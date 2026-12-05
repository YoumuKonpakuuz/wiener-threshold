import Wiener
import Lean

open Lean Elab Command

namespace Wiener.RouteAudit

private partial def visitExpr (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, names) => (seen.insert e, names)
  match e with
  | .const name _ => modify fun (seen, names) => (seen, names.insert name)
  | .proj name _ body =>
    modify fun (seen, names) => (seen, names.insert name)
    visitExpr body
  | .forallE _ type body _ | .lam _ type body _ => do visitExpr type; visitExpr body
  | .letE _ type value body _ => do visitExpr type; visitExpr value; visitExpr body
  | .app fn arg => do visitExpr fn; visitExpr arg
  | .mdata _ body => visitExpr body
  | _ => pure ()

private def exprRefs (e : Expr) (names : NameSet) : NameSet :=
  ((visitExpr e).run ({}, names)).2.2

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def references (info : ConstantInfo) : NameSet := Id.run do
  let names := exprRefs info.type {}
  match info with
  | .inductInfo v => return (v.all ++ v.ctors).foldl NameSet.insert names
  | .ctorInfo v => return names.insert v.induct
  | .recInfo v =>
    return v.rules.foldl (fun set rule => exprRefs rule.rhs (set.insert rule.ctor))
      (v.all.foldl NameSet.insert names)
  | _ => return match info.value? true with
    | some body => exprRefs body names
    | none => names

private partial def exportGraph (env : Environment) (handle : IO.FS.Handle)
    (pending : List Name) (seen : NameHashSet) : IO Nat := do
  match pending with
  | [] => return seen.size
  | name::tail =>
    if seen.contains name then return ← exportGraph env handle tail seen
    let some info := env.find? name | throw (IO.userError s!"Missing declaration {name}")
    let some idx := env.getModuleIdxFor? name | throw (IO.userError s!"Missing module for {name}")
    let some modName := env.header.moduleNames[idx.toNat]? | throw (IO.userError s!"Unknown module for {name}")
    if ["definition", "theorem", "opaque"].contains (kind info) && !(info.hasValue true) then
      throw (IO.userError s!"Missing body for {name}")
    let edges := (references info).toList.mergeSort Name.quickLt
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson modName.toString),
      ("kind", toJson (kind info)), ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial), ("edges", toJson (edges.map Name.toString))]
    handle.putStrLn row.compress
    exportGraph env handle (edges ++ tail) (seen.insert name)

elab "#export_proof_routes" : command => do
  let manifest ← IO.FS.readFile "RouteRoots.txt"
  let mut names := []
  for line in manifest.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty || line.startsWith "#" do
      match line.splitOn " " with
      | [scope, name] =>
        unless scope = "analytic" || scope = "regression" do throwError "Invalid scope: {line}"
        names := name.toName :: names
      | _ => throwError "Invalid root: {line}"
  let out ← IO.FS.Handle.mk "evidence/dependency-graph.jsonl" .write
  let count ← exportGraph (← getEnv) out names {}
  logInfo m!"Exported {count} reachable declarations for {names.length} roots."

end Wiener.RouteAudit

#export_proof_routes
