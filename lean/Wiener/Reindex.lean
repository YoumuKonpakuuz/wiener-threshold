import Wiener.Isometry
import Wiener.Reroot
import Wiener.Leaves

namespace Wiener.Trees.Tree

def Iso.refl (a : Tree) : Iso a a := ⟨id,id,fun _=>rfl,fun _=>rfl,fun _ _=>rfl⟩

def Iso.symm {a b : Tree} (e : Iso a b) : Iso b a :=
  ⟨e.invFun,e.toFun,e.right_inv,e.left_inv,fun x y => by
    have := e.isometry (e.invFun x) (e.invFun y); simpa [e.right_inv] using this.symm⟩

def Iso.trans {a b c : Tree} (e : Iso a b) (f : Iso b c) : Iso a c :=
  ⟨fun x=>f.toFun (e.toFun x),fun y=>e.invFun (f.invFun y),
    fun x=>by simp [f.left_inv,e.left_inv],fun y=>by simp [e.right_inv,f.right_inv],
    fun x y=>(e.isometry x y).trans (f.isometry _ _)⟩

structure RootIso (a b : Tree) extends Iso a b where
  rootDist : ∀ x, a.depth x=b.depth (toFun x)

def RootIso.refl (a : Tree) : RootIso a a := ⟨Iso.refl a,fun _=>rfl⟩

def RootIso.trans {a b c : Tree} (e : RootIso a b) (f : RootIso b c) : RootIso a c :=
  ⟨e.toIso.trans f.toIso, fun x=>(e.rootDist x).trans (f.rootDist _)⟩

def RootIso.join {a b c d : Tree} (e : RootIso a b) (f : RootIso c d) :
    RootIso (a.join c) (b.join d) where
  toFun := Sum.map e.toFun f.toFun
  invFun := Sum.map e.invFun f.invFun
  left_inv x := by cases x <;> simp [Sum.map,e.left_inv,f.left_inv]
  right_inv y := by cases y <;> simp [Sum.map,e.right_inv,f.right_inv]
  isometry x y := by cases x <;> cases y <;> simp [Sum.map,dist,e.isometry,f.isometry,e.rootDist,f.rootDist]
  rootDist x := by cases x <;> simp [Sum.map,depth,e.rootDist,f.rootDist]

/-- Swapping the root across the joining edge preserves the unrooted metric. -/
def edgeSwap (a b : Tree) : Iso (a.join b) (b.join a) where
  toFun := fun | .inl x=>.inr x | .inr x=>.inl x
  invFun := fun | .inl x=>.inr x | .inr x=>.inl x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  isometry x y := by cases x <;> cases y <;> rfl

/-- Reordering children at the same root preserves the rooted metric. -/
def siblings (a b c : Tree) : RootIso ((a.join b).join c) ((a.join c).join b) where
  toFun := fun | .inl (.inl x)=>.inl (.inl x) | .inl (.inr x)=>.inr x | .inr x=>.inl (.inr x)
  invFun := fun | .inl (.inl x)=>.inl (.inl x) | .inl (.inr x)=>.inr x | .inr x=>.inl (.inr x)
  left_inv x := by rcases x with (x|x)|x <;> rfl
  right_inv x := by rcases x with (x|x)|x <;> rfl
  isometry x y := by rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> simp only [dist,depth] <;> omega
  rootDist x := by rcases x with (x|x)|x <;> rfl

theorem Iso.order_eq {a b : Tree} (e : Iso a b) : a.order=b.order := e.transport (fun _=>1)

theorem Iso.twiceW_eq {a b : Tree} (e : Iso a b) : a.twiceW=b.twiceW := by
  unfold twiceW
  simp only [e.isometry]
  have inner (x : a.Vertex) := e.transport (b.dist (e.toFun x))
  simp only [inner]
  exact e.transport (fun x => b.total (b.dist x))

theorem Iso.diameter_eq {a b : Tree} (e : Iso a b) : a.diameter=b.diameter := by
  obtain ⟨x,y,h⟩ := diameter_attained a
  obtain ⟨z,w,g⟩ := diameter_attained b
  have hab := diameter_bound b (e.toFun x) (e.toFun y)
  have hba := diameter_bound a (e.invFun z) (e.invFun w)
  rw [←e.isometry] at hab
  rw [e.isometry,e.right_inv,e.right_inv] at hba
  omega

theorem Iso.degree_eq {a b : Tree} (e : Iso a b) (x : a.Vertex) :
    Wiener.Reroot.degree a x=Wiener.Reroot.degree b (e.toFun x) := by
  have h := e.transport (fun y => if b.dist (e.toFun x) y=1 then 1 else 0)
  simp only [←e.isometry] at h
  change Wiener.Reroot.neighbours a x=Wiener.Reroot.neighbours b (e.toFun x) at h
  rw [Wiener.Reroot.neighbours_eq_degree, Wiener.Reroot.neighbours_eq_degree] at h
  omega

theorem Iso.ecc_eq {a b : Tree} (e : Iso a b) (x : a.Vertex) :
    Wiener.Reroot.ecc a x = Wiener.Reroot.ecc b (e.toFun x) := by
  obtain ⟨y,hy⟩ := Wiener.Reroot.ecc_attained a x
  obtain ⟨z,hz⟩ := Wiener.Reroot.ecc_attained b (e.toFun x)
  have ab := Wiener.Reroot.ecc_bound b (e.toFun x) (e.toFun y)
  have ba := Wiener.Reroot.ecc_bound a x (e.invFun z)
  rw [←e.isometry] at ab
  rw [e.isometry,e.right_inv] at ba
  omega

theorem Iso.maximises_iff {a b : Tree} (e : Iso a b) : a.Maximises ↔ b.Maximises := by
  unfold Maximises
  rw [e.order_eq,e.diameter_eq,e.twiceW_eq]

end Wiener.Trees.Tree

noncomputable section
namespace Wiener.Reroot
open Wiener.Relocate Wiener.Trees Wiener.Trees.Tree

def initialIso (s : Spine) (b : Tree) :
    RootIso (initialJoin s b).core (s.core.join b) := by
  cases s with
  | single => apply RootIso.refl
  | cons t s => exact siblings t b s.core

def decompositionIso (t : Tree) (x : t.Vertex) : RootIso (decompose t x).core t := by
  induction t with
  | point => exact RootIso.refl _
  | join l r hl hr =>
    cases x with
    | inl x => exact (initialIso _ _).trans ((hl x).join (RootIso.refl _))
    | inr x => exact (RootIso.refl _).join (hr x)

def backWithIso (s : Spine) (b : Tree) : Iso (backWith s b) (s.core.join b) := by
  induction s generalizing b with
  | single => exact Iso.refl _
  | cons t s ih =>
    exact ((ih (t.join b)).trans (edgeSwap s.core (t.join b))).trans (siblings t b s.core).toIso

def backwardsIso (s : Spine) : Iso (backwards s) s.core := by
  cases s with
  | single => exact Iso.refl _
  | cons t s => exact (backWithIso s t).trans (edgeSwap s.core t)

/-- Rerooting an arbitrary finite tree is a bijective isometry of all
its vertices, even when several subtrees have identical statistics. -/
def rerootIso (t : Tree) (x : t.Vertex) : Iso (reroot t x) t :=
  (backwardsIso _).trans (decompositionIso t x).toIso

end Wiener.Reroot
