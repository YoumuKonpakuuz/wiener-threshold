import Wiener.EndMove

namespace Wiener.Ends

private theorem forest_nonempty_cost {h : Nat} (xs : List (End h)) :
    (xs.map (size h)).sum = 0 ∨ h+1 ≤ (xs.map (size h)).sum := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x xs => have p := path_fits h x; simp only [List.map_cons,List.sum_cons]; omega

private theorem sibling_cost {h : Nat} {c x : End h} {xs : List (End h)}
    (mem : c ∈ x::xs) :
    size (h+1) (x,xs) - (1+size h c) = 0 ∨ h+1 ≤ size (h+1) (x,xs) - (1+size h c) := by
  cases xs with
  | nil =>
    have eq : c=x := by simpa using mem
    subst c
    simp [size]
  | cons y ys =>
    rcases List.mem_cons.mp mem with eq | within
    · subst c; have p := path_fits h y; simp only [size,List.map_cons,List.sum_cons]; omega
    · have p := path_fits h x; have q := child_size_le_parent within
      simp only [size,List.map_cons,List.sum_cons] at *; omega

/-- The selected arms account for a fixed block of attachments. Every
remaining attachment index is at most the total number of residual vertices. -/
theorem Projection.residual {u a b h : Nat} {e : End h} {is : List Nat} (p : Projection u a b h e is) :
    ∃ tail : List Nat, is = List.replicate a 1 ++ List.replicate (u+b+2) (u+2) ++ tail ∧
      ∀ i ∈ tail, i ≤ tail.length := by
  induction p with
  | here xs =>
    let t := (xs.map (size (u+1))).sum
    refine ⟨List.replicate t (u+2),by simp [t,List.append_assoc],?_⟩
    have f := forest_nonempty_cost xs
    simp only [List.mem_replicate,List.length_replicate]
    intro i hi; dsimp [t] at *; omega
  | @down h c x xs is mem child ih =>
    obtain ⟨tail,he,sub⟩ := ih
    let s := size (h+1) (x,xs) - (1+size h c)
    refine ⟨tail ++ List.replicate s (h+1),by simp [he,List.append_assoc,s],?_⟩
    intro i hi
    have sc := sibling_cost mem
    simp only [List.mem_append,List.mem_replicate] at hi
    simp only [List.length_append,List.length_replicate]
    rcases hi with inside | extra
    · have q := sub i inside; omega
    · dsimp [s] at *; omega

private theorem sum_app_int (l r : List Int) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega

private theorem sum_rep_int (n : Nat) (x : Int) : (List.replicate n x).sum = (n:Int)*x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.sum_cons,ih,Int.natCast_succ]; grind

theorem Projection.sharp_moment {u a b h : Nat} {e : End h} {is : List Nat} (p : Projection u a b h e is) :
    let R := (is.length:Int) - ((a:Int)+(b:Int)+(u:Int)+2)
    (is.map (fun (i:Nat) => (i:Int)-1)).sum ≤ ((u:Int)+(b:Int)+2)*((u:Int)+1)+R*(R-1) := by
  obtain ⟨tail,he,cap⟩ := p.residual
  subst is
  let z := (tail.length:Int)
  have ht := Wiener.Fork.attachment_sum (tail.map (fun (i:Nat) => (i:Int))) (z-1) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have bound := cap i hi
    dsimp [z]; omega)
  dsimp only at *
  simp only [List.length_map,List.map_map,Function.comp_def] at ht
  simp only [List.map_append,List.length_append,List.length_replicate,List.map_replicate,
    sum_app_int,sum_rep_int,Int.natCast_add,Int.natCast_succ]
  grind

end Wiener.Ends
