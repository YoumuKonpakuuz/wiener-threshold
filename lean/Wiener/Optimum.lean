import Wiener.Reindex
import Wiener.Boundary

namespace Wiener.Trees.Tree

theorem total_le (t : Tree) (f g : t.Vertex → Int) (h : ∀ x, f x≤g x) :
    t.total f ≤ t.total g := by
  induction t with
  | point => exact h ()
  | join l r hl hr => exact Int.add_le_add (hl _ _ (fun x=>h (.inl x))) (hr _ _ (fun x=>h (.inr x)))

theorem score_bounded (t : Tree) : t.twiceW ≤ t.order*(t.order*t.diameter) := by
  have rows (x : t.Vertex) : t.total (fun y=>t.dist x y) ≤ t.order*t.diameter := by
    rw [←total_const]
    apply total_le
    exact diameter_bound t x
  have sum := total_le t _ _ rows
  simpa [twiceW,total_const] using sum

/-- Every nonempty fixed-order, fixed-diameter optimisation problem
attains its maximum. We descend on the integer distance from a common
upper bound; no enumeration or structural classification is used. -/
theorem maximiser_exists (witness : Tree) :
    ∃ t : Tree, t.order=witness.order ∧ t.diameter=witness.diameter ∧ t.Maximises := by
  let cap := witness.order*(witness.order*witness.diameter)
  suffices h : ∀ fuel : Nat, ∀ a : Tree, a.order=witness.order →
      a.diameter=witness.diameter → (cap-a.twiceW).toNat=fuel →
      ∃ t : Tree, t.order=witness.order ∧ t.diameter=witness.diameter ∧ t.Maximises by
    exact h _ witness rfl rfl rfl
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro a ho hd hf
    by_cases opt : a.Maximises
    · exact ⟨a,ho,hd,opt⟩
    · have improve : ∃ b : Tree, b.order=a.order ∧ b.diameter=a.diameter ∧ a.twiceW<b.twiceW := by
        apply Classical.byContradiction; intro none
        apply opt
        intro b b₁ b₂
        have impossible : ¬a.twiceW<b.twiceW := fun gt=>none ⟨b,b₁,b₂,gt⟩
        omega
      obtain ⟨b,bo,bd,better⟩ := improve
      have bb : b.twiceW ≤ cap := by simpa only [cap,bo,bd,ho,hd] using score_bounded b
      exact ih (cap-b.twiceW).toNat (by omega) b (bo.trans ho) (bd.trans hd) rfl

/-- It suffices to identify all possible maximisers to prove both
existence and uniqueness of the proposed winner. -/
theorem unique_of_classification (b : Tree)
    (classify : ∀ t : Tree, t.order=b.order → t.diameter=b.diameter → t.Maximises → Nonempty (Iso b t)) :
    b.UniquelyMaximises := by
  obtain ⟨t,ho,hd,opt⟩ := maximiser_exists b
  obtain ⟨e⟩ := classify t ho hd opt
  have win := e.maximises_iff.mpr opt
  refine ⟨win,?_⟩
  intro s so sd sw
  apply classify s so sd
  intro v ov dv
  rw [sw]
  exact win v (ov.trans so) (dv.trans sd)

end Wiener.Trees.Tree
