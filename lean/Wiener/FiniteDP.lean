import Wiener.Diameter

/-! An exhaustive dynamic program for the Wiener maximum at fixed order and
diameter. A row contains one maximum for every attainable pair of root height
and diameter. Root joins range over all positive order splits. Losing a shape
with lower score at the same height/diameter cannot affect any later maximum.
-/
namespace Wiener.FiniteDP
open Wiener.Trees
open Wiener.Trees.Tree

structure Cell where
  size : Int
  height : Int
  diameter : Int
  value : Int
  deriving DecidableEq, Repr

def score (N : Int) (t : Tree) : Int := t.twiceW + 2*(N-t.order)*t.transmission

def profile (N : Int) (t : Tree) : Cell := ⟨t.order,t.height,t.diameter,score N t⟩

def combine (N : Int) (a b : Cell) : Cell :=
  ⟨a.size + b.size, max a.height (1 + b.height),
    max (max a.diameter b.diameter) (a.height + 1 + b.height),
    a.value + b.value + 2*b.size*(N-b.size)⟩

theorem join_profile (N : Int) (a b : Tree) :
    profile N (a.join b) = combine N (profile N a) (profile N b) := by
  simp only [profile, combine, height, diameter, score, order_join, twiceW_join,
    transmission_join, Cell.mk.injEq, true_and]
  grind

def key (a : Cell) := (a.size,a.height,a.diameter)

def Dominates (a b : Cell) : Prop := key a = key b ∧ b.value ≤ a.value

private theorem dom_refl (a : Cell) : Dominates a a := ⟨rfl, Int.le_refl _⟩

private theorem dom_trans {a b c : Cell} (p : Dominates a b) (q : Dominates b c) :
    Dominates a c := ⟨p.1.trans q.1, Int.le_trans q.2 p.2⟩

theorem dominates_combine (N : Int) {a a' b b' : Cell}
    (ha : Dominates a a') (hb : Dominates b b') :
    Dominates (combine N a b) (combine N a' b') := by
  obtain ⟨⟨asize, ah, ad⟩, av⟩ : (a.size = a'.size ∧ a.height = a'.height ∧ a.diameter = a'.diameter) ∧ _ := by
    simpa [Dominates, key] using ha
  obtain ⟨⟨bs, bh, bd⟩, bv⟩ : (b.size = b'.size ∧ b.height = b'.height ∧ b.diameter = b'.diameter) ∧ _ := by
    simpa [Dominates, key] using hb
  simp only [Dominates,key,combine,asize,ah,ad,bs,bh,bd,true_and]
  omega

private def insert (a : Cell) : List Cell → List Cell
  | [] => [a]
  | b :: bs => if key a = key b then (if a.value ≤ b.value then b else a) :: bs
               else b :: insert a bs

private def compress (xs : List Cell) : List Cell := xs.foldl (fun ys x => insert x ys) []

private theorem insert_subset (a : Cell) (xs : List Cell) :
    ∀ y ∈ insert a xs, y = a ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons b bs ih =>
    intro y hy
    by_cases h : key a = key b
    · by_cases v : a.value ≤ b.value <;> simp [insert,h,v] at hy <;> simp_all <;> grind
    · simp [insert,h] at hy
      rcases hy with rfl | hy
      · simp
      · specialize ih y hy; simp_all <;> grind

private theorem insert_covers (a : Cell) (xs : List Cell) :
    ∀ x, x = a ∨ x ∈ xs → ∃ y ∈ insert a xs, Dominates y x := by
  induction xs with
  | nil => intro x h; simp at h; subst x; exact ⟨a, by simp [insert], dom_refl _⟩
  | cons b bs ih =>
    intro x hx
    by_cases h : key a = key b
    · by_cases v : a.value ≤ b.value
      · simp only [insert,if_pos h,if_pos v,List.mem_cons]
        rcases hx with hx | hh
        · subst x; exact ⟨b, Or.inl rfl,h.symm,v⟩
        · exact ⟨x,List.mem_cons.mp hh,dom_refl _⟩
      · simp only [insert,if_pos h,if_neg v,List.mem_cons]
        rcases hx with hx | hh
        · subst x; exact ⟨a,Or.inl rfl,dom_refl _⟩
        · rcases List.mem_cons.mp hh with he | hh
          · subst x; exact ⟨a,Or.inl rfl,h, by omega⟩
          · exact ⟨x,Or.inr hh,dom_refl _⟩
    · rw [insert, if_neg h]
      rcases hx with hx | hh
      · subst x
        obtain ⟨y,hy,dy⟩ := ih a (Or.inl rfl)
        exact ⟨y,List.mem_cons_of_mem _ hy,dy⟩
      · rcases List.mem_cons.mp hh with he | hh
        · subst x; exact ⟨b,by simp,dom_refl _⟩
        · obtain ⟨y,hy,dy⟩ := ih x (Or.inr hh)
          exact ⟨y,List.mem_cons_of_mem _ hy,dy⟩

private theorem fold_subset (xs acc : List Cell) :
    ∀ y ∈ xs.foldl (fun ys x => insert x ys) acc, y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases ih (insert x acc) y hy with e | e
    · rcases insert_subset x acc y e with rfl | e <;> simp_all
    · simp [e]

private theorem fold_covers (xs acc : List Cell) (x : Cell) :
    x ∈ acc ∨ x ∈ xs → ∃ y ∈ xs.foldl (fun ys a => insert a ys) acc, Dominates y x := by
  induction xs generalizing acc x with
  | nil => intro h; simp at h; exact ⟨x,h,dom_refl _⟩
  | cons b bs ih =>
    intro h
    rcases h with h | h
    · obtain ⟨y,hy,dy⟩ := insert_covers b acc x (Or.inr h)
      obtain ⟨z,hz,dz⟩ := ih _ _ (Or.inl hy)
      exact ⟨z,hz,dom_trans dz dy⟩
    · rcases List.mem_cons.mp h with he | h
      · subst x
        obtain ⟨y,hy,dy⟩ := insert_covers b acc b (Or.inl rfl)
        obtain ⟨z,hz,dz⟩ := ih _ _ (Or.inl hy)
        exact ⟨z,hz,dom_trans dz dy⟩
      · exact ih _ _ (Or.inr h)

def candidates (N : Int) (rows : List (List Cell)) : List Cell :=
  (List.range rows.length).flatMap fun i =>
    (rows.getD i []).flatMap fun a =>
      (rows.getD (rows.length - 1 - i) []).map fun b => combine N a b

def next (N : Int) (rows : List (List Cell)) : List Cell :=
  if rows.isEmpty then [profile N .point] else compress (candidates N rows)

def table (N : Int) : Nat → List (List Cell)
  | 0 => []
  | n+1 => let rows := table N n; rows ++ [next N rows]

@[simp] theorem table_length (N : Int) (n : Nat) : (table N n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

private structure Valid (N : Int) (rows : List (List Cell)) : Prop where
  actual : ∀ i, i < rows.length → ∀ a ∈ rows.getD i [],
    ∃ t, profile N t = a ∧ t.order = (i:Int)+1
  covers : ∀ i, i < rows.length → ∀ t : Tree, t.order = (i:Int)+1 →
    ∃ a ∈ rows.getD i [], Dominates a (profile N t)

private theorem candidate_actual {N : Int} {rs : List (List Cell)} (v : Valid N rs)
    {a : Cell} (ha : a ∈ candidates N rs) :
    ∃ t, profile N t = a ∧ t.order = (rs.length:Int)+1 := by
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨i,hi,b,hb,c,hc,rfl⟩ := ha
  obtain ⟨l,hl,ol⟩ := v.actual i hi b hb
  obtain ⟨r,hr,orr⟩ := v.actual (rs.length-1-i) (by omega) c hc
  exact ⟨l.join r, by rw [join_profile, hl, hr], by rw [order_join, ol, orr]; omega⟩

private theorem candidate_covers {N : Int} {rs : List (List Cell)} (v : Valid N rs)
    {l r : Tree} (h : (l.join r).order = (rs.length:Int)+1) :
    ∃ a ∈ candidates N rs, Dominates a (profile N (l.join r)) := by
  have pl := order_pos l
  have pr := order_pos r
  rw [order_join] at h
  let i := l.order.toNat - 1
  have hi : i < rs.length := by dsimp [i]; omega
  have oi : l.order = (i:Int)+1 := by dsimp [i]; omega
  have ri : r.order = ((rs.length-1-i : Nat):Int)+1 := by omega
  obtain ⟨a,ha,da⟩ := v.covers i hi l oi
  obtain ⟨b,hb,db⟩ := v.covers (rs.length-1-i) (by omega) r ri
  refine ⟨combine N a b, ?_, ?_⟩
  · simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i,hi,a,ha,b,hb,rfl⟩
  · rw [join_profile]
    exact dominates_combine N da db

private theorem valid_next {N : Int} {rs : List (List Cell)} (v : Valid N rs) :
    Valid N (rs ++ [next N rs]) := by
  constructor
  · intro i hi a ha
    by_cases h : i < rs.length
    · have hold : (rs ++ [next N rs]).getD i [] = rs.getD i [] := by
        simp [List.getD, List.getElem?_append, h]
      rw [hold] at ha
      exact v.actual _ h _ ha
    · have he : i = rs.length := by simp at hi; omega
      subst i
      simp [List.getD] at ha
      by_cases em : rs.isEmpty
      · have : rs = [] := List.isEmpty_iff.mp em
        subst rs
        simp [next] at ha
        exact ⟨.point,ha.symm,by rfl⟩
      · simp only [next,em, if_false, Bool.false_eq_true] at ha
        rcases fold_subset (candidates N rs) [] a ha with z | z
        · simp at z
        · exact candidate_actual v z
  · intro i hi t ht
    by_cases h : i < rs.length
    · have hold : (rs ++ [next N rs]).getD i [] = rs.getD i [] := by
        simp [List.getD, List.getElem?_append, h]
      rw [hold]
      exact v.covers _ h _ ht
    · have he : i = rs.length := by simp at hi; omega
      subst i
      simp [List.getD]
      cases t with
      | point =>
        have len : rs.length = 0 := by simp at ht; omega
        have : rs = [] := List.length_eq_zero_iff.mp len
        subst rs
        exact ⟨profile N .point, by simp [next], dom_refl _⟩
      | join l r =>
        have lp := order_pos l
        have rp := order_pos r
        have nz : rs.isEmpty = false := by
          cases rs <;> simp_all
          omega
        obtain ⟨a,ha,da⟩ := candidate_covers v ht
        obtain ⟨b,hb,db⟩ := fold_covers (candidates N rs) [] a (Or.inr ha)
        exact ⟨b,by simpa [next,nz,compress] using hb,dom_trans db da⟩

private theorem valid_table (N : Int) (n : Nat) : Valid N (table N n) := by
  induction n with
  | zero => constructor <;> simp [table]
  | succ n ih => exact valid_next ih

def top (N : Nat) : List Cell := (table (N : Int) N).getD (N-1) []

def accepts (rs : List Cell) (d w : Int) : Bool :=
  rs.any (fun a => a.diameter == d && a.value == 2*w) &&
  rs.all (fun a => a.diameter != d || decide (a.value ≤ 2*w))

def IsMaximum (N : Nat) (d w : Int) : Prop :=
  (∃ t : Tree, t.order = (N : Int) ∧ t.diameter = d ∧ t.twiceW = 2*w) ∧
  ∀ t : Tree, t.order = (N : Int) → t.diameter = d → t.twiceW ≤ 2*w

/-- Every successful computational cell gives both existence of a maximizer
and an upper bound over all finite rooted tree presentations of that order. -/
theorem certificate_sound (N : Nat) (hN : 0 < N) (d w : Int)
    (hc : accepts (top N) d w = true) : IsMaximum N d w := by
  have ht : N-1 < (table (N:Int) N).length := by rw [table_length]; omega
  have hn : (((N-1 : Nat) : Int) + 1) = (N : Int) := by omega
  obtain ⟨hex, hall⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨a,ha,hdata⟩ := List.any_eq_true.mp hex
  obtain ⟨t,rfl,ho⟩ := (valid_table (N:Int) N).actual _ ht a ha
  rw [hn] at ho
  simp [profile,score,ho] at hdata
  refine ⟨⟨t,ho,hdata.1,hdata.2⟩,?_⟩
  intro u ou du
  obtain ⟨b,hb,dom⟩ := (valid_table (N:Int) N).covers _ ht u (ou.trans hn.symm)
  have hbd : b.diameter = d := by
    have keyeq := dom.1
    simpa [key,profile,du] using congrArg (fun z => z.2.2) keyeq
  have ub := List.all_eq_true.mp hall b hb
  simp [hbd] at ub
  have low := dom.2
  simp [profile,score,ou] at low
  omega

/-- Completeness of the finite computation: every correct, attained maximum
will be accepted by the same checker. This is independent of the example sizes. -/
theorem certificate_complete (N : Nat) (hN : 0 < N) (d w : Int) (hm : IsMaximum N d w) :
    accepts (top N) d w = true := by
  have ht : N-1 < (table (N:Int) N).length := by rw [table_length]; omega
  have hn : (((N-1 : Nat) : Int) + 1) = (N : Int) := by omega
  have upper (a : Cell) (ha : a ∈ top N) (hd : a.diameter = d) : a.value ≤ 2*w := by
    obtain ⟨t,rfl,ho⟩ := (valid_table (N:Int) N).actual _ ht a ha
    rw [hn] at ho
    have bound := hm.2 t ho hd
    simpa [profile,score,ho] using bound
  obtain ⟨u,ou,du,wu⟩ := hm.1
  obtain ⟨b,hb,db⟩ := (valid_table (N:Int) N).covers _ ht u (ou.trans hn.symm)
  have bd : b.diameter = d := by
    simpa [key,profile,du] using congrArg (fun z => z.2.2) db.1
  have bv : b.value = 2*w := by
    have hi := upper b hb bd
    have lo := db.2
    simp only [profile,score,ou,wu,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero] at lo
    omega
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.any_eq_true.mpr ⟨b,hb,by simp [bd,bv]⟩,?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  by_cases h : a.diameter = d
  · simp [h,upper a ha h]
  · simp [h]

theorem accepts_iff_maximum (N : Nat) (hN : 0 < N) (d w : Int) :
    accepts (top N) d w = true ↔ IsMaximum N d w :=
  ⟨certificate_sound N hN d w,certificate_complete N hN d w⟩

theorem append_checked_row {N : Int} {m : Nat} {rs : List (List Cell)} {a : List Cell}
    (ht : table N m = rs) (hn : next N rs = a) : table N (m+1) = rs ++ [a] := by
  simp [table, ht, hn]

theorem maxima_from_row {N : Nat} (hN : 0 < N) {a : List Cell} {claims : List (Int × Int)}
    (row : top N = a) (verified : claims.all (fun p => accepts a p.1 p.2) = true)
    {d w : Int} (mem : (d,w) ∈ claims) : IsMaximum N d w := by
  apply certificate_sound N hN d w
  rw [row]
  exact List.all_eq_true.mp verified _ mem

end Wiener.FiniteDP
