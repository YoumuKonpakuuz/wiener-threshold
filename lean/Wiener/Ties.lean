import Wiener.Centre
import Wiener.SimpleEnds
import Wiener.EndMove

namespace Wiener.Ties
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Centre

/-- A tip rooted at the former second path vertex. The Boolean chooses
the single support or the balanced pair of supports. The tip uses l extra
vertices in addition to the three vertices on its diametral path. -/
def tip (l : Nat) : Bool → Tree
  | false => point.join (star (l+1))
  | true => (point.join (star ((l+1)/2))).join (star (l/2))

/-- Two independently chosen tips joined across g intervening vertices. -/
def form (g l r : Nat) (s t : Bool) := (tip l s).join (extendStem g (tip r t))

theorem tip_order (l : Nat) (s : Bool) : (tip l s).order=(l:Int)+3 := by
  cases s <;> simp only [tip,order_join,order_point,star_order,Int.natCast_succ] <;> omega

theorem form_order (g l r : Nat) (s t : Bool) :
    (form g l r s t).order=(g:Int)+l+r+6 := by
  simp only [form,order_join,extendOrder,tip_order]; omega

theorem tip_height (l : Nat) (s : Bool) (hs : s=true → 2≤l) : (tip l s).height=2 := by
  cases s with
  | false => simp [tip,height,height_star_succ]; decide
  | true =>
    have h := hs rfl
    obtain ⟨a,ha⟩ : ∃ a, (l+1)/2=a+1 := ⟨(l+1)/2-1,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, l/2=b+1 := ⟨l/2-1,by omega⟩
    simp [tip,ha,hb,height,height_star_succ]; decide

theorem form_diameter (g l r : Nat) (s t : Bool)
    (hs : s=true → 2≤l) (ht : t=true → 2≤r) :
    (form g l r s t).diameter=(g:Int)+5 := by
  have h₁ := diameter_height (tip l s)
  have h₂ := diameter_height (tip r t)
  have bound := stemDiameter g (tip r t)
  simp only [form,diameter,stemHeight,tip_height l s hs,tip_height r t ht] at *
  omega

noncomputable def formSwap (g l r : Nat) (s t : Bool) :
    Iso (form g l r s t) (form g r l t s) :=
  (edgeSwap _ _).trans (by simpa only [form,extend_same] using shiftIso g (tip r t) (tip l s))

private theorem fork_tip_metrics (l : Nat) :
    (tip l false).transmission-(tip l true).transmission=1 ∧
    (tip l false).twiceW-(tip l true).twiceW =
      2*((tip l false).order-Wiener.Fork.boundary (l:Int)) := by
  have hq : (l+1)/2+l/2=l := by omega
  have sc := split_wiener point ((l+1)/2) (l/2)
  have rt := split_rounding l
  simp only [unsplit,split,hq] at sc
  constructor
  · simp only [tip,transmission_join,transmission_point,star_transmission,star_order,Int.natCast_succ]
    omega
  · change (point.join (star (l+1))).twiceW -
      ((point.join (star ((l+1)/2))).join (star (l/2))).twiceW = _
    rw [sc,rt]
    simp only [tip]
    change 2*(_ - 1 - 2*_ * _) = 2*(_-(1+2*_*_))
    grind

theorem toggle_left (g l r : Nat) (t : Bool) :
    (form g l r false t).twiceW-(form g l r true t).twiceW =
      2*((form g l r false t).order-Wiener.Fork.boundary (l:Int)) := by
  obtain ⟨hd,hw⟩ := fork_tip_metrics l
  let v := extendStem g (tip r t)
  have mul := congrArg (fun z : Int => z*v.order) hd
  simp only at mul
  change ((tip l false).join v).twiceW-((tip l true).join v).twiceW = _
  simp only [form,twiceW_join,order_join,tip_order,v] at *
  grind

theorem toggle_right (g l r : Nat) (s : Bool) :
    (form g l r s false).twiceW-(form g l r s true).twiceW =
      2*((form g l r s false).order-Wiener.Fork.boundary (r:Int)) := by
  rw [(formSwap g l r s false).twiceW_eq,(formSwap g l r s true).twiceW_eq,
    (formSwap g l r s false).order_eq,toggle_left]

noncomputable def stemIso {a b : Tree} (h : Nat) (e : RootIso a b) :
    RootIso (extendStem h a) (extendStem h b) := by
  induction h with
  | zero => exact e
  | succ h ih => exact (RootIso.refl point).join ih

private theorem exactTip {a b H : Nat} {E : End H} (hE : ExactFork 0 a b H E) :
    ∃ p, H=p+2 ∧ toTree H E=extendStem p ((point.join (star (b+1))).join (star (a+1))) := by
  induction hE with
  | here =>
    refine ⟨0,rfl,?_⟩
    change (point.join (toTree 1 (arm 0 b))).join (toTree 1 (arm 0 a)) = _
    rw [arm_is_stemStar,arm_is_stemStar]
    rfl
  | up hf ih =>
    obtain ⟨p,hp,ht⟩ := ih
    refine ⟨p+1,by omega,?_⟩
    exact congrArg (point.join ·) ht

private theorem simpleTip (h l : Nat) :
    toTree (h+2) (arm (h+1) l)=extendStem h (tip l false) := by
  rw [arm_is_stemStar]
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (point.join ·) ih

/-- A classified end is represented by an explicitly balanced split when
its flag is true. Differences in ordering of the two children give
root-preserving isometries. -/
theorem identified (h m : Nat) {n : Int} (e : End (h+2))
    (cl : Classified (h+1) n m e) :
    ∃ (l : Nat) (s : Bool), size (h+2) e=h+3+l ∧
      (s=true → l=m) ∧ Nonempty (RootIso (toTree (h+2) e) (extendStem h (tip l s))) := by
  rcases cl with ⟨l,rfl⟩ | ⟨_,w,a,b,ex,ab,ab',ba'⟩
  · exact ⟨l,false,by rw [arm_size]; omega,by simp,by rw [simpleTip]; exact ⟨RootIso.refl _⟩⟩
  · obtain ⟨p,len,ht⟩ := exactTip ex
    change (size (h+2) e : Int) - (((h+1:Nat):Int)+2) = (m:Int) at w
    have ph : p=h := by omega
    subst p
    refine ⟨m,true,by omega,fun _ => rfl,?_⟩
    rw [ht]
    by_cases xy : a≤b
    · have a₁ : a+1=m/2 := by omega
      have b₁ : b+1=(m+1)/2 := by omega
      rw [a₁,b₁]
      exact ⟨RootIso.refl _⟩
    · have a₁ : a+1=(m+1)/2 := by omega
      have b₁ : b+1=m/2 := by omega
      rw [a₁,b₁]
      exact ⟨stemIso h (siblings point _ _)⟩

private theorem stem_sum (a b : Nat) (t : Tree) :
    extendStem a (extendStem b t)=extendStem (a+b) t := by
  simp only [extend_same,extend_add]

noncomputable def identifiedPair (h g l r : Nat) (s t : Bool) (e f : End (h+2))
    (el : RootIso (toTree (h+2) e) (extendStem h (tip l s)))
    (fr : RootIso (toTree (h+2) f) (extendStem h (tip r t))) :
    Iso (doubleEnd (h+2) g e f) (form (h+g+h) l r s t) := by
  have x := (el.join (stemIso g fr)).toIso
  rw [stem_sum] at x
  let y := collect_stems (tip l s) (tip r t) h (g+h)
  exact (Nat.add_assoc h g h).symm ▸ x.trans y

private noncomputable def unflaggedIso (g l r : Nat) :
    Iso (form g l r false false) (doubleBroom (g+2) (l+1) (r+1)) := by
  have h := collect_stems (star (l+1)) (star (r+1)) 1 (g+1)
  have eq : 1+(g+1)=g+2 := by omega
  rw [eq] at h
  change Iso ((extendStem 1 (star (l+1))).join (extendStem g (extendStem 1 (star (r+1)))))
    ((star (l+1)).join (stemStar (g+2) (r+1)))
  rw [stem_sum,←extend_star,←extend_same]
  exact h

private theorem score_unflagged (g l r m : Nat) (s t : Bool)
    (n : (g:Int)+l+r+6=Wiener.Fork.boundary (m:Int))
    (hs : s=true → l=m) (ht : t=true → r=m) :
    (form g l r s t).twiceW=(form g l r false false).twiceW := by
  cases s <;> cases t
  · rfl
  · have hi := ht rfl
    have z := toggle_right g l r false
    have same : Wiener.Fork.boundary (r:Int)=Wiener.Fork.boundary (m:Int) := hi ▸ rfl
    rw [form_order,n,same] at z
    omega
  · have hi := hs rfl
    have z := toggle_left g l r false
    have same : Wiener.Fork.boundary (l:Int)=Wiener.Fork.boundary (m:Int) := hi ▸ rfl
    rw [form_order,n,same] at z
    omega
  · have hi := hs rfl
    have hj := ht rfl
    have z := toggle_left g l r true
    have y := toggle_right g l r false
    have same₁ : Wiener.Fork.boundary (l:Int)=Wiener.Fork.boundary (m:Int) := hi ▸ rfl
    have same₂ : Wiener.Fork.boundary (r:Int)=Wiener.Fork.boundary (m:Int) := hj ▸ rfl
    rw [form_order,n,same₁] at z
    rw [form_order,n,same₂] at y
    omega

private theorem mass_sorted (g l r : Nat) (hs : l≤r)
    (opt : (form g l r false false).Maximises) : r≤l+1 := by
  let a := (l+r)/2
  let b := (l+r+1)/2
  have pair := balanced_among_brooms (g+2) (l+1) (r+1) (a+1) (b+1)
    (by omega) (by dsimp [a,b]; omega) (by dsimp [a,b]; omega) (by dsimp [a,b]; omega)
  have win := (unflaggedIso g l r).maximises_iff.mp opt
  have score := win (doubleBroom (g+2) (a+1) (b+1))
    (by rw [doubleBroom_order,doubleBroom_order]; dsimp [a,b]; omega)
    (by rw [doubleBroom_diameter _ _ _ (by omega) (by omega),
      doubleBroom_diameter _ _ _ (by omega) (by omega)])
  obtain ⟨lm,rm⟩ := pair.2.mp (Int.le_antisymm pair.1 score)
  dsimp [a,b] at *
  omega

/-- The three templates in even/odd parameter notation. A third class is
eligible only when the two unsplit ends have the same leaf count. -/
def Family (G lo m : Nat) (T : Tree) : Prop :=
  Nonempty (Iso T (form G lo m false false)) ∨
  Nonempty (Iso T (form G lo m false true)) ∨
  (lo=m ∧ Nonempty (Iso T (form G lo m true true)))

theorem family_transport {G lo m : Nat} {T U : Tree}
    (eq : Iso T U) (fam : Family G lo m U) : Family G lo m T := by
  unfold Family at fam
  rcases fam with a | b | ⟨eligible,⟨c⟩⟩
  · obtain ⟨a⟩ := a; exact Or.inl ⟨eq.trans a⟩
  · obtain ⟨b⟩ := b; exact Or.inr (Or.inl ⟨eq.trans b⟩)
  · exact Or.inr (Or.inr ⟨eligible,⟨eq.trans c⟩⟩)

theorem flag_family (G lo m : Nat) (s t : Bool) (elig : s=true → lo=m) :
    Family G lo m (form G lo m s t) := by
  cases s <;> cases t
  · exact Or.inl ⟨Iso.refl _⟩
  · exact Or.inr (Or.inl ⟨Iso.refl _⟩)
  · obtain rfl := elig rfl
    exact Or.inr (Or.inl ⟨formSwap ..⟩)
  · exact Or.inr (Or.inr ⟨elig rfl,⟨Iso.refl _⟩⟩)

/-- Reusable finite/analytic boundary step. A maximiser with the two
specified end forms automatically has the balanced allocation of extras. -/
theorem family_of_tip_representation (k G : Nat) (T : Tree) (hk : 4≤k)
    (n : (G:Int)+k+5=Wiener.Fork.boundary ((k/2:Nat):Int))
    (order : T.order=(G:Int)+k+5) (opt : T.Maximises)
    (l r : Nat) (s t : Bool) (iden : Iso T (form G l r s t))
    (ls : s=true → l=k/2) (rt : t=true → r=k/2) : Family G ((k-1)/2) (k/2) T := by
  let m := k/2
  have hm : 2≤m := by dsimp [m]; omega
  have counts := iden.order_eq
  rw [form_order] at counts
  have lm : l+r=k-1 := by omega
  have boundary : (G:Int)+l+r+6=Wiener.Fork.boundary (m:Int) := (by omega : (G:Int)+l+r+6=(G:Int)+k+5) |>.trans n
  have oo := (iden.maximises_iff.mp opt)
  have ow := transfer_maximises (a:=form G l r s t) (b:=form G l r false false)
    (by rw [form_order,form_order])
    (by rw [form_diameter _ _ _ _ _ (by intro z; have := ls z; omega)
      (by intro z; have := rt z; omega),form_diameter _ _ _ _ _ (by simp) (by simp)])
    (score_unflagged G l r m s t boundary ls rt) oo
  by_cases sorted : l≤r
  · have sm := mass_sorted G l r sorted ow
    have lhs : l=(k-1)/2 := by omega
    have rhs : r=m := by dsimp [m]; omega
    rw [lhs,rhs] at iden
    exact family_transport iden (flag_family G _ _ s t (by intro hs; have := ls hs; omega))
  · have sm := mass_sorted G r l (by omega) ((formSwap G l r false false).maximises_iff.mp ow)
    have lhs : r=(k-1)/2 := by omega
    have rhs : l=m := by dsimp [m]; omega
    have flip := iden.trans (formSwap G l r s t)
    rw [lhs,rhs] at flip
    exact family_transport flip (flag_family G _ _ t s (by intro ht; have := rt ht; omega))

theorem boundary_classes_necessary (k G : Nat) (T : Tree) (hk : 24≤k)
    (n : (G:Int)+k+5=Wiener.Fork.boundary ((k/2:Nat):Int))
    (order : T.order=(G:Int)+k+5) (diam : T.diameter=(G:Int)+5) (opt : T.Maximises) :
    Family G ((k-1)/2) (k/2) T := by
  let m := k/2
  let h := k-3
  let g := G-2*h
  have hm : 12≤(m:Int) := by dsimp [m]; omega
  have hn : T.order=Wiener.Fork.boundary (m:Int) := order.trans n
  have long := Wiener.Fork.long_diameter m T.order k (k-1:Int) hm (Int.le_of_eq hn.symm)
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  have gsum : h+g+h=G := by dsimp [h,g]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := maximal_canonical T (h+2) g (by dsimp [h] at *; omega)
    (by dsimp [h] at *; omega) opt
  let T' := doubleEnd (h+2) g e f
  have clOrd := iso.order_eq
  change T.order=T'.order at clOrd
  have clDi := iso.diameter_eq
  change T.diameter=T'.diameter at clDi
  have sizes : T'.order=(size (h+2) e:Int)+(g:Int)+(size (h+2) f:Int) := by
    simp only [T',doubleEnd,order_join,extendOrder,order_toTree]; omega
  obtain ⟨le,ri⟩ := doubleEnd_classify_both e f m (k-1:Int) (iso.maximises_iff.mp opt) hm
    (by change _≤T'.order; rw [←clOrd,hn]; exact Int.le_refl _) (by dsimp [m]; omega)
    (by change (size (h+2) e:Int)+(size (h+2) f:Int)-_= _; dsimp [h] at *; omega)
    (by change _<T'.diameter-2; omega)
  obtain ⟨l,s,lcnt,ls,⟨il⟩⟩ := identified h m e le
  obtain ⟨r,t,rcnt,rt,⟨ir⟩⟩ := identified h m f ri
  have iden := iso.trans (identifiedPair h g l r s t e f il ir)
  rw [gsum] at iden
  exact family_of_tip_representation k G T (by omega) n order opt l r s t iden ls rt

/-- For every candidate of the transition order and diameter, this is an
if-and-only-if classification up to actual unrooted isometry. -/
theorem iff_of_boundary_necessity (k G : Nat) (T : Tree) (hk : 1≤k)
    (classify : ∀ U : Tree, U.order=(G:Int)+k+5 → U.diameter=(G:Int)+5 →
      U.Maximises → Family G ((k-1)/2) (k/2) U)
    (n : (G:Int)+k+5=Wiener.Fork.boundary ((k/2:Nat):Int))
    (order : T.order=(G:Int)+k+5) (diam : T.diameter=(G:Int)+5) :
    T.Maximises ↔ Family G ((k-1)/2) (k/2) T := by
  refine ⟨classify T order diam,?_⟩
  intro belongs
  let lo := (k-1)/2
  let m := k/2
  let base := form G lo m false false
  have count : base.order=(G:Int)+k+5 := by simp only [base,form_order,lo,m]; omega
  have baseD : base.diameter=(G:Int)+5 := form_diameter G lo m false false (by simp) (by simp)
  have size : (G:Int)+lo+m+6=Wiener.Fork.boundary (m:Int) := by
    rw [←form_order G lo m false false]
    exact count.trans n
  have score (u : Tree) (f : Family G lo m u) : u.twiceW=base.twiceW := by
    unfold Family at f
    rcases f with z | z | ⟨same,⟨e⟩⟩
    · obtain ⟨e⟩ := z; exact e.twiceW_eq
    · obtain ⟨e⟩ := z; exact e.twiceW_eq.trans (score_unflagged G lo m m false true size (by simp) (by simp))
    · exact e.twiceW_eq.trans (score_unflagged G lo m m true true size (fun _=>same) (by simp))
  obtain ⟨u,uo,ud,win⟩ := maximiser_exists base
  have uf := classify u (uo.trans count) (ud.trans baseD) win
  exact transfer_maximises ((uo.trans count).trans order.symm) ((ud.trans baseD).trans diam.symm)
    ((score u uf).trans (score T belongs).symm) win

theorem boundary_classes (k G : Nat) (T : Tree) (hk : 24≤k)
    (n : (G:Int)+k+5=Wiener.Fork.boundary ((k/2:Nat):Int))
    (order : T.order=(G:Int)+k+5) (diam : T.diameter=(G:Int)+5) :
    T.Maximises ↔ Family G ((k-1)/2) (k/2) T :=
  iff_of_boundary_necessity k G T (by omega) (fun U=>boundary_classes_necessary k G U hk n)
    n order diam

private theorem atDepth_join (a b : Tree) (j : Int) :
    (a.join b).atDepth j = a.atDepth j+b.atDepth (j-1) := by
  change a.atDepth j+b.total (fun x => if 1+b.depth x=j then 1 else 0)=_
  have eq (x : b.Vertex) : 1+b.depth x=j ↔ b.depth x=j-1 := by omega
  simp only [eq,atDepth]

private theorem stem_top (g : Nat) (t : Tree) :
    (extendStem g t).atDepth ((g:Int)+t.height)=t.atDepth t.height := by
  have non := height_nonneg t
  induction g with
  | zero => simp [extendStem]
  | succ g ih =>
    rw [extendStem,atDepth_join]
    have add : ((g+1:Nat):Int)+t.height-1=(g:Int)+t.height := by omega
    have ne : 0≠((g+1:Nat):Int)+t.height := by omega
    rw [add,ih]
    change (if 0=((g+1:Nat):Int)+t.height then 1 else 0)+t.atDepth t.height=_
    rw [if_neg ne]; omega

def tops (l : Nat) (s : Bool) : Int := (l:Int) + if s then 0 else 1

private theorem tip_top (l : Nat) (s : Bool) : (tip l s).atDepth 2=tops l s := by
  cases s <;> simp only [tip,atDepth_join,tops] <;>
    change _ = _
  · change 0+(star (l+1)).atDepth 1 = (l:Int)+1
    rw [star_top]; omega
  · change 0+(star ((l+1)/2)).atDepth 1+(star (l/2)).atDepth 1=(l:Int)+0
    rw [star_top,star_top]; omega

/-- Number of ordered vertex pairs at the diameter in every eligible
template. This distinguishes the candidate isomorphism classes. -/
theorem form_diametral_pairs (G l r : Nat) (s t : Bool)
    (hs : s=true → 2≤l) (ht : t=true → 2≤r) :
    (form G l r s t).pairCount ((G:Int)+5) = 2*tops l s*tops r t := by
  let L := tip l s
  let R := tip r t
  have lh : L.height=2 := tip_height l s hs
  have rh : R.height=2 := tip_height r t ht
  have left := diameter_height L
  have right := diameter_height R
  have remote := stemDiameter G R
  have ld : L.diameter<(G:Int)+5 := by omega
  have rd : (extendStem G R).diameter<(G:Int)+5 := by omega
  have ht' := stemHeight G R
  have eq := pairCount_cross L (extendStem G R) ((G:Int)+5) (by omega)
  rw [pairCount_above _ _ ld,pairCount_above _ _ rd,ht',stem_top,lh,rh,
    tip_top,tip_top] at eq
  exact (by simpa only [Int.zero_add] using eq)

/-- Distinctness of the two classes for even k and the three classes for
odd k. Each comparison uses a graph-isomorphism invariant. -/
theorem boundary_forms_distinct (G lo m : Nat) (hm : 2≤m) :
    ¬Nonempty (Iso (form G lo m false false) (form G lo m false true)) ∧
    (lo=m →
      (¬Nonempty (Iso (form G lo m false true) (form G lo m true true)) ∧
       ¬Nonempty (Iso (form G lo m false false) (form G lo m true true)))) := by
  have first := form_diametral_pairs G lo m false false (by simp) (by simp)
  have second := form_diametral_pairs G lo m false true (by simp) (fun _=>hm)
  simp only [tops,Bool.false_eq_true,↓reduceIte,Int.add_zero] at first second
  constructor
  · rintro ⟨e⟩
    have same := e.pairCount_eq ((G:Int)+5)
    grind
  · rintro rfl
    have third := form_diametral_pairs G lo lo true true (fun _=>hm) (fun _=>hm)
    simp only [tops,↓reduceIte,Int.add_zero] at third
    constructor <;> rintro ⟨e⟩ <;>
      have same := e.pairCount_eq ((G:Int)+5) <;> grind

theorem class_parity (k : Nat) (hk : 1≤k) :
    ((k-1)/2=k/2) ↔ k%2=1 := by omega

noncomputable def unsplit_is_paper_broom (k G : Nat) (hk : 1≤k) :
    Iso (form G ((k-1)/2) (k/2) false false) (paperBroom k (G+1)) := by
  let e := (unflaggedIso G ((k-1)/2) (k/2)).trans (broomSwap (G+2) (((k-1)/2)+1) ((k/2)+1))
  have count : (k-1)/2+1=k-k/2 := by omega
  rw [count] at e
  exact e.trans (toPaperBroom k (G+1)).symm

/-- The one-split template is the explicit single-split construction used
in the lower bound in the paper. -/
noncomputable def single_is_paper_split (k G : Nat) (hk : 1≤k) :
    Iso (form G ((k-1)/2) (k/2) false true) (paperSplit k (G+1)) := by
  let lo := (k-1)/2
  let p := k/2/2
  let q := (k/2+1)/2
  let u := extendStem G (tip lo false)
  have move := (formSwap G lo (k/2) false true)
  let s₁ := siblings (point.join (star q)) (star p) u
  let s₂ := (siblings point (star q) u).join (RootIso.refl (star p))
  let s₃ := siblings (point.join u) (star q) (star p)
  have ex : point.join u=stemStar (G+1+1) (k-k/2) := by
    have sum : lo+1=k-k/2 := by dsimp [lo]; omega
    change extendStem (G+1) (extendStem 1 (star (lo+1)))=_
    rw [stem_sum,extend_same,extend_star,sum]
  have res := (((move.trans s₁.toIso).trans s₂.toIso).trans s₃.toIso)
  rw [ex] at res
  exact res

/-- j is the number of spine vertices between the two tip roots. -/
def atBoundaryGap (k : Nat) := claimedThreshold k-k-6

theorem gap_boundary (k : Nat) (hk : 24≤k) :
    ((atBoundaryGap k:Int)+(k:Int)+5)=Wiener.Fork.boundary ((k/2:Nat):Int) := by
  let m := k/2
  let n := Wiener.Fork.boundary (m:Int)
  have hm : 12≤(m:Int) := by dsimp [m]; omega
  have length := Wiener.Fork.long_diameter m n k (k-1:Int) hm (Int.le_refl _)
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  have cast : (claimedThreshold k:Int)=n+1 := threshold_cast k
  change (atBoundaryGap k:Int)+(k:Int)+5=n
  unfold atBoundaryGap
  omega

/-- Unrestricted transition classification with the order exactly one
below the paper's closed-form threshold. -/
theorem at_sharp_boundary (k : Nat) (hk : 24≤k) (T : Tree)
    (order : T.order=(claimedThreshold k:Int)-1) (diam : T.diameter=T.order-k) :
    T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T := by
  have g := gap_boundary k hk
  have c := threshold_cast k
  exact boundary_classes k _ T hk g (by omega) (by omega)

theorem boundary_winners (k : Nat) (hk : 24≤k) :
    let G := atBoundaryGap k
    let l := (k-1)/2
    let m := k/2
    (form G l m false false).Maximises ∧ (form G l m false true).Maximises ∧
      (k%2=1 → (form G l m true true).Maximises) := by
  dsimp only
  have n := gap_boundary k hk
  let G := atBoundaryGap k
  let l := (k-1)/2
  let m := k/2
  have win (s t : Bool) (elig : s=true → l=m) : (form G l m s t).Maximises := by
    apply (boundary_classes k G _ hk n ?_ ?_).mpr (flag_family G l m s t elig)
    · rw [form_order]; dsimp [l,m]; omega
    · exact form_diameter _ _ _ _ _ (by intro v; dsimp [l]; omega) (by intro v; dsimp [m]; omega)
  exact ⟨win false false (by simp),win false true (by simp),
    fun odd=>win true true (fun _ => (class_parity k (by omega)).mpr odd)⟩

end Wiener.Ties
