import Reservations.Constants
import Reservations.Pricing
import RecursiveTSP.Exposure
import RecursiveTSP.Pairs
import RecursiveTSP.Bridges

/-!
# Pair removals and missing incidence (Sections 3 and 4)

The order in this file is restoration order. The two candidate links
at each site, the principal component and the allowed set are supplied by
the removal procedure. The reservation choice, simultaneous restoration
for every join, and tour construction are proved here. The estimates for
the high links and the incidence charges are stated separately.
-/

noncomputable section
namespace Reservations.Incidence
open Finset TSPGap RecursiveTSP.Pricing

set_option maxHeartbeats 1200000

variable {n m : ℕ} {c x : Vec n}

/-- Geometric data before the parity choice. The third link is a cheapest
alternative across U and the principal component. Its minimality enters
the numerical premium estimate separately. -/
structure Plan (n m : ℕ) where
  G : Edges n
  a : Fin m → Label n
  b : Fin m → Label n
  alt : Fin m → Label n
  U : Fin m → Finset (Fin n)
  W : Fin m → Finset (Fin n)
  C : Fin m → Finset (Fin n)
  S : Fin m → Finset (Label n)
  uv : ∀ i, Disjoint (U i) (W i)
  uc : ∀ i, Disjoint (U i) (C i)
  wc : ∀ i, Disjoint (W i) (C i)
  pair : ∀ i, Links (U i) (W i) (a i)
  second : ∀ i, Links (W i) (C i) (b i)
  allowed : ∀ i e, e ∈ S i → Links (U i) (C i) e
  cheap : ∀ i, alt i ∈ S i
  earlier : ∀ i j, i < j → a i ∉ cutEdges (U j) ∧ b i ∉ cutEdges (U j)
  parts : ∀ i, Joined (before G a b i) (U i) ∧
    Joined (before G a b i) (W i) ∧ Joined (before G a b i) (C i)
  loopless : ∀ e ∈ G, ¬ e.IsDiag
  connected : (support (G + copies univ a + copies univ b)).Connected

def save (z p a : ℝ) := a - (1-z)*min a p
def both (z p a b : ℝ) := min (save z p a) (save z p b)
def premium (s z p a b : ℝ) := both z p a b - s*z

namespace Plan
variable (P : Plan n m)

def full := P.G + copies univ P.a + copies univ P.b
def rate (x : Vec n) (i : Fin m) := 1 - ∑ e ∈ cutEdges (P.U i) \ P.S i, x e
def swapped (K R : Fin m → Label n) := ∀ i,
  (K i = P.a i ∧ R i = P.b i) ∨ (K i = P.b i ∧ R i = P.a i)

theorem across (i : Fin m) : P.a i ∈ cutEdges (P.U i) := by
  obtain ⟨u,hu,w,hw,rfl'⟩ := P.pair i
  exact mem_cutEdges_iff''.mpr ⟨u,hu,w,mem_compl.mpr (fun h =>
    disjoint_left.mp (P.uv i) h hw),rfl'⟩

theorem away (i : Fin m) : P.b i ∉ cutEdges (P.U i) := by
  obtain ⟨w,hw,v,hv,h⟩ := P.second i
  have h₁ : w ∉ P.U i := fun h => disjoint_left.mp (P.uv i) h hw
  have h₂ : v ∉ P.U i := fun h => disjoint_left.mp (P.uc i) h hv
  rw [h]
  simp only [mem_cutEdges_iff'', Sym2.eq_iff]
  aesop

theorem reserve :
    ∃ K R, P.swapped K R ∧
      ∀ i ∈ (univ : Finset (Fin m)), Odd (crossings (P.U i) (P.G + copies univ K)) := by
  obtain ⟨K,R,hk,ho⟩ :=
    choose_pairs P.G P.a P.b P.U P.across P.away P.earlier univ
  exact ⟨K,R,fun i => hk i (mem_univ _),ho⟩

theorem no_loop (i : Fin m) {e : Label n} (he : e = P.a i ∨ e = P.b i ∨ e = P.alt i) :
    ¬ e.IsDiag := by
  rcases he with rfl | rfl | rfl
  · exact (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (P.across i))).2
  · obtain ⟨u,hu,v,hv,h⟩ := P.second i
    rw [h,Sym2.mk_isDiag_iff]
    rintro rfl
    exact disjoint_left.mp (P.wc i) hu hv
  · obtain ⟨u,hu,v,hv,h⟩ := P.allowed i _ (P.cheap i)
    rw [h,Sym2.mk_isDiag_iff]
    rintro rfl
    exact disjoint_left.mp (P.uc i) hu hv

/-- A simultaneous restoration can use a different physical edge for a
miss. The cheapest alternative and the reserved copy need only connect
the same three pieces together with the kept edge. -/
theorem restore (K R rep : Fin m → Label n) (hs : P.swapped K R)
    (hr : ∀ i, rep i = R i ∨ rep i ∈ P.S i) (J : Finset (Label n)) :
    (support (P.G + copies univ K + J.val +
      copies (missed univ P.S J) rep)).Connected := by
  classical
  let F := P.G + copies univ K
  let M := F + J.val + copies (missed univ P.S J) rep
  have hc : (support (F + copies univ R)).Connected := by
    unfold F
    rw [add_assoc, copies_swap _ _ _ _ hs, ← add_assoc]
    exact P.connected
  have : Nonempty (Fin n) := hc.nonempty
  refine ⟨?_⟩
  intro a b
  by_contra bad
  let A := univ.filter (fun v => (support M).Reachable a v)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  have hb : b ∉ A := fun h => bad (mem_filter.mp h).2
  have miss : ∀ e ∈ M, e ∉ cutEdges A := by
    intro e he he'
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he'
    have huv : u ≠ v := fun eq => mem_compl.mp hv (eq ▸ hu)
    have adj : (support M).Adj u v := ⟨he,huv⟩
    exact mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans adj.reachable⟩)
  have mf : ∀ e ∈ F, e ∉ cutEdges A := fun e he =>
    miss e (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he))))
  have mk (j : Fin m) : K j ∉ cutEdges A :=
    mf _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))
  obtain ⟨walk⟩ := hc.preconnected a b
  obtain ⟨dart, -, hu, hv⟩ := walk.exists_boundary_dart {v | v ∈ A} ha hb
  have hcross : s(dart.fst,dart.snd) ∈ cutEdges A :=
    mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,rfl⟩
  have hmem : s(dart.fst,dart.snd) ∈ F + copies univ R := dart.adj.1
  have someR : (univ.filter fun i => R i ∈ cutEdges A).Nonempty := by
    rcases Multiset.mem_add.mp hmem with hf | hd
    · exact False.elim (mf _ hf hcross)
    obtain ⟨i,hi,h⟩ := mem_copies.mp hd
    exact ⟨i,mem_filter.mpr ⟨hi,h.symm ▸ hcross⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ id someR
  have hiA := (mem_filter.mp hi).2
  have earlier (j : Fin m) (hj : j ∈ Iio i) :
      P.a j ∉ cutEdges A ∧ P.b j ∉ cutEdges A := by
    have hn : R j ∉ cutEdges A := fun hv =>
      not_le.mpr (mem_Iio.mp hj) (hmin j (mem_filter.mpr ⟨mem_univ _,hv⟩))
    rcases hs j with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [← ha, ← hb]
      exact ⟨mk j,hn⟩
    · rw [← ha, ← hb]
      exact ⟨hn,mk j⟩
  have prev : ∀ f ∈ before P.G P.a P.b i, f ∉ cutEdges A := by
    intro f hf
    simp only [before, Multiset.mem_add, mem_copies] at hf
    rcases hf with (hf | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩
    · exact mf f (Multiset.mem_add.mpr (.inl hf))
    · exact (earlier j hj).1
    · exact (earlier j hj).2
  obtain ⟨hu',hw',hc'⟩ := P.parts i
  have cross : ∀ e ∈ P.S i, e ∈ cutEdges A := by
    intro e he
    apply triangle_test hu' hw' hc' prev (P.pair i) (P.second i) (P.allowed i e he)
    rcases hs i with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [← ha, ← hb]
      exact .inr ⟨hiA,mk i⟩
    · rw [← ha, ← hb]
      exact .inl ⟨hiA,mk i⟩
  have hiMiss : i ∈ missed univ P.S J := by
    refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
    intro e hj hs'
    exact miss e (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_val.mpr hj))))) (cross e hs')
  apply miss (rep i) (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,hiMiss,rfl⟩)))
  exact (hr i).elim (fun eq => eq.symm ▸ hiA) (cross _)


theorem cost_mono (c d : Vec n) (h : ∀ e, c e ≤ d e) (F : Edges n) :
    cost c F ≤ cost d F := by
  induction F using Multiset.induction_on with
  | empty => simp [cost]
  | cons e F ih => simpa [cost] using add_le_add (h e) ih

/-- The tour comparison uses the original metric in the join and allows a
larger, possibly nonmetric, price on the retained edges and repairs. -/
theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      ∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) := by
  obtain ⟨K,R,hs,ho⟩ := P.reserve
  let rep := fun i => if d (R i) ≤ d (P.alt i) then R i else P.alt i
  let bound := fun i => min (d (R i)) (d (P.alt i))
  have hF : ∀ e ∈ P.G + copies univ K, ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with he|he
    · exact P.loopless _ he
    obtain ⟨i,_,rfl⟩ := mem_copies.mp he
    exact P.no_loop i ((hs i).elim (fun h => .inl h.1) (fun h => .inr (.inl h.1)))
  have hr : ∀ i, rep i = R i ∨ rep i = P.alt i := by
    intro i
    unfold rep
    split <;> simp
  have hr' : ∀ i ∈ univ, ¬ (rep i).IsDiag := by
    intro i _
    apply P.no_loop i
    rcases hr i with hi|hi
    · rw [hi]
      exact (hs i).elim (fun h => .inr (.inl h.2)) (fun h => .inl h.2)
    · exact .inr (.inr hi)
  have hb : ∀ i ∈ univ, c (rep i) ≤ bound i := by
    intro i _
    refine (hd _).trans_eq ?_
    unfold rep bound
    split
    · exact (min_eq_left (by assumption)).symm
    · exact (min_eq_right (le_of_not_ge (by assumption))).symm
  have restoreAll := P.restore K R rep hs fun i =>
    (hr i).imp_right (fun (eq : rep i = P.alt i) => eq.symm ▸ P.cheap i)
  obtain ⟨v,w,hw,ht⟩ := reservation hn hc hx _ _ R rep P.U P.S bound hF hr' hb ho
    (fun J _ _ => restoreAll J)
  have eq : P.full = P.G + copies univ K + copies univ R := by
    rw [add_assoc, copies_swap _ _ _ _ hs, ← add_assoc]
    rfl
  have hsum : (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) ≤
      ∑ i, (d (R i) - bound i * ∑ e ∈ cutEdges (P.U i) \ P.S i, x e) := by
    refine sum_le_sum fun i _ => ?_
    have hEq : d (R i) - bound i * (∑ e ∈ cutEdges (P.U i) \ P.S i, x e) =
        save (P.rate x i) (d (P.alt i)) (d (R i)) := by
      unfold rate bound save
      ring
    rw [hEq]
    rcases hs i with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact min_le_right _ _
    · rw [h]; exact min_le_left _ _
  refine ⟨v,w,hw,ht.trans ?_⟩
  rw [eq, cost_add c _ (copies univ R), cost_add d _ (copies univ R), cost_copies c univ R, cost_copies d univ R, sum_sub_distrib]
  rw [sum_sub_distrib] at hsum
  linarith only [hsum,cost_mono c d hd (P.G + copies univ K)]
end Plan


/-! ## Premium on a pair and the threshold high-link comparison -/

theorem save_lower {s z p a : ℝ} (hz : 0 ≤ z)
    (hs : s ≤ a) (hp : s ≤ p) :
    s*z + max 0 (a-p) ≤ save z p a := by
  unfold save
  rcases le_total a p with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    nlinarith
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    nlinarith

theorem premium_lower {s z p a b : ℝ} (hz : 0 ≤ z)
    (ha : s ≤ a) (hb : s ≤ b) (hp : s ≤ p) :
    max 0 (min a b-p) ≤ premium s z p a b := by
  unfold premium both
  rw [le_sub_iff_add_le, add_comm]
  exact le_min ((add_le_add_right (max_le_max le_rfl
    (sub_le_sub_right (min_le_left a b) p)) _).trans (save_lower hz ha hp))
    ((add_le_add_right (max_le_max le_rfl
    (sub_le_sub_right (min_le_right a b) p)) _).trans (save_lower hz hb hp))

theorem pair_two {s z p a b ρ : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : s ≤ p)
    (ha : a ≤ (1+ρ)*s) (hb : b ≤ (1+ρ)*s)
    (links : Finset (Label n)) (hx : ∀ e, 0 ≤ x e)
    (hmin : ∀ e ∈ links, p ≤ c e)
    (hm : 1+z ≤ ∑ e ∈ links, x e) :
    a+b-premium s z p a b ≤ (2+ρ)*s + ∑ e ∈ links, x e*(c e-s) := by
  have reservePayment : (1-z)*(p-s) ≤ ∑ e ∈ links, x e*(c e-s) := by
    calc
      _ ≤ (∑ e ∈ links, x e)*(p-s) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hp)
      _ = ∑ e ∈ links, x e*(p-s) := sum_mul _ _ _
      _ ≤ _ := sum_le_sum fun e he => mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hmin e he) s) (hx e)
  have costA := mul_le_mul_of_nonneg_left (min_le_right a p) (sub_nonneg.mpr hz')
  have costB := mul_le_mul_of_nonneg_left (min_le_right b p) (sub_nonneg.mpr hz')
  unfold premium both save
  rcases le_total (a-(1-z)*min a p) (b-(1-z)*min b p) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

def sitePrice (u width ratio z excess pairPrice : ℝ) :=
  (1+u)*z - width*(1+2*z) - width*excess/2 + (1+u)*z*(ratio-pairPrice)

theorem price_mono {u width ratio z z' excess pairPrice : ℝ}
    (hu : 0 ≤ 1+u) (hw : 2*width ≤ 1+u) (hr : pairPrice ≤ ratio) (h : z ≤ z') :
    sitePrice u width ratio z excess pairPrice ≤ sitePrice u width ratio z' excess pairPrice := by
  unfold sitePrice
  have hh := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h)
  have hm := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr h)) (sub_nonneg.mpr hr)
  linarith only [hh, hm]

/-- Integration of a single site's contribution at an adjusted threshold.
The term extra is the length of the exceptional high-link interval. -/
theorem integrated_price {s u width ratio z excess pairPrice extra g : ℝ}
    (h : extra ≤ g) :
    s * sitePrice u width ratio z excess pairPrice ≤
      ((1+u)*s*z+g) -
       (width*s*(1+2*z+excess/2) + extra - (1+u)*s*z*(ratio-pairPrice)) := by
  unfold sitePrice
  linarith

/-- The separate local cases for the low crossing mass at a step. -/
inductive LowCase (L U W x b : ℝ) (k : ℕ) (pairLow : Bool) : Prop where
  | none (hk : k = 0) (hp : pairLow = false) (hl : L = 0)
  | onePair (hk : k = 1) (hp : pairLow = true) (hl : L ≤ x+U)
  | oneOther (hk : k = 1) (hp : pairLow = false) (hl : L ≤ U+W)
  | twoPair (hk : k = 2) (hp : pairLow = true) (hl : L ≤ U+W+b+x)
  | twoOther (hk : k = 2) (hp : pairLow = false) (hl : L ≤ U+W+2*b)
  | many (hk : 3 ≤ k) (hl : L ≤ U+W+2*b+x)

theorem low_count {L U W z x b : ℝ} {k : ℕ} {pairLow : Bool}
    (hu : 1 ≤ U) (hw : 1 ≤ W) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hz : 0 ≤ z) (hz' : z = 1-x-b) (h : LowCase L U W x b k pairLow) :
    L ≤ U + W - 1 + k - (if pairLow then z else 0) := by
  cases h with
  | many hk hl =>
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    split <;> linarith
  | _ => subst k; simp_all only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      Bool.false_eq_true, ↓reduceIte] ; linarith

/-- The inductive step of the high-link count. Here childExcess is the
sum over the j residual components, and parentExcess is the excess of C. -/
theorem high_count_step {L z U W eu ew X childExcess parentExcess : ℝ}
    {j k : ℕ} {pairLow : Bool} {extra : ℝ}
    (hu : U = 1+z+eu) (hw : W = 1+z+ew)
    (hcut : (childExcess-parentExcess)/2 = X-(j+1)-(eu+ew)/2)
    (hl : L ≤ U+W-1+k-(if pairLow then z else 0)) :
    childExcess/2 + (j+1-k+extra : ℝ) ≤
      (X-L) + max 0 parentExcess/2 +
      (1+2*z+(eu+ew)/2 + extra - (if pairLow then z else 0)) := by
  linarith only [hcut,hl,hu,hw,le_max_right 0 parentExcess]

/-- The normalized tour form of Lemma 3.1 (`lem:pair`), given its integrated high-link
count. Different sites may use different grid prices. -/
theorem Plan.tour_of_high_count (P : Plan n m)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (norm : lpCost c x = 1)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (s excess pairPrice extra : Fin m → ℝ) (u width ratio H D : ℝ)
    (hg : ∀ i, extra i ≤ premium ((1+u)*s i) (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i)))
    (hcount : cost d P.full ≤ 1 + D - u*H +
      ∑ i, (width*s i*(1+2*P.rate x i+excess i/2) + extra i -
        (1+u)*s i*P.rate x i*(ratio-pairPrice i))) :
    TourAt c (3/2 + D - u*H -
      ∑ i, s i * sitePrice u width ratio (P.rate x i) (excess i) (pairPrice i)) := by
  obtain ⟨v,w,hw,ht⟩ := P.tour hn hc hx d hd
  rw [norm] at ht
  have hh := sum_le_sum (s := univ) (fun i _ =>
    integrated_price (s := s i) (u := u) (width := width) (ratio := ratio)
      (z := P.rate x i) (excess := excess i) (pairPrice := pairPrice i) (hg i))
  simp only [premium, add_sub_cancel, sum_sub_distrib] at hh hcount
  refine ⟨v,w,hw,?_⟩
  linarith only [ht,hh,hcount]


/-! ## Subtour cuts, residual components and bridge deficits -/

def mass (x : Vec n) (U : Fin m → Finset (Fin n)) : Vec m :=
  Sym2.lift ⟨fun i j => pairSum x (U i) (U j), fun _ _ => pairSum_comm x _ _⟩

theorem double_mass (z : Vec m) (S : Finset (Fin m)) :
    2 * (∑ e ∈ insideEdges S, z e) = ∑ i ∈ S, ∑ j ∈ S.erase i, z s(i,j) := by
  rw [← sum_offDiag_eq_two_mul]
  refine sum_finset_product' S.offDiag S (fun i => S.erase i) ?_ (f := fun i j => z s(i,j))
  intro p
  rw [mem_offDiag, mem_erase]
  tauto

/-- Cut identity for any family of disjoint children with their original
labels. This applies also to the j+2 parts at a removal step. -/
theorem cut_partition (x : Vec n) (U : Fin m → Finset (Fin n))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (S : Finset (Fin m)) :
    cutSum x (S.biUnion U) + 2*(∑ e ∈ insideEdges S, mass x U e) =
      ∑ i ∈ S, cutSum x (U i) := by
  rw [double_mass]
  change cutSum x (S.biUnion U) + (∑ i ∈ S, ∑ j ∈ S.erase i, pairSum x (U i) (U j)) = _
  induction S using Finset.induction_on with
  | empty => simp [cutSum,cutEdges]
  | insert a S ha ih =>
    have disj : Disjoint (U a) (S.biUnion U) := by
      rw [disjoint_biUnion_right]
      exact fun i hi => hd a i (fun eq => ha (eq.symm ▸ hi))
    have add := cutSum_add_cutSum_of_disjoint x disj
    have sum1 : pairSum x (U a) (S.biUnion U) = ∑ i ∈ S, pairSum x (U a) (U i) := by
      rw [pairSum_comm, pairSum, sum_biUnion (show (S : Set (Fin m)).PairwiseDisjoint U
        from fun i _ j _ h => hd i j h)]
      exact sum_congr rfl (fun i _ => pairSum_comm x (U i) (U a))
    have sum2 : (∑ i ∈ S, ∑ j ∈ (insert a S).erase i, pairSum x (U i) (U j)) =
        ∑ i ∈ S, (pairSum x (U a) (U i) + ∑ j ∈ S.erase i, pairSum x (U i) (U j)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [erase_insert_of_ne (show a ≠ i from fun h => ha (h.symm ▸ hi)),
        sum_insert (fun h => ha (mem_of_mem_erase h)), pairSum_comm x (U i) (U a)]
    rw [biUnion_insert, sum_insert ha, sum_insert ha, erase_insert ha, sum2, sum_add_distrib]
    linarith only [ih, add, sum1]

theorem cut_rank (hx : x ∈ subtourLP n) (U : Fin m → Finset (Fin n))
    (hne : ∀ i, (U i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (S : Finset (Fin m)) (hs : S.Nonempty) (hproper : S ≠ univ) :
    (∑ e ∈ insideEdges S, mass x U e) ≤ S.card - 1 + (∑ i ∈ S, (cutSum x (U i)-2))/2 := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨v,hv⟩ := hne i
  have hne' : (S.biUnion U).Nonempty := ⟨v,mem_biUnion.mpr ⟨i,hi,hv⟩⟩
  have hp : S.biUnion U ≠ univ := by
    intro h
    apply hproper
    apply univ_subset_iff.mp
    intro j _
    obtain ⟨a,ha⟩ := hne j
    obtain ⟨k,hk,hk'⟩ := mem_biUnion.mp (show a ∈ S.biUnion U by rw [h]; simp)
    have hj : k = j := by
      by_contra ne
      exact disjoint_left.mp (hd k j ne) hk' ha
    exact hj ▸ hk
  have hcut := hx.2.2 _ hne' hp
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hcut,cut_partition x U hd S]

def missing (x : Vec n) (U : Fin m → Finset (Fin n)) (F : Finset (Label m)) (i : Fin m) :=
  cutSum x (U i) - ∑ j ∈ univ.erase i, if s(i,j) ∈ F then mass x U s(i,j) else 0

theorem missing_sum (x : Vec n) (U : Fin m → Finset (Fin n)) (F : Finset (Label m))
    (hF : F ⊆ TSPGap.edgeFinset m) :
    (∑ i, missing x U F i) =
      2*(m:ℝ) + (∑ i, (cutSum x (U i)-2)) - 2*(∑ e ∈ F, mass x U e) := by
  let z : Vec m := fun e => if e ∈ F then mass x U e else 0
  have h : (∑ e ∈ insideEdges univ, z e) = ∑ e ∈ F, mass x U e := by
    unfold z
    rw [insideEdges_univ, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hF]
  rw [← h,double_mass]
  simp only [missing,z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

open scoped Classical in
/-- Equation (4.1) (`eq:bridge`), for arbitrary surviving child shores.
The graph can include zero-weight adjacencies. Only its nonloop property
is required. The bridge deletion theorem is reused from RecursiveTSP. -/
theorem bridge_deficit (hx : x ∈ subtourLP n) (hm : 0 < m)
    (U : Fin m → Finset (Fin n)) (hne : ∀ i, (U i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (F : Finset (Label m))
    (hF : F ⊆ TSPGap.edgeFinset m) :
    (numComp F : ℝ)-1 +
      (∑ e ∈ F, if (edgeGraph F).IsBridge e then max 0 (1-mass x U e) else 0) ≤
      max ((∑ i, missing x U F i)-2) 0 / 2 := by
  classical
  let B := F.filter (fun e => (edgeGraph F).IsBridge e ∧ mass x U e < 1)
  have hz : ∀ e, 0 ≤ mass x U e := by
    intro e
    induction e using Sym2.ind with
    | _ i j => exact pairSum_nonneg hx.1 _ _
  have hh := RecursiveTSP.Price.bridge_deficit hm hF (show B ⊆ F from filter_subset _ _)
    (fun _ he => (mem_filter.mp he).2.1) (mass x U) (fun i => cutSum x (U i)-2) hz
    (cut_rank hx U hne hd)
  rw [missing_sum x U F hF]
  refine le_trans (le_of_eq ?_) hh
  unfold B
  rw [sum_filter]
  congr 1
  refine sum_congr rfl (fun e _ => ?_)
  by_cases hb : (edgeGraph F).IsBridge e
  · simp only [hb, ↓reduceIte, true_and]
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  · simp [hb]


/-! ## Section 4 incidence charges -/

/-- The parameter mg is the product μγ. -/
structure Rates where
  d : ℝ
  mg : ℝ
  b₀ : ℝ
  b₁ : ℝ
  θ : ℝ
  ω : ℝ
  R : ℝ
  cQ : ℝ
  mg_nn : 0 ≤ mg
  b₀_nn : 0 ≤ b₀
  b₁_nn : 0 ≤ b₁
  gap : b₀ ≤ d-mg

/-- Coefficients for the incidence payments in Lemma 4.1 (`lem:inc`).
The value 2.6 is fixed in the lemma. The other rates use Table 1 (`tab:parameters`). -/
def paperRates : Rates where
  d := Column.d
  mg := ((Column.mu*Column.gamma : ℚ) : ℝ)
  b₀ := Column.share
  b₁ := 2.6
  θ := Column.theta
  ω := ((Column.rho/Column.v : ℚ) : ℝ)
  R := Column.R
  cQ := Column.cQ
  mg_nn := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.mu*Column.gamma)
  b₀_nn := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.share)
  b₁_nn := by norm_num
  gap := by exact_mod_cast (by decide +kernel :
    Column.share ≤ Column.d-Column.mu*Column.gamma)

def Rates.Bp (k : Rates) :=
  2*(k.d-k.mg) - (2*k.mg + max (2*k.b₀) k.ω)*k.θ

structure Site where
  b : ℝ
  q : ℕ
  credit : ℝ
  H : ℝ
  deficit : ℝ
  allocated : ℝ
  high : ℝ
  primary : q = 0 → credit = 0
  floorH : 2 ≤ H
  nonneg : 0 ≤ b

def Site.primaryMass (i : Site) := if i.q = 0 then i.b else 0
def Site.secondaryMass (i : Site) := if i.q = 0 then 0 else i.b

def Site.Y (i : Site) (k : Rates) (D : ℝ) :=
  k.b₁*i.high + if i.q = 0 then
    (2*k.b₀-k.ω)*i.b + if 0 < D then k.d*i.deficit-k.b₀*i.allocated else k.Bp
  else
    k.R*(i.q+i.credit) - (2*k.d+k.ω)*i.b + k.d*i.deficit-k.b₀*i.allocated

theorem Site.positive_payment (i : Site) (k : Rates) {D : ℝ} (h : 0 < D) :
    i.Y k D + k.ω*i.b =
      k.b₁*i.high + k.R*(i.q+i.credit) + k.d*(i.deficit-2*i.secondaryMass)
        + k.b₀*(2*i.primaryMass-i.allocated) := by
  by_cases hq : i.q = 0
  · simp [Y,hq,h,primaryMass,secondaryMass,i.primary hq]
    ring
  · simp [Y,hq,primaryMass,secondaryMass]
    ring

theorem Site.zero_payment (i : Site) (k : Rates) (hq : i.q = 0) (hb : i.b ≤ k.θ) :
    i.Y k 0 + k.ω*i.b + k.mg*(i.H+2*i.b) ≤
      k.b₁*i.high + k.R*(i.q+i.credit) + k.d*i.H := by
  have hh := mul_le_mul_of_nonneg_left i.floorH (k.b₀_nn.trans k.gap)
  have cost := mul_le_mul_of_nonneg_right (le_max_left (2*k.b₀) k.ω) i.nonneg
  have hb' := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2*k.mg+max (2*k.b₀) k.ω by
      linarith only [k.mg_nn,k.b₀_nn,le_max_left (2*k.b₀) k.ω])
  simp only [Y, hq, ↓reduceIte, lt_self_iff_false, Nat.cast_zero, i.primary hq, Rates.Bp]
  linarith only [hh,cost,hb']

variable {ι : Type}

/-- Regional quantities before multiplication by the merger price. -/
structure Region (ι : Type) where
  indices : Finset ι
  step : ι → Site
  D : ℝ
  g : ℝ
  high : ℝ
  outside : ℝ
  finalHigh : ℝ
  nnD : 0 ≤ D
  nng : 0 ≤ g
  nnHigh : 0 ≤ high
  nnOut : 0 ≤ outside
  nnFinal : 0 ≤ finalHigh
  nnSites : ∀ i ∈ indices, 0 ≤ (step i).high
  components : (∑ i ∈ indices, ((step i).q : ℝ)) ≤ D/2
  missing_bound : 0 < D →
    D ≤ g-outside+2*high + ∑ i ∈ indices,
      ((step i).H - (step i).deficit + 2*(step i).secondaryMass)
  allocations : 2*(∑ i ∈ indices, (step i).primaryMass) ≤
    outside+2*high + ∑ i ∈ indices, (step i).allocated
  outside_bound : D = 0 → outside ≤ ∑ i ∈ indices, ((step i).H+2*(step i).b)
  ends : finalHigh + (∑ i ∈ indices, (step i).high) ≤ 2*high

namespace Region

variable (r : Region ι) (k : Rates)

def pay := ∑ j ∈ r.indices, ((r.step j).Y k r.D + k.ω*(r.step j).b)
def count := ∑ j ∈ r.indices, (((r.step j).q : ℝ)+(r.step j).credit)
def totalH := ∑ j ∈ r.indices, (r.step j).H
def totalHigh := ∑ j ∈ r.indices, (r.step j).high

theorem zero_primary (h : r.D = 0) {i : ι} (hi : i ∈ r.indices) : (r.step i).q = 0 := by
  have hsum := single_le_sum (f := fun j => ((r.step j).q : ℝ)) (fun j _ => Nat.cast_nonneg _) hi
  have hzero := hsum.trans r.components
  rw [h,zero_div] at hzero
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hzero)

theorem positive (h : 0 < r.D) :
    k.d*r.D + k.mg*r.outside - k.R*r.count + r.pay k ≤
      k.d*r.g + k.d*(2*r.high) + k.d*r.totalH + k.b₀*(2*r.high) + k.b₁*r.totalHigh := by
  have hd : 0 ≤ k.d := by linarith only [k.gap,k.b₀_nn,k.mg_nn]
  have h1 := mul_le_mul_of_nonneg_left (r.missing_bound h) hd
  have h2 := mul_le_mul_of_nonneg_left r.allocations k.b₀_nn
  have ho := mul_le_mul_of_nonneg_right k.gap r.nnOut
  have h3 := sum_congr (s₁ := r.indices) rfl (fun j _ => (r.step j).positive_payment k h)
  unfold count pay totalH totalHigh
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,ho]

theorem zero (h : r.D = 0) (hb : ∀ i ∈ r.indices, (r.step i).b ≤ k.θ) :
    k.d*r.D + k.mg*r.outside - k.R*r.count + r.pay k ≤
      k.d*r.g + k.d*(2*r.high) + k.d*r.totalH + k.b₀*(2*r.high) + k.b₁*r.totalHigh := by
  have hd : 0 ≤ k.d := by linarith only [k.gap,k.b₀_nn,k.mg_nn]
  have h1 := mul_le_mul_of_nonneg_left (r.outside_bound h) k.mg_nn
  have h2 := sum_le_sum (s := r.indices) (fun j hj =>
    (r.step j).zero_payment k (r.zero_primary h hj) (hb j hj))
  have h3 := mul_nonneg hd r.nng
  have h4 := mul_nonneg hd r.nnHigh
  have h5 := mul_nonneg k.b₀_nn r.nnHigh
  unfold count pay totalH totalHigh
  rw [h]
  simp only [sum_add_distrib,← mul_sum] at h1 h2 ⊢
  linarith only [h1,h2,h3,h4,h5]

theorem incidence (hb : ∀ i ∈ r.indices, (r.step i).b ≤ k.θ) :
    k.d*r.D + k.mg*r.outside - k.R*r.count + r.pay k + k.cQ*r.finalHigh ≤
      k.d*r.g + k.d*(2*r.high) + k.d*r.totalH + (k.b₀+max k.cQ k.b₁)*(2*r.high) := by
  have h₀ := r.nnD.eq_or_lt.elim (fun h => r.zero k h.symm hb) (fun h => r.positive k h)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left k.cQ k.b₁) r.nnFinal
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right k.cQ k.b₁)
    (show 0 ≤ r.totalHigh from sum_nonneg r.nnSites)
  have h₃ := mul_le_mul_of_nonneg_left r.ends (k.b₁_nn.trans (le_max_right k.cQ _))
  change max k.cQ k.b₁ * (r.finalHigh+r.totalHigh) ≤ _ at h₃
  linarith only [h₀,h₁,h₂,h₃]

end Region

/-- The summed incidence inequality for a common grid. -/
theorem incidence {P : Type} (regions : Finset P) (r : P → Region ι) (s : P → ℝ)
    (k : Rates) (hs : ∀ p ∈ regions, 0 ≤ s p)
    (hb : ∀ p ∈ regions, ∀ i ∈ (r p).indices, ((r p).step i).b ≤ k.θ) :
    k.d*(∑ p ∈ regions, s p*(r p).D) + k.mg*(∑ p ∈ regions, s p*(r p).outside)
      - k.R*(∑ p ∈ regions, s p*(r p).count) + (∑ p ∈ regions, s p*(r p).pay k)
      + k.cQ*(∑ p ∈ regions, s p*(r p).finalHigh) ≤
    k.d*(∑ p ∈ regions, s p*(r p).g) + k.d*(2*∑ p ∈ regions, s p*(r p).high)
      + k.d*(∑ p ∈ regions, s p*(r p).totalH) +
        (k.b₀+max k.cQ k.b₁)*(2*∑ p ∈ regions, s p*(r p).high) := by
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_left ((r p).incidence k (hb p hp)) (hs p hp)
  linarith only [h]


/-! ## Increasing missing mass -/

def odds (θ : ℝ) := θ/(1-θ)
def tau (θ a : ℝ) := min a (odds θ*(1-a))
def alpha (θ z : ℝ) := if z = 1 then 1 else min 1 (odds θ*z/(1-z))
def increase (θ t m : ℝ) := max 0 (tau θ (t+m)-tau θ t)

theorem odds_nonneg {θ : ℝ} (h : 0 ≤ θ) (h' : θ < 1) :
    0 ≤ odds θ := div_nonneg h (by linarith)

theorem tau_small {θ a : ℝ} (h : θ < 1) (ha : a ≤ θ) : tau θ a = a := by
  unfold tau odds
  apply min_eq_left
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-θ)]
  linarith

theorem tau_large {θ a : ℝ} (h : θ < 1) (ha : θ ≤ a) :
    tau θ a = odds θ*(1-a) := by
  unfold tau odds
  apply min_eq_right
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1-θ)]
  linarith

theorem tau_slope {θ a b : ℝ} (h : 0 ≤ θ) (h' : θ < 1) (hb : 0 ≤ b) :
    tau θ (a+b) ≤ tau θ a+b := by
  rcases le_total a θ with ha|ha
  · rw [tau_small h' ha]
    exact min_le_left _ _
  rw [tau_large h' ha,tau_large h' (show θ ≤ a+b by linarith)]
  nlinarith only [hb, mul_nonneg (odds_nonneg h h') hb]

theorem positive_increase {θ t m : ℝ} (h : 0 ≤ θ) (h' : θ < 1) (hm : 0 ≤ m)
    (hp : 0 < increase θ t m) : t < θ := by
  by_contra! ht
  unfold increase at hp
  rw [tau_large h' ht,tau_large h' (show θ ≤ t+m by linarith)] at hp
  have hn : odds θ*(1-(t+m))-odds θ*(1-t) ≤ 0 := by
    nlinarith only [mul_nonneg (odds_nonneg h h') hm]
  simp [max_eq_left hn] at hp

theorem increase_bound {θ t z m w : ℝ} (h : 0 ≤ θ) (h' : θ < 1)
    (hm : 0 ≤ m) (hp : 0 < increase θ t m)
    (hz : 0 ≤ z) (hs : z < 1-θ) (hw : 1-z ≤ t+w) (hw' : w ≤ m) :
    increase θ t m ≤ odds θ*z-t ∧
    odds θ*z-t ≤ alpha θ z*w-(1-alpha θ z)*t := by
  have ht := positive_increase h h' hm hp
  have hnew : θ ≤ t+m := by linarith
  have hq := odds_nonneg h h'
  have hsmall : odds θ*z ≤ 1-z := by
    unfold odds
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1-θ)]
    linarith
  have hden : 0 < 1-z := by linarith
  have ha : alpha θ z = odds θ*z/(1-z) := by
    rw [alpha,ite_eq_right (by linarith : z ≠ 1)]
    exact min_eq_right (by rw [div_le_iff₀ hden]; linarith)
  constructor
  · have hup := mul_le_mul_of_nonneg_left (show 1-(t+m) ≤ z by linarith) hq
    unfold increase at hp ⊢
    rw [tau_small h' ht.le,tau_large h' hnew] at hp ⊢
    rcases (lt_max_iff.mp hp) with hbad|hpos
    · exact False.elim (lt_irrefl _ hbad)
    · rw [max_eq_right hpos.le]
      linarith
  · have ha' : 0 ≤ alpha θ z := by
      rw [ha]; exact div_nonneg (mul_nonneg hq hz) hden.le
    have htarget : alpha θ z*(1-z) = odds θ*z := by
      rw [ha,div_mul_cancel₀ _ hden.ne']
    linarith only [mul_le_mul_of_nonneg_left hw ha',htarget]

/-- Process the interval masses in removal order, so the state before
each addition already includes exterior and above-interval labels. -/
def increases (θ : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | t, a::xs => increase θ t a + increases θ (t+a) xs

theorem telescope (θ t : ℝ) (xs : List ℝ) :
    tau θ (t+xs.sum) ≤ tau θ t + increases θ t xs := by
  induction xs generalizing t with
  | nil => simp [increases]
  | cons a xs ih =>
    rw [List.sum_cons,← add_assoc,increases]
    have h := le_max_right (0:ℝ) (tau θ (t+a)-tau θ t)
    unfold increase
    linarith only [h,ih (t+a)]

theorem vertex_bound {θ b high : ℝ} (h : 0 ≤ θ) (h' : θ < 1)
    (hh : 0 ≤ high) (xs : List ℝ) :
    tau θ (b+high+xs.sum) ≤ tau θ b + high + increases θ (b+high) xs := by
  linarith only [tau_slope h h' hh (a := b),telescope θ (b+high) xs]

theorem missing_mass (ordinary other candidates : Finset ι)
    [DecidableEq ι] {θ : ℝ} (b high : ι → ℝ) (steps : ι → List ℝ)
    (h : 0 ≤ θ) (h' : θ < 1)
    (hd : Disjoint ordinary other) (hs : ordinary ∪ other ⊆ candidates)
    (hb : ∀ i ∈ candidates, 0 ≤ b i ∧ b i ≤ 1)
    (hh : ∀ i ∈ ordinary ∪ other, 0 ≤ high i) :
    (∑ i ∈ ordinary, tau θ (b i + high i + (steps i).sum)) +
    (∑ i ∈ other, tau θ (b i + high i + (steps i).sum)) ≤
    (∑ i ∈ candidates, tau θ (b i)) + (∑ i ∈ ordinary ∪ other, high i) +
    (∑ i ∈ ordinary ∪ other, increases θ (b i+high i) (steps i)) := by
  rw [← sum_union hd]
  have h1 := sum_le_sum (s := ordinary ∪ other) (fun i hi =>
    vertex_bound h h' (hh i hi) (steps i) (b := b i))
  rw [sum_add_distrib,sum_add_distrib] at h1
  have h2 : (∑ i ∈ ordinary ∪ other, tau θ (b i)) ≤ ∑ i ∈ candidates, tau θ (b i) := by
    refine sum_le_sum_of_subset_of_nonneg hs fun i hi _ => ?_
    exact le_min (hb i hi).1 (mul_nonneg (odds_nonneg h h') (sub_nonneg.mpr (hb i hi).2))
  linarith only [h1,h2]


/-! ## Graph fact behind the contact inequality -/

open RecursiveTSP.Price.Exposure

section Contact
variable {V : Type} [DecidableEq V]

/-- Take the first vertex of the pair met along a path from a surviving
neighbor a. That vertex remains reachable if the other one is deleted. -/
theorem first_of_two (G : SimpleGraph V) (L : Finset V) {a u w : V}
    (ha : a ∈ L) (hu : a ≠ u) (hw : a ≠ w) (huw : u ≠ w)
    (h : (remaining G L).Reachable a u) :
    (remaining G (L.erase w)).Reachable a u ∨
    (remaining G (L.erase u)).Reachable a w := by
  classical
  let A := (L.erase u).erase w
  let S : Set V := {b | b ∈ A ∧ (remaining G A).Reachable a b}
  have ha' : a ∈ S := ⟨mem_erase.mpr ⟨hw,mem_erase.mpr ⟨hu,ha⟩⟩,SimpleGraph.Reachable.refl _⟩
  have hu' : u ∉ S := fun h => (mem_erase.mp (mem_erase.mp h.1).2).1 rfl
  obtain ⟨path⟩ := h
  obtain ⟨d, -, h₁, h₂⟩ := path.exists_boundary_dart S ha' hu'
  have aux {t : V} (hsub : A ⊆ L.erase t) (hne : d.snd ≠ t) :
      (remaining G (L.erase t)).Reachable a d.snd := by
    have hstep : (remaining G (L.erase t)).Adj d.fst d.snd :=
      ⟨d.adj.1,hsub h₁.1,mem_erase.mpr ⟨hne,d.adj.2.2⟩⟩
    exact (h₁.2.mono (remaining_mono G hsub)).trans hstep.reachable
  by_cases he : d.snd = u
  · left
    rw [← he]
    exact aux (fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_erase.mp (mem_erase.mp h).2).2⟩)
      (he ▸ huw)
  have he' : d.snd = w := by
    by_contra hn
    have hm : d.snd ∈ A := mem_erase.mpr ⟨hn,mem_erase.mpr ⟨he,d.adj.2.2⟩⟩
    have hstep : (remaining G A).Adj d.fst d.snd := ⟨d.adj.1,h₁.1,hm⟩
    exact h₂ ⟨hm,h₁.2.trans hstep.reachable⟩
  right
  rw [← he']
  exact aux (erase_subset _ _) he

/-- L is the live set with v deleted. The anchor a is a final neighbor
of v. The component after deleting the chosen contact b touches v and b,
and contains the other member whenever that member also touches v. -/
theorem contact_component (G : SimpleGraph V) (L : Finset V) {a v u w : V}
    (ha : a ∈ L) (hu : a ≠ u) (hw : a ≠ w)
    (hvu : G.Adj v u) (hva : G.Adj v a) (huw : G.Adj u w)
    (h : (remaining G L).Reachable a u) :
    ∃ b, (b = u ∨ b = w) ∧ G.Adj v b ∧ a ∈ component G L b a ∧
      (∃ z ∈ component G L b a, G.Adj b z) ∧
      (∀ z, z = u ∨ z = w → z ≠ b → G.Adj v z → z ∈ component G L b a) ∧
      (∃ z ∈ component G L b a, G.Adj v z) := by
  have ha' {b : V} (hb : a ≠ b) : a ∈ component G L b a :=
    mem_component.mpr ⟨mem_erase.mpr ⟨hb,ha⟩,SimpleGraph.Reachable.refl _⟩
  by_cases hvw : G.Adj v w
  · rcases first_of_two G L ha hu hw huw.ne h with h₁|h₁
    · have hm : u ∈ component G L w a := by
        refine mem_component.mpr ⟨?_,h₁⟩
        obtain ⟨p⟩ := h₁.symm
        cases p with
        | nil => exact False.elim (hu rfl)
        | cons edge _ => exact edge.2.1
      refine ⟨w,.inr rfl,hvw,ha' hw,⟨u,hm,huw.symm⟩,?_,⟨a,ha' hw,hva⟩⟩
      rintro z (rfl|rfl) hne _
      · exact hm
      · exact False.elim (hne rfl)
    · have hm : w ∈ component G L u a := by
        refine mem_component.mpr ⟨?_,h₁⟩
        obtain ⟨p⟩ := h₁.symm
        cases p with
        | nil => exact False.elim (hw rfl)
        | cons edge _ => exact edge.2.1
      refine ⟨u,.inl rfl,hvu,ha' hu,⟨w,hm,huw⟩,?_,⟨a,ha' hu,hva⟩⟩
      rintro z (rfl|rfl) hne _
      · exact False.elim (hne rfl)
      · exact hm
  · obtain ⟨b,hb,hab,hr⟩ := neighbor_of_reachable G L (mem_erase.mpr ⟨hu,ha⟩) h
    refine ⟨u,.inl rfl,hvu,ha' hu,⟨b,mem_component.mpr ⟨hb,hr⟩,hab⟩,?_,⟨a,ha' hu,hva⟩⟩
    rintro z (rfl|rfl) hne hz
    · exact False.elim (hne rfl)
    · exact False.elim (hvw hz)

end Contact


/-! ## The priority rule and the contact bound -/

structure Policy where
  θ : ℝ
  y : ℝ
  f : ℝ
  aH : ℝ
  κ₀ : ℝ
  fH : ℝ
  theta_nn : 0 ≤ θ
  theta_lt : θ < 1
  small : y ≤ aH
  ordered : f ≤ κ₀
  ordered' : κ₀ ≤ fH
  nonneg : 0 ≤ f

/-- Eligibility thresholds for the full list in Section 3.1 of the pair removal argument
(`Draft.tex` lines 485–497). The three levels are f, κ₀ and f_H. -/
def paperPolicy : Policy where
  θ := Column.theta
  y := Column.y
  f := Column.f
  aH := Column.aH
  κ₀ := Column.k0
  fH := Column.fH
  theta_nn := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.theta)
  theta_lt := by exact_mod_cast (by decide +kernel : Column.theta < 1)
  small := by exact_mod_cast (by decide +kernel : Column.y ≤ Column.aH)
  ordered := by exact_mod_cast (by decide +kernel : Column.f ≤ Column.k0)
  ordered' := by exact_mod_cast (by decide +kernel : Column.k0 ≤ Column.fH)
  nonneg := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.f)

def Policy.threshold (k : Policy) (e : ℝ) :=
  if e ≤ k.aH then k.f else if e ≤ 1 then k.κ₀ else k.fH

structure Trial where
  x : ℝ
  b : ℝ
  left : ℝ
  right : ℝ

def Trial.z (a : Trial) := 1-a.x-a.b
def Trial.large (a : Trial) := max a.left a.right
def Trial.eligible (a : Trial) (k : Policy) : Prop :=
  (a.left ≤ k.y ∨ a.right ≤ k.y) ∧ a.b ≤ k.θ ∧ k.threshold a.large ≤ a.z

def Trial.preferred (a : Trial) (k : Policy) : Prop :=
  a.large ≤ k.y ∧ k.κ₀ ≤ a.z

open scoped Classical in
/-- The input list contains the geometrically available trials. The
restriction on the maximization is made only when both tests hold. -/
def Selected (k : Policy) (pool : Finset Trial) (a : Trial) : Prop :=
  a ∈ pool ∧ a.eligible k ∧
  (if (∃ j ∈ pool, j.eligible k ∧ k.fH ≤ j.z) ∧
      (∃ j ∈ pool, j.eligible k ∧ j.preferred k)
   then a.preferred k ∧ ∀ j ∈ pool, j.eligible k → j.preferred k → j.z ≤ a.z
   else ∀ j ∈ pool, j.eligible k → j.z ≤ a.z)

theorem select (k : Policy) (pool : Finset Trial) (h : ∃ i ∈ pool, i.eligible k) :
    ∃ i, Selected k pool i := by
  classical
  by_cases ht : (∃ j ∈ pool, j.eligible k ∧ k.fH ≤ j.z) ∧
      (∃ j ∈ pool, j.eligible k ∧ j.preferred k)
  · let candidates := pool.filter (fun i => i.eligible k ∧ i.preferred k)
    have ne : candidates.Nonempty := by
      obtain ⟨i,hi,he⟩ := ht.2
      exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image candidates Trial.z ne
    obtain ⟨hi',he,hp⟩ := mem_filter.mp hi
    refine ⟨i,hi',he,?_⟩
    rw [ite_eq_left ht]
    exact ⟨hp,fun j hj he' hp' => hmax _ (mem_filter.mpr ⟨hj,he',hp'⟩)⟩
  · let candidates := pool.filter (fun i => i.eligible k)
    have ne : candidates.Nonempty := by
      obtain ⟨i,hi,he⟩ := h
      exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image candidates Trial.z ne
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    refine ⟨i,hi',he,?_⟩
    rw [ite_eq_right ht]
    exact fun j hj he' => hmax _ (mem_filter.mpr ⟨hj,he'⟩)

theorem Policy.threshold_min (k : Policy) (e : ℝ) : k.f ≤ k.threshold e := by
  unfold threshold
  split_ifs
  · exact le_rfl
  · exact k.ordered
  · exact k.ordered.trans k.ordered'

theorem Policy.lower_threshold (k : Policy) {e d : ℝ} (h : d ≤ max k.y e) :
    k.threshold d ≤ k.threshold e := by
  by_cases hd : d ≤ k.aH
  · rw [threshold,ite_eq_left hd]
    exact k.threshold_min e
  have he : d ≤ e := (le_max_iff.mp h).resolve_left fun h => hd (h.trans k.small)
  have he' : ¬e ≤ k.aH := fun h => hd (he.trans h)
  rw [threshold,threshold,ite_eq_right hd,ite_eq_right he']
  split_ifs <;> linarith [k.ordered']

/-- A contact that keeps one old endpoint and adds a small vertex has
no higher eligibility threshold. This also respects the override in
the selection rule when a preferred pair was chosen. -/
theorem contact_bound {k : Policy} {pool : Finset Trial} {a j : Trial}
    (hs : Selected k pool a) (hj : j ∈ pool) (hv : j.left ≤ k.y) (hw : j.right ≤ a.large)
    {t w : ℝ} (ht : t ≤ k.θ) (hb : j.b ≤ t) (hm : j.x+j.b ≤ t+w) :
    1-a.z ≤ t+w := by
  by_contra! bad
  have hz : a.z < j.z := by unfold Trial.z at *; linarith
  have hd : j.large ≤ max k.y a.large :=
    max_le_max hv hw
  have eligible : j.eligible k :=
    ⟨.inl hv,hb.trans ht,(k.lower_threshold hd).trans (hs.2.1.2.2.trans hz.le)⟩
  have hbest := hs.2.2
  split at hbest
  · have hp : j.preferred k :=
      ⟨max_le hv (hw.trans hbest.1.1),hbest.1.2.trans hz.le⟩
    exact hz.not_ge (hbest.2 _ hj eligible hp)
  · exact hz.not_ge (hbest _ hj eligible)

theorem positive_contact {k : Policy} {pool : Finset Trial} {a j : Trial}
    (hs : Selected k pool a) (hj : j ∈ pool) (hv : j.left ≤ k.y) (hw : j.right ≤ a.large)
    {t w m : ℝ} (hb : j.b ≤ t) (hm : j.x+j.b ≤ t+w) (hm' : w ≤ m)
    (hm0 : 0 ≤ m) (hi : 0 < increase k.θ t m) :
    (1-a.z ≤ t+w ∧ t+w ≤ t+m) ∧ (a.z < 1-k.θ →
      increase k.θ t m ≤ odds k.θ*a.z-t ∧
      odds k.θ*a.z-t ≤ alpha k.θ a.z*w-(1-alpha k.θ a.z)*t) := by
  have ht := positive_increase k.theta_nn k.theta_lt hm0 hi
  have hcontact := contact_bound hs hj hv hw ht.le hb hm
  have hz := k.nonneg.trans ((k.threshold_min a.large).trans hs.2.1.2.2)
  exact ⟨⟨hcontact, by linarith⟩, fun hz' =>
    increase_bound k.theta_nn k.theta_lt hm0 hi hz hz' hcontact hm'⟩


/-! ## The forbidden mass and the optimal orientation -/

theorem Plan.allowed_mass (P : Plan n m) (x : Vec n) (i : Fin m) :
    (∑ e ∈ P.S i, x e) = 1 + P.rate x i + (cutSum x (P.U i)-2) := by
  have hsub : P.S i ⊆ cutEdges (P.U i) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := P.allowed i e he
    exact mem_cutEdges_iff''.mpr ⟨u,hu,v,mem_compl.mpr
      (fun h => disjoint_left.mp (P.uc i) h hv),rfl⟩
  unfold rate cutSum
  rw [sum_sdiff_eq_sub hsub]
  ring

theorem Plan.pair_two (P : Plan n m) (hx : x ∈ subtourLP n) (i : Fin m)
    (d : Vec n) (s ρ : ℝ) (hz : 0 ≤ P.rate x i)
    (hp : s ≤ d (P.alt i)) (hmin : ∀ e ∈ P.S i, d (P.alt i) ≤ d e)
    (ha : d (P.a i) ≤ (1+ρ)*s) (hb : d (P.b i) ≤ (1+ρ)*s) :
    d (P.a i)+d (P.b i)-
      premium s (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i)) ≤
      (2+ρ)*s + ∑ e ∈ P.S i, x e*(d e-s) := by
  obtain ⟨u,hu,w,hw,-⟩ := P.pair i
  have proper : P.U i ≠ univ := fun eq =>
    disjoint_left.mp (P.uv i) (show w ∈ P.U i by rw [eq]; simp) hw
  have hU := hx.2.2 (P.U i) ⟨u,hu⟩ proper
  have hr : P.rate x i ≤ 1 :=
    sub_le_self _ (sum_nonneg fun e _ => hx.1 e)
  apply Incidence.pair_two hz hr hp ha hb (P.S i) hx.1 hmin
  rw [P.allowed_mass]
  linarith

/-- The higher-priority branch cannot select an inferior orientation
of the same pair. This also compares different principal components. -/
theorem optimal_orientation {k : Policy} {pool : Finset Trial} {a j : Trial}
    (hs : Selected k pool a) (hj : j ∈ pool) (hx : j.x = a.x)
    (he : j.large = a.large) (hsmall : j.left ≤ k.y ∨ j.right ≤ k.y) :
    a.b ≤ j.b := by
  by_contra! bad
  have hz : a.z < j.z := by unfold Trial.z; linarith
  have eligible : j.eligible k :=
    ⟨hsmall,bad.le.trans hs.2.1.2.1,by rw [he]; exact hs.2.1.2.2.trans hz.le⟩
  have hbest := hs.2.2
  split at hbest
  · have hp : j.preferred k := ⟨he.trans_le hbest.1.1,hbest.1.2.trans hz.le⟩
    exact hz.not_ge (hbest.2 _ hj eligible hp)
  · exact hz.not_ge (hbest _ hj eligible)

def outsideMass (x : Vec n) (A B C : Finset (Fin n)) :=
  cutSum x A - pairSum x A B - pairSum x A C

def attempt (x : Vec n) (A B C : Finset (Fin n)) : Trial :=
  ⟨pairSum x A B, outsideMass x A B C, cutSum x A-2, cutSum x B-2⟩

def Trial.H (a : Trial) := 2*(1+a.z)+a.left+a.right

/-- Derive both upper bounds on the mass available for final vertices and
later allocations, directly from the cut equations. -/
theorem principal_mass {k : Policy} {pool : Finset Trial} {U W C : Finset (Fin n)}
    (hd : Disjoint U W) (hs : Selected k pool (attempt x U W C))
    (hj : attempt x W U C ∈ pool) :
    pairSum x U C + pairSum x W C ≤ (attempt x U W C).H ∧
    cutSum x (U ∪ W) = (attempt x U W C).H + 2*(attempt x U W C).b := by
  have he : (attempt x W U C).large = (attempt x U W C).large := max_comm _ _
  have hr := optimal_orientation hs hj (pairSum_comm x W U) he hs.2.1.1.symm
  have hcut := cutSum_add_cutSum_of_disjoint x hd
  simp only [Trial.H,Trial.z,attempt,outsideMass,pairSum_comm x W U] at hr ⊢
  constructor <;> linarith only [hr,hcut]

theorem allocation_bound {k : Policy} {pool : Finset Trial} {U W C : Finset (Fin n)}
    (hd : Disjoint U W) (hs : Selected k pool (attempt x U W C))
    (hj : attempt x W U C ∈ pool)
    (q : ℕ) (r alloc : ℝ) (ha : 0 ≤ alloc)
    (hmain : q = 0 → r + alloc ≤ pairSum x U C + pairSum x W C)
    (hrest : r + alloc ≤ cutSum x (U ∪ W)) :
    0 ≤ alloc ∧ alloc ≤
      (attempt x U W C).H + (if q = 0 then 0 else 2*(attempt x U W C).b) - r := by
  obtain ⟨hp,hc⟩ := principal_mass hd hs hj
  refine ⟨ha,?_⟩
  split
  · next h => linarith only [hp,hmain h]
  · linarith only [hc,hrest]

end Reservations.Incidence

