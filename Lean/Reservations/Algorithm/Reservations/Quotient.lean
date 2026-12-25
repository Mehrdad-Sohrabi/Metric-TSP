import Reservations.PoleBounds
import Reservations.HighShare

/-!
# The quotient for a region

Conditioning on a tree inside P reduces every exterior mean. Disjoint
child cuts let us charge their aggregate reduction to the decrease of
the whole cut. The scalar estimates can therefore be combined without a
positive-mass assumption on any particular child.
-/
noncomputable section
namespace Reservations.Exterior.Score
open Finset TSPGap Trees
open Reservations.Exterior.Trees.Count
open Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 850000

variable {I : Type} {n : ℕ} {x : Vec (n+1)}

/-- Weight a scalar lower bound by the conditional mean. The variable
    g is the bonus per unit of the original mass, zero on mixed rows. -/
theorem weight_child {b m a cost g Y C : ℝ}
    (hm : 0 ≤ m) (hb : m ≤ b) (ha : a ≤ b) (hc : 0 ≤ cost)
    (h : a + b*g-cost ≤ C*b*Y) :
    a - (b-m) - cost + m*g ≤ C*m*Y := by
  rcases (hm.trans hb).eq_or_lt with h0|h0
  · have hz : m = 0 := by linarith
    rw [hz,zero_mul,mul_zero,zero_mul]
    linarith only [ha,hc]
  apply le_of_mul_le_mul_left _ h0
  linarith only [mul_le_mul_of_nonneg_left h hm,
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b-a+cost by linarith only [ha,hc])]

theorem weight_sum (S : Finset I) (m b a cost g Y : I → ℝ) (C ξ : ℝ)
    (hm : ∀ i ∈ S, 0 ≤ m i) (hb : ∀ i ∈ S, m i ≤ b i)
    (ha : ∀ i ∈ S, a i ≤ b i) (hc : ∀ i ∈ S, 0 ≤ cost i)
    (h : ∀ i ∈ S, a i + b i*g i-cost i ≤ C*b i*Y i)
    (hξ : ∑ i ∈ S, (b i - m i) ≤ ξ) :
    (∑ i ∈ S, a i) - ξ - (∑ i ∈ S, cost i) + (∑ i ∈ S, m i*g i) ≤
      C * ∑ i ∈ S, m i * Y i := by
  have hl := sum_le_sum (s := S) fun i hi =>
    weight_child (hm i hi) (hb i hi) (ha i hi) (hc i hi) (h i hi)
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at hl
  rw [sum_sub_distrib] at hξ
  linarith only [hl,hξ]

theorem lost_mass (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j)) :
    (∑ i ∈ S, (lpCost (indicator (D i)) x -
      (draws P hx ν hp).avg (fun z => (total (D i) z : ℝ)))) ≤ 2 + excess x P - exitMean x ν P := by
  let f := fun e => edgeMean ν e - conditionalEdge ν P e
  have hsub : S.biUnion (fun i => lifted (D i)) ⊆ cutEdges P := by
    intro e he
    obtain ⟨i,hi,he'⟩ := mem_biUnion.mp he
    exact (map_cut_edge P e).mp (hd i hi (mem_filter.mp he').2)
  have hsep : (S : Set I).PairwiseDisjoint (fun i => lifted (D i)) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (dis i hi j hj hij)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hsum : (∑ i ∈ S, ∑ e ∈ lifted (D i), f e) ≤ ∑ e ∈ cutEdges P, f e := by
    rw [← sum_biUnion hsep]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro e he _
    apply sub_nonneg.mpr
    apply (conditional_shift hx ν hν P hP hp).2.1
    intro hh
    obtain ⟨u,_,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he
    exact mem_compl.mp hv ((mem_internalEdges.mp hh).2 v (Sym2.mem_mk_right _ _))
  simp_rw [change_of_mean,sub_sub_cancel]
  unfold excess exitMean
  unfold f at hsum
  linarith only [hsum]

def regional (p θ : ℝ) (S : Finset I) (m Y : I → ℝ) := θ/p * ∑ i ∈ S, m i * Y i

theorem quotient {C θ V e p R : ℝ} (hp : 0 < p)
    (ht : 1-e/2 ≤ θ) (he : e ≤ 2) (hv : 0 ≤ C * θ * V)
    (h : R ≤ C*V) :
    (1-e/2)*R/p ≤ C*(θ/p*V) := by
  rw [show C*(θ/p*V) = C*θ*V/p by ring]
  apply div_le_div_of_nonneg_right _ hp.le
  rcases le_total R 0 with hn|hn
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hn) hv
  · linarith only [mul_le_mul_of_nonneg_right ht hn,
      mul_le_mul_of_nonneg_left h (show 0 ≤ θ by linarith)]

/-- The quotient of Section 5 on an actual tree law. All the uniform
    multiplicities, including zero exterior masses, are allowed. -/
theorem graph_quotient (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P < 2)
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (a cost g Y : I → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i ∈ S, a i ≤ lpCost (indicator (D i)) x)
    (hc : ∀ i ∈ S, 0 ≤ cost i) (hy : ∀ i ∈ S, 0 ≤ Y i)
    (test : ∀ i ∈ S, let b := lpCost (indicator (D i)) x
      a i + b*g i-cost i ≤ C*b*Y i) :
    let p := exitMean x ν P
    let e := excess x P
    let θ := ν.probEvent (InducesTreeOn P)
    let ξ := 2+e-p
    let m := fun i => (draws P hx ν hp).avg (fun z => (total (D i) z:ℝ))
    (1-e/2) * ((∑ i ∈ S, a i) - ξ - (∑ i ∈ S, cost i) + (∑ i ∈ S, m i*g i)) / p ≤
      C * regional p θ S m Y := by
  intro p e θ ξ m
  have p2 := (attachment_interval hx ν hν P hP he).1
  have he0 : 0 ≤ excess x P := sub_nonneg.mpr
    (hx.2.2 _ (hP.image _) (fun h => last_not_mem P (h.symm ▸ mem_univ _)))
  have p0 : 0 < p := by unfold p; linarith only [he0,p2]
  have hm (i) (_ : i ∈ S) : 0 ≤ m i :=
    sum_nonneg fun z _ => mul_nonneg ((draws P hx ν hp).nonneg _) (Nat.cast_nonneg _)
  have h := weight_sum S m _ a cost g Y C ξ hm
    (fun i hi => decrease P hx ν hν hP hp (hd i hi)) ha hc test
    (lost_mass P hx ν hν hP hp S D hd dis)
  exact quotient p0 (internal_probability hx ν P hP) he.le
    (mul_nonneg (mul_nonneg hC hp.le) (sum_nonneg fun i hi => mul_nonneg (hm i hi) (hy i hi))) h


def scale (r e : ℝ) := r*(2-e)/(4+e)
def regionPrice (r e φ : ℝ) := 2+e-scale r e*(2+(1-φ)*e)
def threshold (r : ℝ) := (2*r-4)/(1+r)

/-- The minimum of the quotient without the nonmixed bonus occurs
    when the attachment count drops by the whole allowed e/2. -/
theorem substitute {e ξ A T R : ℝ} (he : 0 ≤ e) (he' : e ≤ 2)
    (hξ : ξ ≤ e/2) (ha : A ≤ 2+e) (ht : 0 ≤ T)
    (hq : (1-e/2)*(A-ξ-T)/(2+e-ξ) ≤ R) (r : ℝ) (hr : 0 ≤ r) :
    scale r e*(A-e/2-T) ≤ r*R := by
  have h : (A-e/2-T)/(2+e-e/2) ≤ (A-ξ-T)/(2+e-ξ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hξ) (show 0 ≤ 2+e-A+T by linarith)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-e/2 by linarith)
  rw [← mul_div_assoc,← mul_div_assoc] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans hq) hr)
  unfold scale
  exact le_of_eq (by
    rw [show 2+e-e/2 = (4+e)/2 by ring, div_div_eq_mul_div]
    ring)

theorem spend_full {A e T D R Q : ℝ} (hR : 1 ≤ R) (hq : 0 ≤ Q)
    (h : R*(A-e/2-T-D) ≤ Q) : A-Q ≤ e/2+T+D := by
  rcases le_total (A-e/2-T-D) 0 with h0|h0
  · linarith
  linarith only [h,mul_le_mul_of_nonneg_right hR h0]

theorem saving {A e T D J L r Q φ : ℝ} (hr : scale r e ≤ 1) (hd : 0 ≤ D)
    (h : scale r e*(A-e/2-T-D-J-L) ≤ Q) :
    A-Q ≤ regionPrice r e φ + D - (1-scale r e)*(2+e-A) +
      scale r e*(T-(φ-1/2)*e+J+L) := by
  unfold regionPrice
  linarith only [h,mul_le_mul_of_nonneg_right hr hd]

theorem third_row {A A' e D r Q φ : ℝ}
    (hr : 0 ≤ scale r e) (hr' : scale r e ≤ 2/3) (hd : 0 ≤ D)
    (ha : A ≤ 2+e) (ha' : A-(2+e-A)/2 ≤ A')
    (h : scale r e*(A'-e/2-(φ-1/2)*e-D) ≤ Q) :
    A-Q ≤ regionPrice r e φ + D := by
  unfold regionPrice
  linarith only [h,mul_le_mul_of_nonneg_left ha' hr,
    mul_le_mul_of_nonneg_right (show scale r e ≤ 1 by linarith) hd,
    mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr ha)]

/-- Exact cancellation of the J and L penalties at a mixed node. -/
theorem mixed_offset {r e A J L : ℝ} (hr : 2.49 ≤ r)
    (he : 0.28 ≤ e) (he' : e ≤ 0.4)
    (hy : threshold r ≤ e) (ha : A ≤ 2+e)
    (hj : J ≤ (2+e-A)*(e-threshold r)/2)
    (hl : L ≤ 0.29*(e-threshold r)*(2+e-A)) :
    scale r e*(J+L) ≤ (1-scale r e)*(2+e-A) := by
  have hden : 0 < 4+e := by linarith
  have h1 : 1-scale r e = (1+r)/(4+e)*(e-threshold r) := by
    have hp : 0 < 1+r := by linarith
    unfold scale threshold
    field_simp
    ring
  have h2 : 0.29 ≤ (1+r)/(4+e)-scale r e/2 := by
    unfold scale
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_right hr (show 0 ≤ e by linarith)]
  have h3 : 0 ≤ scale r e :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have h4 : scale r e ≤ 1 := by
    apply sub_nonneg.mp
    rw [h1]
    exact mul_nonneg (div_nonneg (by linarith) hden.le) (sub_nonneg.mpr hy)
  have h5 := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ha)
  rw [h1]
  linarith only [mul_le_mul_of_nonneg_right h2 h5, mul_le_mul_of_nonneg_left hj h3,
    mul_le_mul_of_nonneg_left hl h3,mul_le_mul_of_nonneg_right h4 h5]

theorem mixed_row {A e T D J L r Q φ : ℝ} (hr : 2.49 ≤ r)
    (he : 0.28 ≤ e) (he' : e ≤ 0.4)
    (hy : threshold r ≤ e) (ha : A ≤ 2+e) (hd : 0 ≤ D)
    (hj : J ≤ (2+e-A)*(e-threshold r)/2)
    (hl : L ≤ 0.29*(e-threshold r)*(2+e-A))
    (h : scale r e*(A-e/2-T-D-J-L) ≤ Q) :
    A-Q ≤ regionPrice r e φ + D + scale r e*(T-(φ-1/2)*e) := by
  have hh : scale r e ≤ 1 := by
    unfold threshold at hy
    rw [div_le_iff₀ (by linarith : 0 < 1+r)] at hy
    unfold scale
    rw [div_le_iff₀ (by linarith : 0 < 4+e)]
    linarith only [hy]
  have hs := saving (φ := φ) hh hd h
  linarith only [hs,mixed_offset hr he he' hy ha hj hl]

end Reservations.Exterior.Score
