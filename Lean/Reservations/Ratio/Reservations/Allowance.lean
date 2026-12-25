import Reservations.CoarseHit

/-!
# Paying for crossings above the price interval

A label can be missing at no more than two children, one at either
endpoint. We count this directly on the original labels, including any
incidence shared by the two children. The coefficient bound includes
the extra 0.160 used in the two-pole comparison.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} {lam δ : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))

def above (Q : Shore (n+1)) :=
  (mergeLabels D Q).filter (fun e => (1+L.ρ)*L.price Q ≤ c e)

def heavyMass (Q : Shore (n+1)) := ∑ e ∈ L.above Q, x e

def totalHeavy := 2 * ∑ Q ∈ D, L.price Q * L.heavyMass Q

def absent (Q U : Shore (n+1)) := ∑ e ∈ inner Q U, if e ∈ L.interval Q then 0 else x e

theorem absent_eq (hq : Q ∈ D) (hu : U ∈ L.children Q) :
    L.absent Q U = ∑ e ∈ L.above Q, if e ∈ inner Q U then x e else 0 := by
  have floor (e) (he : e ∈ inner Q U) : L.price Q ≤ c e := by
    obtain ⟨d,rfl,rfl,hs,_⟩ := L.checked Q hq U hu
    rw [hs]
    exact d.floor e he
  have sub := merge_owns (L.sides Q hq U hu)
  have eq : (inner Q U).filter (fun e => e ∉ L.interval Q) =
      (L.above Q).filter (fun e => e ∈ inner Q U) := by
    ext e
    by_cases he : e ∈ inner Q U
    · simp [he,above,sub he,interval,intervalLabels,floor e he]
    · simp [he]
  rw [← sum_filter,← eq,sum_filter]
  unfold absent
  exact sum_congr rfl fun e _ => by by_cases h : e ∈ L.interval Q <;> simp [h]

theorem vertex_once (hq : Q ∈ D) (v : Fin (n+1)) :
    ∑ U ∈ L.children Q, (if v ∈ U then (1:ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ U ∈ L.children Q, v ∈ U
  · obtain ⟨U,hu,hv⟩ := h
    rw [sum_eq_single_of_mem U hu,ite_eq_left hv]
    intro V hV hvu
    exact ite_eq_right fun hv' => disjoint_left.mp (L.siblings Q hq V hV U hu hvu) hv' hv
  · rw [sum_eq_zero (fun U hu => ite_eq_right (fun hv => h ⟨U,hu,hv⟩))]
    exact zero_le_one

theorem label_twice (hq : Q ∈ D) (e : Label (n+1)) :
    ∑ U ∈ L.children Q, (if e ∈ inner Q U then (1:ℝ) else 0) ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have h := add_le_add (L.vertex_once hq a) (L.vertex_once hq b)
    rw [← sum_add_distrib] at h
    rw [show (2:ℝ) = 1+1 by norm_num]
    refine le_trans (sum_le_sum ?_) h
    intro U _
    by_cases he : s(a,b) ∈ inner Q U
    · have cut := mem_cutEdges_pair.mp (mem_inter.mp he).1
      rcases cut with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [he,ha,hb]
    · rw [ite_eq_right he]
      exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)

include hx in
theorem sum_absent (hq : Q ∈ D) :
    ∑ U ∈ L.children Q, L.absent Q U ≤ 2*L.heavyMass Q := by
  rw [sum_congr rfl (fun U hu => L.absent_eq hq hu),sum_comm,heavyMass,mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h := mul_le_mul_of_nonneg_right (L.label_twice hq e) (hx.1 e)
  simpa only [sum_mul,ite_mul,zero_mul,one_mul] using h

theorem coefficient {b ρ : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : ρ ≤ 0.073) :
    b*(1.16-b/2)*(1-b+ρ) ≤ 1/3 := by
  have h0 : 0 ≤ 1.16-b/2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hr (mul_nonneg hb h0)
  have h2 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb')
  have h3 := sq_nonneg (b-0.52)
  linarith only [h1,h2,h3,hb,hb']

def allowance (lam δ : ℝ) (Q U : Shore (n+1)) :=
  δ*lam*L.price Q*L.absent Q U/7 *
    ((1.16-mass x Q U/2) * (1-mass x Q U+L.ρ))

theorem prob_le_one (μ : TreeDist n (internal x)) (P : Shore n) :
    μ.probEvent (InducesTreeOn P) ≤ 1 := by
  rw [← asLaw_event μ (InducesTreeOn P),← (asLaw μ).avg_const 1]
  exact (asLaw μ).avg_mono fun T => by split <;> norm_num [Law.avg_const]

include hx in
theorem absent_nonneg (Q U : Shore (n+1)) : 0 ≤ L.absent Q U :=
  sum_nonneg fun e _ => ite_nonneg le_rfl (hx.1 e)

include hx in
theorem allowance_one (hD : Q ∈ D) (hU : U ∈ L.children Q)
    (hl : 0 ≤ lam) (hd : 0 ≤ δ) (hr : L.ρ ≤ 0.073)
    {a p m : ℝ} (_ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : 2 ≤ p) (hm : 0 ≤ m) (hm' : m ≤ mass x Q U) :
    a/p * (m * L.allowance lam δ Q U) ≤
      δ*lam*L.price Q/42 * L.absent Q U := by
  have hs : 0 ≤ L.price Q ∧ 0 ≤ L.ρ := by
    obtain ⟨d,_,_,he,hrho⟩ := L.checked Q hD U hU
    rw [he,hrho]; exact ⟨d.base,d.extra⟩
  let b := mass x Q U
  have hb : 0 ≤ b := hm.trans hm'
  have hb' : b ≤ 1 := L.mass_le hD hU
  have hab : a/p*m ≤ b/2 := by
    have hpp : 0 < p := by linarith
    have h : a/p ≤ 1/2 := (div_le_iff₀ hpp).mpr (by linarith)
    exact (mul_le_mul h hm' hm (by norm_num)).trans_eq (by ring)
  let X := δ*lam*L.price Q*L.absent Q U
  have x0 : 0 ≤ X := mul_nonneg (mul_nonneg (mul_nonneg hd hl) hs.1)
    (L.absent_nonneg hx _ _)
  let H := (1.16-b/2)*(1-b+L.ρ)
  have h0 : 0 ≤ H := mul_nonneg (by linarith) (by linarith [hs.2])
  have h1 : b*H ≤ 1/3 := by
    rw [show b*H = b*(1.16-b/2)*(1-b+L.ρ) by unfold H; ring]
    exact coefficient hb hb' hr
  have h2 := mul_le_mul_of_nonneg_right hab h0
  have h3 : a/p*m*H ≤ 1/6 := by linarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_left h3 x0
  unfold allowance
  unfold H b X at h4
  linarith only [h4]

def charge (lam δ : ℝ) (Q : Shore (n+1)) :=
  δ*lam*L.price Q/21 * L.heavyMass Q

theorem allowance_region (hD : P.image Fin.castSucc ∈ D)
    (hl : 0 ≤ lam) (hd : 0 ≤ δ) (hr : L.ρ ≤ 0.073)
    (hs : 0 ≤ L.price (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let m := means (Conditioned.draws P hx μ hp) Q
    μ.probEvent (InducesTreeOn P)/exitMean x μ P *
      (∑ U ∈ L.children Q, m U * L.allowance lam δ Q U) ≤ L.charge lam δ Q := by
  let Q := P.image Fin.castSucc
  let q := Conditioned.draws P hx μ hp
  have h (U) (hu : U ∈ L.children Q) :=
    L.allowance_one hx hD hu hl hd hr hp.le (prob_le_one μ P)
      (p_bounds hx μ hμ hP he).1
      (show 0 ≤ means q Q U from sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _))
      (L.mean_interval hx hD hu μ hμ hP hp).2
  dsimp only
  rw [mul_sum]
  refine le_trans (sum_le_sum h) ?_
  rw [← mul_sum,charge]
  have h0 : 0 ≤ δ*lam*L.price Q/42 := by unfold Q; positivity
  exact (mul_le_mul_of_nonneg_left (L.sum_absent hx hD) h0).trans_eq (by unfold Q; ring)

end Reservations.Exterior.Trees.RegionList
