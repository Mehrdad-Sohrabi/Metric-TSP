import Reservations.SpokeIntegral
import Reservations.MarginAdvance

/-!
# Site payments from the integrated margin

Low sites use either the spare premium or the single largest
assignment or anchor premium. The spoke estimate works for every
cutoff in the logarithmic averaging interval.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A B V : Piece n}

theorem cutoff_eq {h : ℝ} (w : 0 ≤ h) (k : h ≤ 0.07204) (P : Schedules d hx) (i : Fin P.m) :
    ∃ y, P.price i ≤ y ∧ y < d.s ((P.site i).level+1) ∧ surcharge (P.price i) y = h := by
  let a := 1+(Column.u:ℝ)
  have ha : 1 ≤ a := by norm_num [a,Column.u]
  have hpos : 0 < a := by linarith
  have hp : 0 < P.price i := d.positive _
  have hh : a*(1+h) < (Column.mu:ℝ) := (mul_le_mul_of_nonneg_left
    (add_le_add_right k 1) hpos.le).trans_lt (by norm_num [a,Column.mu,Column.u,Column.rho])
  refine ⟨a*(1+h)*P.price i,le_mul_of_one_le_left hp.le
    (one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right w)),?_,?_⟩
  · rw [d.upper]
    exact mul_lt_mul_of_pos_right hh hp
  · rw [surcharge,mul_div_cancel_right₀ _ hp.ne',
      show a*(1+h)-1-(Column.u:ℝ) = h*a by unfold a; ring,
      max_eq_right (mul_nonneg w hpos.le)]
    exact mul_div_cancel_right₀ _ hpos.ne'

namespace Realized
variable (Q : Realized P T)

theorem assignment_margin (hc : IsMetric c) (hT : Greedy P.priorityKey T)
    (hp : P.Principal i) (ha : A ∈ (P.step i).ends) (hv : V ∈ (P.step i).rest)
    (mass : 0.65 ≤ (P.site i).link A V) (high : 0.020 ≤ Q.pairPrice i) :
    P.adjustedUnit i * min 0.020 (P.contactPremium i A V) * 0.65 ≤ Q.balance i := by
  have ht : (P.contactEdges i A V).Nonempty := by
    by_contra! h
    rw [← contact_mass ha hv,h,sum_empty] at mass
    norm_num at mass
  obtain ⟨e,he,hcst,_,_,eup⟩ := contact_min ha hv ht
  have hh := Q.principal_credit hT (P.layers hc) hp ha
    ((contact_billed ha hv).trans (principal_bills hp ha)) he
    (fun f hf => hcst ▸ least_le hf) eup
  rw [Q.margin_eq,contact_mass ha hv] at hh
  unfold contactPremium
  rw [hcst]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_min high le_rfl)
    (P.adjustedUnit_pos i).le) (le_min (by norm_num) mass) (by norm_num)
    (mul_nonneg (P.adjustedUnit_pos i).le
      (le_min ((by norm_num : (0:ℝ) ≤ 0.020).trans high) (surcharge_nn _ _)))).trans hh

theorem converted_price (i : Fin P.m) : (1+(Column.u:ℝ))*(ratio-Q.pairPrice i) =
      (Column.rho:ℝ) - max (Q.rawPrice i) (Column.u:ℝ) := by
  have hu : 0 < 1+(Column.u:ℝ) := by norm_num [Column.u]
  have hds : (Column.ds:ℝ) = (Column.rho:ℝ)-(Column.u:ℝ) := by simp [Column.ds]
  rw [ratio,pairPrice,surcharge,hds,mul_sub,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hu.ne']
  change _ - max 0 (Q.rawPrice i - (Column.u:ℝ)) = _
  rcases le_total (Q.rawPrice i) (Column.u:ℝ) with le|ge
  · rw [max_eq_left (sub_nonpos.mpr le),max_eq_right le]; ring
  · rw [max_eq_right (sub_nonneg.mpr ge),max_eq_left ge]; ring

theorem low_mate (small : (P.trial i).z < (Column.fH:ℝ)) (low : Q.pairPrice i < 0.020) :
    0.073 + 2*0.35*0.03 ≤ Grid.retained Q i := by
  have hh := Q.converted_price i
  have hz := (P.valid i).2.2.2
  have z : 0.166 ≤ (P.trial i).z := (by norm_num [Column.f] : (0.166:ℝ) ≤ Column.f).trans hz
  have h : 0.052 ≤ (Column.rho:ℝ)-max (Q.rawPrice i) (Column.u:ℝ) := by
    rw [← hh]
    norm_num [Column.u,ratio,Column.rho,Column.ds]
    linarith only [low]
  have a := mul_le_mul z h (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.166).trans z)
  rw [Grid.retained,Grid.keepRate,ite_eq_left small,reserve]
  norm_num [PairBudget.lowPayment,Column.P]
  linarith only [a]

theorem spoke_cutoff (hc : IsMetric c) (hT : Greedy P.priorityKey T)
    (pair : P.Ends i A B) {S : Finset (Piece n)} (sub : S ⊆ (P.step i).rest)
    (hne : ∀ V ∈ S, (P.contactEdges i B V).Nonempty)
    (v : Piece n → ℝ) (weight : ∀ V ∈ S, v V ≤ (P.site i).link B V)
    {h : ℝ} (lo : 0.046 ≤ h) (hi : h ≤ 0.07204) :
    P.adjustedUnit i * (∑ V ∈ S, min h (P.contactPremium i B V) * v V) ≤
      Q.balance i + P.adjustedUnit i * h * (0.367+componentFee P i) +
      P.adjustedUnit i * (ratio-Q.pairPrice i) * 1.37 := by
  obtain ⟨y,hl,hu,he⟩ := cutoff_eq ((by norm_num : (0:ℝ) ≤ 0.046).trans lo) hi P i
  exact he ▸ Q.spoke_credit hc hT pair sub hne v weight hl hu

end Realized
end Reservations.Bands.Schedules
