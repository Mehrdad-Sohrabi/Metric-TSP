import Reservations.MarginFunds

/-!
# Paying the spoke losses on high sites

The unused part of the fixed-label credit pays the high-mate term.
The full-list margin separately covers the count term at the paper's
multiplier 2.70/0.734.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands Bands.Schedules
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T : Finset (Label n)} (Q : Realized L T)
    {i : Fin L.m} {A B₀ : Piece n}

def fixedSurplus (i : Fin L.m) :=
  Q.credit i + Q.fixedLabel i/(v:ℝ) + (b:ℝ)/t*Q.fixedLabel i + outsideCharge L i -
    ((rho:ℝ)/v*(1-(L.trial i).z) + Realized.lowAllowance L i)

theorem fixedSurplus_nn (i : Fin L.m) : 0 ≤ fixedSurplus Q i :=
  sub_nonneg.mpr (Q.fixed_credit i)

theorem high_surplus (hz : 0.61 ≤ (L.trial i).z) :
    (2.70/0.734) * ((1+(Column.u:ℝ))*(Bands.ratio-Q.pairPrice i)*1.37)
      ≤ fixedSurplus Q i := by
  have hH : ¬(L.trial i).z < (fH:ℝ) :=
    not_lt.mpr ((by norm_num [fH] : (fH:ℝ) ≤ 0.61).trans hz)
  have hK : ¬(L.trial i).z < (k0:ℝ) :=
    not_lt.mpr ((by norm_num [k0] : (k0:ℝ) ≤ 0.61).trans hz)
  obtain ⟨hπ,hρ⟩ := Q.raw_bounds i
  obtain ⟨nx,nb,_,_⟩ := L.valid i
  have hm : (L.trial i).x + (L.trial i).b = 1-(L.trial i).z := by
    unfold Incidence.Trial.z
    ring
  have hx' : (L.trial i).x ≤ 1 := by linarith only [hm,nb,hz]
  have ha := mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr hρ)
  have hb := PairBudget.clipping_factor hπ hρ
  have hq := mul_le_mul_of_nonneg_right hz
    (sub_nonneg.mpr (max_le hρ (by norm_num [Column.u,rho] : (Column.u:ℝ) ≤ rho)))
  have hxπ := mul_nonneg nx hπ
  rw [Q.converted_price,fixedSurplus,Realized.credit,ite_eq_right hH,outsideCharge,
    Realized.lowAllowance,ite_eq_right hK,Realized.reserve,Realized.fixedLabel,← hm]
  norm_num [PairBudget.highPayment,PairBudget.factor,Column.u,rho,b,t,v,mu,p,zeta] at ha hb hq hρ ⊢
  linarith only [ha,hb,hq,hρ,hxπ]

def spendable (i : Fin L.m) := localFunds Q i + L.price i * fixedSurplus Q i

theorem spendable_nn (hc : IsMetric c) (hT : Greedy L.priorityKey T) (i : Fin L.m) :
    0 ≤ spendable Q i :=
  add_nonneg (funds_nonneg Q hc hT i)
    (mul_nonneg (D.positive _).le (fixedSurplus_nn Q i))

theorem spoke_funds (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (hz : 0.61 ≤ (L.trial i).z)
    (pair : L.Ends i A B₀) {S : Finset (Piece n)} (sub : S ⊆ (L.step i).rest)
    (hne : ∀ V ∈ S, (L.contactEdges i B₀ V).Nonempty)
    (weight : Piece n → ℝ) (bound : ∀ V ∈ S, weight V ≤ (L.site i).link B₀ V)
    {h : ℝ} (lo : 0.046 ≤ h) (hi : h ≤ 0.07204) :
    (2.70/0.734) * L.adjustedUnit i * ((∑ V ∈ S, min h (L.contactPremium i B₀ V) * weight V) -
      h * (0.367+Realized.componentFee L i)) ≤ spendable Q i := by
  have hp : 0 ≤ L.price i := (D.positive _).le
  have hh := mul_le_mul_of_nonneg_left (high_surplus Q hz) hp
  rw [show L.price i * ((2.70/0.734) * ((1+(Column.u:ℝ))*(Bands.ratio-Q.pairPrice i)*1.37)) =
      (2.70/0.734) * (L.adjustedUnit i*(Bands.ratio-Q.pairPrice i)*1.37)
      by unfold adjustedUnit; ring] at hh
  have hh' := Q.spoke_cutoff hc hT pair sub hne weight bound lo hi
  have ht := mul_nonneg hp (retained_nn Q i)
  unfold spendable localFunds
  linarith only [hh,hh',ht,Q.balance_nonneg hc hT i,Q.unspent_nonneg i]

end Reservations.Grid
