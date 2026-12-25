import Reservations.TailSchedule
import Reservations.RegionalGain
import Reservations.Initial

/-!
# From the hierarchy's actual trial rates to the price schedules
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange Score
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {Q U : Shore (n+1)} {lam : ℝ} (L : RegionList c x D)

def trialAt (x : Vec (n+1)) (D : Finset (Shore (n+1))) (lam : ℝ) (Q U : Shore (n+1)) :=
  Trial.tail D (intensity x lam (mergeLabels D) Q U)

theorem child_chances (hq : Q ∈ D) (hu : U ∈ L.children Q)
    (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam) (hu' : lam ≤ 0.62) :
    Chances (pairSum x U Qᶜ) lam (trialAt x D lam Q U 1) (trialAt x D lam Q U 2) := by
  have h := L.child_sub hq hu
  have nn := pairSum_nonneg hx.1 U Qᶜ
  have bh : pairSum x U Qᶜ ≤ 1 := by
    obtain ⟨d,rfl,rfl,_,_⟩ := L.checked Q hq U hu
    exact d.exterior
  exact chances (intensity_prob x lam (mergeLabels D) Q U) hu' nn bh
    (intensity_total L.nested L.top hq h hx hl (by linarith only [hu']) (sub_nonneg.mpr bh))

theorem child_prices (hq : Q ∈ D) (hu : U ∈ L.children Q)
    (hx : x ∈ subtourLP (n+1)) (hl : 1/1.64 ≤ lam) (hu' : lam ≤ 0.62)
    (hr : 0 ≤ L.ρ) (hr' : L.ρ ≤ 0.073) (hb : 0 < pairSum x U Qᶜ)
    (hb' : pairSum x U Qᶜ ≤ 0.934) :
    let b := pairSum x U Qᶜ
    let π := trialAt x D lam Q U 1
    let ζ := trialAt x D lam Q U 2
    (mixedPlan b lam L.ρ).valid b lam L.ρ π ζ ∧
      ∀ β, 0.53 ≤ β → β ≤ 0.69 → (plainPlan b lam L.ρ β).valid b lam L.ρ π ζ := by
  have h := L.child_chances hq hu hx (by linarith only [hl] : 0 ≤ lam) hu'
  exact ⟨valid_mixed hb hb' hl hu' hr hr' h,fun _ e e' => valid_plain hb hb' e e' hl hu' hr hr' h⟩

theorem child_large (hq : Q ∈ D) (hu : U ∈ L.children Q)
    (hx : x ∈ subtourLP (n+1)) (hl : 1/1.64 ≤ lam) (hu' : lam ≤ 0.62)
    (hr : 1/16 ≤ L.ρ) (hb : 0.934 ≤ pairSum x U Qᶜ) :
    let b := pairSum x U Qᶜ
    let π := trialAt x D lam Q U 1
    let ζ := trialAt x D lam Q U 2
    ∀ β γ w, Last b β γ w → LastPriced b lam L.ρ β γ w π ζ := by
  have h := L.child_chances hq hu hx (by linarith only [hl] : 0 ≤ lam) hu'
  have bh : pairSum x U Qᶜ ≤ 1 := by
    obtain ⟨d,rfl,rfl,_,_⟩ := L.checked Q hq U hu
    exact d.exterior
  exact fun _ _ _ hp => price_strong hp hb bh hr hl hu' h

theorem credit_formula (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)
    (δ : ℝ) (S : Sample n) (Q U : Shore (n+1)) (r : Tariff)
    (ht : 0 < r.t) (ht' : r.t < 1) :
    let b := pairSum x U Qᶜ
    let π := trialAt x D lam Q U 1
    let ζ := trialAt x D lam Q U 2
    L.credit hx hl δ S Q U (r.S b) (r.K b) r.t =
      (1-δ)/9 * (L.full9 S Q U * (psi b r.β + r.γ*b)) +
      δ/7 * earned (L.fullA S hx hl Q U) (L.fullB S hx hl Q U) (r.H b π) (r.H b ζ) := by
  intro b π ζ
  have h (z : ℝ) : Single.payment (r.S b-1/1000000) (r.K b) r.t z = r.H b z := by
    rw [Tariff.S,add_sub_cancel_right]
    rfl
  have e : r.H b 0 = psi b r.β + r.γ*b := by
    rw [Tariff.H,pay_low ht ht' ht.le,mul_zero,sub_zero]
  unfold credit Potential.paid
  simp only [h]
  have hz (k : ℕ) (hk : k = 1 ∨ k = 2) :
      Trial.tail ∅ ((L.v9 S).rate Q U) k = 0 := by
    rcases hk with rfl|rfl <;> simp [Trial.tail,Trial.none,Trial.once]
  rw [hz 1 (.inl rfl),hz 2 (.inr rfl),e]
  change (1-δ)/9 * ((L.full9 S Q U-L.full9 S Q U) * (psi b r.β+r.γ*b)
      + L.full9 S Q U*(psi b r.β+r.γ*b)) + δ/7 *
      earned (L.fullA S hx hl Q U) (L.fullB S hx hl Q U) (r.H b π) (r.H b ζ) = _
  rw [sub_self,zero_mul,zero_add]

end Reservations.Exterior.Trees.RegionList
