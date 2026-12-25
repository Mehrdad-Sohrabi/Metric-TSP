import Reservations.SlotTests

/-!
# Which numerical consequences of the rebates are needed

Only the changes relative to the reference ledger enter these tests.
The mask and every orientation are sampled just once, jointly for all
owners. The preliminary changes need no independence hypothesis.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1350000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]
    (Z : D.Family) (w : J → Bool → ℝ) (f : Payments J A)

def adjustment (j : J) (b : Bool) :=
  8*(D.singleMean (reference Z w) j b - D.singleMean f j b)

structure Rebate (j : J) (e k : ℝ) : Prop where
  fund : D.Allowance j (Z j).rates e k
  room : ∀ b, ((Z j).rates.room:ℝ) ≤ D.free f j b
  total : D.jointMean f j - D.jointMean (reference Z w) j ≤ ((Z j).rates.charge:ℝ)+e
  positive : ∀ b, 0 ≤ w j b →
    ((Z j).rates.charge:ℝ)+((Z j).rates.extra:ℝ)+k ≤ D.adjustment Z w f j b
  negative : ∀ b, ¬ 0 ≤ w j b →
    D.adjustment Z w f j b ≤
      ((Z j).rates.charge:ℝ)+((Z j).rates.extra:ℝ)+((Z j).rates.debit:ℝ)

theorem invoice_joint (hh : D.Distinct) (u : I → ℝ) (j : J) :
    D.ownMean (D.invoice u f) j = D.jointMean f j := by
  simp only [ownMean,jointMean,D.invoice_pair hh]

theorem invoice_error (hh : D.Distinct) (u : I → ℝ) (j : J) (b : Bool) :
    D.slotMean (D.invoice u f) j b = D.singleMean f j b := by
  simp only [slotMean,singleMean,D.invoice_slot hh]

theorem invoice_room (hh : D.Distinct) (u : I → ℝ) (j : J) (b : Bool) :
    D.headroom (D.invoice u f) j b = D.free f j b := by
  unfold headroom spare free
  simp only [D.invoice_slot hh]

variable {D Z w f} {j : J} {e k : ℝ}

theorem Rebate.preliminary (h : D.Rebate Z w f j e k)
    (g : D.Regular) (hh : D.Distinct) (b : Bool) :
    (Z j).rates.preliminary k ((Z j).zero ^^ b) (w j b) (23/40-D.singleMean f j b/5) := by
  have base := D.ref_error Z w g hh j b
  dsimp only at base
  let p := Z j
  let i := p.zero ^^ b
  change p.rates.preliminary k i _ _
  have he : D.singleMean (reference Z w) j b =
      Aprice (averages p.code) i (decide (0 ≤ w j b))/4-(p.rates.diff i:ℝ)/8 := base
  by_cases hw : 0 ≤ w j b
  · have hx := h.positive b hw
    unfold adjustment at hx
    have ha : Aprice (averages p.code) i (decide (0 ≤ w j b)) =
        (p.rates.retained i:ℝ) := by simp only [Aprice,hw,decide_true,ite_true]; rfl
    rw [ha] at he
    rw [Rates.preliminary,ite_eq_left hw]
    simp only [Rates.high,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    unfold p at *
    linarith only [he,hx]
  · have hx := h.negative b hw
    unfold adjustment at hx
    have ha : Aprice (averages p.code) i (decide (0 ≤ w j b)) = 3/2 := by simp [Aprice,hw]
    rw [ha] at he
    rw [Rates.preliminary,ite_eq_right hw]
    simp only [Rates.low,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    unfold p at *
    linarith only [he,hx]

theorem Rebate.seed (h : D.Rebate Z w f j e k) (g : D.Regular) (hh : D.Distinct)
    (u : I → ℝ) : D.Seed (D.invoice u f) j (Z j) e k (w j true) (w j false) := by
  refine ⟨h.fund,?_,?_,?_⟩
  · intro b
    rw [D.invoice_room f hh]
    exact h.room b
  · have hx := h.total
    rw [D.ref_own Z w g hh] at hx
    rw [D.invoice_joint f hh]
    simp only [Rates.mark,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hx]
  · intro b
    rw [D.invoice_error f hh]
    refine ⟨(Z j).zero ^^ b,?_⟩
    cases b <;> exact h.preliminary g hh _

variable (D)
def RebateTarget : Prop :=
  ∀ w : J → Bool → ℝ, ∃ (Z : D.Family) (f : Payments J A),
    D.Size f ∧ D.FourMixed f ∧ D.FourSlots f ∧ D.FiveSlots f ∧
    ∀ j, ∃ e k, D.Rebate Z w f j e k

theorem seed_of_rebates (hh : D.Distinct) (g : D.Regular) (h : D.RebateTarget) :
    D.SeedTarget := by
  intro u r t hu hs
  obtain ⟨Z,f,hf,hm,h₄,h₅,prices⟩ := h (coefficients r t)
  refine ⟨_,D.invoice_donors hh hu hs hf hm h₄ h₅,?_⟩
  intro j
  obtain ⟨e,k,h⟩ := prices j
  exact ⟨Z j,e,k,h.seed g hh u⟩

theorem first_of_rebates [Fintype I] (hh : D.Distinct) (g : D.Regular)
    (h : D.RebateTarget) : D.FirstTarget := D.first_of_seed hh g (D.seed_of_rebates hh g h)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.first_of_rebates
