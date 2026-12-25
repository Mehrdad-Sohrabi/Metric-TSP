import Reservations.MixedRows
import Reservations.MixedTail
import Reservations.MixedPanelImplication
import Reservations.MixedMeanEndpoints

/-! # From finite packed tests to mixed endpoints for all real parameters -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart BinomialLaw
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000

theorem grid_of_rows {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    (safe : SafePrice v) (proof : AllRows E) : Grid v := by
  obtain ⟨T,tables,verified⟩ := proof
  intro k m s M d q₂ q₃ adm hs z hz hz1 y hy
  let V := 100*k+s
  have had : Sample 0 V M d q₂ q₃ := by
    refine ⟨adm.dense,?_,adm.hd,adm.h₃,adm.h₃₂,adm.h₂,?_⟩
    · simpa [meshMean,V] using adm.close
    · simpa [V] using adm.pressure
  have htr : 0 ≤ trialRate m y s ∧ trialRate m y s ≤ 1 := by
    by_cases hm : m = 0
    · simpa [trialRate,hm] using hy
    · have hs' : (s:ℝ) ≤ 100*m := by exact_mod_cast hs
      have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      rw [trialRate,ite_eq_right hm]
      exact ⟨by positivity,(div_le_one (by positivity)).mpr hs'⟩
  have he : (k:ℝ) + m*trialRate m y s = V/100 := by
    unfold V
    push_cast
    by_cases hm : m = 0
    · have h₀ : s = 0 := by omega
      rw [hm,h₀];push_cast;ring
    · have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      rw [trialRate,ite_eq_right hm]
      field_simp
  have hV : (V:ℝ) ≤ 140 := by
    have hh := had.pressure
    simp only [Nat.mul_zero,Nat.zero_add] at hh
    linarith only [hh,had.h₃,had.h₃₂]
  have hV' : V ≤ 140 := by exact_mod_cast hV
  have h₀ := tail_payoff safe had z hz hz1
  obtain ⟨strong,hpass⟩ := verified V (Nat.zero_le _) (by omega)
  have ht := row_tests hV' h₀ (strong:=strong) (by
    intro r hr
    have ch : Ultra.check E T V r = true :=
      List.all_eq_true.mp hpass r hr
    have h : 0 < r.total := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ch).1
    exact check_implies Ultra.raw_sound ok had z hz hz1 (tables.ready r h) ch)
  have hw := certify htr he (by linarith) strong (h₀ 5 (by decide)) ht
  rw [sum_eq _ _ _ _ _ _ _ _ hz1 _ (binLaw_sum _ _ _)] at hw
  simpa [sampleTest,V,meshMean,meshExit] using sub_nonneg.mp hw

theorem endpoints_of_rows (h : ∀ p ∈ inputs, AllRows p.2) : MixedChart.Endpoints := by
  exact endpoints_of_grid (fun _ hp => grid_of_rows (valid hp) (prices hp) (h _ hp))

private theorem first {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hl x hx

theorem combine
    (h00 : AllRows data00)
    (h01 : AllRows data01)
    (h02 : AllRows data02)
    (h03 : AllRows data03)
    (h04 : AllRows data04)
    (h05 : AllRows data05)
    (h06 : AllRows data06)
    (h07 : AllRows data07)
    (h08 : AllRows data08)
    (h09 : AllRows data09)
    (h10 : AllRows data10)
    (h11 : AllRows data11)
    (h12 : AllRows data12)
    (h13 : AllRows data13)
    (h14 : AllRows data14)
    (h15 : AllRows data15)
    (h16 : AllRows data16)
    (h17 : AllRows data17)
    (h18 : AllRows data18)
    (h19 : AllRows data19)
    (h20 : AllRows data20)
    (h21 : AllRows data21)
    : MixedChart.Endpoints := by
  apply endpoints_of_rows
  unfold inputs
  refine first h00 ?_
  refine first h01 ?_
  refine first h02 ?_
  refine first h03 ?_
  refine first h04 ?_
  refine first h05 ?_
  refine first h06 ?_
  refine first h07 ?_
  refine first h08 ?_
  refine first h09 ?_
  refine first h10 ?_
  refine first h11 ?_
  refine first h12 ?_
  refine first h13 ?_
  refine first h14 ?_
  refine first h15 ?_
  refine first h16 ?_
  refine first h17 ?_
  refine first h18 ?_
  refine first h19 ?_
  refine first h20 ?_
  refine first h21 ?_
  simp

end Reservations.Exterior.CertKernel.Mixed
#print axioms Reservations.Exterior.CertKernel.Mixed.combine
