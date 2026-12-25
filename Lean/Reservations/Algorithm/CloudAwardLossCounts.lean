import CloudAwardBlocks
import CloudAward35All
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Complete loss table under bounded local refresh -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

namespace FairLaw
variable (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C) (acc : AcceptFacts C μ)
include H g hb R

theorem single_bound (q : D.SinglePair j) : C.collapse μ j ≤ 1/16 := by
  have u := H.stop_general g hb R q
    ((Knows.const C _ (0:ℝ)).mono le_rfl (show 0 ≤ 64 by decide))
    (fun _ => zero_le_one) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  simp only [mul_zero,H.unit] at u
  linarith only [u]

include acc
theorem override_loss (q : D.SinglePair j) {τ : ℝ} (h : SelectiveScan.Override q τ) :
    C.collapse μ j ≤ 1/16 - τ/(4*16384*(Signed.T:ℝ)) := by
  let M := C.δ.scan C.hh
  have S := C.δ.scan_shapes C.hh g.complete
  obtain ⟨p,he,hf,cases₀⟩ := h
  have low : D.ht p.i < D.ht q.i := he ▸ p.earlier
  have top := D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))
  have hm : D.ht q.i ≤ D.height (D.mark q.k) := by
    rw [← he]
    exact (D.unique_top top (D.height_top g (C.hh.nz q.k))).le
  have high (ω) : D.BlocksAt (M.tests ω) q.k p.i p.b :=
    ⟨p.earlier.trans p.below,S.lower q.k p ω⟩
  have hT : (0:ℝ) ≤ 4*16384*(Signed.T:ℝ) := by norm_num [Signed.T]
  rcases cases₀ with small|⟨large,v,hv⟩
  · let B : M.BlockData q false := ⟨p.i,p.b,low,hf,hm,high,fun h => by contradiction⟩
    exact (H.block_counts g hb R acc q B).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right small hT) _)
  · have block (ω) : D.BlocksAt (M.tests ω) q.i p.i (!p.b) :=
      ⟨low,by rw [← hv]; exact S.upper q.i v ω⟩
    let B : M.BlockData q true := ⟨p.i,p.b,low,hf,hm,high,fun _ => block⟩
    exact (H.block_counts g hb R acc q B).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right large hT) _)

theorem loss_count (zero : ZeroFacts C μ) (q : D.SinglePair j) {τ : ℝ}
    (h : SelectiveScan.LossCount q τ) :
    C.collapse μ j ≤ 1/16 - τ/(4*16384*(Signed.T:ℝ)) := by
  have hT : (0:ℝ) ≤ 4*16384*(Signed.T:ℝ) := by norm_num [Signed.T]
  rcases h with (le|⟨hl,hr,le⟩)|h|⟨le,h⟩
  · linarith only [H.single_bound g hb R q,div_nonpos_of_nonpos_of_nonneg le hT]
  · have u := H.low_loss g R q hl
    have v := H.represented_blocked g R acc hr q.b
    norm_num [Signed.T]
    linarith only [u,v,le]
  · exact H.override_loss g hb R acc q h
  exact (H.count35_all g acc zero (H.stop35 g hb R) q h).trans
    (sub_le_sub_left (div_le_div_of_nonneg_right le hT) _)

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.loss_count
