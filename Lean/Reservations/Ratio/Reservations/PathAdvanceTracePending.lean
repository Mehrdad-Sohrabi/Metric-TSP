import Reservations.PathAdvanceTraceLeaf

/-!
# A trace obstruction yields the manuscript's actual reattachment data

The saved bridge credit at the isolate forces the sharper cut bound
and the combined mass threshold for its two alternatives.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch.Pressed
variable {M : q.BranchBatch H T J} (h : M.Pressed U W)
include h
open Paths.Price (eps)
open MissBatch (pay_limits paired duo rate_constants betaFacts)

theorem tight_charge :
    M.traceFees W ≤ 0.35135 ∧ M.traceFees W ≤ q.bond q.F U W + 0.019071 ∧
    (M.externalMass W ≤ 0.2659 → M.traceFees W ≤ q.bond q.F U W) := by
  have hd := M.paired_demand h.host h.owns
  rw [h.sole,card_singleton,paired,ite_eq_left rfl,duo] at hd
  obtain ⟨hc,hm⟩ := M.receipts_cap h.terminal
  rw [h.two,Nat.cast_ofNat] at hc
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := pay_limits
  rcases max_choice 0 ((1+Paths.Global.T)*min (2*(Column.f:ℝ)) (q.bond q.F U W)-
      ((Column.R:ℝ)-1)) with e|e
  · rw [e] at hd
    have h₅ := h.large
    exact ⟨by linarith only [hd,hc,h₀],by linarith only [hd,hc,h₅,h₁],
      fun _ => by linarith only [hd,hc,h₁,h₅]⟩
  rw [e] at hd
  have h₅ := min_le_right (2*(Column.f:ℝ)) (q.bond q.F U W)
  have h₆ := min_le_left (2*(Column.f:ℝ)) (q.bond q.F U W)
  have h₇ := mul_le_mul_of_nonneg_left h₆ rate_constants.2.2.2
  refine ⟨by linarith only [hd,hc,h₂,h₆,h₇],by linarith only [hd,hc,h₃,h₅,h₇],?_⟩
  intro he
  linarith only [hd,h₅,h₇,h₄,hm,mul_le_mul_of_nonneg_left he betaFacts.2.1]

theorem short_bounds (hx : x ∈ subtourLP n) (hs : M.unmetPlus W) :
    (∀ V ∈ J ∩ q.ordinary, q.bond q.F V W < 0.35135) ∧
      0.2659 < M.externalMass W ∧ cutSum x W < 2.13274 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.tight_charge
  have hn := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1
    (mem_erase.mp h.terminal_mem).2)
  have hv (V) (hv : V ∈ J ∩ q.ordinary) : q.bond q.F V W < 0.35135 := by
    by_contra! hi
    have hg : (0.35135:ℝ) ≤ min 1 (q.bond q.F V W) := le_min (by norm_num) hi
    linarith only [hg,hn,hs V hv,h₁]
  have hg := hs U h.regular
  rw [min_eq_right ((hv U h.regular).le.trans (by norm_num))] at hg
  refine ⟨hv,?_,?_⟩
  · by_contra! ho
    linarith only [ho,hn,hg,h₃ ho]
  by_contra! hi
  obtain ⟨_,_,_,_,_,h₆,h₇⟩ := pay_limits
  have h₈ : 0.019071 ≤ unitVa x W := by
    refine le_min h₆ (h₇.trans (div_le_div_of_nonneg_right ?_ (by norm_num)))
    exact mul_le_mul_of_nonneg_left (sub_le_sub hi le_rfl) (by norm_num [eps,Column.f])
  linarith only [hg,h₂,h₈]

theorem pending (hx : x ∈ subtourLP n) (hq : q.Full) (hs : M.unmetPlus W) : q.PendingLeaf H T J U W := by
  obtain ⟨upper,mass,cut⟩ := h.short_bounds hx hs
  refine ⟨h.regular,h.terminal,h.attached,h.leaf,fun _ => h.ordinary_sides,
    fun _ => h.only_chord hx hq,h.large,upper,cut,?_⟩
  obtain ⟨V,Y,ne,he⟩ := card_eq_two.mp h.two
  have hm := h.mass
  rw [BranchBatch.externalMass,he,sum_pair ne] at hm mass
  exact ⟨V,Y,ne,h.choices (by rw [he];simp),h.choices (by rw [he];simp),hm,mass⟩


end BranchBatch.Pressed
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.Pressed.pending
