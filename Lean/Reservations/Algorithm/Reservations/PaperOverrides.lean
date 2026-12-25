import Reservations.PaperBlockCounts
import Reservations.PaperResidual

/-!
# Applying the overriding counts in §13

The occurrence data for the common witness and its partner now suffice.
Their exclusion tests follow from the same family of single-pair shapes.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

/-- The upper mark is represented by a slot at the lower owner and an
earlier witness. In the two-block case, the partner of that witness is
also a member of the lower mark's representation. -/
def Override {j : J} (q : D.SinglePair j) (τ : ℝ) : Prop :=
  ∃ p : D.SinglePair q.k, p.k = q.i ∧ D.ht p.i ≤ D.height (D.mark q.i) ∧
    (τ ≤ 66 ∨ (τ ≤ 132 ∧ ∃ v : D.SinglePair q.i,
      D.value v.k v.c = D.value p.i (!p.b)))

theorem override_loss (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {τ : ℝ} (h : Override q τ) :
    M.loss j ≤ 1/16 - τ/(4*16384*(Signed.T:ℝ)) := by
  obtain ⟨p,he,hf,cases₀⟩ := h
  have low : D.ht p.i < D.ht q.i := he ▸ p.earlier
  have top := D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))
  have hm : D.ht q.i ≤ D.height (D.mark q.k) := by
    rw [← he]
    exact (D.unique_top top (D.height_top g (hh.nz q.k))).le
  have high (ω) : D.BlocksAt (M.tests ω) q.k p.i p.b :=
    ⟨p.earlier.trans p.below,S.lower q.k p ω⟩
  have hT : (0:ℝ) ≤ 4*16384*(Signed.T:ℝ) := by norm_num [Signed.T]
  rcases cases₀ with small|⟨large,v,hv⟩
  · let B : M.BlockData q false := ⟨p.i,p.b,low,hf,hm,high,fun h => by contradiction⟩
    exact (M.block_counts hh g S q B).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right small hT) _)
  · have block (ω) : D.BlocksAt (M.tests ω) q.i p.i (!p.b) :=
      ⟨low,by rw [← hv]; exact S.upper q.i v ω⟩
    let B : M.BlockData q true := ⟨p.i,p.b,low,hf,hm,high,fun _ => block⟩
    exact (M.block_counts hh g S q B).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right large hT) _)

/-- The remaining single-pair cases after the simultaneous blockers. -/
structure Unresolved (Z : D.Family) (N : J → Totals) : Prop where
  collapse : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    ¬LossCase q (N j).τ → ¬Override q (N j).τ →
    M.loss j ≤ 1/16 - (N j).τ/(4*16384*(Signed.T:ℝ))
  saving : ∀ j (q : D.SinglePair j), Z j = .single q →
    ¬M.KnownGain q (extra D N j) → ∀ b,
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

theorem remaining (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (h : M.Unresolved Z N) : M.SingleRemainder Z N := by
  refine ⟨?_,h.saving⟩
  intro j q hz hp h0
  by_cases h₁ : Override q (N j).τ
  · exact M.override_loss hh g S q h₁
  exact h.collapse j q hz hp h0 h₁

end Reservations.Selection.System.SelectiveScan

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System
open scoped Classical
set_option maxHeartbeats 1100000
variable {n : ℕ} {I K E Ω : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx) [Fintype Ω]

theorem signed_of_selective_overrides (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (M : o.system.SelectiveScan Ω) (S : M.Shapes)
    {Z : o.system.Family} {N : _ → Totals} (P : SelectiveScan.Panels Z N)
    (R : M.Unresolved Z N) : A.SignedOK f :=
  A.signed_of_selective_cases o span cut del M S P
    (M.remaining (A.system_distinct o del cut) (A.regular o span cut) S R)

end Reservations.Cover.CycleTree.Physical
