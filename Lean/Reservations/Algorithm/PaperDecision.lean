import PaperWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Semantics of the two split flags

The original-city side list must cover the small cuts returned by the
minimum-cut stage. Extra candidates are permitted. Flexible directions
are supplied as a table preserving the opposite cells and the live mass.
-/
noncomputable section
namespace Reservations.Paper
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod
set_option maxHeartbeats 2400000

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}

def tested (c : Prices n) (xs : List ℚ) (s : ℚ) (r : Fin n) (K : Nodes)
    (D : Node) (F : Weights) (Q : Nodes) :=
  splitReply ((((((input c,s),xs),r.val),K),D,F),Q)

def CoversSides (x : Vec n) (A : Finset (Fin n)) (r : Fin n) (Q : Nodes) : Prop :=
  ∀ I, Admissible.Side x A r I → ∃ u ∈ Q, decode n u = I

theorem empty_iff (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) (K : Nodes)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (hd : (decode n D).Nonempty)
    (F : Weights) (Q : Nodes) (hq : CoversSides (edgeVec n xs) (decode n D) r Q) :
    (tested c xs s r K D F Q).2.2.isEmpty = true ↔
      ¬ ∃ I, Witness.admissible (d := d) hn r (· ∈ readFamily n K) (decode n D) I ∧
        Witness.shortfall (x := edgeVec n xs) (decode n D) (flexibleMass n F) I := by
  simp only [tested,splitReply,List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · rintro h ⟨I,hi,hm⟩
    obtain ⟨u,hu,rfl⟩ := hq I hi.1
    exact h u hu ((witness_iff hn hc hl hx hs r K hk D u hd F).mpr ⟨hi,hm⟩)
  · intro h u _ hu
    exact h ⟨_,(witness_iff hn hc hl hx hs r K hk D u hd F).mp hu⟩

theorem flags_iff (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) (K : Nodes)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (hd : (decode n D).Nonempty)
    (F : Weights) (Q : Nodes) (hq : CoversSides (edgeVec n xs) (decode n D) r Q) :
    let y := tested c xs s r K D F Q
    let total : ℝ := (F.map Prod.snd).sum
    let e := cutSum (edgeVec n xs) (decode n D) - 2
    (y.1 = true ↔ 1 + e < total) ∧
    (y.2.1 = true ↔ e ≤ total ∧
      ¬ ∃ I, Witness.admissible (d := d) hn r (· ∈ readFamily n K) (decode n D) I ∧
        Witness.shortfall (x := edgeVec n xs) (decode n D) (flexibleMass n F) I) := by
  dsimp only
  rw [← empty_iff hn hc hl hx hs r K hk D hd F Q hq]
  simp only [tested,splitReply,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,and_congr ?_ Iff.rfl⟩
  · rw [← Rat.cast_lt (K := ℝ),Rat.cast_add,Rat.cast_one,Rat.cast_sub,Rat.cast_ofNat,border_eq hn c hl hx]
  rw [← Rat.cast_le (K := ℝ),Rat.cast_sub,Rat.cast_ofNat,border_eq hn c hl hx]

open RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
variable (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
  (C : ChildTrees d) (L : d.Schedules (Near.feasible_gap hx))
  {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
  (r : Fin n) (K : Nodes) (R : d.Region) (a b : Fin R.children.card)

local notation "𝕗" => portionAt (T := T) C L (metric_gap hc) hK
local notation "ℙ" => (fun U => U ∈ readFamily n K)
local notation "𝕀" => flexDirs hn C 𝕗 r ℙ R.P R a b
local notation "𝕄" => lands (T := T) C L (metric_gap hc) hK r

/-- The table may use any order. Each row records an opposite original
cell and the current incoming mass for the split under consideration. -/
def DescribesSplit (F : Weights) : Prop :=
  ∀ f : Finset (Fin n) → ℝ → ℝ,
    (F.map fun j => f (decode n j.1) j.2).sum =
      ∑ i ∈ 𝕀, f (sideOf (paidAdj C i.1) (!i.2)) (𝕄 i R.P)

theorem split_spec (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (hd : decode n D = R.P)
    (F : Weights) (hf : DescribesSplit (T := T) hn hc hx C L hK r K R a b F)
    (Q : Nodes) (hq : CoversSides (edgeVec n xs) R.P r Q) :
    let y := tested c xs s r K D F Q
    (y.1 = true ↔ 1 + (cutSum (edgeVec n xs) R.P - 2) < flexTotal hn C 𝕗 r ℙ R.P R a b) ∧
    (y.2.1 = true ↔ Witness.stop (T := T) hn C L (metric_gap hc) hK r ℙ R a b) := by
  have ht : ((F.map Prod.snd).sum : ℝ) = flexTotal hn C 𝕗 r ℙ R.P R a b := by
    rw [cast_sum,List.map_map]
    exact hf (fun _ w => w)
  have hm : flexibleMass n F = Witness.amount (T := T) hn C L (metric_gap hc) hK r ℙ R a b := by
    funext B
    rw [Witness.amount_original,sum_filter]
    exact hf (fun A w => if A ⊆ B then w else 0)
  have hne : (decode n D).Nonempty := hd.symm ▸ R.upper.nonempty
  have h := flags_iff hn hc hl hx hs r K hk D hne F Q (hd.symm ▸ hq)
  dsimp only at h
  rw [ht,hm,hd] at h
  exact h

end Reservations.Paper
#print axioms Reservations.Paper.split_spec
