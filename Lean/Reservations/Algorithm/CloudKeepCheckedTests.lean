import CloudKeepCorrect
import CloudKeepCheckedWall
import Reservations.CloudCycleEmpty
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading both probes of the screened wall -/
noncomputable section
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9600

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec n xs)}
    (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (C : ChildTrees d) (L M : d.Schedules (Near.feasible_gap hx))
    {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
    (r : Fin n) (m : Finset (Fin n) → ℝ)
variable (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
  (K : Nodes) (hk : readFamily n K ⊆ (ofBands d hn).sets)
local notation "𝕗" => portionAt (T:=T) C L (metric_gap hc) hK
local notation "Row" => Describes (T:=T) hn hc hx C L M hK r m
local notation "ℙ" => (fun U => U ∈ readFamily n K)

private theorem empty_read (A : Finset (Fin n)) (ha : A ∈ readFamily n []) :
    A = univ ∨ A.card = 1 := by
  rcases (read_iff _ _).mp ha with top|⟨u,rfl⟩|⟨_,h,_⟩
  · exact .inl top
  · exact .inr (card_singleton _)
  simp at h

include hl hs in
theorem free_test (R : d.Region) (a b : Fin R.children.card)
    (D : Node) (hd : decode n D = R.P) (F : Weights)
    (hf : DescribesSplit (T:=T) hn hc hx C L hK r K R a b F)
    (Q : Nodes) (hq : CoversSides (edgeVec n xs) (decode n D) r Q) :
    (tested c xs s r [] D F Q).2.1 = true ↔
      WallAudit.Checked.fullStop (T:=T) hn C L (metric_gap hc) hK r ℙ R a b := by
  have ht : ((F.map Prod.snd).sum : ℝ) = flexTotal hn C 𝕗 r ℙ R.P R a b := by
    rw [cast_sum,List.map_map]
    exact hf (fun _ w => w)
  have hm : flexibleMass n F = Witness.amount (T:=T) hn C L (metric_gap hc) hK r ℙ R a b := by
    funext B
    rw [Witness.amount_original,sum_filter]
    exact hf (fun A w => if A ⊆ B then w else 0)
  have valid : readFamily n [] ⊆ (ofBands d hn).sets := by
    intro U hu
    rcases empty_read U hu with rfl|single
    · exact (ofBands d hn).top
    obtain ⟨v,rfl⟩ := card_eq_one.mp single
    exact (ofBands d hn).single v
  have hne : (decode n D).Nonempty := hd.symm ▸ R.upper.nonempty
  have h := (flags_iff hn hc hl hx hs r [] valid D hne F Q hq).2
  rw [ht,hm,hd] at h
  have free := WallAudit.Checked.free_admissible (d:=d) hn r
    (fun U => U ∈ readFamily n []) R.upper.nonempty (fun U hu => .inr (empty_read U hu))
  simp only [free] at h
  exact h

def probeFor (c : Prices n) (xs : List ℚ) (s : ℚ) (r : Fin n) (K : Nodes) (q : Card) :=
  request c xs s r K q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs)
    (Flex.tables n K q.1 q.2.1.2).1 (Flex.tables n K q.1 q.2.1.2).2.1
    (Flex.tables n K q.1 q.2.1.2).2.2 q.2.2.1 q.2.2.2 0

include hl hs hk in
theorem probe_for (q : Card) (S : WallSplit C (decode n q.1)) (good : Row q S)
    (off : r ∉ decode n q.1) (cut : cutSum (edgeVec n xs) (decode n q.1) ≤ 4)
    (kept : decode n q.1 ∈ readFamily n K) :
    let req := probeFor c xs s r K q
    ((outcomes req).1 = true ↔ WallAudit.first (T:=T) hn C L (metric_gap hc) hK r ℙ (decode n q.1)) ∧
    ((outcomes req).2.1 = true ↔ WallAudit.second (T:=T) hn C L (metric_gap hc) hK r ℙ (decode n q.1)) ∧
    ((lastFree req).2.1 = true ↔ WallAudit.Checked.fullStop (T:=T) hn C L (metric_gap hc)
      hK r ℙ S.R S.a S.a') := by
  have cover := SmallCut.coversSides q.1 xs hx off cut
  obtain ⟨f,splits,choice⟩ := good.labels
  let X := Flex.renumberAll f q.2.1.2
  have tab := Flex.tables_spec (T:=T) hn hc hx C L hK r K q.1 hk kept X
    good.signals splits choice
  have tests := outcomes_spec (T:=T) hn hc hx C L hK r K hl hs hk q.1 q.2.1.1 _
    cover _ tab.1 _ tab.2.1 S _ tab.2.2 q.2.2.1 q.2.2.2 0
  have names : outcomes (request c xs s r K q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs)
      (Flex.tables n K q.1 X).1 (Flex.tables n K q.1 X).2.1
      (Flex.tables n K q.1 X).2.2 q.2.2.1 q.2.2.2 0) = outcomes (probeFor c xs s r K q) :=
    outcomes_renumber n f q.2.1.2 ((((input c,s),xs),r.val),K)
      q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs) (q.2.2.1,q.2.2.2,0)
  dsimp only at tests
  rw [names] at tests
  exact ⟨tests.1,tests.2.1,free_test (T:=T) hn hc hx C L hK r hl hs K S.R S.a S.a'
    q.1 S.hR.symm _ tab.2.2 _ cover⟩

include hl hs in
theorem probe_empty (q : Card) (S : WallSplit C (decode n q.1)) (good : Row q S)
    (off : r ∉ decode n q.1) (cut : cutSum (edgeVec n xs) (decode n q.1) ≤ 4)
    (mem : decode n q.1 ∈ (ofBands d hn).sets) :
    (outcomes (probeFor c xs s r [q.1] q)).2.1 = true ↔
      WallAudit.second (T:=T) hn C L (metric_gap hc) hK r
        (aboveKeep (fun _ => False) (decode n q.1)) (decode n q.1) := by
  have trivial (U) (hu : U ∈ readFamily n [q.1]) :
      U = decode n q.1 ∨ U = univ ∨ U.card = 1 := by
    rcases (read_iff _ _).mp hu with top|⟨_,rfl⟩|⟨v,hv,rfl⟩
    · exact .inr (.inl top)
    · exact .inr (.inr (card_singleton _))
    rw [List.mem_singleton.mp hv]
    exact .inl rfl
  have valid : readFamily n [q.1] ⊆ (ofBands d hn).sets := by
    intro U hu
    rcases trivial U hu with rfl|rfl|single
    · exact mem
    · exact (ofBands d hn).top
    obtain ⟨v,rfl⟩ := card_eq_one.mp single
    exact (ofBands d hn).single v
  have here := (read_iff [q.1] (decode n q.1)).mpr (.inr (.inr ⟨q.1,by simp,rfl⟩))
  have tests := probe_for (T:=T) hn hc hx C L M hK r m hl hs _ valid q S good off cut here
  exact tests.2.1.trans (WallAudit.Checked.own_second (T:=T) hn C L (metric_gap hc) hK r
    _ (S.hR ▸ S.R.upper.nonempty) here trivial)

end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.probe_empty
