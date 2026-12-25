import CloudKeepWall
import CloudKeepNames
import CloudFlexPaper
import Reservations.CloudCyclePolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of all rounds of the retention agenda

A single static description of the original directions and child trees
is used for the entire sweep. The original direction schedule L and the
remaining-child schedule M need not coincide. -/
noncomputable section
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

theorem visible_eq (n : ℕ) (D : Node) (K : Nodes) :
    (fun E => E ∈ readFamily n (visible n D K)) =
      aboveKeep (fun E => E ∈ readFamily n K) (decode n D) := by
  unfold visible
  apply (reader n).above
  intro E
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,within_iff]
  exact Iff.rfl

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec n xs)}
    (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (C : ChildTrees d) (L M : d.Schedules (Near.feasible_gap hx))
    {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
    (r : Fin n) (m : Finset (Fin n) → ℝ)

local notation "𝕗" => portionAt (T:=T) C L (metric_gap hc) hK
local notation "𝕨" => WallAudit.wall (T:=T) hn C L M (metric_gap hc) hK r m

structure Describes (q : Card) {D : Finset (Fin n)} (S : WallSplit C D) : Prop where
  cell : decode n q.1 = D
  children : family n q.2.1.1 = (HeadTripod.remaining M S.R).image S.R.kid
  distinct : (q.2.1.1.map (decode n)).Nodup
  signals : Flex.Static hn C 𝕗 r D q.2.1.2.1
  labels : ∃ f : ℕ → ℕ,
    Flex.Cuts C D (Flex.renumberAll f q.2.1.2).2.1 ∧
    Flex.CutFor C S (Flex.renumberAll f q.2.1.2).2.2
  path : WallAudit.selected C M S
  remains : q.2.2.1 = decide (D ∉ M.removals)
  incoming : (q.2.2.2:ℝ) = m D

local notation "Row" => Describes (T:=T) hn hc hx C L M hK r m

structure Faithful (data : Cards) : Prop where
  valid : ∀ q ∈ data, ∃ D, ∃ S : WallSplit C D, Row q S
  covers : ∀ D, r ∉ D → cutSum (edgeVec n xs) D ≤ 4 →
    ∀ S : WallSplit C D, WallAudit.selected C M S → ∃ q ∈ data, Row q S

local notation "Faith" => Faithful (T:=T) hn hc hx C L M hK r m

variable (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
  (K : Nodes) (hk : readFamily n K ⊆ (ofBands d hn).sets)
local notation "ℙ" => (fun U => U ∈ readFamily n K)
local notation "ℚ₀" => ((((input c,s),xs),r.val),K)

private theorem accepted {i : ℕ} {a b c : Prop} (h : i = 0 ↔ ¬a ∧ ¬b ∧ ¬c) :
    i ≠ 0 ↔ a ∨ b ∨ c := by
  rw [Ne,h]
  tauto

include hl hs hk in
theorem dispatch_exact (q : Card) (S : WallSplit C (decode n q.1)) (good : Row q S)
    (off : r ∉ decode n q.1) (cut : cutSum (edgeVec n xs) (decode n q.1) ≤ 4)
    (kept : decode n q.1 ∈ readFamily n K) :
    let req := request c xs s r K q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs)
      (Flex.tables n K q.1 q.2.1.2).1 (Flex.tables n K q.1 q.2.1.2).2.1
      (Flex.tables n K q.1 q.2.1.2).2.2 q.2.2.1 q.2.2.2 0
    (wallStep req).1.2 ≠ 0 ↔
      WallAudit.fires (T:=T) hn C L M (metric_gap hc) hK r ℙ S q.2.2.1 q.2.2.2 := by
  have cover := SmallCut.coversSides q.1 xs hx off cut
  obtain ⟨f,splits,choice⟩ := good.labels
  let X := Flex.renumberAll f q.2.1.2
  have tab := Flex.tables_spec (T:=T) hn hc hx C L hK r K q.1 hk kept X
    good.signals splits choice
  have big := poles_spec (T:=T) hn hc hx C M hK r K S.R hl q.1 S.hR.symm q.2.1.1
    good.children good.distinct
  have tests := outcomes_spec (T:=T) hn hc hx C L hK r K hl hs hk q.1 q.2.1.1 _
    cover _ tab.1 _ tab.2.1 S _ tab.2.2 q.2.2.1 q.2.2.2 0
  let req := request c xs s r K q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs)
    (Flex.tables n K q.1 q.2.1.2).1 (Flex.tables n K q.1 q.2.1.2).2.1
    (Flex.tables n K q.1 q.2.1.2).2.2 q.2.2.1 q.2.2.2 0
  have h := dispatch_spec hn c hl hx q.1 q.2.1.1 r q.2.2.1 q.2.2.2 0 (outcomes req)
  dsimp only at tests big
  have names : outcomes (request c xs s r K q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs)
      (Flex.tables n K q.1 X).1 (Flex.tables n K q.1 X).2.1
      (Flex.tables n K q.1 X).2.2 q.2.2.1 q.2.2.2 0) = outcomes req :=
    outcomes_renumber n f q.2.1.2 ((((input c,s),xs),r.val),K)
      q.1 q.2.1.1 (SmallCut.smallSides n r.val q.1 xs) (q.2.2.1,q.2.2.2,0)
  rw [names] at tests
  have ok := accepted h.2.2.2.2
  simp only [truth,tests.1,tests.2.1,tests.2.2,big.2,
    WallAudit.poles_eq (T:=T) hn C M (metric_gap hc) hK r ℙ,Rat.cast_zero] at ok
  exact ok

include hl hs hk in
theorem succeeds_iff {q : Card} {D : Finset (Fin n)} {S : WallSplit C D}
    (good : Row q S) (mem : D ∈ (ofBands d hn).sets) (off : r ∉ D) :
    succeeds ℚ₀ q = true ↔ cutSum (edgeVec n xs) D ≤ 4 ∧
      WallAudit.fires (T:=T) hn C L M (metric_gap hc) hK r (aboveKeep ℙ D) S
        (decide (D ∉ M.removals)) (m D) := by
  have eq := good.cell
  subst D
  simp only [succeeds,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_ofNat,border_eq hn c hl hx]
  refine and_congr_right fun cut => ?_
  have eqV := visible_eq n q.1 K
  have here : decode n q.1 ∈ readFamily n (visible n q.1 K) :=
    (congrFun eqV _).symm ▸ aboveKeep_self ℙ (decode n q.1)
  have valid : readFamily n (visible n q.1 K) ⊆ (ofBands d hn).sets := by
    intro E he
    have hh : aboveKeep ℙ (decode n q.1) E := (congrFun eqV E) ▸ he
    rcases hh with rfl|⟨_,h⟩|h
    · exact mem
    · exact hk h
    obtain ⟨v,rfl⟩ := card_eq_one.mp h
    exact (ofBands d hn).single v
  have result := dispatch_exact (T:=T) hn hc hx C L M hK r m hl hs _ valid q S good off cut here
  dsimp only at result
  rw [eqV] at result
  rw [← good.remains,← good.incoming]
  simp only [prepare,normalize_input,Prim.cities_correct]
  exact result

include hl hs hk in
theorem assigned_iff (data : Cards) (faith : Faith data)
    (D : Finset (Fin n)) (mem : D ∈ (ofBands d hn).sets) (off : r ∉ D) :
    (∃ q ∈ data, decode n q.1 = D ∧ succeeds ℚ₀ q = true) ↔ 𝕨 ℙ D := by
  constructor
  · rintro ⟨q,hq,rfl,ans⟩
    obtain ⟨A,S,good⟩ := faith.valid q hq
    have eq := good.cell
    subst A
    obtain ⟨cut,fires⟩ := (succeeds_iff (T:=T) hn hc hx C L M hK r m hl hs K hk good mem off).mp ans
    exact ⟨cut,S,good.path,fires⟩
  rintro ⟨cut,S,path,fires⟩
  obtain ⟨q,hq,good⟩ := faith.covers D off cut S path
  exact ⟨q,hq,good.cell,(succeeds_iff (T:=T) hn hc hx C L M hK r m hl hs K hk good mem off).mpr
    ⟨cut,fires⟩⟩

include hl hs in
theorem evaluates_cards {data : Cards} (faith : Faith data) :
    Evaluates testCards hn d s r 𝕨 data := by
  intro K hk D hd off
  have mem := (pool_iff hn hc hs _).mp
    ((read_iff _ _).mpr (.inr (.inr ⟨D,hd,rfl⟩)))
  rw [← assigned_iff (T:=T) hn hc hx C L M hK r m hl hs K hk data faith _ mem off]
  simp only [testCards,existsHit_iff,matchesCell,normalize_input,Prim.cities_correct,
    Bool.and_eq_true,within_iff]
  exact exists_congr fun q => and_congr_right fun _ =>
    ⟨fun h => ⟨Subset.antisymm h.2.1 h.1,h.2.2⟩,fun h =>
      ⟨h.1.ge,h.1.le,h.2⟩⟩

include hl hs in
theorem run_covers {data : Cards} (faith : Faith data) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ row ∈ run (data,(((input c,s),xs),r.val)),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ D, D ∈ readFamily n row.2 ↔
        D ∈ (ofBands d hn).sets ∧ procKeep (edgeVec n xs) r 𝕨 z D :=
  complete_covers testCards hn hc hs hl hx
    (WallAudit.local_wall (T:=T) hn C L M (metric_gap hc) hK r m)
    (WallAudit.within_wall (T:=T) hn C L M (metric_gap hc) hK r m)
    (evaluates_cards (T:=T) hn hc hx C L M hK r m hl hs faith) hz

end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.run_covers
