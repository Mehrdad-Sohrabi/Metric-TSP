import CloudKeepCheckedTests
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of all screened rounds -/
noncomputable section
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec n xs)}
    (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (C : ChildTrees d) (L M : d.Schedules (Near.feasible_gap hx))
    {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
    (r : Fin n) (m : Finset (Fin n) → ℝ)

variable (loss : Finset (Fin n) → Prop)
local notation "𝕗" => portionAt (T:=T) C L (metric_gap hc) hK
local notation "𝕨" => WallAudit.Checked.wall (T:=T) hn C L M (metric_gap hc) hK r m loss

local notation "Row" => Describes (T:=T) hn hc hx C L M hK r m

local notation "Faith" => Faithful (T:=T) hn hc hx C L M hK r m

variable (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
  (K : Nodes) (hk : readFamily n K ⊆ (ofBands d hn).sets)
local notation "ℙ" => (fun U => U ∈ readFamily n K)
local notation "ℚ₀" => ((((input c,s),xs),r.val),K)

private theorem accepted {i : ℕ} {a b c : Prop} (h : i = 0 ↔ ¬a ∧ ¬b ∧ ¬c) :
    i ≠ 0 ↔ a ∨ b ∨ c := by
  rw [Ne,h]
  tauto

private theorem implies {a b : Prop} : (¬a ∨ b) ↔ (a → b) := by tauto

include hl hs hk in
theorem dispatch_exact (q : Card) (S : WallSplit C (decode n q.1)) (good : Row q S)
    (off : r ∉ decode n q.1) (cut : cutSum (edgeVec n xs) (decode n q.1) ≤ 4)
    (kept : decode n q.1 ∈ readFamily n K) (mem : decode n q.1 ∈ (ofBands d hn).sets) :
    screen (probeFor c xs s r K q) (probeFor c xs s r [q.1] q) = true ↔
      WallAudit.Checked.fires (T:=T) hn C L M (metric_gap hc) hK r ℙ S q.2.2.1 q.2.2.2 := by
  have tests := probe_for (T:=T) hn hc hx C L M hK r m hl hs K hk q S good off cut kept
  have bare := probe_empty (T:=T) hn hc hx C L M hK r m hl hs q S good off cut mem
  have big := poles_spec (T:=T) hn hc hx C M hK r K S.R hl q.1 S.hR.symm q.2.1.1
    good.children good.distinct
  have gate := (dispatch_spec hn c hl hx q.1 q.2.1.1 r q.2.2.1 q.2.2.2 0
    (false,true,false)).2.2.2.2
  have reply := accepted (dispatch_spec hn c hl hx q.1 q.2.1.1 r q.2.2.1 q.2.2.2 0
    (answers (probeFor c xs s r K q))).2.2.2.2
  dsimp only at tests big
  simp only [truth,Bool.false_eq_true,and_false,and_true,not_false_eq_true,true_and,
    big.2,WallAudit.poles_eq (T:=T) hn C M (metric_gap hc) hK r ℙ,Rat.cast_zero] at gate
  simp only [truth,answers,tests.1,tests.2.1,tests.2.2,big.2,
    WallAudit.poles_eq (T:=T) hn C M (metric_gap hc) hK r ℙ,Rat.cast_zero] at reply
  simp only [screen,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  exact and_congr ((or_congr gate bare).trans implies) reply

include hl hs hk in
theorem succeeds_iff {q : Card} {D : Finset (Fin n)} {S : WallSplit C D}
    (good : Row q S) (mem : D ∈ (ofBands d hn).sets) (off : r ∉ D) :
    succeeds ℚ₀ q = true ↔ cutSum (edgeVec n xs) D ≤ 4 ∧
      WallAudit.Checked.fires (T:=T) hn C L M (metric_gap hc) hK r (aboveKeep ℙ D) S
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
  have result := dispatch_exact (T:=T) hn hc hx C L M hK r m hl hs _ valid q S good off cut here mem
  rw [eqV] at result
  rw [← good.remains,← good.incoming]
  simp only [prepare,normalize_input,Prim.cities_correct]
  change screen (probeFor c xs s r (visible n q.1 K) q) (probeFor c xs s r [q.1] q) = true ↔ _
  exact result

include hl hs hk in
theorem assigned_iff (data : Cards) (faith : Faith data)
    (D : Finset (Fin n)) (mem : D ∈ (ofBands d hn).sets) (off : r ∉ D) :
    loss D ∧ (∃ q ∈ data, decode n q.1 = D ∧ succeeds ℚ₀ q = true) ↔ 𝕨 ℙ D := by
  refine and_congr Iff.rfl ?_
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

variable (X : Nodes) (listed : ∀ U, (∃ E ∈ X, SmallCut.members n E = U) ↔ loss U)

include hl hs listed in
theorem evaluates_cards {data : Cards} (faith : Faith data) :
    Evaluates testCards hn d s r 𝕨 (X,data) := by
  intro K hk D hd off
  have mem := (pool_iff hn hc hs _).mp
    ((read_iff _ _).mpr (.inr (.inr ⟨D,hd,rfl⟩)))
  rw [← assigned_iff (T:=T) hn hc hx C L M hK r m loss hl hs K hk data faith _ mem off]
  simp only [testCards,existsHit_iff,matchesCell,normalize_input,Prim.cities_correct,
    Bool.and_eq_true,within_iff,Flex.listedIn_iff]
  rw [listed, SmallCut.members_decode]
  refine and_congr Iff.rfl ?_
  exact exists_congr fun q => and_congr_right fun _ =>
    ⟨fun h => ⟨Subset.antisymm h.2.1 h.1,h.2.2⟩,fun h =>
      ⟨h.1.ge,h.1.le,h.2⟩⟩

include hl hs listed in
theorem run_covers {data : Cards} (faith : Faith data) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ row ∈ run ((X,data),(((input c,s),xs),r.val)),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ D, D ∈ readFamily n row.2 ↔
        D ∈ (ofBands d hn).sets ∧ procKeep (edgeVec n xs) r 𝕨 z D :=
  complete_covers testCards hn hc hs hl hx
    (WallAudit.Checked.local_wall (T:=T) hn C L M (metric_gap hc) hK r m loss)
    (WallAudit.Checked.within_wall (T:=T) hn C L M (metric_gap hc) hK r m loss)
    (evaluates_cards (T:=T) hn hc hx C L M hK r m loss hl hs X listed faith) hz

end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.run_covers
