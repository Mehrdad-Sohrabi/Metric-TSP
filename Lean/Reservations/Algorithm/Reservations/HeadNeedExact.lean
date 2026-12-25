import Reservations.LocalPricesPrefix
import Reservations.SpecialNeed
import Reservations.HeadExactTable
import Reservations.HeadPole
import Reservations.HeadClear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The actual head liability for the initial retention

This constructs a common table satisfying the `ScheduleNeedOpen` obligation of
`Review.Accounting` for every choice of child trees, at an average within
arbitrary positive epsilon of the exact integral. The converse bound
holds even when one only requests domination at regular rational points.
`ScheduleSigned` at those points, if established, transfers to every table.

The two statements about the average do not address whether the available
spoke savings cover the head and path liabilities at the same time.
-/

noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 800000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

def ScheduleNeedOpen (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (Column.J:ℝ) * (paperPoolAt hc C (provided (ProjectionBound.band c x s hs) hx) ht z).loss
        ((C.fullPrescription K₀).links (provided (ProjectionBound.band c x s hs) hx) hc ht).ledger.m +
      (∑ U ∈ Purchase.Offer.PrimaryFlow.Program.tails
          (paperDiagramAt hc C (provided (ProjectionBound.band c x s hs) hx) ht hn2 z),
        tailUnitPos (paperDiagramAt hc C (provided (ProjectionBound.band c x s hs) hx) ht hn2 z)
          (paperPoolAt hc C (provided (ProjectionBound.band c x s hs) hx) ht z) U *
          Purchase.Offer.PrimaryFlow.Program.volumeCap x (Fin.last n) z U) ≤
      (Column.J:ℝ) * tab.value z

def ScheduleSigned (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (paperDiagramAt hc C (provided (ProjectionBound.band c x s hs) hx) ht hn2 z).ProjAt c

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

/-- The exact pool loss plus restoration, in units of J, for the initial retention. -/
def need (z : ℝ) : ℝ :=
  paperNeedOf 𝕟 C 𝕃 hc ht hn2 ht 𝕣 (initKeep x 𝕣 (Retention.eta z))
    (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _) z

/-- The infimum average over valid tables. -/
def mean : ℝ := ∫ z in (0:ℝ)..1, need hc hx C ht hn2 z

theorem falls : Retention.FallsBetween (keepBreaks x 𝕣) (need hc hx C ht hn2) := by
  intro z w hz hzw hw hf
  have he := needOf_congr (paperNeedOf 𝕟 C 𝕃 hc ht hn2 ht 𝕣)
    (initKeep_const x 𝕣 hzw hf).symm (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _)
      (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _) w
  unfold need
  rw [he]
  exact paperNeedOf_antitone 𝕟 C 𝕃 hc ht hn2 ht 𝕣 _ _ _ hz hzw hw

theorem integrable :
    IntervalIntegrable (need hc hx C ht hn2) MeasureTheory.volume 0 1 := by
  exact (falls hc hx C ht hn2).integrable (fun z hz =>
    paperNeedOf_ge 𝕟 C 𝕃 hc ht hn2 ht 𝕣 (initKeep x 𝕣 (Retention.eta z))
      (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _) hz.1 hz.2)

theorem lower {tab : Retention.Table} (h : ScheduleNeedOpen hc hx C ht hn2 tab) :
    mean hc hx C ht hn2 ≤ tab.average := by
  refine (falls hc hx C ht hn2).lower (integrable hc hx C ht hn2) tab ?_
  intro q hq hq'
  unfold need paperNeedOf
  rw [div_le_iff₀ J_pos',mul_comm (tab.value _)]
  exact h q hq hq'

/-- **Unconditional table production for ScheduleNeedOpen**, uniformly in C. -/
theorem table {ε : ℝ} (hε : 0 < ε) :
    ∃ tab, ScheduleNeedOpen hc hx C ht hn2 tab ∧
      mean hc hx C ht hn2 ≤ tab.average ∧ tab.average ≤ mean hc hx C ht hn2 + ε := by
  obtain ⟨tab,dom,havg⟩ := paperNeed_table 𝕟 C 𝕃 hc ht hn2 ht 𝕣
    (need hc hx C ht hn2) (integrable hc hx C ht hn2) (fun _ _ => le_rfl) hε
  have ok : ScheduleNeedOpen hc hx C ht hn2 tab := fun q hq _ => dom q ⟨hq.1,hq.2.le⟩
  exact ⟨tab,ok,lower hc hx C ht hn2 ok,havg⟩

/-- A finite explicit upper bound, using any family of chain weights. -/
def cellBound (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) : ℝ :=
  clearedTotal C 𝕃 hc ht (T := K₀) 𝕣 +
    (∑ U : (ofBands (𝔇) 𝕟).Node, cellWeight 𝕟 𝕣 U * lossAt 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 U) +
    (∑ U ∈ univ.image (paperTail C (T := K₀)),
      sigmaPos C 𝕃 hc ht 𝕣 (portionAt (T := K₀) C 𝕃 hc ht) U *
        restoreBound (cutSum (splitPoint x 𝕣) U - 2))

theorem mean_le_cells (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) :
    mean hc hx C ht hn2 ≤ cellBound hc hx C ht W := by
  obtain ⟨g,hg,dom,price⟩ := paperNeedBound_cells 𝕟 C 𝕃 hc ht hn2 ht 𝕣 W
  exact (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (integrable hc hx C ht hn2) hg dom).trans price

/-- The diagram test at a fixed retained family, including its signed projection. -/
def supported (K : Finset (Fin (n+1)) → Prop) : Prop :=
  ∀ (ha : K univ) (hb : ∀ v, K {v}),
    (diagramWith 𝕟 𝕣 (fullLabels (𝔇) C (T := K₀))
      (paperHeads_spec 𝕟 (keep := K) (htop := ha) (hsingle := hb) C 𝕃 hc ht ht 𝕣)
      hn2 ht hc).ProjAt c

/-- The finite set of excluded thresholds cannot hide a bad initial diagram.
The retained family at any z below one also occurs at a larger regular rational. -/
theorem signed_real {tab : Retention.Table} (h : ScheduleSigned hc hx C ht hn2 tab)
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (paperDiagramAt hc C 𝕃 ht hn2 z).ProjAt c := by
  obtain ⟨q,hq,hq',hgap⟩ := Retention.right_gap (keepBreaks x 𝕣 ∪ tab.cuts) hz.2
  have out : (q:ℝ) ∉ tab.cuts := fun hq0 =>
    lt_irrefl _ (hgap q (mem_union_right _ hq0) hq)
  have hold : supported hc hx C ht hn2 (initKeep x 𝕣 (Retention.eta q)) :=
    fun _ _ => h q ⟨hz.1.trans_lt hq,hq'⟩ out
  have eq := initKeep_const x 𝕣 hq.le (fun b hb h' =>
    (hgap b (mem_union_left _ hb) h'.1).not_ge h'.2)
  rw [← eq] at hold
  exact @hold (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _)

theorem signed_transfer {tab : Retention.Table} (h : ScheduleSigned hc hx C ht hn2 tab)
    (tab' : Retention.Table) : ScheduleSigned hc hx C ht hn2 tab' :=
  fun _ hz _ => signed_real hc hx C ht hn2 h ⟨hz.1.le,hz.2⟩

/-- The exact initial-retention charge before comparison to the path and spoke offers. -/
def charge (β : ℝ) : ℝ :=
    (gamma:ℝ)*mean hc hx C ht hn2 + ((cQ:ℝ)*(𝕃).candidateFee - (extCost:ℝ)*(𝕃).plainScore) -
    ((mu:ℝ)*gamma*(𝕃).exterior + 2*((cQ:ℝ)+gamma)*chargeTotal hc (𝔇).u (roots c 𝕣) +
      (poleCost:ℝ)*(3/2-β+precision) +
      (Ggap:ℝ)*skippedExcess hc x (𝔇).u +
      bill hc (𝔇).u (𝕃).removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

theorem charge_lower {tab : Retention.Table} (h : ScheduleNeedOpen hc hx C ht hn2 tab) (β : ℝ) :
    charge hc hx C ht hn2 β ≤ headAt hc 𝕃 tab (𝕃).plainScore β := by
  unfold charge headAt
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (lower hc hx C ht hn2 h) HeadPole.gamma_nn) le_rfl) le_rfl

/-- **The head table and row together**, without any assumption on the price.
The transfer is the exact charge plus the chosen table tolerance. -/
theorem rows {ε : ℝ} (hε : 0 < ε) :
    ∃ tab, ScheduleNeedOpen hc hx C ht hn2 tab ∧
      (∀ β, headAt hc 𝕃 tab (𝕃).plainScore β ≤ charge hc hx C ht hn2 β + (gamma:ℝ)*ε) ∧
      HeadRowOpen hc tab 𝕃 (𝕃).plainScore (charge hc hx C ht hn2 (tourOpt c) + (gamma:ℝ)*ε) := by
  obtain ⟨tab,htab,_,hub⟩ := table hc hx C ht hn2 hε
  have h : ∀ β, headAt hc 𝕃 tab (𝕃).plainScore β ≤ charge hc hx C ht hn2 β + (gamma:ℝ)*ε := by
    intro β
    have h1 := mul_le_mul_of_nonneg_left hub HeadPole.gamma_nn
    rw [mul_add] at h1
    unfold charge headAt
    linarith only [h1]
  exact ⟨tab,htab,h,h (tourOpt c)⟩

end Reservations.Review.Initial
