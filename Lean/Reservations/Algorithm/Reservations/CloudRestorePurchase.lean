import Reservations.WallFamily
import Reservations.CloudRestoreWide
import Reservations.CloudRestoreFit
import Reservations.FinalAssembly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8 purchases at the actual integral price. Each threshold uses a
single list of columns with the same retained family for every test. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick

variable (z : ℝ) (hn2 : 2 ≤ n+1) (discount : Finset (Cities (n+1)) → Option ℝ)
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "F" => Ret d hn (K) (procKeep_top x (root) (rule) z) (procKeep_single x (root) (rule) z)
local notation "spec" => procChainSpec hn C (E) hc ht hT (root) (rule) z
local notation "pool" => procChainPool hn C (E) hc ht hT (root) (rule) z
local notation "cheap" => procChainPool_cheap hn C (E) hc ht hT (root) (rule) z
local notation "B" => PoolWallWith hn C (E) hc ht (root) (pool)
local notation "diag" => headDiag hn C hc hn2 hT (root) (spec)
local notation "tests" => headTests hn C hc hn2 hT (root) (spec)
local notation "sps" => poolSpsWith hn2 hT (spec) (cheap)

local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "needed" => limitedAmount hn C L hc ht hn2 hT (root) (rule) (fees) discount
local notation "pools" => procChainPool hn C (E) hc ht hT (root) (rule)
local notation "atDiag" => fun w : ℝ => headDiag hn C hc hn2 hT (root)
    (procChainSpec hn C (E) hc ht hT (root) (rule) w)

theorem purchase_limited
    (permitted : ∀ U, PrimaryFlow.Permitted (diag) (pool) z U (allowance x (root) discount z U))
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2)
    {tab : Retention.Table} (dom : needed z ≤ tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc ht) tab z := by
  obtain ⟨m,walls,m₂,m₃,walls2,walls3,wall,nn,covered,pay⟩ :=
    family hn C L hc ht hT enable pick z hn2 hz e1 e3
  refine wide_limited hn C L hc ht hn2 hT (root) (spec) (pool) (cheap) hz
    (allowance x (root) discount z) permitted (sps walls)
    (fun k => bigWall x (root) z k.2 (wall k))
    (fun k => bigWall_nonneg x (root) z k.2 (nn k)) (Ws)
    (fun q w => proc_child_cut hn hx (root) (rule) hz.1.le q w)
    walls2 walls3 ?_ ?_
  · intro D hD
    rcases covered D hD with ⟨i,he,pr⟩|h
    · refine .inl ⟨i,he,?_⟩
      have valid := procWalls_eligible (root) (rule) z hD
      rw [bigWall_of_lt x (root) _ valid.2]
      exact pr
    exact .inr h
  · have h := mul_le_mul_of_nonneg_left dom J_pos'.le
    unfold limitedAmount limitedOrdinary at h
    dsimp only at h
    rw [mul_add,mul_div_cancel₀ _ J_pos'.ne'] at h
    rw [add_assoc _ (∑ k ∈ allWallKeys (F).cells (tests), bigWall x (root) z k.2 (wall k) *
      PrimaryFlow.Program.volumeCap x (root) z k.2)]
    exact (add_le_add le_rfl pay).trans h

def limitedMean := ∫ r in (0:ℝ)..1, needed r

theorem buy_limited
    (permitted : ∀ z ∈ Set.Ioo (0:ℝ) 1, ∀ U,
      PrimaryFlow.Permitted ((atDiag) z) ((pools) z) z U (allowance x (root) discount z U))
    (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
        OnFlows ((C.fullPrescription T).links L hc ht) tab z) ∧
      tab.average ≤ limitedMean hn C L hc ht hT enable pick hn2 discount + ε := by
  have pos := bill_nn (T:=T) hn C L hc ht enable pick
  have hg := limited_integrable hn C L hc ht hn2 hT (root) (rule) (fees) discount pos
  obtain ⟨b,lb⟩ := limited_lower hn C L hc ht hn2 hT (root) (rule) (fees) discount pos
  obtain ⟨tab,h,price⟩ := Retention.Table.exists_fit_le (needed) (keepBreaks x (root)) b
    lb (limited_falls hn C L hc ht hn2 hT (root) (rule) (fees) discount)
    (needed) hg (fun _ _ => le_rfl) he
  refine ⟨tab,?_,price⟩
  intro u hu _
  exact purchase_limited hn C L hc ht hT enable pick u hn2 discount (permitted u hu) hu e1 e3
    (h u ⟨hu.1,hu.2.le⟩)

local notation "ruleK" => HeadTripod.Witness.rule (T:=K₀) hn C (E) hc ht (root) enable
  (pairOnCut (T:=K₀) hn C L hc ht) pick

theorem buyOpen_limited
    (permitted : ∀ z ∈ Set.Ioo (0:ℝ) 1, ∀ U,
      PrimaryFlow.Permitted (headDiag hn C hc hn2 ht (root)
        (procChainSpec hn C (E) hc ht ht (root) (ruleK) z))
        (procChainPool hn C (E) hc ht ht (root) (ruleK) z) z U (allowance x (root) discount z U))
    (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table,
      Assembly.BuyOpen hc L ht C tab ∧
      tab.average ≤ limitedMean hn C L hc ht ht enable pick hn2 discount + ε := by
  exact buy_limited hn C L hc ht ht enable pick hn2 discount permitted e1 e3 he

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.purchase_limited
#print axioms Reservations.Laminar.ChainWalls.buy_limited
#print axioms Reservations.Laminar.ChainWalls.buyOpen_limited

