import Reservations.CloudWallIntegral
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Allocate each step at most once. The allocation covers every retained-row loss for which the direction is never exposed at that region. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls.Pruned
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (r : HeadTripod.Rows C)
local notation "rt" => Fin.last n
local notation "edges" => everyEdge d hx
local notation "M" => shares C (edges) hc ht (T:=T) (rt)
local notation "W" => siteWeights C L hc ht (T:=T) (rt)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "node" => cellOf hn C (W) (Prod.fst r) (Prod.snd r)
local notation "capAt" => cutoffOf hn C (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "lostAt" => stepLoss hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "sp" => arrival hc d.u
local notation "localP" => birth hc d.u
local notation "initN" => sideNode hn (adjOf C (Prod.fst r)) (Prod.snd r)
local notation "size" => Finset.card (destination C r)
local notation "sched" => ofBands d hn

variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (edges) hc ht (rt) enable (other) pick
local notation "K" => procKeep x (rt) (rule) z
local notation "Ws" => procWalls x (rt) (rule) z
local notation "init" => initKeep x (rt) (Retention.eta z)
local notation "X" => siteHead (T:=T) hn C L hc ht enable pick z r
local notation "refP" => referencePremium (T:=T) hn C L hc ht enable pick z r
local notation "rawP" => terminalPremium (T:=T) hn C L hc ht enable pick z r
local notation "steps" => chainCharge (T:=T) hn C L hc ht r (binary z)
local notation "chg" => switchRow hn C L hc ht (T:=T) (rt) z (Prod.fst r) (Prod.snd r)


local notation "raw" => cellOf hn C (M) (Prod.fst r) (Prod.snd r)
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (rt) (rule) z r
local notation "dst" => landing (T:=T) hn C L hc ht enable pick z r
local notation "value" => pricedMass (T:=T) C hc ht (hx:=hx) r z
local notation "mass" => M (Prod.fst r) (Prod.snd r)
local notation "seen" => exposed (T:=T) hn C L hc ht r enable pick
local notation "common" => shared (T:=T) hn C L hc ht r enable pick z

variable (P : d.Region)
local notation "part" => bankUnit (T:=T) hn C L hc ht r enable pick
local notation "bank" => bankRow (T:=T) hn C L hc ht r enable pick
local notation "region" => regionNode hn

def deposit :=
  if Cleared C (rt) r.1 then 0 else
    ∑ i ∈ range size, if node i = region P then part i else 0

local notation "paid" => deposit (T:=T) hn C L hc ht r enable pick

def purse := ∑ q : HeadTripod.Rows C, deposit (T:=T) hn C L hc ht q enable pick P

local notation "pool" => purse (T:=T) hn C L hc ht enable pick

theorem deposit_nn : 0 ≤ paid P := by
  unfold deposit
  split
  · exact le_rfl
  rename_i live
  exact sum_nonneg fun i _ =>
    ite_nonneg (bankUnit_nn (T:=T) hn C L hc ht r enable pick live i) le_rfl

theorem purse_nn : 0 ≤ pool P :=
  sum_nonneg fun q _ => deposit_nn (T:=T) hn C L hc ht q enable pick P

private theorem deposit_sum : (∑ Q, paid Q) ≤ bank := by
  unfold deposit bankRow
  by_cases clear : Cleared C (rt) r.1
  · simp only [ite_eq_left clear,sum_const_zero,le_refl]
  simp only [ite_eq_right clear]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases found : ∃ Q : d.Region, node i = region Q
  · obtain ⟨Q,hQ⟩ := found
    rw [sum_eq_single Q,ite_eq_left hQ]
    · intro R _ neq
      exact ite_eq_right (fun eq => neq (Bands.Region.P_injective
        (congrArg Subtype.val (eq.symm.trans hQ))))
    exact fun no => False.elim (no (mem_univ _))
  have zero : ∀ Q : d.Region, node i ≠ region Q := fun Q eq => found ⟨Q,eq⟩
  simp only [ite_eq_right (zero _),sum_const_zero]
  exact bankUnit_nn (T:=T) hn C L hc ht r enable pick clear i

theorem purse_sum :
    (∑ Q, pool Q) ≤ reserveAll (T:=T) hn C L hc ht enable pick := by
  unfold purse reserveAll
  rw [sum_comm]
  exact sum_le_sum fun q _ => deposit_sum (T:=T) hn C L hc ht q enable pick

variable (en : Piece (n+1) → Prop)
local notation "D" => actual hn C L hc ht (T:=T) en P
local notation "J" => site_rowShare hn C L hc ht (T:=T) (rt) P
local notation "κ" => site_rowTake hn C L hc ht (T:=T) (rt) P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "liveRows" => HeadTripod.remaining L P

theorem deposit_eq (off : ¬ seen P.P) :
    sp P.P * (J r P.P - κ r) = paid P := by
  unfold site_rowShare site_rowTake site_visitRow deposit destination
  by_cases clear : Cleared C (rt) r.1
  · simp [clear]
  simp only [ite_eq_right clear]
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : node i = region P
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,← sub_mul,bankUnit]
    have eq : (node i).val = P.P := congrArg Subtype.val hi
    rw [eq,ite_eq_right off]
    unfold HeadT1.lost stepLoss
    rw [eq]
    rfl
  rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,sub_zero,mul_zero]

theorem deposit_covers (hr : (rt) ∉ P.P) (off : ¬ seen P.P) :
    sp P.P * (F * ((∑ v ∈ (D).rem, (D).share r v) - (D).kept r)) ≤ paid P := by
  have sharesEq : (∑ v ∈ (D).rem, (D).share r v) =
      (∑ v ∈ liveRows, J r (P.kid v) / F) := by
    unfold actual
    split <;> rfl
  have take : (D).kept r = κ r / F := by
    unfold actual
    split <;> rfl
  rw [sharesEq,take,← sum_div,rem_sum L P (J r),← sub_div]
  by_cases hf : F = 0
  · rw [hf,zero_mul,mul_zero]
    exact deposit_nn (T:=T) hn C L hc ht r enable pick P
  rw [mul_div_cancel₀ _ hf,← deposit_eq (T:=T) hn C L hc ht r enable pick P off]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (share_whole hn C L hc ht (T:=T) (rt) P r) le_rfl) (base_nn hc (rt) P hr)

theorem purse_covers (hr : (rt) ∉ P.P) (A : Finset (HeadTripod.Rows C))
    (off : ∀ q ∈ A, ¬ exposed (T:=T) hn C L hc ht q enable pick P.P) :
    sp P.P * (F * ∑ q ∈ A, ((∑ v ∈ (D).rem, (D).share q v) - (D).kept q)) ≤ pool P := by
  unfold purse
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun q _ _ => deposit_nn (T:=T) hn C L hc ht q enable pick P))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun q hq => deposit_covers (T:=T) hn C L hc ht q enable pick P en hr (off q hq)

theorem purse_held (hr : (rt) ∉ P.P)
    (held : ∀ t ∈ Set.Ioo (0:ℝ) 1, procKeep x (rt) (rule) t P.P) :
    sp P.P * (F * (D).loss) ≤ pool P := by
  refine purse_covers (T:=T) hn C L hc ht enable pick P en hr (D).live ?_
  rintro _ _ ⟨t,ht',off,_⟩
  exact off (held t ht')

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.purse_sum
#print axioms Reservations.Laminar.ChainWalls.Pruned.purse_covers
#print axioms Reservations.Laminar.ChainWalls.Pruned.purse_held
