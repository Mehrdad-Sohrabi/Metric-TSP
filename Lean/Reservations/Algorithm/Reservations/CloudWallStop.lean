import Reservations.CloudWallCommon
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The cost of the unmatched schedule suffix is backed either by the landing value or by a single switch. -/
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
local notation "guided" => (fun j b => guide d (M j b))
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


local notation "raw" => cellOf hn C (guided) (Prod.fst r) (Prod.snd r)
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (rt) (rule) z r
local notation "dst" => landing (T:=T) hn C L hc ht enable pick z r
local notation "value" => pricedMass (T:=T) C hc ht (hx:=hx) r z
local notation "mass" => M (Prod.fst r) (Prod.snd r)
local notation "seen" => exposed (T:=T) hn C L hc ht r enable pick
local notation "common" => shared (T:=T) hn C L hc ht r enable pick z

local notation "cut" => switchCut hn C L hc ht (T:=T) (rt) (Prod.fst r) (Prod.snd r)
local notation "unitS" => switchUnit hn C L hc ht (T:=T) (rt) (Prod.fst r) (Prod.snd r)

private theorem paid_switch (live : ¬ Cleared C (rt) r.1) {i : ℕ} (hi : i < size)
    (hitS : switchAt hn C L hc ht (T:=T) (rt) r.1 r.2 i) (active : z < cut i)
    (cap : mass (node (i+1)).val ≤ switchCap hn C L hc ht (T:=T) (rt) r.1 r.2 i) :
    ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) * mass (node (i+1)).val ≤ chg := by
  have nn (j : ℕ) : 0 ≤ unitS j * (if z < cut j then (1:ℝ) else 0) :=
    mul_nonneg (switchUnit_nn hn C L hc ht (T:=T) (rt) r.1 r.2 j)
      (ite_nonneg zero_le_one le_rfl)
  refine le_trans ?_ (single_le_sum (fun j _ => nn j) (mem_range.mpr hi))
  rw [ite_eq_left active,mul_one,switchUnit,ite_eq_left (And.intro live hitS)]
  exact mul_le_mul_of_nonneg_left cap (((C.fullPrescription T).links (edges) hc ht).pos _)

theorem last_cap (live : ¬ Cleared C (rt) r.1) {k : ℕ} (h : common k)
    (off : ¬ init (node k).val) : z < capAt k := by
  apply lt_chainMin
  intro i hi
  refine not_initKeep_lt ?_ (reached_free hn C (W) (rt) r.1 r.2 live i)
  rcases hi.eq_or_lt with rfl|lt
  · exact off
  exact fun g => (h i lt).2 ((retProc_unfold _ _ _).mpr (.inl g))

private theorem differing_end (live : ¬ Cleared C (rt) r.1) (hz : 0 < z)
    {i : ℕ} (hi : i < size) (h : common (i+1)) (diff : node (i+1) ≠ raw (i+1)) :
    value (node (i+1)).val ≤ value (dst) + chg := by
  have upper : value (node (i+1)).val ≤ ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) * mass (node (i+1)).val := by
    unfold pricedMass
    refine mul_le_mul_of_nonneg_right ?_ (shares_nn C (edges) hc ht (rt) r.1 r.2 _)
    split
    · exact le_rfl
    rename_i off
    exact paid_below (T:=T) hn C L hc ht r live
      (hz.trans (last_cap (T:=T) hn C L hc ht r enable pick z live h off))
  have active : z < cut i := by
    apply lt_chainMin
    intro j hj
    refine not_initKeep_lt ?_ (reached_free hn C (W) (rt) r.1 r.2 live j)
    exact fun g => (h j (Nat.lt_succ_of_le hj)).2 ((retProc_unfold _ _ _).mpr (.inl g))
  have hitS : switchAt hn C L hc ht (T:=T) (rt) r.1 r.2 i :=
    ⟨fun j hj => (h j (Nat.lt_succ_of_le hj)).1,diff⟩
  exact upper.trans ((paid_switch (T:=T) hn C L hc ht r z live hi hitS active le_rfl).trans
    (le_add_of_nonneg_left (terminal_nonneg (T:=T) hn C L hc ht r enable pick z)))

theorem common_end (live : ¬ Cleared C (rt) r.1) (hz : 0 < z) :
    ∃ k ≤ size, common k ∧ value (node k).val ≤ value (dst) + chg := by
  let bad : ℕ → Prop := fun i => node i ≠ raw i ∨ K (node i).val
  have single := procKeep_single x (rt) (rule) z
  have existsK := Family.exists_keep_free (w:=W r.1 r.2) single (initN)
  have existsBad : ∃ i, bad i := ⟨Nat.find existsK,.inr (Nat.find_spec existsK)⟩
  let k := Nat.find existsBad
  have bound : k ≤ size := (Nat.find_min' existsBad
    (show bad (Nat.find existsK) from .inr (Nat.find_spec existsK))).trans
      (Family.stopIdx_le (w:=W r.1 r.2) single (initN))
  have h : common k := by
    intro j hj
    have no : ¬ bad j := Nat.find_min existsBad hj
    exact ⟨Classical.byContradiction fun e => no (.inl e),fun g => no (.inr g)⟩
  refine ⟨k,bound,h,?_⟩
  by_cases same : node k = raw k
  · have yes : K (node k).val := (show bad k from Nat.find_spec existsBad).resolve_left
      (not_not.mpr same)
    rw [same] at yes
    rw [landed (T:=T) hn C L hc ht r enable pick z h yes,same]
    exact le_add_of_nonneg_right (switchRow_nn hn C L hc ht (T:=T) (rt) z r.1 r.2)
  generalize k = m at bound h same ⊢
  cases m with
  | zero => exact False.elim (same rfl)
  | succ i => exact differing_end (T:=T) hn C L hc ht r enable pick z live hz bound h same

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.common_end
