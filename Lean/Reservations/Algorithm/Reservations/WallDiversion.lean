import Reservations.WallSwitch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A positive discrepancy can occur only on a common discarded
prefix that reaches a removed maximizer. The process must discard
the actual next child as well. The discrepancy is at most both
the site continuation and the loss at that step. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (root : Fin n) (rule : RetRule n) (z : ℝ)
local notation "E" => everyEdge d hx
local notation "K" => procKeep x root rule z
local notation "pool" => procChainPool hn C (E) hc ht hT root rule z
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "guided" => (fun j b => guide d (M j b))
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "idx" => Fin (Fintype.card C.Edge)


private theorem follows {N : Family n} {K' : Piece n → Prop} {w : Piece n → ℝ}
    {p : N.Node} {k : ℕ} (never : ∀ i ≤ k, ¬ K' (N.chainSeq K' w p i).val) :
    ∀ i ≤ k+1, N.chainSeq K' w p i = N.freeSeq w p i := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    rw [Family.chainSeq_succ,Family.freeSeq_succ,
      Family.chainNext_eq_free (never i (by omega)),ih (by omega)]

private theorem change_point {N : Family n} {K₅ : Piece n → Prop}
    (single : ∀ v, K₅ {v}) (p : N.Node) (m f : Piece n → ℝ)
    (ne : N.chain K₅ f p ≠ N.chain K₅ m p) :
    ∃ k < p.val.card,
      (∀ i ≤ k, N.chainSeq K₅ f p i = N.chainSeq K₅ m p i ∧ ¬ K₅ (N.chainSeq K₅ f p i).val) ∧
      N.chainSeq K₅ f p (k+1) ≠ N.chainSeq K₅ m p (k+1) := by
  let bad := fun i => N.chainSeq K₅ f p i ≠ N.chainSeq K₅ m p i
  have ex : ∃ i, bad i := ⟨p.val.card,ne⟩
  have last : Nat.find ex ≤ p.val.card := Nat.find_min' ex ne
  have first : bad (Nat.find ex) := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := fun eq => (eq ▸ first : bad 0) rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [hk] at first last
  have prior (i) (hi : i ≤ k) :
      N.chainSeq K₅ f p i = N.chainSeq K₅ m p i ∧ ¬ K₅ (N.chainSeq K₅ f p i).val := by
    have eq : N.chainSeq K₅ f p i = N.chainSeq K₅ m p i :=
      not_not.mp (Nat.find_min ex (by omega : i < Nat.find ex))
    refine ⟨eq,fun kept => ne ?_⟩
    have other : K₅ (N.chainSeq K₅ m p i).val := by rwa [← eq]
    exact (Family.chain_eq_of_keep single kept).trans
      (eq.trans (Family.chain_eq_of_keep single other).symm)
  exact ⟨k,last,prior,first⟩

variable (j : Fin (Fintype.card C.Edge)) (b : Bool)
local notation "F" => ofBands d hn
local notation "p" => sideNode hn (adjOf C j) b
local notation "raw" => cellOf hn C (guided) j b
local notation "site" => cellOf hn C (W) j b
local notation "delta" => diversion hn C L hc ht (T:=T) root rule z j b
local notation "step" => stepLoss hn C (E) hc ht (T:=T) (W) root j b
local notation "size" => (Finset.card (sideOf (adjOf C j) b))

def switchAt (k : ℕ) : Prop :=
  (∀ i ≤ k, site i = raw i) ∧ site (k+1) ≠ raw (k+1)

def switchCap (k : ℕ) := M j b (site (k+1)).val
def switchCut (k : ℕ) := cutoffOf hn C (W) root j b k

theorem change_bound
    (pos : 0 < M j b (starW hn (keep:=K) (adjOf C j) (W j b) b).val)
    (different : starW hn (keep:=K) (adjOf C j) (W j b) b ≠
      starW hn (keep:=K) (adjOf C j) (guide d (M j b)) b) :
    ¬ Cleared C root j ∧ ∃ k < size,
      switchAt hn C L hc ht (T:=T) root j b k ∧
      z < switchCut hn C L hc ht (T:=T) root j b k ∧
      M j b (starW hn (keep:=K) (adjOf C j) (W j b) b).val ≤
        switchCap hn C L hc ht (T:=T) root j b k := by
  let Y := (F).chainSeq (K) (W j b) (p)
  let X := (F).chainSeq (K) (guide d (M j b)) (p)
  let g := fun U : (F).Node => M j b U.val
  have off : ¬ Cleared C root j := by
    intro clear
    have zero : ∀ U, M j b U = 0 := by
      intro U
      unfold shares massIn clearedPor clearAt
      simp [show root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V from clear]
    rw [zero] at pos
    exact lt_irrefl _ pos
  have away : root ∉ sideOf (adjOf C j) b := by
    intro hit
    apply off
    cases b
    · exact .inl hit
    exact .inr hit
  have single := procKeep_single x root rule z
  obtain ⟨k,hk,prior,switched⟩ :=
    change_point single (p) (guide d (M j b)) (W j b) different
  change k < size at hk
  have mon : Monotone g := fun A B h => massIn_mono (adjOf C j)
    (clearedPor_nn C (E) hc ht (T:=T) root j) root b ((F).le_iff.mp h)
  have siteEnd : g (Y size) ≤ g (Y (k+1)) := mon (before_end single (p) (W j b) _ hk)
  have noY : ∀ i ≤ k, ¬ K (Y i).val := fun i hi => (prior i hi).2
  have noX : ∀ i ≤ k, ¬ K (X i).val := by
    intro i hi
    rw [show X i = Y i from (prior i hi).1.symm]
    exact noY i hi
  have ys : ∀ i ≤ k+1, Y i = site i := follows noY
  have xs : ∀ i ≤ k+1, X i = raw i := follows noX
  refine ⟨off,k,hk,⟨fun i hi => ?_,?_⟩,?_,?_⟩
  · rw [← ys i (by omega),← xs i (by omega)]
    exact (prior i hi).1
  · rw [← ys (k+1) le_rfl,← xs (k+1) le_rfl]
    exact switched
  · apply lt_chainMin
    intro i hi
    refine not_initKeep_lt ?_ (fun h => away (((F).le_iff.mp
      (Family.freeSeq_le (w:=W j b) (p) i)) h))
    rw [← ys i (by omega)]
    exact fun g => noY i hi ((retProc_unfold _ _ _).mpr (.inl g))
  change g (Y size) ≤ g (site (k+1))
  rw [← ys (k+1) le_rfl]
  exact siteEnd

theorem switch_cap (pos : 0 < delta) :
    ¬ Cleared C root j ∧ ∃ k < size,
      switchAt hn C L hc ht (T:=T) root j b k ∧
      z < switchCut hn C L hc ht (T:=T) root j b k ∧
      delta ≤ switchCap hn C L hc ht (T:=T) root j b k := by
  let Y := starW hn (keep:=K) (adjOf C j) (W j b) b
  let X := starW hn (keep:=K) (adjOf C j) (guide d (M j b)) b
  have gt : M j b X.val < M j b Y.val :=
    sub_pos.mp ((lt_max_iff.mp pos).resolve_left (lt_irrefl _))
  have nn := shares_nn C (E) hc ht (T:=T) root j b X.val
  obtain ⟨off,k,hk,sw,cut,cap⟩ := change_bound hn C L hc ht (T:=T) root rule z j b
    (nn.trans_lt gt) (fun h => gt.ne' (congrArg (fun u => M j b u.val) h))
  refine ⟨off,k,hk,sw,cut,?_⟩
  exact le_trans (max_le (nn.trans gt.le) (sub_le_self _ nn)) cap

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.switch_cap
