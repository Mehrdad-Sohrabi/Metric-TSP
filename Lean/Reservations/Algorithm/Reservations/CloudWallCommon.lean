import Reservations.WallChainIntegral
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compare the schedule chain with the chain used by the wall tests.
Stop the comparison at their *first* different child. The switch pays
for that whole schedule child, so later steps can be refunded. -/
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

/-- The same retention policy is used for all cells and all rows. -/
def exposed (U : Piece (n+1)) : Prop :=
  ∃ t ∈ Set.Ioo (0:ℝ) 1, ¬ procKeep x (rt) (rule) t U ∧
    ((sched).chain (aboveKeep (procKeep x (rt) (rule) t) U) (guide d (mass)) (initN)).val = U

local notation "seen" => exposed (T:=T) hn C L hc ht r enable pick

private theorem reaches {N : ℕ} {A : Family N} (p : A.Node)
    {K₀ : Piece N → Prop} (single : ∀ v, K₀ {v}) (f : Piece N → ℝ)
    (i : ℕ) (prior : ∀ j ≤ i, ¬ K₀ (A.freeSeq f p j).val) :
    A.chain (aboveKeep K₀ (A.freeSeq f p i).val) f p = A.freeSeq f p i := by
  let U := (A.freeSeq f p i).val
  let K' := aboveKeep K₀ U
  have h (j : ℕ) (hj : j < i) : ¬ K' (A.freeSeq f p j).val := by
    have child := Family.children_nonempty_of (L:=A) single (prior j hj.le)
    have lt : A.freeSeq f p i < A.freeSeq f p j := by
      apply lt_of_le_of_lt (Family.freeSeq_mono p (Nat.succ_le_of_lt hj))
      rw [Family.freeSeq_succ]
      exact (A.mem_children.mp (Family.freeNext_child child)).1
    exact fun hold => prior j hj.le ((aboveKeep_above (A.ne _ (A.freeSeq f p i).2)
      (A.lt_iff.mp lt)).mp hold)
  have eq := Family.chainSeq_eq_free (keep:=K') (w:=f) p i h
  have kept : K' (A.chainSeq K' f p i).val := by rw [eq]; exact aboveKeep_self _ _
  exact (Family.chain_eq_of_keep (aboveKeep_single _ U) kept).trans eq

theorem terminal_net : value (dst) + rawP = ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) * hit := by
  have held : K (dst) := Family.chain_keep (w:=guide d (mass)) (procKeep_single x (rt) (rule) z) (initN)
  have eq : hit = mass (dst) := rfl
  rw [pricedMass,terminalPremium,eq]
  by_cases kept : init (dst)
  · have no : dst ∉ Ws := fun h => (mem_specialCells.mp h).2 kept
    rw [ite_eq_left kept,ite_eq_right no,add_zero]
  rw [ite_eq_right kept,ite_eq_left (show dst ∈ Ws from mem_specialCells.mpr ⟨held,kept⟩)]
  ring

theorem terminal_nonneg : 0 ≤ value (dst) := by
  unfold pricedMass
  refine mul_nonneg ?_ (shares_nn C (edges) hc ht (rt) r.1 r.2 _)
  split
  · exact ((C.fullPrescription T).links (edges) hc ht).pos _
  rename_i off
  have proper : dst ≠ univ := fun h => off (.inl h)
  have mem : dst ∈ (sched).sets :=
    ((sched).chain (K) (guide d (mass)) (initN)).property
  obtain ⟨_,hj⟩ := ((mem_ofBands d hn).mp mem).resolve_right
    (fun h => off (h.imp_right Or.inl))
  exact (prices_nn hc (shift_ok d) ((shifted_cell hc d proper).mp hj).1).1

/-- Until the first difference or first stop, both chains use the same
discarded cell. No such cell can refund this direction. -/
def shared (k : ℕ) : Prop := ∀ i < k, node i = raw i ∧ ¬ K (node i).val

local notation "common" => shared (T:=T) hn C L hc ht r enable pick z

theorem shared_exposed (hz : z ∈ Set.Ioo (0:ℝ) 1) {k : ℕ}
    (h : common k) {i : ℕ} (hi : i < k) : seen (node i).val := by
  refine ⟨z,hz,(h i hi).2,?_⟩
  rw [(h i hi).1]
  have off (j) (hj : j ≤ i) : ¬ K (raw j).val := by
    rw [← (h j (hj.trans_lt hi)).1]
    exact (h j (hj.trans_lt hi)).2
  exact congrArg Subtype.val (reaches (initN) (procKeep_single x (rt) (rule) z) (guide d (mass)) i off)

theorem landed {k : ℕ} (h : common k) (held : K (raw k).val) : dst = (raw k).val := by
  have prior (i) (hi : i < k) : ¬ K (raw i).val := by
    rw [← (h i hi).1]
    exact (h i hi).2
  have eq := Family.chainSeq_eq_free (keep:=K) (w:=guide d (mass)) (initN) k prior
  have atK : K ((sched).chainSeq (K) (guide d (mass)) (initN) k).val := by rw [eq]; exact held
  exact congrArg Subtype.val
    ((Family.chain_eq_of_keep (procKeep_single x (rt) (rule) z) atK).trans eq)

end Reservations.Laminar.ChainWalls.Pruned
