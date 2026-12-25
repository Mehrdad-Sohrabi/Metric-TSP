import Reservations.WallPrice
import Reservations.WallTwo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The local payment at a special wall for the actual retention.
Rule (i) has priority. The test-dependent rule (ii) uses no excess
charges. Rule (iii) pays the flexible excess on the chosen split. -/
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

variable (K : Piece (n+1) → Prop) (D : Piece (n+1))
local notation "A" => aboveKeep K D
local notation "one" => enable (A) D ∧ RuleI hn C (por) (root) (A) D

def selected (s : WallSplit C D) : Prop :=
  (enable (A) D ∧ cutSum (splitPoint x (root)) (Family.lift D) - 1 <
    flexTotal hn C (por) (root) (A) D s.R s.a s.a') ∨
  (¬ (one) ∧ ¬ (other) (A) D ∧ pick (A) s.R s.a s.a' ∧
    HeadTripod.Witness.stop (T:=T) hn C (E) hc ht (root) (A) s.R s.a s.a')

local notation "chooseAt" => selected (T:=T) hn C L hc ht enable pick K D

abbrev fixed : Prop := ∃ s, chooseAt s

def premium (s : WallSplit C D) : ℝ :=
  ∑ r ∈ flexDirs hn C (por) (root) (A) D s.R s.a s.a',
    HeadTripod.lands (T:=T) C (E) hc ht (root) r D *
      (((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ r.1) - arrival hc d.u D)

def unitFee : ℝ :=
  max 0 (arrival hc d.u D * Grid.excess x D +
    if h : fixed (T:=T) hn C L hc ht enable pick K D
    then premium (T:=T) (hx:=hx) hn C hc ht K D h.choose else 0)

local notation "fee" => unitFee (T:=T) hn C L hc ht enable pick K

def bill (Ws : Finset (Piece (n+1))) : ℝ := ∑ U ∈ Ws, fee U

theorem bill_nn (Ws : Finset (Piece (n+1))) :
    0 ≤ bill (T:=T) hn C L hc ht enable pick K Ws :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem selected_pass (hr : (root) ∉ D) (s : WallSplit C D) (ok : chooseAt s) :
    HeadTripod.Witness.stop (T:=T) hn C (E) hc ht (root)
      (aboveKeep K s.R.P) s.R s.a s.a' := by
  rcases ok with h|h
  · apply HeadTripod.Witness.stop_of_big (T:=T) hn C (E) hc ht (root) K s.R s.a s.a'
      (by rwa [s.hR])
    rw [s.hR]
    exact h.2
  rw [s.hR]
  exact h.2.2.2

theorem selected_bound (hr : (root) ∉ D)
    (e1 : ∀ K (P : d.Region), enable K P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K (P : d.Region) i j, pick K P i j → Grid.excess x P.P ≤ 2)
    (s : WallSplit C D) (ok : chooseAt s) :
    cutSum (splitPoint x (root)) (Family.lift D) ≤ 4 := by
  have hi : Grid.excess x D ≤ 2 := by
    rcases ok with h|h
    · have he := e1 (A) s.R (by rw [s.hR]; exact h.1)
      rw [s.hR] at he
      exact he
    have he := e3 (A) s.R s.a s.a' h.2.2.1
    rw [s.hR] at he
    exact he
  rw [Grid.excess,if_neg (show D ≠ univ from fun eq => hr (eq ▸ mem_univ _))] at hi
  rw [cutSum_splitPoint_lift (root) D hr]
  linarith

theorem common_of_rule (held : rule K D)
    (off : ¬ fixed (T:=T) hn C L hc ht enable pick K D) :
    (other) (A) D := by
  have first : ¬ (one) := by
    rintro ⟨en,s,h⟩
    exact off ⟨s,.inl ⟨en,h⟩⟩
  by_contra no
  rcases held with en|ok|⟨s,hs⟩
  · exact first en
  · exact no ok.2
  exact off ⟨s,.inr ⟨first,no,hs⟩⟩

theorem common_fee (hr : (root) ∉ D)
    (off : ¬ fixed (T:=T) hn C L hc ht enable pick K D) :
    (2 * (Column.J:ℝ) * arrival hc d.u D) * ((cutSum x D - 2) / 2) ≤
      (Column.J:ℝ) * fee D := by
  unfold unitFee
  rw [dif_neg off,add_zero,Grid.excess,
    if_neg (show D ≠ univ from fun eq => hr (eq ▸ mem_univ _))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) J_nonneg)
  exact le_of_eq (by ring)

theorem fixed_fee (hr : (root) ∉ D)
    (on : fixed (T:=T) hn C L hc ht enable pick K D) :
    (Column.J:ℝ) * (arrival hc d.u D * (cutSum x D - 2) +
      premium (T:=T) (hx:=hx) hn C hc ht K D on.choose) ≤ (Column.J:ℝ) * fee D := by
  unfold unitFee
  rw [dif_pos on,Grid.excess,if_neg (show D ≠ univ from fun eq => hr (eq ▸ mem_univ _))]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) J_nonneg

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.bill_nn
#print axioms Reservations.Laminar.ChainWalls.selected_pass
