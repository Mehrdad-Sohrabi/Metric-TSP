import Reservations.WallEntryFixed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 8300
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

variable (z : ℝ) (hn2 : 2 ≤ n+1)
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
local notation "paid" => fixed (T:=T) hn C L hc ht enable pick (K)
local notation "fee" => unitFee (T:=T) hn C L hc ht enable pick (K)
local notation "allowed" => (fun U => (Column.J:ℝ) * fee U)


variable {D : Piece (n+1)}
local notation "goal" => supplied hn C L hc ht hT enable pick z hn2

private theorem image_list {ι β : Type} [Fintype ι] (f : ι → β) :
    ∃ s : Finset β, ∀ (m : ℕ) (walls : Fin m → β), lists s walls →
      ∀ j, ∃ i, walls i = f j := by
  exact ⟨univ.image f,fun _ _ sub j => sub (f j) (mem_image_of_mem f (mem_univ j))⟩

theorem common_entry (hr : (root) ∉ D) (kept : K D) (held : rule (K) D) (off : ¬ paid D) :
    ∃ w : Finset B, ∀ (m : ℕ) (walls : Fin m → B), lists w walls → goal D m walls := by
  obtain ⟨P,eq,_,pass⟩ := common_of_rule (T:=T) hn C L hc ht enable pick (K) D held off
  have hp : (root) ∉ P.P := by rwa [eq]
  obtain ⟨u,w,hw⟩ := as_child (T:=T) hn C L hc ht enable pick z P hp (by rwa [eq])
  rw [← eq] at pass
  let good := suitable (hx:=hx) hn C hc ht hT (rule) z w hn2
  let I := {X : ↥(tests u) // good X}
  have one (i : I) := for_test hn C hc ht hT (rule) z w P hw hp pass hn2 i.val i.property
  let f : I → B := fun i => (one i).choose
  obtain ⟨group,rep⟩ := image_list f
  refine ⟨group,fun m walls sub => ⟨fun yes => (off yes).elim,fun _ => ?_⟩⟩
  have covered : ∀ X, good X → ∃ i, joins (hx:=hx) hn C hc ht hT (rule) z P hn2 X (walls i) := by
    intro X ok
    let j : I := ⟨X,ok⟩
    obtain ⟨i,hi⟩ := rep m walls sub j
    refine ⟨i,?_⟩
    rw [hi]
    exact (one j).choose_spec
  refine ⟨record hn C hc ht hT (rule) z w P hn2 walls covered,hw.trans eq,
    mul_nonneg (mul_nonneg (by norm_num) J_nonneg) (base_nn hc (root) P hp),?_⟩
  change 2 * (Column.J:ℝ) * arrival hc d.u P.P * ((cutSum x D - 2) / 2) ≤ _
  rw [eq]
  exact common_fee (T:=T) hn C L hc ht enable pick (K) D hr off

theorem entries (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2) :
    ∃ (m : ℕ) (walls : Fin m → B), ∀ D ∈ Ws, goal D m walls := by
  apply gather (Ws) (goal)
  intro D hD
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,held⟩ := procWalls_rule x (root) localR z hD
  have kept : K D := (mem_specialCells.mp hD).1
  by_cases active : paid D
  · exact fixed_entry hn C L hc ht hT enable pick z hn2 hr kept active e1 e3
  exact common_entry hn C L hc ht hT enable pick z hn2 hr kept held active

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.entries
