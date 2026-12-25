import Reservations.ProposalUpgrade
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Automatic selection of all currently witnessed positive deficits
The test uses only physical input data and the current choice of
directions. Every eligible witnessed cell is included, even when
ancestors and descendants both occur.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4100000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕄" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "δ" => perRegion hc hx C ht en m a


def Fits (P : (𝔇).Region) (v w : Fin P.children.card) (I : Piece (n+1)) : Prop :=
  v ≠ w ∧ (𝕄 P).large = {v,w} ∧ Admissible.Side x P.P 𝕣 I ∧
  (∀ A ∈ (𝔇).nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ) ∧
  HeadTripod.Witness.shortfall (x:=x) P.P
    (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (𝕄 P).live v w A) I

def CanPropose (P : (𝔇).Region) : Prop :=
  0 < δ P ∧ 𝕣 ∉ P.P ∧ Grid.excess x P.P ≤ 0.24 ∧
    (𝕄 P).NoSplit (edgeGraph (C.tree P)) ∧ ∃ v w I, Fits hc hx C ht en P v w I

theorem picks (P : (𝔇).Region) :
    ∃ v w I, CanPropose hc hx C ht en m a P → Fits hc hx C ht en P v w I := by
  by_cases h : CanPropose hc hx C ht en m a P
  · obtain ⟨v,w,I,hh⟩ := h.2.2.2.2
    exact ⟨v,w,I,fun _ => hh⟩
  have h₀ := P.two_children
  exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,∅,fun h' => (h h').elim⟩

theorem selected_exists :
    ∃ B : Listing 𝔇, B.regions = univ.filter (CanPropose hc hx C ht en m a) ∧
      LocalList hc hx C ht en m a B := by
  choose v w I chooseSpec using picks hc hx C ht en m a
  let B : Listing 𝔇 := ⟨univ.filter (CanPropose hc hx C ht en m a),v,w,I⟩
  have active (P) (hP : P ∈ B.regions) : CanPropose hc hx C ht en m a P :=
    (mem_filter.mp hP).2
  have choice (P) (hP : P ∈ B.regions) := chooseSpec P (active P hP)
  refine ⟨B,rfl,⟨?_,fun P hP => (active P hP).1,fun P hP => (active P hP).2.2.1,
    fun P hP => (active P hP).2.2.2.1,fun P hP => (choice P hP).2.1,
    fun P hP => (choice P hP).2.2.2.2⟩⟩
  refine ⟨fun P hP => (active P hP).2.1,?_,fun P hP => (choice P hP).2.2.1,
    fun P hP => (choice P hP).2.2.2.1⟩
  intro P hP
  exact ⟨P.kid_mem _,P.kid_mem _,fun he => (choice P hP).1 (P.kid_inj he)⟩

def selectedList := (selected_exists hc hx C ht en m a).choose

theorem selected_iff (P : (𝔇).Region) :
    P ∈ (selectedList hc hx C ht en m a).regions ↔ CanPropose hc hx C ht en m a P := by
  rw [selectedList,(selected_exists hc hx C ht en m a).choose_spec.1]
  simp only [mem_filter,mem_univ,true_and]

theorem automatic (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) :
    Certified hc hx C ht en m a (selectedList hc hx C ht en m a) :=
  upgrade hc hx C ht en m a ha (selected_exists hc hx C ht en m a).choose_spec.2

def measuredRemainder :=
  (∑ P : (𝔇).Region, P.price * residual hc hx C ht en m a (selectedList hc hx C ht en m a) P)
    - (poleCost:ℝ)*precision

theorem automatic_remainder (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) :
    activationBalance hc hx C ht en m a (tourOpt c) ≤ measuredRemainder hc hx C ht en m a :=
  proposal_remainder hc hx C ht en m a hn2 unit ha (automatic hc hx C ht en m a ha)

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.automatic_remainder
