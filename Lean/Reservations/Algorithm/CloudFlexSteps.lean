import CloudFlexRoute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Finite simulation of the free routes

The static transition table for a direction associates each nonleaf
with the selected child, and each leaf with itself. Repeated states at
a leaf do not duplicate directions. At most n transitions cover all
possible stopping locations for all choices of retained ancestors.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
set_option maxHeartbeats 950000

abbrev Transitions := List (Cell × Cell)
abbrev RouteSeed := (Cell × Cell) × Transitions × List Part

def follows (n : ℕ) (U : Cell) (i : ℕ) (p : Cell × Cell) :=
  equalCity n U p.1 && p.2.contains i

def move (n : ℕ) (T : Transitions) (U : Cell) :=
  (List.range n).filter fun i => !((T.filter (follows n U i)).isEmpty)

def walkRoute (n : ℕ) (T : Transitions) (U : Cell) :=
  (List.range (n+1)).map fun j => (move n T)^[j] U

def routeOf (n : ℕ) (p : RouteSeed) : Route :=
  (p.1,walkRoute n p.2.1 p.1.1,p.2.2)

def routes (n : ℕ) (V : List RouteSeed) := V.map (routeOf n)

noncomputable section
open scoped Classical
variable {n : ℕ} {L : Laminar.Family n} {w : Finset (Fin n) → ℝ}
    {p : L.Node} {T : Transitions} {U : Cell}

/-- Precision required of the transitions only on descendants of the
starting side. -/
def NextFor (L : Laminar.Family n) (w : Finset (Fin n) → ℝ) (p : L.Node)
    (T : Transitions) :=
  ∀ q : L.Node, q ≤ p →
    (∃ a ∈ T, members n a.1 = q.val) ∧
    (∀ a ∈ T, members n a.1 = q.val → members n a.2 = (L.freeNext w q).val)

theorem move_eq (h : NextFor L w p T) {q : L.Node} (hp : q ≤ p) (hu : members n U = q.val) :
    members n (move n T U) = (L.freeNext w q).val := by
  have someEntry (i : ℕ) :
      (!(T.filter (follows n U i)).isEmpty) = true ↔
        ∃ a ∈ T, follows n U i a = true := by
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
    simp
  ext i
  simp only [mem_members,move,List.mem_filter,List.mem_range,i.isLt,true_and,someEntry,
    follows,Bool.and_eq_true,equalCity_iff,hu,List.contains_iff_mem]
  constructor
  · rintro ⟨a,ha,he,hi⟩
    rw [← (h q hp).2 a ha he.symm]
    exact mem_members.mpr hi
  · intro hi
    obtain ⟨a,ha,he⟩ := (h q hp).1
    rw [← (h q hp).2 a ha he] at hi
    exact ⟨a,ha,he.symm,mem_members.mp hi⟩

theorem iterate_eq (h : NextFor L w p T) (hu : members n U = p.val) (k : ℕ) :
    members n ((move n T)^[k] U) = (L.freeSeq w p k).val := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply',Laminar.Family.freeSeq_succ]
    exact move_eq h (Laminar.Family.freeSeq_le p k) ih

theorem walkRoute_iff (h : NextFor L w p T) (hu : members n U = p.val)
    {A : Finset (Fin n)} (ha : A.Nonempty) :
    (∃ B ∈ walkRoute n T U, members n B = A) ↔ (L.chain (onlyAt A) w p).val = A := by
  constructor
  · rintro ⟨B,hb,he⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    rw [iterate_eq h hu] at he
    refine chain_first L w p onlyAt_single (aboveKeep_self _ _) ⟨k,he⟩ ?_
    intro E _ he _ hE
    exact (aboveKeep_above ha he (K:=fun _ => False)).mp hE
  · intro he
    let k := Laminar.Family.stopIdx (w:=w) (onlyAt_single (D:=A)) p
    have hk : k ≤ n := by
      have h₁ : k ≤ p.val.card := Laminar.Family.stopIdx_le _ _
      exact h₁.trans (by simpa using card_le_univ p.val)
    refine ⟨(move n T)^[k] U,List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩,?_⟩
    rw [iterate_eq h hu]
    rw [Laminar.Family.chain_eq_free (onlyAt_single (D:=A)) p] at he
    exact he

variable {c x : Vec n} {d : Bands c x} {J : Finset (Label n)}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c J).card) → Label n → ℝ) (r : Fin n)

local notation "W" => paidWeights C por r

/-- The weight can be either the landing mass or an alternative
deterministic priority, provided it implements the designated heads. -/
structure SeedFor (i : Rows C) (q : RouteSeed) : Prop where
  start : members n q.1.1 = sideOf (paidAdj C i.1) i.2
  opposite : members n q.1.2 = sideOf (paidAdj C i.1) (!i.2)
  choices : ∃ g, NextFor (ofBands d hn) g (sideNode hn (paidAdj C i.1) i.2) q.2.1 ∧
    ∀ A, (ofBands d hn).chain (onlyAt A) g (sideNode hn (paidAdj C i.1) i.2) =
      starOf hn (keep:=onlyAt A) (paidAdj C i.1) (W i.1) r i.2
  portions : RepresentsParts (W i.1) q.2.2

theorem SeedFor.route {i : Rows C} {q : RouteSeed} (h : SeedFor hn C por r i q) :
    RouteFor hn C por r i (routeOf n q) := by
  refine ⟨h.start,h.opposite,?_,h.portions⟩
  intro A hA
  obtain ⟨g,hg,he⟩ := h.choices
  have hu : members n q.1.1 = (sideNode hn (paidAdj C i.1) i.2).val := h.start
  have hw := walkRoute_iff hg hu hA
  rw [he A] at hw
  exact hw

theorem routes_spec {I : List (Rows C)} {label : Rows C → RouteSeed}
    (hi : I.Nodup) (hall : I.toFinset = univ) (hl : ∀ i, SeedFor hn C por r i (label i)) :
    Routed hn C por r (routes n (I.map label)) :=
  ⟨I,routeOf n ∘ label,hi,hall,List.map_map,fun i => (hl i).route hn C por r⟩

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.routes_spec
