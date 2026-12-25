import CloudExteriorOccurrence
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The proposal evaluator sums the exact restricted expectation of
each reward. No joint state indexed by all proposals is enumerated. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Paper.Proposals Proposals
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
variable {n : ℕ} {counter : Counter}

def proposalBonus (counter : Counter) (n : ℕ) (xs : List ℚ) (l : List Pair) (E : Event)
    (a b : Pair) (L : List Scored) := (L.map (proposalTerm counter n xs l E a b)).sum / 3

theorem treeMean.add (l : List (Edge n)) (E : Event) (f g : Sample n → ℝ) :
    treeMean l E f + treeMean l E g = treeMean l E (fun T => f T + g T) := by
  simp only [treeMean,← sum_add_distrib]
  exact sum_congr rfl fun T _ => by split <;> simp [mul_add]

theorem treeMean.sub (l : List (Edge n)) (E : Event) (f g : Sample n → ℝ) :
    treeMean l E f - treeMean l E g = treeMean l E (fun T => f T - g T) := by
  simp only [treeMean,← sum_sub_distrib]
  exact sum_congr rfl fun T _ => by split <;> simp [mul_sub]

theorem treeMean.div (l : List (Edge n)) (E : Event) (f : Sample n → ℝ) (b : ℝ) :
    treeMean l E f / b = treeMean l E (fun T => f T / b) := by
  simp only [treeMean,sum_div]
  exact sum_congr rfl fun T _ => by split <;> simp [mul_div_assoc]

theorem treeMean.list {α : Type} (l : List (Edge n)) (E : Event) (L : List α)
    (f : α → ℚ) (g : Sample n → α → ℝ)
    (eq : ∀ i ∈ L, (f i:ℝ) = treeMean l E (fun T => g T i)) :
    ((L.map f).sum:ℝ) = treeMean l E (fun T => (L.map (g T)).sum) := by
  induction L with
  | nil => simp [treeMean]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,eq _ (List.mem_cons_self ..),
      ih (fun i h => eq i (List.mem_cons_of_mem a h)),treeMean.add]

theorem treeMean.const (spec : Counts counter) (l : List (Edge n)) (E : Event) (r : ℝ) :
    r * (E.mass counter n (l.map code):ℝ) = treeMean l E (fun _ => r) := by
  rw [Event.mass_eq spec,Rat.cast_sum,Finset.mul_sum,treeMean]
  exact sum_congr rfl fun T _ => by split <;> simp [treeProb,mul_comm]

variable {xs : List ℚ} {c : Vec (n+1)} {d : Bands c (edgeVec (n+1) xs)}
    {B : Listing d} {L : List Scored}

def Planned (B : Listing d) := Plan c (edgeVec (n+1) xs) (Fin.last n) B.regions
  (fun R => R.P) B.first B.second B.inner B.parent (fun R => R.price)

theorem Planned.good (h : Planned B) (rep : OnListing B L) :
    ∀ z ∈ L, GoodRow n (unpack (n+1) z) := by
  obtain ⟨S,_,eq,decode⟩ := rep
  intro z hz
  have mem : unpack (n+1) z ∈ S.map (fields B) := by
    rw [← decode]
    exact List.mem_map_of_mem hz
  obtain ⟨P,hP,hu⟩ := List.mem_map.mp mem
  have hp : P ∈ B.regions := eq ▸ List.mem_toFinset.mpr hP
  rw [← hu]
  exact ⟨h.free P hp,(h.witness.side P hp).root,(h.witness.side P hp).off,
    h.left P hp,h.right P hp,h.sep P hp⟩

theorem proposalBonus_eq (spec : Counts counter) (hn : 2 ≤ n)
    (h : Planned B) (rep : OnListing B L)
    (l : List (Edge n)) (E : Event) (a b : RootLabel n) :
    (proposalBonus counter n xs (l.map code) E (code a.val) (code b.val) L:ℝ) =
      treeMean l E (fun T => (∑ R ∈ B.regions, R.price *
        realizedScore (edgeVec (n+1) xs) (sampled T a b) R.P (B.inner R) (B.parent R)
          (B.first R) (B.second R)) / 3) := by
  let g := fun T z => rowValue (edgeVec (n+1) xs) (sampled T a b) (unpack (n+1) z)
  rw [proposalBonus,Rat.cast_div,treeMean.list l E L _ g
    (fun z hz => proposalTerm_eq spec hn xs l E a b z (h.good rep z hz)),treeMean.div]
  norm_num only [Rat.cast_ofNat]
  congr 1
  funext T
  exact congrArg (fun r : ℝ => r / 3) (rep.sum (rowValue (edgeVec (n+1) xs) (sampled T a b)))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.proposalBonus_eq
