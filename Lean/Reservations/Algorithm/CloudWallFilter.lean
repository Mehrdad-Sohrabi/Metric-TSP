import CloudWallScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Soundness and completeness of the binary tests for inner sets. -/
namespace Reservations.Paper.Proposals
open Flex SmallCut TSPGap MetricTSP Exterior.Proposals Laminar Finset
set_option maxHeartbeats 1480000
set_option maxRecDepth 8200

theorem apart_iff (n : ℕ) (U V : Cell) :
    overlaps n U V = false ↔ Disjoint (members n U) (members n V) := by
  rw [← Bool.not_eq_true,overlaps_iff,not_nonempty_iff_eq_empty,disjoint_iff_inter_eq_empty]

theorem respects_iff (n : ℕ) (K : Cells) (D I : Cell) :
    respects n K D I = true ↔ ∀ A ∈ K, Disjoint (members n A) (members n D) →
      members n A ⊆ members n I ∨ members n A ⊆ (members n D ∪ members n I)ᶜ := by
  simp only [respects,List.isEmpty_iff,List.filter_eq_nil_iff,cuts,Bool.and_eq_true,
    Bool.not_eq_true',apart_iff]
  simp only [← Bool.not_eq_true,contained_iff,minus_eq,members_union]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  tauto

theorem respects_nodes {n : ℕ} {K : Cells} (D I : Cell) {A : Finset (Piece n)}
    (names : ∀ W, W ∈ A ↔ ∃ U ∈ K, members n U = W) :
    respects n K D I = true ↔ ∀ U ∈ A, Disjoint U (members n D) →
      U ⊆ members n I ∨ U ⊆ (members n D ∪ members n I)ᶜ := by
  rw [respects_iff]
  constructor
  · intro h W hw
    obtain ⟨U,hu,rfl⟩ := (names _).mp hw
    exact h U hu
  exact fun h U hu => h _ ((names _).mpr ⟨U,hu,rfl⟩)

theorem compare (a b : ℚ) : decide (a < b) = true ↔ (a:ℝ) < (b:ℝ) := by
  rw [decide_eq_true_eq,Rat.cast_lt]

theorem opening_iff (n : ℕ) (xs : List ℚ) (r : ℕ) (K : Cells) (d : District)
    (q : Profile) (I : Cell) :
    opening ((((n,xs),r,K),d),q) I = true ↔
      pairSum (edgeVec n xs) (members n I) (members n d.1.2 ∪ members n I)ᶜ < 1 ∧
      HeadTripod.Witness.shortfall (x:=edgeVec n xs) (members n d.1.2)
        (fun A => 2 * amountAt n q.2.2 A) (members n I) := by
  simp only [opening,Bool.and_eq_true,Bool.or_eq_true,compare,Rat.cast_one,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div,terrain_eq,crossing_eq,mass_eq,
    minus_eq,members_union,HeadTripod.Witness.shortfall,Admissible.missing]

theorem test_iff {n : ℕ} (xs : List ℚ) (r : Fin n) {K : Cells} (d : District)
    (q : Profile) (I : Cell) {A : Finset (Piece n)}
    (names : ∀ W, W ∈ A ↔ ∃ U ∈ K, members n U = W) :
    test ((((n,xs),r.val,K),d),q) I = true ↔
      Admissible.Side (edgeVec n xs) (members n d.1.2) r (members n I) ∧
      (∀ U ∈ A, Disjoint U (members n d.1.2) →
        U ⊆ members n I ∨ U ⊆ (members n d.1.2 ∪ members n I)ᶜ) ∧
      HeadTripod.Witness.shortfall (x:=edgeVec n xs) (members n d.1.2)
        (fun B => 2 * amountAt n q.2.2 B) (members n I) := by
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',apart_iff,overlaps_iff,inter_self]
  simp only [← Bool.not_eq_true,List.contains_iff_mem,← mem_members (i:=r),opening_iff,
    respects_nodes _ _ names]
  constructor
  · rintro ⟨ne,off,root,good,small,short⟩
    exact ⟨⟨ne,off,root,small⟩,good,short⟩
  rintro ⟨h,good,short⟩
  exact ⟨h.ne,h.off,h.root,good,h.small,short⟩

theorem penalty_eq (n : ℕ) (xs : List ℚ) (D U : Cell) :
    (penalty (n,xs) D U:ℝ) =
      HeadPole.unused (outside (edgeVec n xs) (members n D) (members n U)) +
      HeadPole.extra (ex (edgeVec n xs) (members n D)) (ex (edgeVec n xs) (members n U))
        (outside (edgeVec n xs) (members n D) (members n U)) := by
  simp only [penalty,Rat.cast_add,omitted_eq,toll_eq,crossing_eq,minus_eq,terrain_eq,outside,ex]

theorem gap_eq (n : ℕ) (xs : List ℚ) (r : ℕ) (K : Cells) (d : District) (q : Profile) :
    let p : Panel := ((((n,xs),r,K),d),q)
    let e := ex (edgeVec n xs) (members n d.1.2)
    let u := amountAt n q.2.2 univ - e/2
    ((gap p).1:ℝ) = e ∧ ((gap p).2.1:ℝ) = u ∧
      ((gap p).2.2:ℝ) = Small.uncovered (edgeVec n xs) (members n d.1.2)
        (members n q.1.1) (members n q.1.2) u := by
  simp only [gap,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_div,terrain_eq,mass_eq,
    members_all,penalty_eq,Small.uncovered,Small.reserve,Small.fees,ex,true_and]
  ring

theorem ticket_iff (p : Panel) (K : Cells) (t : Ticket) :
    t ∈ issue p K ↔ enabled p = true ∧
      ∃ I ∈ K, test p I = true ∧ ((gap p).2.2,I,p.2.1) = t := by
  unfold issue
  split <;> rename_i h
  · simp only [h,true_and,List.mem_map,List.mem_filter,and_assoc]
  simp [h]

end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.test_iff
#print axioms Reservations.Paper.Proposals.gap_eq
