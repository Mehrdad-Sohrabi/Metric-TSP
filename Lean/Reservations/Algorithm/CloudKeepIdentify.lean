import CloudKeepEntries
import CloudKeepOriginal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recover the price from either endpoint of each unpriced tree link

Child sets determine their unique parent region, so any matching
record yields the same price. The input has no ad hoc labels for
the parent or for its price.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def identifies (n : ℕ) (U : Cell) (b : Cluster) := listedIn n b.2.2 U

def lookup (n : ℕ) (B : List Cluster) (e : Cell × Cell) : PaidRow :=
  (((B.filter (identifies n e.1)).headD (0,[],[])).1,e)

def identify (n : ℕ) (B : List Cluster) (D : Sides) := D.map (lookup n B)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {C : ChildTrees d}
    {B : List Cluster} {D : Sides} {A : Adjacency d} {e : Cell × Cell}

def ReadsEdge (A : Adjacency d) (e : Cell × Cell) : Prop :=
  (members n e.1 = A.U ∧ members n e.2 = A.V) ∨
    (members n e.1 = A.V ∧ members n e.2 = A.U)

def ReadsTree (C : ChildTrees d) (D : Sides) : Prop :=
  ∃ (I : List (LinkId C)) (f : LinkId C → Cell × Cell), I.Nodup ∧ I.toFinset = univ ∧
    D = I.map f ∧ ∀ j, ReadsEdge (paidAdj C j) (f j)

theorem ClusterFor.identifies_iff {R : d.Region} {b : Cluster} (h : ClusterFor R b) (U : Cell) :
    identifies n U b = true ↔ members n U ∈ R.children := by
  rw [identifies,listedIn_iff,← h.child,List.mem_toFinset,List.mem_map]

theorem lookup_spec (hb : Clusters d B) (he : ReadsEdge A e) :
    Faces A (lookup n B e) := by
  refine ⟨?_,he⟩
  have left : members n e.1 ∈ A.parent.children := by
    rcases he with ⟨h,_⟩ | ⟨h,_⟩
    · exact h.symm ▸ A.left
    exact h.symm ▸ A.right
  obtain ⟨b,hm,ha⟩ := hb.complete A.parent
  have hy : b ∈ B.filter (identifies n e.1) :=
    List.mem_filter.mpr ⟨hm,(ha.identifies_iff _).mpr left⟩
  unfold lookup
  cases eq : B.filter (identifies n e.1) with
  | nil => simp [eq] at hy
  | cons y ys =>
    have hy' : y ∈ B.filter (identifies n e.1) := by simp [eq]
    obtain ⟨hm',hc⟩ := List.mem_filter.mp hy'
    obtain ⟨Q,hQ⟩ := hb.sound y hm'
    have eq' := child_unique ((hQ.identifies_iff _).mp hc) left
    rw [← eq']
    exact hQ.price

theorem identify_spec (hb : Clusters d B) (hd : ReadsTree C D) :
    DescribesPaid C (identify n B D) := by
  obtain ⟨I,f,hi,hall,rfl,hf⟩ := hd
  rw [identify,List.map_map]
  exact ⟨I,_,hi,hall,rfl,fun j => lookup_spec hb (hf j)⟩

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.identify_spec
