import CloudKeepPrimary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Reachability among lists of cells with the original low-band edges

Each pass retains the previous vertices and all of their adjacent
vertices. Repeated spellings of a cell are harmless. Any strict pass
adds at least one distinct vertex, hence the number of supplied cells
is a valid bound on the number of passes.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200

def joined (v : Rate) (L : Cells) (U : Cell) :=
  listedIn v.1.1 L U || !((L.filter fun W => adjacent v (W,U)).isEmpty)

def expand (v : Rate) (K L : Cells) := K.filter (joined v L)
def access (v : Rate) (K : Cells) (U : Cell) := (expand v K)^[K.length] [U]

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {K L : Cells} {U : Cell}
local notation "rate" => ((n,cs,xs),s)

def reads (n : ℕ) (L : Cells) := (L.map (members n)).toFinset

theorem reads_iff {u : Piece n} : u ∈ reads n L ↔ ∃ W ∈ L, members n W = u := by
  rw [reads,List.mem_toFinset,List.mem_map]

theorem reads_card : (reads n K).card ≤ K.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem Context.joined_iff (h : Context R cs xs s) (L : Cells) (U : Cell) :
    joined rate L U = true ↔ members n U ∈ reads n L ∨
      ∃ B ∈ reads n L, R.graph.Adj B (members n U) := by
  simp only [joined,Bool.or_eq_true,listedIn_iff,Bool.not_eq_true',← Bool.not_eq_true,
    List.isEmpty_iff,List.filter_eq_nil_iff,reads_iff,h.adjacent_iff]
  push Not
  apply or_congr_right
  constructor
  · rintro ⟨W,hw,he⟩
    exact ⟨_,⟨W,hw,rfl⟩,he⟩
  rintro ⟨_,⟨W,hw,rfl⟩,he⟩
  exact ⟨W,hw,he⟩

theorem Context.expand_iff (h : Context R cs xs s) (K L : Cells) (B : Piece n) :
    B ∈ reads n (expand rate K L) ↔
      B ∈ reads n K ∧ (B ∈ reads n L ∨ ∃ A ∈ reads n L, R.graph.Adj A B) := by
  constructor
  · intro hb
    obtain ⟨U,hu,rfl⟩ := reads_iff.mp hb
    obtain ⟨um,ue⟩ := List.mem_filter.mp hu
    exact ⟨reads_iff.mpr ⟨_,um,rfl⟩,(h.joined_iff _ _).mp ue⟩
  rintro ⟨hb,he⟩
  obtain ⟨U,hu,rfl⟩ := reads_iff.mp hb
  exact reads_iff.mpr ⟨_,List.mem_filter.mpr ⟨hu,(h.joined_iff _ _).mpr he⟩,rfl⟩

theorem Context.access_iff (h : Context R cs xs s) (hu : members n U ∈ reads n K)
    (B : Piece n) :
    B ∈ reads n (access rate K U) ↔
      (remaining R.graph (reads n K)).Reachable (members n U) B := by
  let S := fun j : ℕ => reads n ((expand rate K)^[j] [U])
  let G := remaining R.graph (reads n K)
  have init : S 0 = {members n U} := by simp [S,reads]
  have step (j : ℕ) (b : Piece n) :
      b ∈ S (j+1) ↔ b ∈ reads n K ∧ (b ∈ S j ∨ ∃ a ∈ S j, R.graph.Adj a b) := by
    dsimp only [S]
    rw [Function.iterate_succ_apply',h.expand_iff]
  have sub (j) : S j ⊆ reads n K := by
    cases j with
    | zero => rw [init]; exact singleton_subset_iff.mpr hu
    | succ j => exact fun b hb => ((step j b).mp hb).1
  have mono : Monotone S := monotone_nat_of_le_succ fun j b hb =>
    (step j b).mpr ⟨sub j hb,.inl hb⟩
  have sound (j) (b) (hb : b ∈ S j) : G.Reachable (members n U) b := by
    induction j generalizing b with
    | zero =>
      rw [init,mem_singleton] at hb
      subst b
      exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      rcases (step j b).mp hb with ⟨hk,hb⟩
      rcases hb with hb|⟨a,ha,he⟩
      · exact ih b hb
      have edge : G.Adj a b := ⟨he,sub j ha,hk⟩
      exact (ih a ha).trans edge.reachable
  have stable : ∃ j < K.length, S (j+1) ⊆ S j := by
    by_contra bad
    have grow (j : ℕ) (hj : j ≤ K.length) : j < (S j).card := by
      induction j with
      | zero => rw [init,card_singleton]; omega
      | succ j ih =>
        have hlt := card_lt_card (show S j ⊂ S (j+1) from
          ⟨mono (Nat.le_succ _),fun hs => bad ⟨j,hj,hs⟩⟩)
        have := ih (Nat.le_of_succ_le hj)
        omega
    exact (not_lt_of_ge ((card_le_card (sub K.length)).trans reads_card)) (grow _ le_rfl)
  refine ⟨sound K.length B,?_⟩
  intro r
  obtain ⟨j,hj,hst⟩ := stable
  refine mono hj.le (propagate_reachable r (fun b => b ∈ S j)
    (mono (Nat.zero_le j) (by rw [init]; exact mem_singleton_self _)) ?_)
  intro a b ha hab
  exact hst ((step j b).mpr ⟨hab.2.2,.inr ⟨a,ha,hab.1⟩⟩)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.access_iff
