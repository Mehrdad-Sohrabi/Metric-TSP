import CloudFlexWalkGuard
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Connectivity on lists of named edges

Cells and directions may be spelled arbitrarily many ways. Each
step adds all one-hop neighbours, then forgets duplicate spellings
at the level of the decoded vertex set. -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut Flex Flex.Measure
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200

def same (n : ℕ) (x y : Arc) :=
  equalCity n x.1 y.1 && equalCity n x.2 y.2
def adjacent (n : ℕ) (E : List Arc) (x : Arc) :=
  sees E fun y => same n x y || same n x y.swap
def joined (n : ℕ) (E : List Arc) (L : Cells) (U : Cell) :=
  listedIn n L U || sees L fun W => adjacent n E (W,U)
def expand (n : ℕ) (E : List Arc) (K L : Cells) := K.filter (joined n E L)
def access (n : ℕ) (E : List Arc) (K : Cells) (U : Cell) := (expand n E K)^[K.length] [U]

noncomputable section
open scoped Classical
variable {n : ℕ} {K L : Cells} {U : Cell} {G : SimpleGraph (Piece n)} {E : List Arc}

theorem adjacent_iff (x : Arc) :
    adjacent n E x = true ↔ ∃ e ∈ E,
      (members n x.1 = members n e.1 ∧ members n x.2 = members n e.2) ∨
      (members n x.1 = members n e.2 ∧ members n x.2 = members n e.1) := by
  simp only [adjacent,sees_iff,Bool.or_eq_true,same,Bool.and_eq_true,equalCity_iff,Prod.fst_swap,
    Prod.snd_swap]

def Presents (n : ℕ) (E : List Arc) (G : SimpleGraph (Piece n)) :=
  ∀ u v, adjacent n E (u,v) = true ↔ G.Adj (members n u) (members n v)

theorem joined_iff (h : Presents n E G) (L : Cells) (U : Cell) :
    joined n E L U = true ↔ members n U ∈ reads n L ∨
      ∃ B ∈ reads n L, G.Adj B (members n U) := by
  simp only [joined,Bool.or_eq_true,listedIn_iff,sees_iff,reads_iff,h _ _]
  apply or_congr_right
  constructor
  · rintro ⟨W,hw,he⟩
    exact ⟨_,⟨W,hw,rfl⟩,he⟩
  rintro ⟨_,⟨W,hw,rfl⟩,he⟩
  exact ⟨W,hw,he⟩

theorem expand_iff (h : Presents n E G) (K L : Cells) (B : Piece n) :
    B ∈ reads n (expand n E K L) ↔
      B ∈ reads n K ∧ (B ∈ reads n L ∨ ∃ A ∈ reads n L, G.Adj A B) := by
  constructor
  · intro hb
    obtain ⟨U,hu,rfl⟩ := reads_iff.mp hb
    obtain ⟨um,ue⟩ := List.mem_filter.mp hu
    exact ⟨reads_iff.mpr ⟨_,um,rfl⟩,(joined_iff h _ _).mp ue⟩
  rintro ⟨hb,he⟩
  obtain ⟨U,hu,rfl⟩ := reads_iff.mp hb
  exact reads_iff.mpr ⟨_,List.mem_filter.mpr ⟨hu,(joined_iff h _ _).mpr he⟩,rfl⟩

theorem access_iff (h : Presents n E G) (hu : members n U ∈ reads n K)
    (B : Piece n) :
    B ∈ reads n (access n E K U) ↔
      (remaining G (reads n K)).Reachable (members n U) B := by
  let S := fun j : ℕ => reads n ((expand n E K)^[j] [U])
  let J := remaining G (reads n K)
  have init : S 0 = {members n U} := by simp [S,reads]
  have step (j : ℕ) (b : Piece n) :
      b ∈ S (j+1) ↔ b ∈ reads n K ∧ (b ∈ S j ∨ ∃ a ∈ S j, G.Adj a b) := by
    dsimp only [S]
    rw [Function.iterate_succ_apply',expand_iff h]
  have sub (j) : S j ⊆ reads n K := by
    cases j with
    | zero => rw [init]; exact singleton_subset_iff.mpr hu
    | succ j => exact fun b hb => ((step j b).mp hb).1
  have mono : Monotone S := monotone_nat_of_le_succ fun j b hb =>
    (step j b).mpr ⟨sub j hb,.inl hb⟩
  have sound (j) (b) (hb : b ∈ S j) : J.Reachable (members n U) b := by
    induction j generalizing b with
    | zero =>
      rw [init,mem_singleton] at hb
      subst b
      exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      rcases (step j b).mp hb with ⟨hk,hb⟩
      rcases hb with hb|⟨a,ha,he⟩
      · exact ih b hb
      have edge : J.Adj a b := ⟨he,sub j ha,hk⟩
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
end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.access_iff
