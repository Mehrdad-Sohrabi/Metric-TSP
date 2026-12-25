import Reservations.ProposalAccounting
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The deficient comparable side for the normalized two-pole mass -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "𝔸" => regionNode hn P



local notation "𝕄" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)



variable (S : Finset (HeadTripod.Rows C)) (v w : Fin P.children.card)
local notation "𝕍" => P.kid v
local notation "𝕎" => P.kid w
local notation "𝕖" => ex x P.P

local notation "𝕃" => less hn C L hc hK (T:=T) root P v w
local notation "𝕊" => sources hn C L hc hK (T:=T) root P S v w
local notation "𝕡" => amount hn C L hc hK (T:=T) root P S v w
local notation "𝕝" => lesser hn C L hc hK (T:=T) root P S v w
local notation "𝕦" => width hn C L hc hK (T:=T) root P S v w



open Exterior.Proposals.Small
open HeadTripod.Witness (shortfall transfer cross_bound four left_mono deficient_of_shortfall)
private theorem comparable {D I J W : Finset (Fin n)}
    (hi : Disjoint I D) (hj : Disjoint J D) (h : I ⊆ J ∨ J ⊆ I ∨ Disjoint I J)
    (hw : W = I ∨ W = (D ∪ I)ᶜ) :
    ∃ Q, (Q = J ∨ Q = (D ∪ J)ᶜ) ∧ Disjoint D Q ∧ (Q ⊆ W ∨ W ⊆ Q) := by
  have hy : Disjoint D (D ∪ J)ᶜ := disjoint_left.mpr fun _ hv hv' =>
    mem_compl.mp hv' (mem_union_left _ hv)
  rcases hw with rfl|rfl
  · rcases h with h|h|h
    · exact ⟨J,Or.inl rfl,hj.symm,Or.inr h⟩
    · exact ⟨J,Or.inl rfl,hj.symm,Or.inl h⟩
    · refine ⟨_,Or.inr rfl,hy,Or.inr ?_⟩
      exact fun _ u => mem_compl.mpr fun v =>
        (mem_union.mp v).elim (disjoint_left.mp hi u) (disjoint_left.mp h u)
  · rcases h with h|h|h
    · refine ⟨_,Or.inr rfl,hy,Or.inl ?_⟩
      exact fun _ u => mem_compl.mpr fun v => mem_compl.mp u (union_subset_union Subset.rfl h v)
    · refine ⟨_,Or.inr rfl,hy,Or.inr ?_⟩
      exact fun _ u => mem_compl.mpr fun v => mem_compl.mp u (union_subset_union Subset.rfl h v)
    · refine ⟨J,Or.inl rfl,hj.symm,Or.inl ?_⟩
      exact fun _ u => mem_compl.mpr fun v =>
        (mem_union.mp v).elim (disjoint_left.mp hj u) (disjoint_left.mp h.symm u)


theorem amount_grows {A B : Piece n} (h : A ⊆ B) : 𝕡 A ≤ 𝕡 B := by
  rw [amount,amount]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hr => mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans h⟩)
    fun r _ _ => less_nn hn C L hc hK root P v w r

theorem comparable_cap (hvw : v ≠ w) (hr : root ∉ P.P) (he : cutSum x P.P ≤ 4)
    {I J : Piece n} (hi : Admissible.Side x P.P root I)
    (whole : ∀ A ∈ d.nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ)
    (hw : shortfall (x:=x) P.P (fun A => 2*𝕡 A) I) (hj : Admissible.Side x P.P root J) :
    ∃ Q, (Q = J ∨ Q = (P.P ∪ J)ᶜ) ∧
      2*𝕡 Q ≤ max ((cutSum x P.P - 2)/2) (pairSum x P.P Q - 1) := by
  obtain ⟨W,hW,hm⟩ := deficient_of_shortfall hx hr hi hw
  obtain ⟨Q,hQ,hd,hcQ⟩ := comparable hi.off hj.off
    (Admissible.laminar hx hr he hi hj) hW
  refine ⟨Q,hQ,?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hm
  rcases hcQ with hs|hs
  · exact le_max_of_le_left
      ((mul_le_mul_of_nonneg_left (amount_grows hn C L hc hK root P S v w hs) zero_le_two).trans h1.le)
  apply le_max_of_le_right
  have hd' : Disjoint I (P.P ∪ I)ᶜ := disjoint_left.mpr fun _ hv hv' =>
    mem_compl.mp hv' (mem_union_right _ hv)
  have hsplit : 𝕡 Q ≤ 𝕡 W + 𝕡 (Q \ W) := by
    refine split_sources hn C L hc hK root P S v w fun r h u => ?_
    obtain ⟨ho,hf⟩ := origins hn C L hc hK root P S v w h
    have cut := whole _ ho hf
    have alt : source C r ⊆ W ∨ Disjoint (source C r) W := by
      rcases hW with rfl|rfl
      · exact cut.imp_right (fun g => hd'.symm.mono_left g)
      exact cut.symm.imp_right (fun g => hd'.mono_left g)
    exact alt.imp_right fun g _ h' => mem_sdiff.mpr ⟨u h',disjoint_left.mp g h'⟩
  have hcap := half_side hn C L hc hK (T:=T) root P S v w
    (hd.mono_right (show Q \ W ⊆ Q from sdiff_subset)) hvw
  have hsum := Admissible.pair_two (x:=x) P.P (disjoint_sdiff : Disjoint W (Q \ W))
  rw [union_sdiff_of_subset hs] at hsum
  linarith only [h2,hsplit,hcap,hsum]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.comparable_cap
