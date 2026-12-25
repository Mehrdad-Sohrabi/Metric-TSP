import Reservations.ProposalNextColors
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The two upper bounds on heavy candidate mass in a discarded cell -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
variable {I V : Type*} (D : Cell I V) {S : Finset V} {G : SimpleGraph V}
  {i j : I} {v u w : V}

theorem live_positive (hi : i ∈ D.live) (hv : v ∈ D.rem) (h : 0 < D.share i v) :
    0 < D.mass i :=
  h.trans_le ((single_le_sum (f:=D.share i) (fun _ hw => D.nonneg i hi _ hw) hv).trans (D.row i hi))

theorem sees_positive (hi : i ∈ D.live) (h : D.commonSplit G i j) :
    0 < D.mass i := by
  obtain ⟨_,_,_,⟨⟨_,hv,_,hp⟩,_⟩,_⟩ := h
  exact D.live_positive hi hv hp

theorem several_positive (hs : S ⊆ D.rem) (hi : i ∈ D.live) (h : D.several S i) :
    0 < D.mass i := by
  obtain ⟨v,hv,_,_,_,hp⟩ := h
  exact D.live_positive hi (hs hv) hp.1

end Reservations.Laminar.HeadTripod.Cell
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6900
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "D" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "E" => Grid.excess x P.P

local notation "G" => edgeGraph (C.tree P)
local notation "𝕓" => incomingOuter d P.P

variable {S : Finset (Fin P.children.card)} {R : d.Region}

theorem heavy_joined (hR : P.P ∈ R.children) (hs : S ⊆ (D).rem)
    (hh : ∀ v ∈ S, (D).peak + 𝕓 < 2*(D).b v) : (D).joined S (testedSource C R) := by
  intro v hv u hu hne
  have h : 𝕓 < (D).hitMass ((D).hitsBoth v u) := by
    have hp := (D).pair_peak hne (hs hv) (hs hu)
    linarith only [hp,hh v hv,hh u hu,incomingOuter_nn (d:=d) hx P.P]
  obtain ⟨i,hi,hp,_,ht⟩ := tested_some hn C L hc hK P hR h
  exact ⟨i,hi,ht,hp⟩

theorem fails_test {A : Piece (n+1)} (hA : originalCut P A)
    (no : ∀ i ∈ (D).live, ∀ j ∈ (D).live, testedSource C R i → testedSource C R j →
      source C i ⊆ A → source C j ⊆ (P.P ∪ A)ᶜ → ¬(D).commonSplit G i j) :
    (D).sameOnSplits G (testedSource C R) (fun r => source C r ⊆ A) := by
  intro i hi j hj pi pj split
  have h (r) (_hr : r ∈ (D).live) (hp : 0 < (D).mass r) :
      source C r ⊆ A ∨ source C r ⊆ (P.P ∪ A)ᶜ := by
    obtain ⟨hu,hd⟩ := row_origin hn C L hc hK P hp
    exact hA.2 _ hu hd
  apply propext
  constructor
  · intro hei
    exact (h j hj ((D).sees_positive hj ((D).common_symm split))).resolve_right
      fun he => no i hi j hj pi pj hei he split
  intro hej
  exact (h i hi ((D).sees_positive hi split)).resolve_right
    fun he => no j hj i hi pj pi hej he ((D).common_symm split)

theorem monochrome_bound {A : Piece (n+1)} (hr : 𝕣 ∉ P.P) (hA : originalCut P A)
    (hs : S ⊆ (D).rem) (hj : (D).joined S (testedSource C R))
    (same : (D).sameOnSplits G (testedSource C R) (fun r => source C r ⊆ A)) :
    (D).hitMass (fun i => testedSource C R i ∧ (D).several S i) ≤ 1 + E := by
  let Y := (D).live.filter fun i => testedSource C R i ∧ (D).several S i
  have hY : (D).hitMass (fun i => testedSource C R i ∧ (D).several S i) =
      ∑ i ∈ Y, (D).mass i := by
    unfold Y
    rw [HeadTripod.Cell.hitMass,sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  rw [hY]
  obtain ⟨hl,hu⟩ := side_limits P hx hr hA.1
  by_cases h : ∃ i ∈ Y, source C i ⊆ A
  · obtain ⟨i,hi,hi'⟩ := h
    obtain ⟨hi,pi,hsi⟩ := mem_filter.mp hi
    refine le_trans (normalized_capacity hn C L hc hK P hA.1.off.symm ?_) hl.le
    intro j hj'
    obtain ⟨hj',pj,hsj⟩ := mem_filter.mp hj'
    exact Eq.mp ((D).same_several (HeadTripod.child_connected C P) hs hj same hi hj' pi pj hsi hsj) hi'
  have hd : Disjoint P.P (P.P ∪ A)ᶜ := disjoint_left.mpr fun _ h k =>
    (mem_compl.mp k) (mem_union_left _ h)
  refine le_trans (normalized_capacity hn C L hc hK P hd ?_) hu.le
  intro i hi
  obtain ⟨hi',_,hsi⟩ := mem_filter.mp hi
  obtain ⟨ho,hp⟩ := row_origin hn C L hc hK P ((D).several_positive hs hi' hsi)
  exact (hA.2 _ ho hp).resolve_left fun he => h ⟨i,hi,he⟩

theorem heavy_subset (hr : 𝕣 ∉ P.P) (off : ¬testedWall hn C L hc hK (T:=T) P)
    (hs : S ⊆ (D).rem) (hp : S.Nonempty)
    (hh : ∀ v ∈ S, (D).peak + 𝕓 < 2*(D).b v) :
    ∑ v ∈ S, (D).b v ≤ min ((S.card:ℝ)*((D).peak+𝕓))
      ((D).peak+𝕓 + (1+E)*(1-1/(S.card:ℝ))) := by
  unfold testedWall at off
  push Not at off
  obtain ⟨R,hR,A,hA,no⟩ := off
  have h := heavy_joined hn C L hc hK P hR hs hh
  have ht := monochrome_bound hn C L hc hK P hr hA hs h
    (fails_test hn C L hc hK P hA no)
  have hv : 1 ≤ (S.card:ℝ) := by exact_mod_cast hp.card_pos
  have hk := sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hv)).mpr
    (show 1 ≤ 1*(S.card:ℝ) by simpa only [one_mul] using hv))
  refine le_min ((D).subset_peak hs |>.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (incomingOuter_nn hx _)) (by positivity))) ?_
  rw [mul_comm (1+E)]
  exact ((D).subset_mass hs hp (testedSource C R)).trans
    (add_le_add (add_le_add le_rfl (higher_capacity hn C L hc hK P hR))
      (mul_le_mul_of_nonneg_left ht hk))

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.heavy_subset
