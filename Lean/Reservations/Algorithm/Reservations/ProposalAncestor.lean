import Reservations.ProposalComparable
import Reservations.ProposalOriented
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Ancestor leakage for the normalized paid rows
For the small proposal list, every recorded ancestor already has
excess at most 0.24. Its positive two-pole remainder forces the
ancestor inequality in either orientation.
-/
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

theorem selected_ancestor {D I J : Piece n} (hD : D ∈ d.nodes) (hne : D.Nonempty)
    (hsub : D ⊂ P.P) (hI : Admissible.Side x D root I)
    (origI : ∀ A ∈ d.nodes, Disjoint A D → A ⊆ I ∨ A ⊆ (D ∪ I)ᶜ)
    (he : ex x D ≤ 0.24) (hs : (P.P ∩ I).Nonempty)
    (hr : root ∉ P.P) (hJ : Admissible.Side x P.P root J)
    (origJ : ∀ A ∈ d.nodes, Disjoint A P.P → A ⊆ J ∨ A ⊆ (P.P ∪ J)ᶜ)
    (hh : shortfall (x:=x) P.P (fun A => 2*𝕡 A) J)
    (hvw : v ≠ w) (hsmall : 𝕖 ≤ 0.24)
    (hu : 𝕦 ≤ 1/2) (hg : 0 < uncovered x P.P 𝕍 𝕎 𝕦) :
    pairSum x D (I \ P.P) ≤ 1.5 * ex x I := by
  have ha0 := sub_nonneg.mpr (Admissible.cut_ge hx hI.ne hI.root)
  have ha1 : cutSum x I - 2 ≤ 0.24 := by
    have hmiss : 0 < Admissible.missing x D I := sub_pos.mpr hI.small
    rw [Admissible.missing_eq hI.off] at hmiss
    obtain ⟨u,hu'⟩ := hI.ne
    have gy := Admissible.cut_ge hx (S := (D ∪ I)ᶜ) (r := u)
      ⟨root,mem_compl.mpr (fun h => (mem_union.mp h).elim (fun g => hr (hsub.1 g)) hI.root)⟩
      (fun h => mem_compl.mp h (mem_union_right _ hu'))
    unfold ex at he
    linarith only [gy,hmiss,he]
  rcases (I \ P.P).eq_empty_or_nonempty with h0|hout
  · rw [h0]
    simp only [pairSum,sum_empty,sum_const_zero,ex]
    linarith only [ha0]
  have hd : D ⊆ P.P \ I := fun _ h => mem_sdiff.mpr ⟨hsub.1 h,disjoint_left.mp hI.off.symm h⟩
  have h4 := four hx hr hI.root hs (hne.mono hd) hout
  have hside := transfer hx hI hsub.1 hout
  have e : P.P ∪ (I \ P.P) = P.P ∪ I := by ext; simp only [mem_union,mem_sdiff]; tauto
  have c4 : cutSum x P.P ≤ 4 := by unfold ex at hsmall; linarith only [hsmall]
  obtain ⟨Q,hq,hm⟩ := comparable_cap hn C L hc hK (T:=T) root P S v w hvw hr c4 hJ origJ hh hside
  rw [e] at hq
  have dg : Disjoint (P.P ∩ I) (P.P \ I) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have du : Disjoint (I \ P.P) (P.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ (mem_sdiff.mp h).1)
  have dy : Disjoint P.P (P.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_left _ h)
  have eq : P.Pᶜ = (I \ P.P) ∪ (P.P ∪ I)ᶜ := by
    ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto
  have hcls := classify_child hD hsub origI
  have hp : 𝕝 ≤ 𝕡 (I \ P.P) + 𝕡 (P.P ∪ I)ᶜ := by
    refine split_total hn C L hc hK root P S v w fun i h => ?_
    obtain ⟨ho,hd'⟩ := origins hn C L hc hK root P S v w h
    rcases origI _ ho (hd'.mono_right hsub.1) with h|h
    · exact .inl fun _ h' => mem_sdiff.mpr ⟨h h',disjoint_left.mp hd' h'⟩
    refine .inr fun _ h' => mem_compl.mpr fun h'' => ?_
    exact (mem_union.mp h'').elim (disjoint_left.mp hd' h')
      (fun b => mem_compl.mp (h h') (mem_union_right _ b))
  have hF : 𝕝 ≤ (1+(cutSum x P.P-2))/2 := by
    unfold width ex at hu
    linarith only [hu]
  have hfee : 0 ≤ fees x P.P 𝕍 𝕎 := by
    have h (i : Fin P.children.card) : 0 ≤ ex x (P.kid i) :=
      sub_nonneg.mpr (Admissible.cut_ge hx (P.mem_children.mp (P.kid_mem i)).1.nonempty
        (r:=root) (fun h => hr ((P.mem_children.mp (P.kid_mem i)).2 h)))
    exact add_nonneg (HeadPole.extra_nn (h v) _ _) (HeadPole.extra_nn (h w) _ _)
  have hprice : HeadPole.unused (P.outer 𝕍) + HeadPole.unused (P.outer 𝕎) +
      1.5*(cutSum x P.P-2) < 𝕝 := by
    change reserve x P.P 𝕍 𝕎 + 1.5*ex x P.P < 𝕝
    unfold uncovered width at hg
    linarith only [hg,hfee]
  rcases hq with rfl|rfl
  · have ht := hside.into hx
    rw [pairSum_comm] at ht
    refine small_oriented hx hr hne hd hI.root ha0 ha1 hs hvw hprice hF
      inter_subset_left sdiff_subset dg eq du hcls h4.inside ht.le h4.diagonal h4.off
      h4.forward h4.reverse hm ?_
    obtain ⟨h₁,h₂⟩ := on_side hn C L hc hK (T:=T) root P S v w dy
    rintro _ (rfl|rfl) <;> linarith only [h₁,h₂,hp]
  have ht := hside.away hx hr
  rw [e,pairSum_comm] at ht
  rw [union_comm] at eq
  refine small_oriented hx hr hne hd hI.root ha0 ha1 hs hvw hprice hF
    sdiff_subset inter_subset_left dg.symm eq du.symm
    (fun t => by rcases hcls t with g|g|g <;> tauto) h4.outside ht.le h4.off h4.diagonal
    h4.reverse h4.forward hm ?_
  obtain ⟨h₁,h₂⟩ := on_side hn C L hc hK (T:=T) root P S v w
    (show Disjoint P.P (I \ P.P) from sdiff_disjoint.symm)
  rintro _ (rfl|rfl) <;> linarith only [h₁,h₂,hp]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.selected_ancestor
