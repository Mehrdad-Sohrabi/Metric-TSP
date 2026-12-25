import Reservations.ProposalPhysical
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The capacity of a subset of normalized physical rows -/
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
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "J" => site_rowShare hn C L hc hK (T:=T) root P
local notation "𝕄" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "κ" => cutoffOf hn C W root

private theorem pair_out {S A : Finset (Fin n)} (hd : Disjoint S A) :
    outMass x Aᶜ S = pairSum x S A := by
  unfold outMass
  rw [← sum_betweenEdges x hd]
  have he : betweenEdges S A =
      univ.filter fun e : Label n => ∃ u ∈ S, ∃ w, w ∉ Aᶜ ∧ s(u,w) = e := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      simp only [mem_betweenEdges_pair,mem_compl,not_not,mem_filter,mem_univ,true_and]
      constructor
      · rintro (⟨hp,hq⟩|⟨hq,hp⟩)
        · exact ⟨p,hp,q,hq,rfl⟩
        · exact ⟨q,hq,p,hp,Sym2.eq_swap⟩
      · rintro ⟨u,hU,w,hw,huw⟩
        rcases Sym2.eq_iff.mp huw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨hU,hw⟩
        · exact Or.inr ⟨hU,hw⟩
  rw [he,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · obtain ⟨u,hU,w,hw,rfl⟩ := h
    have hne : u ≠ w := fun e => hw (mem_compl.mpr fun h => disjoint_left.mp hd hU (e ▸ h))
    exact ite_eq_left (show s(u,w) ∈ TSPGap.edgeFinset n by simp [TSPGap.edgeFinset,hne])
  · rfl


def reached (r : HeadTripod.Rows C) := ∃ i ∈ range (sideOf (adjOf C r.1) r.2).card,
    D r.1 r.2 i = 𝔸

theorem reached_of_positive (r : HeadTripod.Rows C) (B : Piece n) (h : 0 < J r B/F) :
    reached hn C L hc hK (T:=T) root P r := by
  by_contra hn'
  have hz : J r B = 0 := by
    unfold site_rowShare site_visitRow
    split
    · exact rfl
    exact sum_eq_zero fun i hi => ite_eq_right (fun hit => hn' ⟨i,hi,hit⟩)
  rw [hz,zero_div] at h
  exact (lt_irrefl _ h).elim

theorem source_apart (r : HeadTripod.Rows C) (B : Piece n) (h : 0 < J r B/F) :
    Disjoint P.P (source C r) := by
  obtain ⟨i,_,hi⟩ := reached_of_positive hn C L hc hK root P r B h
  exact visits_hit hn C W P r.1 r.2 i hi

theorem row_capacity (r : HeadTripod.Rows C) (B : Piece n) (h : 0 < J r B/F)
    {A : Piece n} (hs : source C r ⊆ A) :
    J r B/F ≤ linkOut C 𝔼 hc hK (T:=T) r.1 Aᶜ B := by
  have hnn := linkOut_nonneg C 𝔼 hc hK (T:=T) r.1 Aᶜ B
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with hf|hf
  · rw [← hf,div_zero]
    exact hnn
  obtain ⟨i,hi,he⟩ := reached_of_positive hn C L hc hK root P r B h
  rw [div_le_iff₀ hf]
  unfold site_rowShare site_visitRow
  split
  · exact mul_nonneg hnn hf.le
  rename_i hcl
  rw [sum_eq_single_of_mem i hi,ite_eq_left he]
  · have hcap : 𝕄 r.1 r.2 B ≤ linkOut C 𝔼 hc hK (T:=T) r.1 Aᶜ B :=
      massIn_le_out _ (clearedPor_le C 𝔼 hc hK root r.1)
        (fun e => ((C.fullPrescription T).links 𝔼 hc hK).nn _ e) root r.2 _
        (disjoint_left.mpr fun _ hu hv => mem_compl.mp hu (hs hv))
    have hreach := reach_le (hx := hx) hn C W root r.1 r.2 hcl (le_refl i)
    rw [he] at hreach
    exact mul_le_mul hcap hreach (le_min zero_le_one (le_max_left _ _)) hnn
  intro k _ hk
  apply ite_eq_right
  intro hit
  have hch : ((𝔽).children (D r.1 r.2 i)).Nonempty := by
    obtain ⟨u,hu⟩ := P.upper.nonempty
    obtain ⟨V,hV,_⟩ := P.children_cover hu
    rw [he]
    exact region_children hn P V hV
  exact hk (Family.freeSeq_inj hch (hit.trans he.symm))

theorem rows_capacity {S : Finset (HeadTripod.Rows C)} {B A : Piece n} (hd : Disjoint B A)
    (h : ∀ r ∈ S, 0 < J r B/F) (ha : ∀ r ∈ S, source C r ⊆ A) :
    ∑ r ∈ S, J r B/F ≤ pairSum x B A := by
  have hr := fun r h' => reached_of_positive hn C L hc hK root P r B (h r h')
  have hinj : Set.InjOn Prod.fst (↑S : Set (HeadTripod.Rows C)) := by
    rintro ⟨j,t⟩ ht ⟨k,u⟩ hu h'
    change j = k at h'
    subst k
    cases t <;> cases u
    · rfl
    · exact (onChain_unique hn C W j 𝔸 ⟨hr _ hu,hr _ ht⟩).elim
    · exact (onChain_unique hn C W j 𝔸 ⟨hr _ ht,hr _ hu⟩).elim
    · rfl
  let g := fun j => linkOut (T := T) C 𝔼 hc hK j Aᶜ B
  calc
    _ ≤ ∑ i ∈ S, g i.1 := sum_le_sum fun r hr => row_capacity hn C L hc hK root P r B
      (h r hr) (ha r hr)
    _ = ∑ j ∈ S.image Prod.fst, g j := (sum_image hinj).symm
    _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      linkOut_nonneg (T := T) C 𝔼 hc hK j Aᶜ B
    _ ≤ outMass x Aᶜ B := sum_linkOut_le (T := T) C 𝔼 hc hK Aᶜ B
    _ = _ := pair_out hd

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.rows_capacity
