import Reservations.SiteFamilyP

/-!
# The capacity bound and the anchor at a connector site

Draft lines 5226–5237. At site `i` the tested member `U` sends its whole cut either to its
partner `V`, to the rest of the forbidden labels, or into the principal component
`C₀ = (P.step i).C`. The step's rate is `1 - z - b` with `z` the pair mass and `b` the other
forbidden mass, so the mass from `U` into `C₀` is exactly `cutSum U - 1 + rate`
(`principal_mass`). Distinct contacts are disjoint pieces of `C₀`, so the interval masses
from `U` to its contacts add up to at most this amount (`capacity`):

  `∑ A ∈ contacts(U), link U A ≤ 1 + z + e(U)`

in the paper's notation, with `z` the rate and `e(U) = cutSum U - 2`.

With the class conditions of a primary site in question, `rate ≤ z₁ = f + 0.0044` and
`e(U) ≤ 0.23`, the right side is below `2(1 - f_H - 0.05)` (`Column.anchor_small_mass`), so
at most one contact of `U` carries interval mass at least `1 - f_H - 0.05`, over all trees
(`anchor_unique_of_class`). This is the uniqueness half of the paper's anchor claim. The
existence half (a maximal neighbour in the rooted tree order carries that mass) is not
formalized here.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- A piece of the principal component is neither member of the step. -/
theorem C_ne_ends {i : Fin P.m} {A : Piece n} (hA : A ∈ (P.step i).C) :
    A ≠ (P.step i).U ∧ A ≠ (P.step i).V := by
  obtain ⟨a,_,heq⟩ := (P.avail i).comp
  rw [heq] at hA
  have h := (RecursiveTSP.Price.Exposure.mem_component.mp hA).1
  exact ⟨(ne_of_mem_erase (mem_of_mem_erase h)),ne_of_mem_erase h⟩

/-- Two distinct live pieces of a step are disjoint. -/
theorem live_disjoint {i : Fin P.m} {A B : Piece n} (hA : A ∈ (P.step i).live)
    (hB : B ∈ (P.step i).live) (hne : A ≠ B) : Disjoint A B :=
  (P.live_cell hA).1.separate (P.live_cell hB).1 hne

theorem C_disjoint_U {i : Fin P.m} {A : Piece n} (hA : A ∈ (P.step i).C) :
    Disjoint (P.step i).U A :=
  P.live_disjoint (P.ends_live (mem_insert_self _ _)) (P.C_live hA) (P.C_ne_ends hA).1.symm

theorem C_disjoint_V {i : Fin P.m} {A : Piece n} (hA : A ∈ (P.step i).C) :
    Disjoint (P.step i).V A :=
  P.live_disjoint (P.ends_live (mem_insert_of_mem (mem_singleton_self _))) (P.C_live hA)
    (P.C_ne_ends hA).2.symm

/-- The union of the principal component is disjoint from both members. -/
theorem principal_disjoint_U (i : Fin P.m) : Disjoint (P.step i).U (P.C i) := by
  rw [disjoint_left]
  intro u hu hC
  obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hC
  exact disjoint_left.mp (P.C_disjoint_U hA) hu huA

theorem principal_disjoint_V (i : Fin P.m) : Disjoint (P.step i).V (P.C i) := by
  rw [disjoint_left]
  intro u hu hC
  obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hC
  exact disjoint_left.mp (P.C_disjoint_V hA) hu huA

theorem UV_disjoint (i : Fin P.m) : Disjoint (P.step i).U (P.step i).V :=
  P.live_disjoint (P.ends_live (mem_insert_self _ _))
    (P.ends_live (mem_insert_of_mem (mem_singleton_self _))) (P.avail i).adj.ne

theorem between_sub_cut {A B : Finset (Fin n)} (h : Disjoint A B) :
    betweenEdges A B ⊆ cutEdges A := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  exact mem_cutEdges_pair.mpr (.inl ⟨hu,fun hv' => disjoint_left.mp h hv' hv⟩)

/-- **The mass from the tested member into the principal component** is
`cutSum U - 1 + rate`. -/
theorem principal_mass (i : Fin P.m) :
    ∑ e ∈ betweenEdges (P.step i).U (P.C i), x e = cutSum x (P.step i).U - 1 + (P.step i).rate x := by
  set s := P.step i
  have hsub : betweenEdges s.U (P.C i) ⊆ cutEdges s.U :=
    between_sub_cut (P.principal_disjoint_U i)
  have hpair : betweenEdges s.U s.V ⊆ s.forbidden := by
    intro e he
    refine mem_sdiff.mpr ⟨between_sub_cut (P.UV_disjoint i) he,fun hc => ?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    rcases mem_betweenEdges_pair.mp hc with ⟨_,hv'⟩|⟨hv',hu'⟩
    · exact disjoint_left.mp (P.principal_disjoint_V i) hv hv'
    · exact disjoint_left.mp (P.UV_disjoint i) hv' hv
  have hcut : cutSum x s.U = ∑ e ∈ s.forbidden, x e + ∑ e ∈ betweenEdges s.U (P.C i), x e := by
    unfold cutSum Region.Step.forbidden
    have : betweenEdges s.U (s.C.biUnion id) = betweenEdges s.U (P.C i) := rfl
    rw [this,← sum_sdiff hsub]
  have hforb : ∑ e ∈ s.forbidden, x e = s.z x + s.b x := by
    unfold Region.Step.z Region.Step.b
    rw [← sum_sdiff hpair]
    ring
  unfold Region.Step.rate
  linarith

/-- **The capacity bound.** The interval masses from the tested member to its contacts add
up to at most `cutSum U - 1 + rate`. -/
theorem capacity (hxlp : x ∈ subtourLP n) (i : Fin P.m) :
    ∑ A ∈ P.contactsAt i (P.step i).U, (P.site i).link (P.step i).U A ≤
      cutSum x (P.step i).U - 1 + (P.step i).rate x := by
  set s := P.step i
  have hC : ∀ A ∈ P.contactsAt i s.U, A ∈ s.C := fun A hA => (mem_filter.mp hA).1
  -- each link is at most the full mass between `U` and the contact
  have step1 : ∀ A ∈ P.contactsAt i s.U, (P.site i).link s.U A ≤ pairSum x s.U A := by
    intro A hA
    have hne : s.U ≠ A := (P.C_ne_ends (hC A hA)).1.symm
    unfold Region.link
    rw [ite_eq_right hne,← sum_betweenEdges x (P.C_disjoint_U (hC A hA))]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hxlp.1 e)
  -- the contacts are pairwise disjoint pieces of the principal component
  have hdisj : (↑(P.contactsAt i s.U) : Set (Piece n)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact P.live_disjoint (P.C_live (hC A hA)) (P.C_live (hC B hB)) hne
  have union : ∑ A ∈ P.contactsAt i s.U, pairSum x s.U A =
      pairSum x s.U ((P.contactsAt i s.U).biUnion id) := by
    unfold pairSum
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_biUnion hdisj]
    rfl
  have sub : (P.contactsAt i s.U).biUnion id ⊆ P.C i := by
    intro v hv
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨A,hC A hA,hvA⟩
  have hdC : Disjoint s.U ((P.contactsAt i s.U).biUnion id) :=
    disjoint_of_subset_right sub (P.principal_disjoint_U i)
  have mono : pairSum x s.U ((P.contactsAt i s.U).biUnion id) ≤
      ∑ e ∈ betweenEdges s.U (P.C i), x e := by
    rw [← sum_betweenEdges x hdC]
    apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hxlp.1 e)
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,u,hu,v,sub hv,rfl⟩
  calc ∑ A ∈ P.contactsAt i s.U, (P.site i).link s.U A
      ≤ ∑ A ∈ P.contactsAt i s.U, pairSum x s.U A := sum_le_sum step1
    _ = pairSum x s.U ((P.contactsAt i s.U).biUnion id) := union
    _ ≤ ∑ e ∈ betweenEdges s.U (P.C i), x e := mono
    _ = cutSum x s.U - 1 + s.rate x := P.principal_mass i

/-- The class conditions of a primary connector site on its tested member: the rate is at
most `z₁ = f + 0.0044` (Draft line 4823) and the excess of the member is at most `0.23`
(Draft line 5232). -/
structure AnchorClass (i : Fin P.m) : Prop where
  rate_le : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044
  excess_le : cutSum x (P.step i).U - 2 ≤ 0.23

/-- **The anchor of the tested member is unique over all trees** at a site of the class:
at most one contact carries interval mass at least `1 - f_H - 0.05`. -/
theorem anchor_unique_of_class (hxlp : x ∈ subtourLP n) {i : Fin P.m} (h : P.AnchorClass i)
    {A B : Piece n} (hA : A ∈ P.contactsAt i (P.step i).U) (hB : B ∈ P.contactsAt i (P.step i).U)
    (mA : (1 - (Column.fH:ℝ) - 0.05) ≤ (P.site i).link (P.step i).U A)
    (mB : (1 - (Column.fH:ℝ) - 0.05) ≤ (P.site i).link (P.step i).U B) : A = B := by
  have num : (1:ℝ) + ((Column.f:ℝ) + 0.0044) + 0.23 < 2*(1 - (Column.fH:ℝ) - 0.05) := by
    have h := Column.anchor_small_mass
    have h' : (((1:ℚ) + (Column.f + 0.0044) + 0.23 : ℚ) : ℝ) <
        ((2*(1 - Column.fH - 0.05) : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have cap := P.capacity hxlp i
  refine P.heavy_unique i (P.step i).U (M := 1 - (Column.fH:ℝ) - 0.05) ?_ hA hB mA mB
  linarith [h.rate_le,h.excess_le]

/-- Under the class conditions any two anchors of the tested member coincide. -/
theorem Anchor.unique_of_class (hxlp : x ∈ subtourLP n) {i : Fin P.m} (h : P.AnchorClass i)
    (a b : P.Anchor i (P.step i).U (1 - (Column.fH:ℝ) - 0.05)) : a.A = b.A :=
  P.anchor_unique_of_class hxlp h (P.final_sub _ _ a.final) (P.final_sub _ _ b.final)
    a.heavy b.heavy

end Reservations.Bands.Schedules
