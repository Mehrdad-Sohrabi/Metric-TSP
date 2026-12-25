import Reservations.PathPrivateTerminal

/-!
# Lemma 6.2, LP cuts for the block count

For a block containing no joint, or a component consisting of leaves at
a single joint, all neighbours stay in the indicated union. These are
the two uses of the component cut in the incidence count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J A B : Finset (Piece n)}

def NeedsCut := R.P ≠ univ ∨ q.HasComplex

theorem component_lower (hx : x ∈ subtourLP n) (hc : q.NeedsCut)
    (ha : A ⊆ q.final) (hn : A.Nonempty)
    (ho : ∀ J ∈ q.cyclic, q.complex J → ¬J ⊆ A) : 2 ≤ q.edgeExposure A := by
  rcases hc with h|⟨J,hj,hk⟩
  · obtain ⟨U,hu⟩ := hn
    obtain ⟨i,hi⟩ := (R.mem_children.mp (q.final_sub (ha hu))).1.nonempty
    refine (hx.2.2 _ ⟨i,mem_biUnion.mpr ⟨U,hu,hi⟩⟩ ?_).trans (q.exposure_lower hx ha)
    intro he
    apply h
    apply eq_univ_of_forall
    intro j
    obtain ⟨V,hv,hj⟩ := mem_biUnion.mp (show j ∈ A.biUnion id by rw [he]; exact mem_univ _)
    exact (R.mem_children.mp (q.final_sub (ha hv))).2 hj
  exact q.exposure_two hx ha hn (fun h => ho J hj hk ((q.blocks.sub _ (mem_filter.mp hj).1).trans h))

theorem isolated_lower (hx : x ∈ subtourLP n) (hc : q.NeedsCut)
    (hj : J ∈ q.blocks.blocks) (hn : ¬ (J ∈ q.cyclic ∧ q.complex J)) :
    2 ≤ q.edgeExposure J := by
  refine q.component_lower hx hc (q.blocks.sub _ hj) (q.blocks.nonempty hj) ?_
  intro B hb hB h
  by_cases eq : B = J
  · exact hn (eq ▸ (show B ∈ q.cyclic ∧ q.complex B from ⟨hb,hB⟩))
  have hm := q.blocks.meet _ (mem_filter.mp hb).1 _ hj eq
  rw [inter_eq_left.mpr h] at hm
  have hs := (mem_filter.mp hb).2.size
  omega

theorem less_one_lower (hx : x ∈ subtourLP n) (ha : A ⊆ q.final)
    (hu : U ∈ A) (hc : 2 ≤ A.card) (hl : 2 ≤ q.edgeExposure A) :
    1 ≤ (∑ V ∈ A.erase U, q.exposureAt A V) + leafAllowance x U := by
  have he := card_erase_add_one hu
  have hn : (A.erase U).Nonempty := card_pos.mp (by omega)
  have hb := q.exposure_two hx ((erase_subset U A).trans ha) hn
    (fun h => (notMem_erase U A) (h (ha hu)))
  have hh := q.bond_ins (notMem_erase U A)
  rw [insert_erase hu] at hh
  have h₁ : (∑ V ∈ A.erase U, q.exposureAt A V) =
      q.edgeExposure (A.erase U) - ∑ V ∈ A.erase U, q.bond q.F U V := by
    rw [edgeExposure,← sum_sub_distrib]
    refine sum_congr rfl fun V hv => ?_
    rw [exposureAt,exposureAt,← add_sum_erase _ _ hu,q.bond_rev q.F V U]
    ring
  have nn : 0 ≤ ∑ V ∈ A.erase U, q.exposureAt A V := by
    apply sum_nonneg
    intro V hv
    have hf := ha (mem_erase.mp hv).2
    have h : (∑ W ∈ A, q.bond q.F V W) ≤ q.reception q.F V :=
      sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => q.bond_nn hx _ _ _)
    rw [(q.reception_full V).resolve_right (not_not.mpr hf)] at h
    rw [exposureAt]
    linarith only [h,q.loss_nn hx hf]
  rw [leafAllowance,add_min]
  exact le_min (by linarith only [nn]) (by linarith only [hb,hl,hh,h₁])

theorem exposure_closed (ha : A ⊆ q.final) (hu : U ∈ A)
    (hs : q.neighbors U ⊆ A) : q.exposureAt A U = q.loss U := by
  have he : (∑ V ∈ A, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset ha fun V hv hn => ?_
    exact ite_eq_right fun hh => hn (hs (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl hh⟩))
  rw [exposureAt,he,(q.reception_full U).resolve_right (not_not.mpr (ha hu)),sub_sub_cancel]

/-- Interiors of the incident leaves, kept as disjoint sets. -/
def interiors (U : Piece n) := (q.memberOf U).biUnion fun J => J \ q.joints

theorem interiors_disjoint (U) :
    ((q.memberOf U : Finset _) : Set _).PairwiseDisjoint (fun J => J \ q.joints) := by
  intro J hj B hb hne
  refine disjoint_left.mpr fun V hv hw => hne ?_
  have he := q.only_private (q.member_iff.mp hj).1 hv
  have hm := q.member_iff.mpr (And.intro (q.member_iff.mp hb).1 (mem_sdiff.mp hw).1)
  rw [he,mem_singleton] at hm
  exact hm.symm

theorem interiors_sub (U) : q.interiors U ⊆ q.final := by
  intro V hv
  obtain ⟨J,hj,hu⟩ := mem_biUnion.mp hv
  exact q.blocks.sub _ (q.member_iff.mp hj).1 (mem_sdiff.mp hu).1

theorem joint_outside (hu : U ∈ q.joints) : U ∉ q.interiors U := by
  intro hm
  obtain ⟨_,_,hv⟩ := mem_biUnion.mp hm
  exact (mem_sdiff.mp hv).2 hu

theorem star_closed (hu : U ∈ q.joints)
    (h : ∀ J ∈ q.memberOf U, J ∩ q.joints = {U})
    (hv : V ∈ insert U (q.interiors U)) : q.neighbors V ⊆ insert U (q.interiors U) := by
  have hsub (J) (hj : J ∈ q.memberOf U) : J ⊆ insert U (q.interiors U) := by
    intro W hw
    by_cases hh : W ∈ q.joints
    · exact mem_insert.mpr (.inl (mem_singleton.mp (h J hj ▸ mem_inter.mpr ⟨hw,hh⟩)))
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨J,hj,mem_sdiff.mpr ⟨hw,hh⟩⟩)
  rcases mem_insert.mp hv with rfl|hv
  · intro W hw
    obtain ⟨hw,ha⟩ := q.neighbors_mem hw
    obtain ⟨J,hj,hU,hW⟩ := q.blocks.cover _ (mem_filter.mp hu).1 _ hw ha
    exact hsub J (q.member_iff.mpr ⟨hj,hU⟩) hW
  obtain ⟨J,hj,hV⟩ := mem_biUnion.mp hv
  exact (q.private_neighbors (q.member_iff.mp hj).1 hV).trans (hsub J hj)

theorem star_lower (hx : x ∈ subtourLP n) (hc : q.NeedsCut) (hu : U ∈ q.joints)
    (h : ∀ J ∈ q.memberOf U, J ∩ q.joints = {U})
    (ht : ∀ J ∈ q.memberOf U, ¬(J ∈ q.cyclic ∧ q.complex J)) :
    2 ≤ q.loss U + ∑ V ∈ q.interiors U, q.loss V := by
  let A := insert U (q.interiors U)
  have ha : A ⊆ q.final := insert_subset (mem_filter.mp hu).1 (q.interiors_sub _)
  have he : 2 ≤ q.edgeExposure A := by
    refine q.component_lower hx hc ha (insert_nonempty _ _) ?_
    intro J hj hJ hh
    have hm := (mem_filter.mp hj).2.size
    obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (J.erase U).card by
      by_cases h : U ∈ J
      · rw [card_erase_of_mem h]; omega
      rw [erase_eq_of_notMem h]; omega)
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨B,hb,hv'⟩ := mem_biUnion.mp ((mem_insert.mp (hh hv)).resolve_left hne)
    have eq := q.only_private (q.member_iff.mp hb).1 hv'
    have h₂ := q.member_iff.mpr (And.intro (mem_filter.mp hj).1 hv)
    rw [eq,mem_singleton] at h₂
    exact ht J (h₂.symm ▸ hb) ⟨hj,hJ⟩
  rw [edgeExposure,sum_congr rfl (fun V hv => q.exposure_closed ha hv (q.star_closed hu h hv))] at he
  rwa [show A = insert U (q.interiors U) from rfl,sum_insert (q.joint_outside hu)] at he

end Reservations.Bands.Region.Schedule
