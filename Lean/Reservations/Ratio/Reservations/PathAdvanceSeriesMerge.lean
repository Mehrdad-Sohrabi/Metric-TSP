import Reservations.PathAdvancePairLayer

/-! # Counting the components lost on restoring an ordinary vertex -/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical SimpleGraph RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000
variable {V : Type*} [DecidableEq V] {G F : SimpleGraph V} {A J U : Finset V} {u l r : V}

private def restored (G : SimpleGraph V) (J C : Finset V) :=
  if h : C.Nonempty then cluster G J h.choose else ∅

omit [DecidableEq V] in
private theorem restored_eq (h : A ⊆ J) (hu : u ∈ A) :
    restored G J (cluster G A u) = cluster G J u := by
  have live : (cluster G A u).Nonempty := ⟨u,cluster_self _ hu⟩
  rw [restored,dite_eq_left live]
  have a := mem_cluster.mp live.choose_spec
  exact (cluster_eq (mem_cluster.mpr ⟨h a.1,a.2.mono (remaining_mono _ h)⟩)).symm

private theorem restored_cover (hl : l ∈ A) (e : G.Adj u l) :
    clusters G (insert u A) ⊆ (clusters G A).image (restored G (insert u A)) := by
  intro C hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  rcases mem_insert.mp hw with rfl|h
  · refine mem_image.mpr ⟨cluster G A l,mem_image_of_mem _ hl,?_⟩
    rw [restored_eq (subset_insert _ _) hl]
    exact (cluster_eq (mem_erase.mp (adjacent_mem (mem_insert_self _ _)
      (mem_insert_of_mem hl) e)).2).symm
  exact mem_image.mpr ⟨cluster G A w,mem_image_of_mem _ h,restored_eq (subset_insert _ _) h⟩

theorem restore_one (hl : l ∈ A) (e : G.Adj u l) :
    (clusters G (insert u A)).card ≤ (clusters G A).card :=
  (card_le_card (restored_cover hl e)).trans card_image_le

theorem restore_two (hl : l ∈ A) (hr : r ∈ A) (el : G.Adj u l) (er : G.Adj u r)
    (sep : ¬(remaining G A).Reachable l r) :
    (clusters G (insert u A)).card < (clusters G A).card := by
  let f := restored G (insert u A)
  have neq : cluster G A l ≠ cluster G A r := by
    intro eq
    exact sep (mem_cluster.mp (show r ∈ cluster G A l by rw [eq];exact cluster_self _ hr)).2
  have eq : f (cluster G A l) = f (cluster G A r) := by
    unfold f
    rw [restored_eq (subset_insert _ _) hl,restored_eq (subset_insert _ _) hr]
    have left := cluster_eq (mem_erase.mp (adjacent_mem (mem_insert_self u A)
      (mem_insert_of_mem hl) el)).2
    have right := cluster_eq (mem_erase.mp (adjacent_mem (mem_insert_self u A)
      (mem_insert_of_mem hr) er)).2
    exact left.symm.trans right
  refine lt_of_le_of_lt (card_le_card (restored_cover hl el)) (lt_of_le_of_ne card_image_le ?_)
  intro same
  exact neq (card_image_iff.mp same (mem_image_of_mem _ hl) (mem_image_of_mem _ hr) eq)

def retainedCore (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∉ U ∨ y ∉ U)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem retained_count (h : Retains G F J U) :
    (clusters F J).card ≤ (clusters (retainedCore G U) J).card := by
  let f := restored F J
  have sub : clusters F J ⊆ (clusters (retainedCore G U) J).image f := by
    intro C hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨cluster (retainedCore G U) J a,mem_image_of_mem _ ha,?_⟩
    have live : (cluster (retainedCore G U) J a).Nonempty := ⟨a,cluster_self _ ha⟩
    unfold f
    rw [restored,dite_eq_left live]
    have hit := mem_cluster.mp live.choose_spec
    refine (cluster_eq (mem_cluster.mpr ⟨hit.1,?_⟩)).symm
    refine propagate_reachable hit.2 (fun b => (remaining F J).Reachable a b) (.refl _) ?_
    intro v w r e
    rcases e.1.2 with left|right
    · exact r.trans (h _ e.2.1 left _ e.2.2 e.1.1)
    exact r.trans (h _ e.2.2 right _ e.2.1 e.1.1.symm).symm
  exact (card_le_card sub).trans card_image_le

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.restore_two
#print axioms Reservations.Bands.Residual.retained_count
