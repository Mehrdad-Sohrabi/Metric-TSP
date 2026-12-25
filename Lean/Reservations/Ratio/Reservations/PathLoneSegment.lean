import Reservations.PathLone

/-!
# Selecting the last neighbour on the opposite side of a failed link
Maximize a component after deleting the owner and a neighbour. The
chosen component covers all intermediate contacts and contains no
terminal, since both poles meet the isolate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card}

theorem cluster_start {G : SimpleGraph (Piece n)} (hv : V ∈ cluster G I U) : U ∈ I := by
  obtain ⟨hv,hr⟩ := mem_cluster.mp hv
  exact propagate_reachable hr.symm (· ∈ I) hv (fun _ _ _ h => h.2.2)

theorem larger_segment {G : SimpleGraph (Piece n)} (h : connectedOn G J)
    (hy : Y ∈ J) (hz : Z ∈ J) (hv : V ≠ Z)
    (hn : V ∉ cluster G (J.erase Z) Y) :
    cluster G (J.erase Z) Y ⊂ cluster G (J.erase V) Y := by
  let I := cluster G (J.erase Z) Y
  have hY : Y ∈ J.erase V := by
    refine mem_erase.mpr ⟨fun eq => hn ?_,hy⟩
    subst V
    exact cluster_self _ (mem_erase.mpr ⟨hv,hy⟩)
  have hZ := mem_erase.mpr ⟨hv.symm,hz⟩
  have sub : I ⊆ J.erase V :=
    fun K hk => mem_erase.mpr ⟨fun h => hn (h ▸ hk),(mem_erase.mp (mem_cluster.mp hk).1).2⟩
  have embed (K) (hk : K ∈ I) : (remaining G (J.erase V)).Reachable Y K := by
    have hk' := cluster_start hk
    exact (cluster_connected G hk' _ (cluster_self _ hk') _ hk).mono (remaining_mono _ sub)
  have hm : Z ∉ I := fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl
  refine ⟨fun K hk => mem_cluster.mpr ⟨sub hk,embed K hk⟩,fun h' => hm (h' ?_)⟩
  refine mem_cluster.mpr ⟨hZ,?_⟩
  have hr : Z ∈ I ∨ (remaining G (J.erase V)).Reachable Y Z := by
    refine propagate_reachable (h Y hy Z hz)
      (fun K => K ∈ I ∨ (remaining G (J.erase V)).Reachable Y Z) ?_ ?_
    · by_cases he : Y = Z
      · exact .inr (he ▸ Reachable.refl _)
      exact .inl (cluster_self _ (mem_erase.mpr ⟨he,hy⟩))
    intro A B ha he
    rcases ha with ha|ha
    · by_cases hb : B = Z
      · subst B
        exact .inr ((embed A ha).trans (Adj.reachable (show (remaining G (J.erase V)).Adj A Z from
          ⟨he.1,sub ha,hZ⟩)))
      have hb' := mem_erase.mpr ⟨hb,he.2.2⟩
      exact .inl (mem_cluster.mpr ⟨hb',(mem_cluster.mp ha).2.trans (Adj.reachable
        (show (remaining G (J.erase Z)).Adj A B from ⟨he.1,(mem_cluster.mp ha).1,hb'⟩))⟩)
    exact .inr ha
  exact hr.resolve_left hm

structure SegmentEnd (q : Schedule R R.children) (J : Finset (Piece n))
    (U X W Z : Piece n) (I : Finset (Piece n)) : Prop where
  inside : I ⊆ J ∩ q.ordinary
  left : U ∉ I
  right : Z ∉ I
  pole : W ∉ I
  tip : Z ∈ J
  different : U ≠ Z
  apart : Z ≠ W
  supported : Z ∈ q.neighbors U
  hits : q.neighbors U ⊆ insert X (insert W (insert Z I))
  closed : ∀ V ∈ I, q.neighbors V ⊆ insert U (insert Z I)

namespace Lone
variable (b : q.Lone H T J C W U X)
include b

theorem segment :
    ∃ Z I, q.SegmentEnd J U X W Z I := by
  have h := b.L.triad
  have hj := h.rel.1
  have hb := (mem_filter.mp hj).1
  have hc := (mem_filter.mp hj).2
  obtain ⟨hu,ho⟩ := mem_inter.mp b.owner
  have hh := b.usable_link
  obtain ⟨Y,hy,ne⟩ : ∃ Y, usable R.graph J U = {X,Y} ∧ X ≠ Y := by
    obtain ⟨V,D,hne,he⟩ := card_eq_two.mp (q.ordinary_degree hb hu ho)
    rw [he,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact ⟨_,he,hne⟩
    exact ⟨_,he.trans (pair_comm _ _),hne.symm⟩
  have hy' : Y ∈ usable R.graph J U := by rw [hy];simp
  have hyJ := mem_erase.mpr ⟨(mem_usable.mp hy').2.1.ne.symm,(mem_usable.mp hy').1⟩
  have hyW : Y ≠ W := fun e =>
    disjoint_left.mp (mem_filter.mp b.L.iso).2 (usable_symm hu (e ▸ hy')) ho
  let N := ((q.neighbors U).erase X).erase W
  have hyN : Y ∈ N := mem_erase.mpr ⟨hyW,mem_erase.mpr ⟨ne.symm,
    q.usable_neighbors (q.blocks.sub _ hb) _ hy'⟩⟩
  obtain ⟨Z,hz,hm⟩ := exists_max_image N
    (fun Z => (cluster R.graph ((J.erase U).erase Z) Y).card) ⟨Y,hyN⟩
  obtain ⟨hzw,hz'⟩ := mem_erase.mp hz
  obtain ⟨hzx,hzn⟩ := mem_erase.mp hz'
  have hZ := q.witness_neighbors hb hu ho hzn
  have huZ := (q.neighbors_mem hzn).2.ne
  have hzJ := mem_erase.mpr ⟨huZ.symm,hZ⟩
  let K := (J.erase U).erase Z
  let I := cluster R.graph K Y
  have h₀ : W ∉ I := by
    intro hw
    have hY : Y ∈ K := cluster_start hw
    have hnd : Z ∉ usable R.graph J U := by
      rw [hy,mem_insert,mem_singleton]
      exact not_or.mpr ⟨hzx,(mem_erase.mp hY).1.symm⟩
    exact chord_separates hc hu hy hZ (q.neighbors_mem hzn).2 hnd
      ((b.x_bypass hzn hzx hzw).trans (mem_cluster.mp hw).2.symm)
  have h₁ : U ∉ I := fun h => (mem_erase.mp (mem_erase.mp (mem_cluster.mp h).1).2).1 rfl
  have h₂ : Z ∉ I := fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl
  have adj (V) (hv : V ∈ I) (A) (ha : A ∈ K) (hadj : R.graph.Adj V A) : A ∈ I :=
    mem_cluster.mpr ⟨ha,(mem_cluster.mp hv).2.trans (Adj.reachable
      (show (remaining R.graph K).Adj V A from ⟨hadj,(mem_cluster.mp hv).1,ha⟩))⟩
  have sub : I ⊆ J ∩ q.ordinary := by
    intro V hv
    have hV := (mem_erase.mp (mem_erase.mp (mem_cluster.mp hv).1).2).2
    refine mem_inter.mpr ⟨hV,?_⟩
    by_contra hn
    have hp : V ∈ q.poles J := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hV,hn⟩,fun hi =>
      h₀ ((card_le_one.mp h.one.le _ hi _ b.L.iso) ▸ hv)⟩
    have hvw : V ∈ usable R.graph J W := by rw [h.degree b.L.iso];exact hp
    exact h₀ (adj V hv W (mem_erase.mpr ⟨hzw.symm,mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp b.isolate).2 (e.symm ▸ ho),(mem_sdiff.mp b.isolate).1⟩⟩)
      (mem_usable.mp hvw).2.1.symm)
  refine ⟨Z,I,sub,h₁,h₂,h₀,hZ,huZ,hzw,hzn,?_,?_⟩
  · intro V hv
    by_contra hn
    simp only [mem_insert,not_or] at hn
    have hm' : V ∈ N := mem_erase.mpr ⟨hn.2.1,mem_erase.mpr ⟨hn.1,hv⟩⟩
    exact (not_lt_of_ge (hm V hm')) (card_lt_card
      (larger_segment (hc.erase U hu) hyJ hzJ hn.2.2.1 hn.2.2.2))
  intro V hv A ha
  obtain ⟨hV,hO⟩ := mem_inter.mp (sub hv)
  by_cases he : A = U
  · exact mem_insert.mpr (.inl he)
  by_cases he' : A = Z
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl he')))
  have hf := q.witness_neighbors hb hV hO ha
  exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
    (adj V hv A (mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hf⟩⟩) (q.neighbors_mem ha).2))))

end Lone
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Lone.segment
