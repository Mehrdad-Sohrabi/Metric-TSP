import Reservations.SoftTodaySeparation

/-!
# Finding two protected incidences at a marked terminal

Each core neighbor determines a different terminal by following its
ordinary string, or by taking a direct terminal edge. Three incidences
at a mark have just two possible destinations. A repeated destination
must use two distinct strings by separation.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)}
  {p r u v y z : Piece n}

def shielded (q : Schedule R R.children) (J : Finset (Piece n)) (u : Piece n) :=
  ∃ p r A B, q.Arm J A p r ∧ q.Arm J B p r ∧ A ≠ B ∧ u ∈ A

theorem shielded.ordinary (h : q.shielded J u) : u ∈ q.ordinary := by
  obtain ⟨_,_,_,_,a,_,_,hu⟩ := h
  exact a.ordinary hu

theorem shielded.sole (h : q.shielded J u) (ht : 3 ≤ (q.terminals J).card)
    (hp : p ∈ q.terminals J) (hr : r ∈ q.terminals J)
    (hu : usable R.graph J u = {p,r}) : q.neighbors u = {p,r} := by
  obtain ⟨i,j,A,B,a,b,ne,hu'⟩ := h
  have hj := a.rel.1
  have hb := (mem_filter.mp hj).1
  have ext (v) (hv : v ∈ A) (e : (core R.graph J).Adj v u) : False := by
    have vm : v ∈ usable R.graph J u := mem_usable.mpr ⟨a.sub hv,e.symm⟩
    rw [hu,mem_insert,mem_singleton] at vm
    exact (a.outside (show v ∈ q.terminals J from vm.elim (fun eq => eq.symm ▸ hp)
      (fun eq => eq.symm ▸ hr))) hv
  have lone : ∀ v ∈ A, v = u := by
    intro v hv
    by_contra hn
    obtain ⟨w,hw,we,_⟩ := neighbor_of_reachable (core R.graph J) A
      (mem_erase.mpr ⟨hn,hv⟩) (component_connected a.string _ hv _ hu')
    exact ext w (mem_erase.mp hw).2 we.symm
  symm
  rw [← hu]
  refine Subset.antisymm (q.usable_neighbors (q.blocks.sub _ hb) _) ?_
  intro w hw
  have wj := q.witness_neighbors hb (a.sub hu') (a.ordinary hu') hw
  have uw := (q.neighbors_mem hw).2
  have hm := (mem_union.mp (a.confined b ne ht hu' wj uw)).resolve_left
    (fun h => uw.ne (lone w h).symm)
  refine mem_usable.mpr ⟨wj,?_⟩
  rcases mem_insert.mp hm with he|he
  · obtain ⟨v,hv,edge⟩ := a.start
    rw [he,← lone _ hv]
    exact edge
  obtain ⟨v,hv,edge⟩ := a.finish
  rw [mem_singleton.mp he,← lone _ hv]
  exact edge

theorem two_shielded (hj : q.relevant J) (ht : (q.terminals J).card = 3)
    (hp : p ∈ q.marked J) :
    ∃ u ∈ usable R.graph J p, ∃ v ∈ usable R.graph J p,
      u ≠ v ∧ q.shielded J u ∧ q.shielded J v := by
  have hm := q.mark_terminal_base _ hp
  have h3 := (mem_filter.mp hp).2.2.2.1
  have target (u) (hu : u ∈ usable R.graph J p) :
      ∃ r ∈ (q.terminals J).erase p, u = r ∨ ∃ A, q.Arm J A p r ∧ u ∈ A := by
    obtain ⟨uj,pu⟩ := mem_usable.mp hu
    by_cases ho : u ∈ q.ordinary
    · let A := cluster (core R.graph J) (J ∩ q.ordinary) u
      have mem := mem_inter.mpr ⟨uj,ho⟩
      have ha : A ∈ q.strings J := mem_image_of_mem _ mem
      have hi : u ∈ A := cluster_self _ mem
      obtain ⟨r,a⟩ := arm_of_end hj ha hm hi (show (core R.graph J).Adj p u from pu).symm
      exact ⟨_,mem_erase.mpr ⟨a.ne.symm,a.right⟩,.inr ⟨A,a,hi⟩⟩
    exact ⟨u,mem_erase.mpr ⟨pu.1.ne.symm,mem_sdiff.mpr ⟨uj,ho⟩⟩,.inl rfl⟩
  choose! f hf using target
  have many : ∃ u ∈ usable R.graph J p, ∃ v ∈ usable R.graph J p, u ≠ v ∧ f u = f v := by
    by_contra! no
    have inj : Set.InjOn f (usable R.graph J p) :=
      fun x hx y hy eq => by_contra fun ne => no _ hx _ hy ne eq
    have sub : (usable R.graph J p).image f ⊆ (q.terminals J).erase p := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (hf _ hi).1
    have := card_le_card sub
    rw [card_image_of_injOn inj,h3,card_erase_of_mem hm,ht] at this
    omega
  obtain ⟨u,hu,v,hv,ne,eq⟩ := many
  have hv' := (hf v hv).2
  rw [← eq] at hv'
  refine ⟨u,hu,v,hv,ne,?_⟩
  rcases (hf u hu).2 with he|⟨A,a,hua⟩ <;> rcases hv' with he'|⟨B,b,hvb⟩
  · exact (ne (he.trans he'.symm)).elim
  · exact (b.no_direct ht.ge (he ▸ hu)).elim
  · exact (a.no_direct ht.ge (he' ▸ hv)).elim
  have ab : A ≠ B := by
    intro e
    subst B
    exact ne (a.unique_left hvb hua (mem_usable.mp (usable_symm (mem_sdiff.mp hm).1 hv)).2
      (mem_usable.mp (usable_symm (mem_sdiff.mp hm).1 hu)).2)
  exact ⟨⟨_,_,_,_,a,b,ab,hua⟩,⟨_,_,_,_,b,a,ab.symm,hvb⟩⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.two_shielded
