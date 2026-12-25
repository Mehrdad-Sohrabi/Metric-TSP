import Reservations.PathTodayLiveBound
import Reservations.PathPressureLayers

/-!
# §6.7. Terminal incidences on intact circuit strings

Starting from a particular active terminal, follow the restricted
basis until another terminal is reached. The first string traversed
from end to end is intact and belongs to the circuit. Hence every
active terminal is paid by one of the two ends of such a string.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A K : Finset (Piece n)}
  {U V W X Y Z : Piece n} {H T : Labels q.final.card}

namespace CycleSet
variable (C : q.CycleSet J)

theorem live_at_terminal (hj : q.relevant J) (h : q.First H J)
    {P : Piece n} (hP : P ∈ q.vertices C.pool J) (hP' : P ∈ q.terminals J) :
    ∃ A ∈ C.liveStrings H, P ∈ (q.ends J A).image Prod.snd := by
  obtain ⟨hp,U,hU⟩ := mem_filter.mp hP
  have ht : U ∈ C.interior := by
    have hw := (q.vertices_of_adj C.in_block hU).2
    have hpool := q.indexed_mono C.sub hU
    obtain ⟨i,j,rfl,rfl,ha⟩ := hpool
    have ho := (q.pool_core hj.1 (edgeGraph_adj.mp ha).1 ha.ne).2.resolve_left
      (mem_sdiff.mp hP').2
    exact mem_inter.mpr ⟨hw,ho⟩
  let B := cluster (core R.graph J) (J ∩ q.ordinary) U
  have hb : B ∈ q.strings J := mem_image_of_mem _ (C.in_subset ht)
  have hut : U ∈ B := cluster_self _ (C.in_subset ht)
  have hs := C.whole_string hb hut ht
  obtain ⟨p,r,hne,he⟩ := q.string_ends hj.1 (q.rim_two hj) hb
  have hp₀ : p ∈ q.ends J B := he.symm ▸ mem_insert_self _ _
  have hr₀ : r ∈ q.ends J B := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hp₁,hp₂,hp₃⟩ := directed_mem.mp hp₀
  obtain ⟨hr₁,hr₂,hr₃⟩ := directed_mem.mp hr₀
  obtain ⟨Y,Z,hy,hz,hZ,hyz⟩ : ∃ Y Z, Y ∈ B ∧ Z ∈ q.terminals J ∧
      Z ≠ P ∧ (core R.graph J).Adj Y Z := by
    by_cases heq : p.2 = P
    · have ne : r.2 ≠ P := fun e => hne (heq.trans e.symm)
      exact ⟨r.1,r.2,hr₁,hr₂,ne,hr₃⟩
    exact ⟨p.1,p.2,hp₁,hp₂,heq,hp₃⟩
  have hadj : (core R.graph J).Adj U P :=
    (mem_usable.mp (q.indexed_pool_core hj.1 (q.indexed_mono C.sub hU.symm))).2
  have hjoin := C.restricted_join hj h.1 ht hp hadj
  have hjoin' := C.restricted_join hj h.1 (hs hy) (mem_sdiff.mp hz).1 hyz
  have hmid : (remaining (q.indexed (H ∩ C.pool)) J).Reachable U Y := by
    refine propagate_reachable (component_connected hb _ hut _ hy)
      (fun W => (remaining (q.indexed (H ∩ C.pool)) J).Reachable U W) (.refl _) ?_
    intro X Y ih hxy
    exact ih.trans (C.restricted_join hj h.1 (hs hxy.2.1)
      (mem_inter.mp (component_sub hb hxy.2.2)).1 hxy.1)
  have hr := hjoin.symm.trans (hmid.trans hjoin')
  by_contra hf
  let Q := fun W => W = P ∨ ∃ A ∈ q.strings J, W ∈ A ∧
    ∃ X ∈ A, (q.indexed H).Adj X P ∧ X ∈ C.interior
  have h₀ : Q Z := by
    refine propagate_reachable hr Q (.inl rfl) ?_
    intro W X hW e
    have hx := e.2.2
    have hxw := q.indexed_mono (show H ∩ C.pool ⊆ H from inter_subset_left) e.1
    rcases hW with eq|⟨A,ha,hw,Y,hy,hyv,hyc⟩
    · subst W
      have ho := (q.basis_touches h.1 hxw).resolve_left (mem_sdiff.mp hP').2
      have ht : X ∈ J ∩ q.ordinary := mem_inter.mpr ⟨hx,ho⟩
      have he' := q.indexed_mono (show H ∩ C.pool ⊆ C.pool from inter_subset_right) e.1
      have hin := (q.vertices_of_adj C.in_block he').2
      exact .inr ⟨_,mem_image_of_mem _ ht,cluster_self _ ht,X,cluster_self _ ht,hxw.symm,
        mem_inter.mpr ⟨hin,ho⟩⟩
    by_cases ho : X ∈ q.ordinary
    · exact .inr ⟨A,ha,component_adj ha hw (mem_inter.mpr ⟨hx,ho⟩)
        (mem_usable.mp (q.basis_core hj.1 h.1 hxw)).2,Y,hy,hyv,hyc⟩
    refine .inl (by_contra fun he => ?_)
    refine hf ⟨A,mem_filter.mpr ⟨q.unbroken_of_distinct hj h ha hy hw hP'
      (mem_sdiff.mpr ⟨hx,ho⟩) hyv hxw (Ne.symm he),Y,mem_inter.mpr ⟨hy,hyc⟩⟩,?_⟩
    exact mem_image.mpr ⟨(Y,P),directed_mem.mpr ⟨hy,hP',
      (mem_usable.mp (q.basis_core hj.1 h.1 hyv)).2⟩,rfl⟩
  rcases h₀ with he|⟨A,ha,hA,_⟩
  · exact hZ he
  exact (mem_sdiff.mp hz).2 (mem_inter.mp (component_sub ha hA)).2

theorem live_two (hj : q.relevant J) (h : q.First H J) :
    (q.vertices C.pool J ∩ q.terminals J).card ≤ 2*(C.liveStrings H).card := by
  let f := fun A => (q.ends J A).image Prod.snd
  have hs : q.vertices C.pool J ∩ q.terminals J ⊆ (C.liveStrings H).biUnion f := by
    intro V hv
    obtain ⟨hV,hV'⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr (C.live_at_terminal hj h hV hV')
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have hb (A) (ha : A ∈ C.liveStrings H) : (f A).card ≤ 2 := by
    obtain ⟨p,r,ne,he⟩ := q.string_ends hj.1 (q.rim_two hj)
      (q.unbroken_mem.mp (mem_filter.mp ha).1).1
    refine card_image_le.trans ?_
    rw [he,card_pair (fun h => ne (congrArg Prod.snd h))]
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum hb

theorem live_hits (hj : q.relevant J) (h : q.First H J) :
    C.hits ≤ 2*((C.liveStrings H).card + q.cycles J) := by
  have h₀ (A) (ha : A ∈ q.strings J) :
      (directed (q.indexed C.pool) A (q.terminals J)).card ≤
        (if A ∈ C.liveStrings H then 2 else 0) +
        (if A ∈ q.skippedStrings H J then 2 else 0) := by
    rcases (directed (q.indexed C.pool) A (q.terminals J)).eq_empty_or_nonempty with he|he
    · rw [he,card_empty]; exact Nat.zero_le _
    have hs : directed (q.indexed C.pool) A (q.terminals J) ⊆ q.ends J A := by
      rintro ⟨U,V⟩ hu
      obtain ⟨hu,hv,h₁⟩ := directed_mem.mp hu
      exact directed_mem.mpr ⟨hu,hv,(mem_usable.mp (q.indexed_pool_core hj.1
        (q.indexed_mono C.sub h₁))).2⟩
    have hc := card_le_card hs
    obtain ⟨p,r,ne,eq⟩ := q.string_ends hj.1 (q.rim_two hj) ha
    rw [eq,card_pair (fun h => ne (congrArg Prod.snd h))] at hc
    by_cases hn : A ∈ q.skippedStrings H J
    · rw [ite_eq_left hn]; omega
    obtain ⟨⟨Y,Z⟩,hy⟩ := he
    obtain ⟨hY,_,h₁⟩ := directed_mem.mp hy
    have h₂ : A ∈ C.liveStrings H := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hn⟩,Y,
      mem_inter.mpr ⟨hY,mem_inter.mpr ⟨(q.vertices_of_adj C.in_block h₁).1,
        (mem_inter.mp (component_sub ha hY)).2⟩⟩⟩
    rw [ite_eq_left h₂]; omega
  rw [C.hits_strings]
  refine (sum_le_sum h₀).trans ?_
  have hs : C.liveStrings H ⊆ q.strings J := (filter_subset _ _).trans sdiff_subset
  have ht : q.skippedStrings H J ⊆ q.strings J := filter_subset _ _
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    filter_mem_eq_inter,inter_eq_right.mpr ht,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    q.skipped_eq_omitted hj.1 h.1,poolOmitted,card_sdiff_of_subset h.1.sub]
  have := q.cycles_eq hj h.1
  omega

theorem live_pressure (hj : q.relevant J) (h : q.First H J) :
    2*(q.cycles J:ℝ) - (2*(Column.f:ℝ))*((C.liveStrings H).card + (q.cycles J:ℝ)) ≤ C.pressure := by
  have h₁ : (C.hits:ℝ) + 2*C.interior.card = 2*C.pool.card :=
    by exact_mod_cast C.hits_eq (mem_filter.mp hj.1).1
  have h₂ : (q.cycles J:ℝ) + C.tree.card ≤ C.pool.card := by exact_mod_cast C.captures hj
  have h₃ : (C.hits:ℝ) ≤ 2*((C.liveStrings H).card + (q.cycles J:ℝ)) :=
    by exact_mod_cast C.live_hits hj h
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  rw [pressure]
  change _ ≤ (1-(Column.f:ℝ))*C.hits + 2*(C.interior.card:ℝ) - 2*C.tree.card
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hf]

end CycleSet
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CycleSet.live_two
#print axioms Reservations.Bands.Region.Schedule.CycleSet.live_pressure
