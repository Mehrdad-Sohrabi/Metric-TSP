import Reservations.CloudKruskalBandPayment

/-! A static order of tests and their prerequisite paths. At each
band all active cables are inserted in this order before completing
the final tree. The omitted labels depend only on the data and
activity in that band. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}
open Spokes
structure CableOrder (L : d.Schedules hx) (T : Labels n) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (h : ℝ) (prior : ℤ → Fin L.m → Labels n) : Prop where
  lo : ∀ j i, T ∩ L.lowPrefix (ceiling d j h) ⊆ prior j i
  hi : ∀ j i, prior j i ⊆ T ∩ L.lowPrefix (d.s (j+1))
  mono : ∀ j, Monotone (prior j)
  cut : ∀ i ∈ A, ∃ f : Fin n → Prop,
    (∃ u v, ext i = s(u,v) ∧ f u ∧ ¬f v) ∧
    (∀ u v, s(u,v) ∈ prior (L.site i).level i → (f u ↔ f v)) ∧
    ∀ k ∈ A, k < i → (L.site k).level = (L.site i).level →
      ∀ u v, ext k = s(u,v) → (f u ↔ f v)

namespace CableOrder
variable {α : Type} [LinearOrder α] {I : Finset α} {F H : Labels n}
  {E : α → Label n} {P : α → Labels n} {a b : α}

def earlier (I : Finset α) (E : α → Label n) (a : α) :=
  (I.filter fun t => t < a).image E

def frame (I : Finset α) (E : α → Label n) (P : α → Labels n) (a : α) :=
  P a ∪ earlier I E a

structure Local (I : Finset α) (E : α → Label n) (P : α → Labels n) (H F : Labels n) : Prop where
  small : H ⊆ F
  forest : (edgeGraph F).IsAcyclic
  labels : F ∪ I.image E ⊆ TSPGap.edgeFinset n
  prior : ∀ a ∈ I, H ⊆ P a ∧ P a ⊆ F
  mono : Monotone P
  cut : ∀ a ∈ I, ∃ u v, E a = s(u,v) ∧ ¬ (edgeGraph (frame I E P a)).Reachable u v

variable (L₀ : Local I E P H F)
include L₀
theorem Local.later (ha : a ∈ I) (lt : a < b) :
    insert (E a) (frame I E P a) ⊆ frame I E P b := by
  apply insert_subset
  · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha,lt⟩))
  exact union_subset_union (L₀.mono lt.le) (image_mono E fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans lt⟩)

theorem Local.fresh (ha : a ∈ I) : E a ∉ frame I E P a := by
  obtain ⟨u,v,eq,no⟩ := L₀.cut a ha
  intro hit
  rw [eq] at hit
  by_cases h : u = v
  · exact no (h ▸ SimpleGraph.Reachable.refl _)
  exact no (edgeGraph_adj.mpr ⟨hit,h⟩).reachable

theorem Local.inject : Set.InjOn E I := by
  intro a ha b hb eq
  rcases lt_trichotomy a b with lt|rfl|lt
  · exact (L₀.fresh hb (eq ▸ L₀.later ha lt (mem_insert_self ..))).elim
  · rfl
  exact (L₀.fresh ha (eq.symm ▸ L₀.later hb lt (mem_insert_self ..))).elim

theorem Local.chain_tree :
    ∃ K, Forest K (F ∪ I.image E) ∧ H ⊆ K ∧ I.image E ⊆ K ∧
      ∀ a ∈ I, spans K (frame I E P a) := by
  let S := I.biUnion fun a => {frame I E P a,insert (E a) (frame I E P a)}
  have both (a) (ha : a ∈ I) : frame I E P a ∈ S ∧ insert (E a) (frame I E P a) ∈ S :=
    ⟨mem_biUnion.mpr ⟨a,ha,mem_insert_self ..⟩,mem_biUnion.mpr
      ⟨a,ha,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have between (A) (h : A ∈ S) : ∃ a ∈ I, frame I E P a ⊆ A ∧ A ⊆ insert (E a) (frame I E P a) := by
    obtain ⟨a,ha,g⟩ := mem_biUnion.mp h
    refine ⟨a,ha,?_⟩
    rcases mem_insert.mp g with rfl|g
    · exact ⟨Subset.rfl,subset_insert ..⟩
    rw [mem_singleton.mp g]
    exact ⟨subset_insert ..,Subset.rfl⟩
  have prior (A) (h : A ∈ S) : H ⊆ A ∧ A ⊆ F ∪ I.image E := by
    obtain ⟨a,ha,lo,hi⟩ := between A h
    refine ⟨(L₀.prior _ ha).1.trans (subset_union_left.trans lo),hi.trans ?_⟩
    refine insert_subset (mem_union_right _ (mem_image_of_mem _ ha)) ?_
    exact union_subset_union (L₀.prior _ ha).2 (image_mono E (filter_subset _ _))
  have co : comparable (insert H S) := by
    intro A ha' B hB
    rcases mem_insert.mp ha' with rfl|hA
    · rcases mem_insert.mp hB with rfl|hB
      · exact .inl Subset.rfl
      exact .inl (prior _ hB).1
    rcases mem_insert.mp hB with rfl|hB
    · exact .inr (prior _ hA).1
    obtain ⟨a,ha,lo,hi⟩ := between A hA
    obtain ⟨b,hb,lo',hi'⟩ := between B hB
    rcases lt_trichotomy a b with lt|rfl|lt
    · exact .inl (hi.trans ((L₀.later ha lt).trans lo'))
    · by_cases e : E a ∈ A
      · exact .inr (hi'.trans (insert_subset e lo))
      exact .inl (Subset.trans (fun f h => (mem_insert.mp (hi h)).resolve_left
        (fun eq => e (eq ▸ h))) lo')
    exact .inr (hi'.trans ((L₀.later hb lt).trans lo))
  have incl : ∀ A ∈ insert H S, A ⊆ F ∪ I.image E := by
    intro A hA
    rcases mem_insert.mp hA with rfl|hA
    · exact L₀.small.trans subset_union_left
    exact (prior _ hA).2
  obtain ⟨K,tree,sp⟩ := chain L₀.labels (mem_insert_self _ (insert H S))
    (fun A hA => (mem_insert.mp hA).elim (fun eq => eq.subset)
      (incl A)) (adjoin co incl)
  have sat (D) (h : D ∈ S) : spans K D := sp _ (mem_insert_of_mem (mem_insert_of_mem h))
  have core := tree.contains L₀.labels (L₀.small.trans subset_union_left)
    (sp H (mem_insert_of_mem (mem_insert_self ..))) (isAcyclic_of_subset L₀.small L₀.forest)
  refine ⟨K,tree,core,?_,fun a ha => sat _ (both a ha).1⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  by_contra missing
  have path := sat _ (both a ha).2
  unfold spans at path
  obtain ⟨u,v,eq,no⟩ := L₀.cut a ha
  have move : (edgeGraph (insert (E a) (frame I E P a))).Reachable u v := by
    have ne : u ≠ v := by rintro rfl;exact no (.refl _)
    exact (edgeGraph_adj.mpr ⟨eq ▸ mem_insert_self _ _,ne⟩).reachable
  rw [← path] at move
  apply no
  have sub : K ∩ insert (E a) (frame I E P a) ⊆ frame I E P a := by
    intro e h
    exact (mem_insert.mp (mem_inter.mp h).2).resolve_left
      (fun eq => missing (eq ▸ (mem_inter.mp h).1))
  exact move.mono (edgeGraph_mono sub)

theorem Local.exchange :
    ∃ Q ⊆ F \ H,
      (I.card:ℝ) = Paths.Graphic.rank F (I.image E) + Q.card ∧
      (∀ u v, s(u,v) ∈ F → (edgeGraph ((F \ Q) ∪ I.image E)).Reachable u v) ∧
      ∀ a ∈ I, ∀ u v, s(u,v) ∈ P a →
        (edgeGraph ((F \ Q) ∪ earlier I E a)).Reachable u v := by
  obtain ⟨K,tree,core,all,prior⟩ := L₀.chain_tree
  let R := K \ I.image E
  let Q := F \ R
  have keep : R ⊆ F := fun _ h =>
    (mem_union.mp (tree.sub (mem_sdiff.mp h).1)).resolve_right (mem_sdiff.mp h).2
  have eq : F \ Q = R := by
    ext e
    simp only [Q,mem_sdiff]
    exact ⟨fun h => by_contra fun bad => h.2 ⟨h.1,bad⟩,fun h => ⟨keep h,fun p => p.2 h⟩⟩
  have Fsub := subset_union_left.trans L₀.labels
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨inF,out⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨inF,fun h => out (mem_sdiff.mpr ⟨core h,?_⟩)⟩
    intro hit
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hit
    exact L₀.fresh ha (mem_union_left _ ((L₀.prior _ ha).1 h))
  · have before := (show Forest F F from ⟨Subset.rfl,L₀.forest,rfl⟩).count Fsub
    have after := tree.count L₀.labels
    have left : (Q.card:ℝ) + R.card = F.card := by
      exact_mod_cast card_sdiff_add_card_eq_card keep
    have right : (R.card:ℝ) + I.card = K.card := by
      rw [← card_image_iff.mpr L₀.inject]
      exact_mod_cast card_sdiff_add_card_eq_card all
    unfold Paths.Graphic.rank
    linarith only [before,after,left,right]
  · intro u v he
    rw [eq,show R ∪ I.image E = K from sdiff_union_of_subset all,tree.reach]
    exact (edgeGraph_adj.mpr ⟨mem_union_left _ he,mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp (Fsub he)).2⟩).reachable
  intro a ha u v he
  rw [eq]
  have sub : K ∩ frame I E P a ⊆ R ∪ earlier I E a := by
    intro e hit
    obtain ⟨chosen,member⟩ := mem_inter.mp hit
    by_cases inE : e ∈ I.image E
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp inE
      rcases lt_trichotomy b a with lt|rfl|lt
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hb,lt⟩))
      · exact (L₀.fresh ha member).elim
      exact (L₀.fresh hb (L₀.later ha lt (mem_insert_of_mem member))).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨chosen,inE⟩)
  have step : (edgeGraph (K ∩ frame I E P a)).Reachable u v := by
    rw [show (edgeGraph (K ∩ frame I E P a)).Reachable = _ from prior a ha]
    exact (edgeGraph_adj.mpr ⟨mem_union_left _ he,mt Sym2.mk_isDiag_iff.mpr
      (mem_filter.mp (Fsub ((L₀.prior _ ha).2 he))).2⟩).reachable
  exact step.mono (edgeGraph_mono sub)

end CableOrder
end Reservations.Bands.Schedules.Realized
