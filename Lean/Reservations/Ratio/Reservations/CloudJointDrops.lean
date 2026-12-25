import Reservations.CloudJointTrees
import Reservations.CloudKruskalCableOrder

/-! # Deterministic cable omissions

Use the initial forest, the requests before and after each planned
insertion, and the full candidate set. The explicit scan makes one
predecessor query per candidate label. The price and replay conclusions
match Local.exchange for this particular selection. -/
namespace Reservations.Bands.Schedules.Realized.CableOrder
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic
set_option maxHeartbeats 2200000
set_option maxRecDepth 7600
variable {n : ℕ} {α : Type} [LinearOrder α] {I : Finset α} {F H : Labels n}
  {E : α → Label n} {P : α → Labels n}

def requests (I : Finset α) (E : α → Label n) (P : α → Labels n) (H : Labels n) :=
  insert H (I.biUnion fun a => {frame I E P a,insert (E a) (frame I E P a)})

def selected (I : Finset α) (E : α → Label n) (P : α → Labels n) (H F : Labels n) :=
  Scan.build (requests I E P H) (F ∪ I.image E)

def dropped (I : Finset α) (E : α → Label n) (P : α → Labels n) (H F : Labels n) :=
  F \ (selected I E P H F \ I.image E)

theorem request_count :
    (requests I E P H).card ≤ 2*I.card + 1 := by
  have cap := card_biUnion_le (s:=I) (t:=fun a =>
    ({frame I E P a,insert (E a) (frame I E P a)} : Finset (Labels n)))
  have two : ∀ a ∈ I, ({frame I E P a,insert (E a) (frame I E P a)} :
      Finset (Labels n)).card ≤ 2 := fun _ _ => card_le_two
  unfold requests
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply cap.trans
  simpa [mul_comm] using sum_le_sum two

theorem query_count :
    (Scan.queries (Scan.chainKey (requests I E P H) Scan.number) (F ∪ I.image E)).card ≤
      F.card + I.card := by
  rw [Scan.query_count]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

variable (L₀ : Local I E P H F)
include L₀

theorem Local.scan_tree :
    let K := selected I E P H F
    Forest K (F ∪ I.image E) ∧ H ⊆ K ∧ I.image E ⊆ K ∧
      ∀ a ∈ I, spans K (frame I E P a) := by
  let K := selected I E P H F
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
  obtain ⟨tree,sp⟩ := Scan.basis L₀.labels incl co
  have sat (D) (h : D ∈ S) : spans K D := sp _ (mem_insert_of_mem h)
  have core := tree.contains L₀.labels (L₀.small.trans subset_union_left)
    (sp H (mem_insert_self ..)) (isAcyclic_of_subset L₀.small L₀.forest)
  refine ⟨tree,core,?_,fun a ha => sat _ (both a ha).1⟩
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

theorem Local.scan_exchange :
    let Q := dropped I E P H F
    Q ⊆ F \ H ∧
      (I.card:ℝ) = Paths.Graphic.rank F (I.image E) + Q.card ∧
      (∀ u v, s(u,v) ∈ F → (edgeGraph ((F \ Q) ∪ I.image E)).Reachable u v) ∧
      ∀ a ∈ I, ∀ u v, s(u,v) ∈ P a →
        (edgeGraph ((F \ Q) ∪ earlier I E a)).Reachable u v := by
  obtain ⟨tree,core,all,prior⟩ := L₀.scan_tree
  unfold dropped
  generalize selected I E P H F = K at tree core all prior ⊢
  let R := K \ I.image E
  let Q := F \ R
  have keep : R ⊆ F := fun _ h =>
    (mem_union.mp (tree.sub (mem_sdiff.mp h).1)).resolve_right (mem_sdiff.mp h).2
  have eq : F \ Q = R := by
    ext e
    simp only [Q,mem_sdiff]
    exact ⟨fun h => by_contra fun bad => h.2 ⟨h.1,bad⟩,fun h => ⟨keep h,fun p => p.2 h⟩⟩
  have Fsub := subset_union_left.trans L₀.labels
  refine ⟨?_,?_,?_,?_⟩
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

end Reservations.Bands.Schedules.Realized.CableOrder
#print axioms Reservations.Bands.Schedules.Realized.CableOrder.Local.scan_exchange
