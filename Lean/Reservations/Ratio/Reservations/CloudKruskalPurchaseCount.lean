import Reservations.CloudKruskalPurchase

/-! The quotient incurs exactly as many purchases as the number of
tree labels retained by the stagewise rank computation. -/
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
local notation "picks" => Assembly.Discount.Cutoff.Quotient.bought
local notation "oldSet" => Assembly.Discount.Cutoff.Quotient.old

theorem data_stage (hT : Bands.Greedy L.priorityKey T) (i : Fin L.m) :
    entireStage L T i = oldSet L T i := by
  ext e
  simp only [entireStage,Assembly.Discount.Cutoff.Quotient.old,allBills,mem_filter,mem_inter]
  exact and_congr_right fun h => (and_iff_right
    (subset_edgeFinset_of_isSpanningTree hT.tree h)).symm

variable (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) (valid : L.CablesValid A ext)
local notation "𝓕" => groupedPrefix L A ext i
local notation "𝓗" => contracted L T A ext i
local notation "𝓓" => entireStage L T i
local notation "𝓡" => (𝓓 \ W.shed A ext i)
local notation "𝓚" => quotient L A ext i
local notation "𝓨" => picks (W.order A ext i) (W.more A ext i)
variable {P : Fin n → Prop} {C : Piece n}

include hT in
private theorem extend_previous (p : Stable P (𝓗)) : Stable P (𝓕) := by
  have h : Stable P (L.pre i) := Stable.initial hT (L.pre_down _) fun a b he =>
    p a b (mem_union_left _ he)
  intro u v he
  rcases mem_union.mp he with old|cable
  · exact h _ _ old
  exact p _ _ (mem_union_right _ cable)

include hT in
private theorem full_previous (p : Stable P (𝓗)) (s : Stable P (𝓓)) : Stable P (L.allBills i) := by
  have h : Stable P (L.pre i ∪ L.allBills i) := by
    apply Stable.initial hT (stage_down L i)
    intro u v he
    obtain ⟨t,b⟩ := mem_inter.mp he
    rcases mem_union.mp b with pre|step
    · exact p _ _ (mem_union_left _ (mem_inter.mpr ⟨t,pre⟩))
    exact s _ _ (mem_filter.mpr ⟨t,(mem_filter.mp step).2⟩)
  exact fun a b he => h _ _ (mem_union_right _ he)

include hT valid in
private theorem retained_hit (p : Stable P (𝓕)) (s : Stable P (𝓡)) :
    Stable P (L.allBills i) := by
  have h : Stable P (𝓗) := fun u v he => p u v
    ((union_subset_union inter_subset_right Subset.rfl) he)
  apply full_previous hT h
  intro u v he
  have past : Stable P (𝓗 ∪ 𝓡) := fun a b hb =>
    (mem_union.mp hb).elim (h a b) (s a b)
  apply past.path
  rw [(W.prior_kept valid i).1]
  exact (edgeGraph_adj.mpr ⟨mem_union_right _ he,
    mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp (stage_sub _ he)).2⟩).reachable

include valid in
private theorem stable_previous (i : Fin L.m) :
    Stable (fun u => u ∈ L.U i ∪ L.V i) (groupedPrefix L A ext i) := by
  intro a b mem
  have no : s(a,b) ∉ L.touches i := by
    rcases mem_union.mp mem with he|he
    · exact L.pre_avoids he le_rfl rfl
    have hi : L.CablesValid (A.filter fun k => i < k) ext := fun k h =>
      valid k (mem_filter.mp h).1
    exact hi.misses he
  have aux {K : Piece n} (avoid : s(a,b) ∉ cutEdges K) : a ∈ K ↔ b ∈ K :=
    ⟨fun x => Classical.byContradiction fun y => avoid (mem_cutEdges_pair.mpr (.inl ⟨x,y⟩)),
      fun y => Classical.byContradiction fun x => avoid (mem_cutEdges_pair.mpr (.inr ⟨y,x⟩))⟩
  have left := aux (K:=L.U i) fun h => no (mem_union_left _ h)
  have right := aux (K:=L.V i) fun h => no (mem_union_right _ h)
  simp only [mem_union,left,right]

include hT valid in
private theorem retained_each (mem : C ∈ (𝓚).pieces) :
    ∃ e ∈ (𝓡).erase (W.plan.a i), e ∈ links L i C := by
  by_contra empty
  have part : C ∈ parts L i (𝓕) := mem
  obtain ⟨f,hf⟩ := (𝓚).touches C mem
  obtain ⟨a,ha,b,hb,rfl⟩ := ends_part hf
  let P : Fin n → Prop := (edgeGraph (𝓕)).Reachable b
  have away {z : Fin n} (hz : z ∈ L.U i ∪ L.V i) : ¬ P z := by
    intro reach
    exact disjoint_left.mp (members_rest L i)
      (((stable_previous valid i).path reach).mpr hz) (part_sub part hb)
  have prev : Stable P (𝓕) := by
    intro u v he
    by_cases eq : u = v
    · rw [eq]
    have path := (edgeGraph_adj.mpr ⟨he,eq⟩).reachable
    exact ⟨fun p => p.trans path,fun p => p.trans path.symm⟩
  have now : Stable P (𝓡) := by
    intro u v he
    have old : s(u,v) ∈ oldSet L T i := data_stage hT i ▸ (mem_sdiff.mp he).1
    have live := (mem_inter.mp old).2
    rcases classify (𝓕) live with link|⟨D,hD,link⟩
    · rcases mem_betweenEdges_pair.mp link with p|p
      · exact iff_of_false (away (mem_union_left _ p.1)) (away (mem_union_right _ p.2))
      exact iff_of_false (away (mem_union_right _ p.2)) (away (mem_union_left _ p.1))
    have other : s(u,v) ≠ W.plan.a i := by
      have sub := part_sub hD
      have no := (mem_union.mp link).elim (not_mate (mem_insert_self ..) sub)
        (not_mate (mem_insert_of_mem (mem_singleton_self _)) sub)
      intro eq
      rw [eq] at no
      exact no (Slot.original W i).pair
    obtain ⟨x,hx,y,hy,eq⟩ := ends_part link
    have out : ¬P y := by
      intro reach
      have dest : y ∈ C := by
        rw [part_of_mem part hb]
        exact mem_inter.mpr ⟨part_sub hD hy,spanAt_mem.mpr reach⟩
      have id := (part_of_mem hD hy).trans (part_of_mem part dest).symm
      exact empty ⟨_,mem_erase.mpr ⟨other,he⟩,id ▸ link⟩
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_of_false (away hx) out
    exact iff_of_false out (away hx)
  exact away ha ((W.retained_hit hT valid prev now a b
    (link_all (part_sub part) hf)).mpr .rfl)

include hT valid in
private theorem enough_retained (i : Fin L.m) :
    (picks (W.order A ext i) (W.more A ext i)).card ≤
      (entireStage L T i \ W.shed A ext i).card := by
  obtain ⟨a,_⟩ := (L.U_cell i).nonempty
  have : NeZero n := ⟨fun h => by have := a.isLt; omega⟩
  let K := quotient L A ext i
  let R := entireStage L T i \ W.shed A ext i
  choose! q hit belongs using fun C (hc : C ∈ K.pieces) => W.retained_each hT valid hc
  have inj : Set.InjOn q K.pieces := by
    intro C hC E hE eq
    exact K.separate _ hC _ hE _ (belongs C hC) (eq.symm ▸ belongs E hE)
  have sub : K.pieces.card ≤ (R.erase (W.plan.a i)).card :=
    card_le_card_of_injOn q (fun _ h => hit _ h) inj
  have mate : W.plan.a i ∈ R := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(W.in_tree i).1,(W.mate i).1⟩,?_⟩
    intro bad
    have mem := Multiset.mem_toFinset.mp (mem_filter.mp (W.shed_sub _ _ _ bad)).1
    have unique : (W.plan.G + copies univ W.plan.a + copies univ W.plan.b).Nodup := by
      rw [←Incidence.Plan.full,W.full]
      exact T.nodup
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp
      (Multiset.nodup_add.mp unique).1).2.2 mem (mem_copies.mpr ⟨_,mem_univ _,rfl⟩)
  rw [(W.purchased A ext i).count_all]
  exact (Nat.add_le_add_right sub _).trans_eq (card_erase_add_one mate)

include hT in
private theorem purchased_components (i : Fin L.m) :
    numComp (contracted L T A ext i ∪ entireStage L T i) =
      numComp (contracted L T A ext i ∪ picks (W.order A ext i) (W.more A ext i)) := by
  let H := contracted L T A ext i
  let S := picks (W.order A ext i) (W.more A ext i)
  let D := entireStage L T i
  have bills : D ⊆ L.allBills i := fun _ h =>
    mem_filter.mpr ⟨stage_sub _ h,(mem_filter.mp h).2⟩
  have same (P : Fin n → Prop) : Stable P (H ∪ D) ↔ Stable P (H ∪ S) := by
    constructor
    · intro p u v h
      rcases mem_union.mp h with he|he
      · exact p _ _ (mem_union_left _ he)
      have prev : Stable P H := fun a b h => p a b (mem_union_left _ h)
      have now : Stable P D := fun a b h => p a b (mem_union_right _ h)
      exact full_previous hT prev now _ _ ((W.purchased A ext i).valid he)
    intro p u v h
    rcases mem_union.mp h with he|he
    · exact p _ _ (mem_union_left _ he)
    have prev : Stable P H := fun a b h => p a b (mem_union_left _ h)
    have now : Stable P S := fun a b h => p a b (mem_union_right _ h)
    exact purchase_covers (F:=groupedPrefix L A ext i) (incl:=subset_union_left)
      (W.purchased A ext i) (extend_previous hT prev) now _ _ (bills he)
  have path (F : Labels n) (a : Fin n) : Stable ((edgeGraph F).Reachable a) F := by
    intro u v h
    by_cases eq : u = v
    · rw [eq]
    have p := (edgeGraph_adj.mpr ⟨h,eq⟩).reachable
    exact ⟨fun q => q.trans p,fun q => q.trans p.symm⟩
  apply numComp_eq_of_reachable_eq
  funext a b
  apply propext
  exact ⟨fun h => (((same _).mpr (path (H ∪ S) a)).path h).mp (.refl _),
    fun h => (((same _).mp (path (H ∪ D) a)).path h).mp (.refl _)⟩

include hT valid in
private theorem enough_purchased (i : Fin L.m) :
    (entireStage L T i \ W.shed A ext i).card ≤
      (picks (W.order A ext i) (W.more A ext i)).card := by
  let H := contracted L T A ext i
  let S := picks (W.order A ext i) (W.more A ext i)
  have sub : S ⊆ L.allBills i := (W.purchased A ext i).valid
  have sep : Disjoint H S := by
    refine disjoint_left.mpr fun e h s => contracted_misses valid h ?_
    exact (L.stage_spec (mem_filter.mp (sub s)).2).1.2
  have high : L.CablesValid (A.filter fun k => i < k) ext :=
    fun k hk => valid k (mem_filter.mp hk).1
  have hf : H ∪ S ⊆ TSPGap.edgeFinset n :=
    union_subset (union_subset (inter_subset_right.trans (filter_subset _ _))
      (high.subset _)) (sub.trans (filter_subset _ _))
  obtain ⟨K,hK⟩ := Paths.Graphic.greedy (H:=H) (B:=S) hf Subset.rfl Subset.rfl (fun _ => 0)
  have eq := hK.toForest.relative hf subset_union_left subset_union_right hK.pre hK.all sep
  have prior := (W.prior_kept valid i).2
  rw [Paths.Graphic.rank,W.purchased_components (A:=A) (ext:=ext) hT] at prior
  change _ = Paths.Graphic.rank H S at prior
  exact Nat.cast_le (α:=ℝ) |>.mp (prior.trans_le
    (eq.symm.trans_le (Nat.cast_le.mpr (card_le_card inter_subset_right))))

include hT valid in
theorem order_count (i : Fin L.m) :
    (picks (W.order A ext i) (W.more A ext i)).card + (W.shed A ext i).card =
      (oldSet L T i).card := by
  rw [← data_stage hT i,le_antisymm (W.enough_retained hT valid i) (W.enough_purchased hT valid i)]
  exact card_sdiff_add_card_eq_card (fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1)

#print axioms Reservations.Bands.Schedules.Realized.order_count

end Reservations.Bands.Schedules.Realized

