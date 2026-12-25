import Reservations.CloudKruskalShed

/-! Each omitted secondary attachment accounts for exactly one rank
increment supplied by active connectors across the top pieces.
The rank remaining after each stage telescopes to zero. -/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}

namespace Realized

def stageBase (L : d.Schedules hx) (T : Labels n) (l : ℤ) (r : ℕ) :=
  T.filter fun e => d.band e < d.s l ∨ d.band e = d.s l ∧ L.stage e ≤ r

theorem stage_initial (L : d.Schedules hx) (hT : Bands.Greedy L.priorityKey T) (l : ℤ) :
    stageBase L T l 0 = T ∩ L.lowPrefix (d.s (l+1)) := by
  ext e
  simp only [stageBase,mem_inter,mem_filter,lowPrefix,low]
  apply and_congr_right
  intro ht
  have h := subset_edgeFinset_of_isSpanningTree hT.tree ht
  have lim := d.strict_price (show l < l+1 by omega)
  constructor
  · intro p
    refine ⟨⟨h,d.band_lt.mp (lt_of_le_of_lt ?_ lim)⟩,?_⟩
    · exact p.elim (fun h => h.le) (fun h => h.1.le)
    rcases p with p|p
    · exact .inr (by rw [d.succ]; exact mul_lt_mul_of_pos_left p (by norm_num))
    exact .inl (by omega)
  rintro ⟨⟨_,he⟩,a|a⟩
  · have le : d.band e ≤ d.s l := by
      have u := d.band_lt.mpr he
      by_cases pos : 0 < c e
      · rw [Bands.band.eq_def d e,ite_eq_left pos] at u ⊢
        have lt := d.strict_price.lt_iff_lt.mp u
        exact d.monotone (by omega)
      rw [Bands.band.eq_def d e,ite_eq_right pos]
      exact (d.positive l).le
    exact le.lt_or_eq.imp_right fun h => ⟨h,a.le⟩
  rw [d.succ] at a
  exact .inl (lt_of_mul_lt_mul_left a (by norm_num))

theorem stage_at (hT : Bands.Greedy L.priorityKey T) (i : Fin L.m) :
    stageBase L T (L.site i).level i.val = T ∩ L.pre i := by
  ext e
  simp only [stageBase,mem_inter,pre,mem_filter]
  exact and_congr_right fun h => (and_iff_right
    (subset_edgeFinset_of_isSpanningTree hT.tree h)).symm

theorem stage_step (L : d.Schedules hx) (T : Labels n) (l : ℤ) (i : Fin L.m) :
    stageBase L T l (i.val+1) =
      if (L.site i).level = l then stageBase L T l i.val ∪ entireStage L T i
      else stageBase L T l i.val := by
  ext e
  have step (h : L.stage e = i.val+1) := (L.stage_spec h).1.1
  split
  · rename_i eq
    subst l
    simp only [stageBase,entireStage,mem_union,mem_filter]
    constructor
    · rintro ⟨he,h|⟨eq,h⟩⟩
      · exact .inl ⟨he,.inl h⟩
      rcases h.eq_or_lt with h|h
      · exact .inr ⟨he,h⟩
      exact .inl ⟨he,.inr ⟨eq,Nat.le_of_lt_succ h⟩⟩
    rintro (⟨he,h|⟨eq,h⟩⟩|⟨he,h⟩)
    · exact ⟨he,.inl h⟩
    · exact ⟨he,.inr ⟨eq,Nat.le_succ_of_le h⟩⟩
    exact ⟨he,.inr ⟨step h,h.le⟩⟩
  rename_i ne
  simp only [stageBase,mem_filter]
  exact and_congr_right fun _ => or_congr_right <|
    and_congr_right fun eq => ⟨fun h => h.eq_or_lt.elim
      (fun hit => (ne (d.strict_price.injective ((step hit).symm.trans eq))).elim)
      Nat.le_of_lt_succ,Nat.le_succ_of_le⟩

theorem cables_fade (hT : Bands.Greedy L.priorityKey T) (valid : L.CablesValid A ext)
    (l : ℤ) (r : ℕ) {F : Labels n} (sub : stageBase L T l r ⊆ F) :
    numComp (F ∪ L.cables A ext l) =
      numComp (F ∪ L.cables (A.filter fun k => r < k.val) ext l) := by
  apply numComp_eq_of_reachable_eq
  funext a b
  apply propext
  have incl : L.cables (A.filter fun k => r < k.val) ext l ⊆ L.cables A ext l :=
    image_mono ext (filter_subset_filter _ (filter_subset _ _))
  refine ⟨?_,fun h => h.mono (edgeGraph_mono (union_subset_union Subset.rfl incl))⟩
  intro h
  let G := edgeGraph (F ∪ L.cables (A.filter fun k => r < k.val) ext l)
  apply Bands.propagate_reachable h (fun z => G.Reachable a z) (.refl _)
  intro u v reach edge
  apply reach.trans
  obtain ⟨he,ne⟩ := edgeGraph_adj.mp edge
  rcases mem_union.mp he with he|he
  · exact (edgeGraph_adj.mpr ⟨mem_union_left _ he,ne⟩).reachable
  obtain ⟨j,hj,eq⟩ := mem_image.mp he
  obtain ⟨mem,lev⟩ := mem_filter.mp hj
  rcases lt_or_ge r j.val with lt|le
  · exact (edgeGraph_adj.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem,lt⟩,lev⟩,eq⟩),ne⟩).reachable
  have inside := (valid j mem).1
  rw [eq] at inside
  have ins := (mem_insideEdges.mp inside).2
  have via := L.pre_reach_C (ins u (Sym2.mem_mk_left _ _)) (ins v (Sym2.mem_mk_right _ _))
  rw [← hT.prefix_reach _ (L.pre_down j),← stage_at hT j,lev] at via
  refine via.mono (edgeGraph_mono (Subset.trans ?_ (sub.trans subset_union_left)))
  intro e he
  have hh := mem_filter.mp he
  exact mem_filter.mpr ⟨hh.1,hh.2.imp_right fun h => ⟨h.1,h.2.trans le⟩⟩

theorem stage_terminal (hT : Bands.Greedy L.priorityKey T) (valid : L.CablesValid A ext)
    (l : ℤ) : Paths.Graphic.rank (stageBase L T l L.m) (L.cables A ext l) = 0 := by
  rw [Paths.Graphic.rank,cables_fade hT valid l L.m Subset.rfl,
    show A.filter (fun k => L.m < k.val) = ∅ from
      filter_eq_empty_iff.mpr (fun k _ => (not_lt.mpr k.isLt.le))]
  simp [cables]

variable (W : Realized L T)
theorem shed_one (hT : Bands.Greedy L.priorityKey T) (valid : L.CablesValid A ext)
    (i : Fin L.m) :
    let K := T ∩ L.pre i
    let D := entireStage L T i
    let X := L.cables A ext (L.site i).level
    ((W.shed A ext i).card:ℝ) = Paths.Graphic.rank K X - Paths.Graphic.rank (K ∪ D) X := by
  intro K D X
  have clear : Disjoint K D :=
    disjoint_left.mpr fun _ h a => stage_apart a (mem_inter.mp h).2
  have sub : W.shed A ext i ⊆ D := fun _ h =>
    (mem_sdiff.mp (mem_inter.mp h).2).1
  have count (E : Labels n) (h : E ⊆ T) : (E.card:ℝ) + numComp E = n := by
    exact_mod_cast card_add_numComp_of_isAcyclic
      (h.trans (subset_edgeFinset_of_isSpanningTree hT.tree))
      (isAcyclic_of_subset h (isAcyclic_edgeGraph_of_isSpanningTree hT.tree))
  have one := count K inter_subset_left
  have all := count (K ∪ D) (union_subset inter_subset_left (filter_subset _ _))
  rw [card_union_of_disjoint clear,Nat.cast_add] at all
  have pay : ((D \ W.shed A ext i).card:ℝ) = Paths.Graphic.rank
      (K ∪ L.cables (A.filter fun k => i.val < k.val) ext (L.site i).level) D :=
    (W.prior_kept valid i).2
  rw [Paths.Graphic.rank,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    union_right_comm] at pay
  have first : stageBase L T (L.site i).level i.val ⊆ K := (stage_at hT i).subset
  unfold X
  rw [Paths.Graphic.rank,Paths.Graphic.rank,cables_fade hT valid _ _ first,
    cables_fade hT valid _ _ (first.trans (subset_union_left (s₂:=D)))]
  linarith only [one,all,pay]

theorem shed_total (hT : Bands.Greedy L.priorityKey T) (valid : L.CablesValid A ext) (l : ℤ) :
    (∑ i ∈ univ.filter (fun i => (L.site i).level = l), ((W.shed A ext i).card:ℝ)) =
      Paths.Graphic.rank (T ∩ L.lowPrefix (d.s (l+1))) (L.cables A ext l) := by
  let f := fun r => Paths.Graphic.rank (stageBase L T l r) (L.cables A ext l)
  have tel : (∑ i : Fin L.m, (f i.val - f (i.val+1))) = f 0 - f L.m := by
    rw [Fin.sum_univ_eq_sum_range (fun r => f r - f (r+1)),sum_range_sub']
  have eq : f 0 = Paths.Graphic.rank (T ∩ L.lowPrefix (d.s (l+1))) (L.cables A ext l) := by
    dsimp only [f]
    rw [stage_initial L hT l]
  have endeq : f L.m = 0 := stage_terminal hT valid l
  rw [eq,endeq,sub_zero] at tel
  rw [sum_filter,←tel]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [stage_step L T l i]
  split
  · rename_i e
    subst l
    rw [stage_at hT i]
    exact W.shed_one hT valid i
  exact (sub_self _).symm

end Realized
end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.Realized.shed_total
