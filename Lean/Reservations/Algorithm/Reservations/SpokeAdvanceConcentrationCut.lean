import Reservations.SpokeAdvanceConcentration
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The part of the mass above two at the early threshold remains
available when components merge. Each live pair can spend its mass
only once, and each surviving component pays one cut of size two. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early.Concentration
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 450000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}
variable {B : Finset (Piece n)}

def touched (L : d.Schedules hx) (j : ℤ) := (row L j).biUnion (group L)

def heavy (L : d.Schedules hx) (j : ℤ) :=
  (touched L j).filter fun K => 2 < totalAt L j K

theorem total_levy (L : d.Schedules hx) (j : ℤ) :
    ∑ i ∈ row L j, levy L i = ∑ K ∈ heavy L j, (totalAt L j K - 2) := by
  have h (i : Fin L.m) (hi : i ∈ row L j) :
      levy L i = ∑ K ∈ touched L j, (amount L i K - share L i K) := by
    rw [levy,← amount_total,usable,← sum_sub_distrib]
    refine sum_subset (subset_biUnion_of_mem _ hi) fun K _ hk => ?_
    rw [share,amount_zero hk,zero_mul,sub_zero]
  rw [sum_congr rfl h,sum_comm,heavy,sum_filter]
  refine sum_congr rfl fun K _ => ?_
  rw [sum_sub_distrib,share_total]
  change totalAt L j K - min (totalAt L j K) 2 = _
  split
  next h => rw [min_eq_right h.le]
  next h => rw [min_eq_left (not_lt.mp h),sub_self]

theorem follow (w : during d j t) (hk : K ∈ touched L j) :
    Located L j t (part L t K) ∧ K ⊆ part L t K ∧
      ∀ C ∈ L.clear t, Disjoint (compVerts C) (part L t K) := by
  obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
  obtain ⟨A,hA,he⟩ := mem_image.mp hk
  have hs := (mem_filter.mp hA).1
  obtain ⟨hf,u,hu,v,hv,hne,price⟩ := mem_filter.mp hs
  have hl := in_row.mp hi
  have hb : base L i < t := by rw [base,hl]; exact w.1
  have cell : d.Cell j A := by
    rw [← hl]
    exact ((L.site i).mem_children.mp ((L.localPlan _).final_sub hf)).1
  have eq : K = spanAt (L.lowPrefix (base L i)) u := he.symm.trans (part_at hs hu)
  have sub : K ⊆ spanAt (L.lowPrefix t) u := by
    rw [eq]
    exact fun z hz => spanAt_mem.mpr ((spanAt_mem.mp hz).mono
      (edgeGraph_mono (prefix_mono L hb.le)))
  have ne : K.Nonempty := ⟨u,by rw [eq]; exact spanAt_mem.mpr (SimpleGraph.Reachable.refl _)⟩
  have out : part L t K = spanAt (L.lowPrefix t) u := by
    rw [part,dite_eq_left ne]
    exact congrArg compVerts
      (SimpleGraph.ConnectedComponent.sound (spanAt_mem.mp (sub ne.choose_spec)).symm)
  rw [out]
  refine ⟨⟨i,A,hl,hf,part_eq w.band hl cell hu⟩,sub,?_⟩
  intro C hC
  have link : (edgeGraph (RecursiveTSP.Price.low c t)).Adj u v :=
    edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp hne⟩,price.trans_lt hb⟩,hne⟩
  refine disjoint_left.mpr fun y hy hy' => ?_
  have path := (spanAt_mem.mp hy').symm.mono (edgeGraph_mono
    (show L.lowPrefix t ⊆ RecursiveTSP.Price.low c t from filter_subset _ _))
  have touch := (path.trans link.reachable).symm
  have hc : v ∈ compVerts C :=
    mem_compVerts.mpr ((SimpleGraph.ConnectedComponent.sound touch).trans (mem_compVerts.mp hy))
  rcases mem_union.mp hv with hv|hv
  · exact disjoint_left.mp (L.clear_side hC (w.band.active hl) (mem_insert_self ..)) hc hv
  exact disjoint_left.mp
    (L.clear_side hC (w.band.active hl) (mem_insert_of_mem (mem_singleton_self _))) hc hv

theorem received (L : d.Schedules hx) (i : Fin L.m) (sub : ∀ U ∈ B, U ⊆ K) :
    (∑ U ∈ B, amount L i U) ≤ pairSum x (Both L i) K := by
  let R := L.site i
  let s := L.step i
  let F := (positive L i).filter (fun V => part L (base L i) V ∈ B)
  have cover : F ⊆ R.children := by
    intro V hv
    have g := (mem_filter.mp (mem_filter.mp hv).1).1
    exact (L.localPlan R).final_sub (mem_filter.mp g).1
  have eq : (∑ U ∈ B, amount L i U) = ∑ V ∈ F, R.load s V := by
    rw [← sum_fiberwise_of_maps_to (s:=F) (t:=B) (g:=part L (base L i))
      (fun V hv => (mem_filter.mp hv).2)]
    refine sum_congr rfl fun U hu => ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext V
    simp only [F,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have inside : F.biUnion id ⊆ K := by
    intro z hz
    obtain ⟨V,hv,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hp,hk⟩ := mem_filter.mp hv
    apply sub _ hk
    rw [part_at (mem_filter.mp hp).1 hz]
    exact spanAt_mem.mpr (SimpleGraph.Reachable.refl _)
  rw [eq,Both,pairSum_union_left x _ (show Disjoint (L.U i) (L.V i) from
    Bands.Region.Step.disjoint_uv (L.avail i))]
  refine le_trans ?_ (add_le_add (right_sub (U:=L.U i) hx inside)
    (right_sub (U:=L.V i) hx inside))
  rw [← R.union_mass _ cover,← R.union_mass _ cover,← sum_add_distrib]
  exact sum_le_sum fun _ hv => add_le_add
    (link_le (i:=i) ((L.avail i).sub (L.avail i).left) (cover hv))
    (link_le (i:=i) ((L.avail i).sub (L.avail i).right) (cover hv))

theorem received_cut (w : Band d j t) (z : Located L j t K)
    (sub : ∀ U ∈ B, U ⊆ K) :
    (∑ U ∈ B, totalAt L j U) ≤ cutSum x K := by
  have dis : (row L j : Set (Fin L.m)).PairwiseDisjoint (Both L) :=
    fun _ hi _ hr h => Early.pairwise (in_row.mp hi) (in_row.mp hr) h
  have comp : (row L j).biUnion (Both L) ⊆ Kᶜ := by
    intro a ha
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    exact mem_compl.mpr (disjoint_left.mp (z.free w (w.active (in_row.mp hi))) ha)
  rw [cutSum_eq_pairSum,pairSum_comm]
  have hle : pairSum x ((row L j).biUnion (Both L)) K ≤ pairSum x Kᶜ K :=
    sum_le_sum_of_subset_of_nonneg comp fun _ _ _ => sum_nonneg fun _ _ => hx.1 _
  refine le_trans ?_ hle
  unfold totalAt
  rw [sum_comm,pairSum,sum_biUnion dis]
  exact sum_le_sum fun i _ => received L i sub

theorem merged (w : during d j t) (z : Located L j t K)
    (sub : ∀ U ∈ B, U ∈ touched L j ∧ part L t U = K) :
    (∑ U ∈ B, (totalAt L j U - 2)) ≤ Grid.excess x K := by
  rw [Grid.excess,ite_eq_right (z.proper w.band)]
  rcases B.eq_empty_or_nonempty with he|hn
  · rw [he,sum_empty]
    exact sub_nonneg.mpr (hx.2.2 _ z.nonempty (z.proper w.band))
  have h : ∀ U ∈ B, U ⊆ K := by
    intro U hu
    rw [← (sub U hu).2]
    exact (follow w (sub U hu).1).2.1
  have cnt : (1:ℝ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card from card_pos.mpr hn)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [received_cut w.band z h,cnt]

theorem rent_paid (hT : Bands.Greedy L.priorityKey T) (w : during d j t) :
    ∃ B O, L.PrefixPieces T t B O ∧
      L.clearPrice t / 2 + (∑ i ∈ row L j, levy L i)/2 ≤ prefixRent c x t B O := by
  let A := heavy L j
  have sub : A ⊆ touched L j := filter_subset _ _
  have loc : ∀ K ∈ A.image (part L t), Located L j t K := by
    intro K hK
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hK
    exact (follow w (sub hU)).1
  refine Persistence.clear_plus hT w.band.pos (prefix_all hT w.band loc) ?_ ?_
  · rw [total_levy,← sum_fiberwise_of_maps_to (s:=A) (t:=A.image (part L t)) (g:=part L t)
      (fun U hu => mem_image_of_mem _ hu),sum_div]
    refine sum_le_sum fun K hK => ?_
    refine le_trans (div_le_div_of_nonneg_right (merged w (loc _ hK) ?_)
        (by norm_num)) (rent hT w.band (loc _ hK))
    intro U hu
    exact ⟨sub (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  intro C hC K hK
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hK
  exact (follow w (sub hU)).2.2 C hC

end Reservations.Assembly.Discount.Cutoff.Early.Concentration
