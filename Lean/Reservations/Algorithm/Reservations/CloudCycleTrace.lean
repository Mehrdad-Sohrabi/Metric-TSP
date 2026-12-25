import Reservations.CloudCycleSupport
import Reservations.CloudCycleCredit
import Reservations.PathAdvanceCycleLoose

/-! # Trace billing outside the cycle support

Tips in the two trace directions use a common weighted budget.
The uncovered and repeated interior losses are restricted to the
complement of the ordinary cycle interior. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}


def tracePool (q : Schedule R R.children) (J : Finset (Piece n)) :=
  q.offCycle J \ q.isolates J

theorem tracePool_sum (q : Schedule R R.children) (hj : q.relevant J) :
    (∑ V ∈ q.tracePool J, unitVa x V) + (∑ V ∈ q.isolates J, unitVa x V) =
    q.offCycleCredit J := by
  have hs : q.isolates J ⊆ q.offCycle J := fun _ hu =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1,
      fun hp => q.isolated_out hj.1 (q.circuit J).sub hp hu⟩
  rw [offCycleCredit,ite_eq_left hj,tracePool,sum_sdiff hs]

namespace TraceDirection
variable {A : Finset (Piece n)}
variable (a : q.TraceDirection H T J U X) (s : q.TwinSegment J U X Z I)
    (b : q.TraceDirection H T J V Y) (t : q.TwinSegment J V Y Z A)
include a s b t

theorem common_off_debit (off : Z ∉ q.vertices (q.circuit J).pool J) (good : ¬q.barrier H T J Z)
    (hx : x ∈ subtourLP n) (hm : 1 ≤ (q.isolates J).card)
    (hd : Disjoint (insert U I) (insert V A)) :
    q.tipDebit (insert U I) Z + q.tipDebit (insert V A) Z ≤ unitVa x Z := by
  have hz : Z ∈ q.ordinary := by
    by_contra hn
    have ht : Z ∈ q.terminals J := mem_sdiff.mpr ⟨s.tip,hn⟩
    obtain ⟨C,hc,hcz⟩ := a.tip_hit s
    obtain ⟨D,hd',hdz⟩ := b.tip_hit t
    have hh := (insert_subset a.owner s.inside) hc
    have hk := (insert_subset b.owner t.inside) hd'
    have eq := (q.circuit J).off_unique a.b off good ht hh hk hcz hdz
    exact disjoint_left.mp hd hc (eq ▸ hd')
  obtain ⟨_,_,_,_,hy,_⟩ := mem_filter.mp (mem_filter.mp hz).1
  have he : cutSum x Z - 2 ≤ (Column.y:ℝ) := hy
  have hn : 0 ≤ (Paths.Price.eps:ℝ)/Column.f := by norm_num [Paths.Price.eps,Column.f]
  have hi : ((Paths.Price.eps:ℝ)/Column.f)*(cutSum x Z-2)/2 ≤ Paths.Price.eps := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hn)
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    norm_num [Paths.Price.eps,Column.y,Column.f]
  rw [unitVa,min_eq_right hi,mul_div_assoc,tipDebit,tipDebit]
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    ((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (a.common_charge s b t hx hm hd) hn))


end TraceDirection

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def outsideFree := M.free \ (q.circuit J).interior

def outsideLoss := ∑ U ∈ M.outsideFree, q.loss U

def insideLoose := (q.circuit J).interior ∩ M.loose

def insideLooseLoss := ∑ U ∈ M.insideLoose, q.loss U

theorem split_looseLoss (hx : x ∈ subtourLP n) :
    M.outsideLoss + M.insideLooseLoss ≤ M.looseLoss := by
  have hd : Disjoint M.outsideFree M.insideLoose := disjoint_left.mpr fun _ hu hv =>
    (mem_sdiff.mp hu).2 (mem_inter.mp hv).1
  have hs : M.outsideFree ∪ M.insideLoose ⊆ M.loose := by
    refine union_subset ?_ inter_subset_right
    intro U hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp (mem_sdiff.mp hu).1
    exact mem_filter.mpr ⟨hu,.inl hn⟩
  rw [outsideLoss,insideLooseLoss,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ hu _ =>
    q.loss_nn hx (q.ordinary_final (mem_inter.mp (M.loose_sub hu)).2)

include M in
theorem outside_hard_nn (hx : x ∈ subtourLP n) :
    0 ≤ q.hardLoss J - (q.circuit J).insideLoss := by
  rw [q.hard_eq M.path.rel,sub_nonneg]
  exact sum_le_sum_of_subset_of_nonneg (q.circuit J).in_subset fun _ hu _ =>
    q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)

namespace TracePlan
variable {M} (A : M.TracePlan)

theorem off_far_joint (hu : U ∈ M.traceSingles) (hv : V ∈ M.traceSingles)
    (h : A.far V = A.far U) (hne : U ≠ V) (hx : x ∈ subtourLP n) :
    A.cost U + A.cost V ≤ unitVa x (A.far U) := by
  unfold cost
  rw [h]
  exact (A.arrow hu).common_off_debit (A.segment U hu) (A.arrow hv)
    (h ▸ A.segment V hv) (A.off_forward (q.circuit J) hu) (A.clear U hu) hx (M.trace_iso hu) (A.disjoint_far hu hv h hne)

theorem off_far_cap (hx : x ∈ subtourLP n) (hz : Z ∈ J) :
    (∑ U ∈ M.traceSingles.filter (fun U => A.far U = Z), A.cost U) ≤ unitVa x Z := by
  let L := M.traceSingles.filter fun U => A.far U = Z
  have h : L.card ≤ 2 := A.hits_le Z
  change (∑ U ∈ L, A.cost U) ≤ _
  rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty]
    exact q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1 hz)
  · obtain ⟨U,hu⟩ := card_eq_one.mp hh
    obtain ⟨hU,eq⟩ := mem_filter.mp (show U ∈ L by rw [hu];simp)
    rw [hu,sum_singleton,← eq]
    exact (A.arrow hU).debit_unit (A.segment U hU) (M.trace_iso hU) hx
  obtain ⟨U,V,ne,hUV⟩ := card_eq_two.mp hh
  obtain ⟨hU,e₁⟩ := mem_filter.mp (show U ∈ L by rw [hUV];simp)
  obtain ⟨hV,e₂⟩ := mem_filter.mp (show V ∈ L by rw [hUV];simp)
  rw [hUV,sum_pair ne,← e₁]
  exact A.off_far_joint hU hV (e₂.trans e₁.symm) ne hx

theorem off_far_total (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.traceSingles, A.cost U) ≤ (∑ V ∈ q.tracePool J, unitVa x V) := by
  have sub (U) (hu : U ∈ M.traceSingles) : A.far U ∈ q.tracePool J :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨A.far_mem hu,A.off_forward (q.circuit J) hu⟩,(A.segment U hu).apart⟩
  rw [← sum_fiberwise_of_maps_to (g:=A.far) sub A.cost]
  exact sum_le_sum fun _ hz => A.off_far_cap hx (mem_sdiff.mp (mem_sdiff.mp hz).1).1

theorem inside_outside (hu : U ∈ M.traceSingles) : A.inside U ⊆ M.outsideFree := by
  intro W hw
  refine mem_sdiff.mpr ⟨A.inside_free U hu hw,fun hit => ?_⟩
  exact (q.circuit J).off_segment (A.arrow hu) (A.segment U hu)
    ((q.circuit J).off_claimant (M.trace_sub hu)) (mem_insert_of_mem hw) (mem_inter.mp hit).1

theorem off_coverage (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.traceSingles, ∑ V ∈ A.inside U, q.loss V) ≤ 2*M.outsideLoss := by
  have eq (U) (hu : U ∈ M.traceSingles) :
      (∑ V ∈ A.inside U, q.loss V) = ∑ V ∈ M.outsideFree, if V ∈ A.inside U then q.loss V else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (A.inside_outside hu)]
  rw [sum_congr rfl eq,sum_comm,outsideLoss,mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : ((A.passing V).card:ℝ) ≤ 2 := by exact_mod_cast A.passing_le V
  exact mul_le_mul_of_nonneg_right hp
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2))

theorem off_turn_loss (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, q.loss (A.peer U)) ≤ 2*(q.hardLoss J - (q.circuit J).insideLoss) := by
  have maps : ∀ U ∈ A.reversals, A.peer U ∈ (J ∩ q.ordinary) \ (q.circuit J).interior :=
    fun _ hu => mem_sdiff.mpr ⟨(A.reverse hu).owner,fun h => A.off_peer _ hu (mem_inter.mp h).1⟩
  rw [q.hard_eq M.path.rel,blockLosses,CycleSet.insideLoss,← sum_sdiff_eq_sub (q.circuit J).in_subset,mul_sum,← sum_fiberwise_of_maps_to
    (g:=A.peer) maps (fun U => q.loss (A.peer U))]
  refine sum_le_sum fun L hl => ?_
  have eq (V) (hv : V ∈ A.reversals.filter fun U => A.peer U = L) :
      q.loss (A.peer V) = q.loss L := congrArg _ (mem_filter.mp hv).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.tip_degree (mem_sdiff.mp hl).1)
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hl).1).2))

namespace ReturnPlan
variable {A} (B : A.ReturnPlan)

theorem off_far_joint (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (hne : U ≠ V) (hx : x ∈ subtourLP n) :
    B.cost U + B.cost V ≤ unitVa x (B.far U) := by
  unfold cost
  rw [h]
  exact (A.reverse hu).common_off_debit (B.segment U hu) (A.reverse hv)
    (h ▸ B.segment V hv) (B.off_reverse (q.circuit J) hu) (B.clear U hu) hx (M.trace_iso (mem_filter.mp hu).1)
    (B.disjoint_far hu hv h hne)

theorem off_hits_le (hz : Z ∈ J) :
    (A.reversals.filter fun U => B.far U = Z).card ≤ 2 := by
  let L := A.reversals.filter fun U => B.far U = Z
  choose! w hw hp using fun U (hu : U ∈ A.reversals) => B.far_hit hu
  have ha (U) (hu : U ∈ L) : (core R.graph J).Adj (w U) Z :=
    (mem_filter.mp hu).2 ▸ hp U (mem_filter.mp hu).1
  have ho (U) (hu : U ∈ L) : w U ∈ J ∩ q.ordinary :=
    B.support_sub (mem_filter.mp hu).1 (hw U (mem_filter.mp hu).1)
  have inj : Set.InjOn w L := by
    intro U hu V hv he
    obtain ⟨hu,e₁⟩ := mem_filter.mp hu
    obtain ⟨hv,e₂⟩ := mem_filter.mp hv
    by_contra hn
    exact disjoint_left.mp (B.disjoint_far hu hv (e₂.trans e₁.symm) hn)
      (hw U hu) (he ▸ hw V hv)
  by_cases h : Z ∈ q.ordinary
  · rw [← q.ordinary_degree (mem_filter.mp M.path.rel.1).1 hz h]
    exact card_le_card_of_injOn w (fun U hu => mem_usable.mpr
      ⟨(mem_inter.mp (ho U hu)).1,(ha U hu).symm⟩) inj
  have ht := mem_sdiff.mpr ⟨hz,h⟩
  have single : L.card ≤ 1 := by
    refine card_le_one.mpr fun U hu V hv => inj hu hv ?_
    have clear : ¬q.barrier H T J Z :=
      (mem_filter.mp hu).2 ▸ B.clear U (mem_filter.mp hu).1
    exact (q.circuit J).off_unique M.path
      ((mem_filter.mp hu).2 ▸ B.off_reverse (q.circuit J) (mem_filter.mp hu).1) clear ht (ho U hu) (ho V hv) (ha U hu) (ha V hv)
  exact single.trans (by decide)

theorem off_far_cap (hx : x ∈ subtourLP n) (hz : Z ∈ J) :
    (∑ U ∈ A.reversals.filter (fun U => B.far U = Z), B.cost U) ≤ unitVa x Z := by
  let L := A.reversals.filter fun U => B.far U = Z
  have h : L.card ≤ 2 := B.off_hits_le hz
  change (∑ U ∈ L, B.cost U) ≤ _
  rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty]
    exact q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1 hz)
  · obtain ⟨U,hu⟩ := card_eq_one.mp hh
    obtain ⟨hU,eq⟩ := mem_filter.mp (show U ∈ L by rw [hu];simp)
    rw [hu,sum_singleton,← eq]
    exact (A.reverse hU).debit_unit (B.segment U hU) (M.trace_iso (mem_filter.mp hU).1) hx
  obtain ⟨U,V,ne,hUV⟩ := card_eq_two.mp hh
  obtain ⟨hU,e₁⟩ := mem_filter.mp (show U ∈ L by rw [hUV];simp)
  obtain ⟨hV,e₂⟩ := mem_filter.mp (show V ∈ L by rw [hUV];simp)
  rw [hUV,sum_pair ne,← e₁]
  exact B.off_far_joint hU hV (e₂.trans e₁.symm) ne hx

theorem off_far_total (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, B.cost U) ≤ (∑ V ∈ q.tracePool J, unitVa x V) := by
  have sub (U) (hu : U ∈ A.reversals) : B.far U ∈ q.tracePool J :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨B.far_mem hu,B.off_reverse (q.circuit J) hu⟩,(B.segment U hu).apart⟩
  rw [← sum_fiberwise_of_maps_to (g:=B.far) sub B.cost]
  exact sum_le_sum fun _ hz => B.off_far_cap hx (mem_sdiff.mp (mem_sdiff.mp hz).1).1

theorem inside_outside (hu : U ∈ A.reversals) : B.inside U ⊆ M.outsideFree := by
  intro W hw
  refine mem_sdiff.mpr ⟨B.free U hu hw,fun hit => ?_⟩
  exact (q.circuit J).off_segment (A.reverse hu) (B.segment U hu)
    (A.off_peer (q.circuit J) hu) (mem_insert_of_mem hw) (mem_inter.mp hit).1

theorem off_coverage (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, ∑ V ∈ B.inside U, q.loss V) ≤ 2*M.outsideLoss := by
  have eq (U) (hu : U ∈ A.reversals) :
      (∑ V ∈ B.inside U, q.loss V) = ∑ V ∈ M.outsideFree, if V ∈ B.inside U then q.loss V else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (B.inside_outside hu)]
  rw [sum_congr rfl eq,sum_comm,outsideLoss,mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : ((B.passing V).card:ℝ) ≤ 2 := by exact_mod_cast B.passing_two V
  exact mul_le_mul_of_nonneg_right hp
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2))

end ReturnPlan
end TracePlan
end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.off_far_total
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.ReturnPlan.off_far_total
