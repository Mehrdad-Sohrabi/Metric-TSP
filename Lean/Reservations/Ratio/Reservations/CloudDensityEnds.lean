import Reservations.CloudDensityLift
import Reservations.CloudDensityCapture
import Reservations.CloudKruskalBasis
import Reservations.CloudDensityExchange

/-! # End costs on lifted strings

The pressure cost counts the two terminal incidences with multiplicity.
The available sum X counts each distinct ordinary end once. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
  {C : q.CutPool J}
namespace RimSelection
variable (L : q.RimSelection J T)

def D (e : Label q.final.card) :=
  L.X e + ∑ p ∈ q.ends J (L.string e), q.loss p.1

def middle (e : Label q.final.card) :=
  ∑ U ∈ L.string e \ q.stringOrdEnds J (L.string e), q.loss U

theorem middle_nn (hx : x ∈ subtourLP n) (hj : q.relevant J) (he : e ∈ L.E) :
    0 ≤ L.middle e := sum_nonneg fun _ hu => q.loss_nn hx
  (q.ordinary_final (mem_inter.mp (component_sub (L.string_mem hj he) (mem_sdiff.mp hu).1)).2)

theorem X_nn (hx : x ∈ subtourLP n) (hj : q.relevant J) (he : e ∈ L.E) :
    0 ≤ L.X e := sum_nonneg fun _ hu => q.loss_nn hx
  (q.blocks.sub _ (mem_filter.mp hj.1).1 (q.stringOrdEnds_sub (L.string_mem hj he) hu))

theorem D_nn (hx : x ∈ subtourLP n) (hj : q.relevant J) (he : e ∈ L.E) :
    0 ≤ L.D e := add_nonneg (L.X_nn hx hj he) (sum_nonneg fun _ hp => q.loss_nn hx
  (q.ordinary_final (mem_inter.mp
    (component_sub (L.string_mem hj he) (directed_mem.mp hp).1)).2))

theorem charges (hx : x ∈ subtourLP n) (hj : q.relevant J) :
    Paths.Density.Charges L.E L.D L.M L.X := by
  intro e he
  have ha := L.string_mem hj he
  refine ⟨L.M_nn e,L.X_nn hx hj he,?_⟩
  obtain ⟨p,r,hne,hends⟩ := q.string_ends hj.1 (q.rim_two hj) ha
  have ne : p ≠ r := fun h => hne (congrArg Prod.snd h)
  have h := q.stringEndMax_le hx hj.1 (q.rim_two hj) ha
  change L.M e ≤ L.X e ∧ L.X e ≤ 2*L.M e at h
  have eq : L.D e = L.X e + (q.loss p.1 + q.loss r.1) := by
    rw [D,hends,sum_pair ne]
  have ends : q.stringOrdEnds J (L.string e) = {p.1,r.1} := by
    rw [stringOrdEnds,hends,image_insert,image_singleton]
  by_cases hpr : p.1 = r.1
  · left
    rw [hpr,pair_eq_singleton] at ends
    have hM : q.loss r.1 ≤ L.M e := (le_fold_max _).mpr (.inr ⟨r.1,by rw [ends]; simp,le_rfl⟩)
    have hX : L.X e = q.loss r.1 := by rw [X,stringEndSum,ends,sum_singleton]
    rw [hpr] at eq
    constructor <;> linarith only [h.1,hX,hM,eq]
  right
  refine ⟨h.2,?_⟩
  have hX : L.X e = q.loss p.1 + q.loss r.1 := by rw [X,stringEndSum,ends,sum_pair hpr]
  linarith only [hX,eq]

theorem string_disjoint (hj : q.relevant J) (he : S ⊆ L.E) :
    Set.PairwiseDisjoint (↑S : Set _) L.string := by
  intro a ha b hb hab
  have h₁ := he ha
  have h₂ := he hb
  exact clusters_disjoint (core R.graph J) (J ∩ q.ordinary) (L.string_mem hj h₁)
    (L.string_mem hj h₂) (fun h => hab ((L.pick_string hj h₁).symm.trans ((congrArg L.pick h).trans (L.pick_string hj h₂))))

theorem charge_string (C : q.CutPool J) (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (he : e ∈ L.E) :
    (∑ U ∈ L.string e, (q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U)) ≤
      L.D e + L.middle e := by
  have ha := L.string_mem hj he
  have sub : q.stringOrdEnds J (L.string e) ⊆ L.string e := by
    intro U hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact (directed_mem.mp hp).1
  have dir : directed (q.indexed C.pool) (L.string e) (q.terminals J) ⊆
      q.ends J (L.string e) := by
    rintro ⟨U,V⟩ huv
    obtain ⟨hu,hv,h⟩ := directed_mem.mp huv
    exact directed_mem.mpr ⟨hu,hv,(mem_usable.mp (q.indexed_pool_core hj.1
      (q.indexed_mono C.sub h))).2⟩
  have face : (∑ U ∈ L.string e, ((C.contactEnds U).card:ℝ)*q.loss U) =
      ∑ p ∈ directed (q.indexed C.pool) (L.string e) (q.terminals J), q.loss p.1 := by
    rw [directed,sum_filter,sum_product]
    refine sum_congr rfl fun U _ => ?_
    have ends : C.contactEnds U = (q.terminals J).filter ((q.indexed C.pool).Adj U) := by
      ext V
      rw [CutPool.contactEnds,mem_filter,mem_filter,adj_comm]
    dsimp only
    rw [ends,← sum_filter,sum_const,nsmul_eq_mul]
  have faces := sum_le_sum_of_subset_of_nonneg (f:=fun p => q.loss p.1) dir fun p hp _ =>
    q.loss_nn hx (q.ordinary_final (mem_inter.mp (component_sub ha (directed_mem.mp hp).1)).2)
  rw [sum_add_distrib,face,D,X,stringEndSum,middle]
  linarith only [faces,sum_sdiff (f:=q.loss) sub]

theorem cost_bound (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (hs : C.pool ⊆ L.base ∪ S) (he : S ⊆ L.E) :
    C.insideLoss + C.interiorFee ≤ (∑ e ∈ S, L.D e) + ∑ e ∈ S, L.middle e := by
  let f := fun U => q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U
  have hi : (∑ U ∈ C.interior, f U) ≤ ∑ U ∈ S.biUnion L.string, f U := by
    refine sum_le_sum_of_subset_of_nonneg (L.interior_selected hj hs) ?_
    intro U hu _
    obtain ⟨e,he',hu⟩ := mem_biUnion.mp hu
    have h := q.loss_nn hx (q.ordinary_final
      (mem_inter.mp (component_sub (L.string_mem hj (he he')) hu)).2)
    exact add_nonneg h (mul_nonneg (Nat.cast_nonneg _) h)
  rw [sum_biUnion (L.string_disjoint hj he)] at hi
  unfold f at hi
  rw [sum_add_distrib,C.interior_fee_sum] at hi
  rw [← sum_add_distrib]
  exact hi.trans (sum_le_sum fun _ h => L.charge_string C hx hj (he h))

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.cost_bound
