import Reservations.CloudDensityPool
import Reservations.PathPressureCredit

/-! # Cut incidence for a proper subset of strings

These are the terminal and interior bond comparisons from PathCycleEnds,
PathDensePressure and PathTodayCycleCut with the full-nullity condition
removed. The ambient span H can already include all other blocks. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search
open RecursiveTSP.Pricing Paths.Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
namespace CutPool
variable (C : q.CutPool J)

theorem opposite (hv : V ∈ q.terminals J) (he : (q.indexed C.pool).Adj V U) :
    U ∈ J ∩ q.ordinary := by
  refine mem_inter.mpr ⟨(q.indexed_local C.in_block he).2,?_⟩
  obtain ⟨i,j,rfl,rfl,ha⟩ := he
  obtain ⟨_,a,b,h,ho,_⟩ := mem_filter.mp (mem_inter.mp (C.sub (edgeGraph_adj.mp ha).1)).1
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ((mem_sdiff.mp hv).2 ho).elim
  exact ho

def toll (V U : Piece n) :=
  if (q.indexed C.pool).Adj V U then q.loss U + surcharge x V else 0

theorem end_face (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hv : V ∈ q.terminals J) :
    (1-Incidence.paperPolicy.f) * q.valence C.pool V ≤
    q.reception C.pool V + ∑ U ∈ J ∩ q.ordinary, C.toll V U := by
  have sub : J ∩ q.ordinary ⊆ J := inter_subset_left
  have hh : J.filter ((q.indexed C.pool).Adj V) ⊆ J ∩ q.ordinary :=
    fun U hu => C.opposite hv (mem_filter.mp hu).2
  have hf : (J ∩ q.ordinary).filter ((q.indexed C.pool).Adj V) =
      J.filter ((q.indexed C.pool).Adj V) :=
    Subset.antisymm (filter_subset_filter _ sub) (fun U hu => mem_filter.mpr
      ⟨hh hu,(mem_filter.mp hu).2⟩)
  have hb := q.blocks.sub _ (mem_filter.mp hj).1
  rw [q.neighbor_valence C.in_block,← hf,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter,
    q.reception_local hb C.in_block]
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg sub
    (fun U _ _ => q.bond_nn hx C.pool V U)) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro U hu
  simp only [toll,bond]
  split
  · rename_i ha
    have hv' := q.indexed_pool_core hj (q.indexed_mono C.sub ha.symm)
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
    obtain ⟨_,_,_,_,he,_⟩ := mem_filter.mp hh
    have g := (q.heavy hx hq hb (mem_filter.mp hj).2 hu
      (q.witness_neighbors (mem_filter.mp hj).1 hu ho) he hl hv').1
    rw [pairSum_comm]
    linarith only [g]
  simp

def contactEnds (U : Piece n) :=
  (q.terminals J).filter (fun V => (q.indexed C.pool).Adj V U)

def interiorFee := ∑ U ∈ J ∩ q.ordinary, ((C.contactEnds U).card:ℝ)*q.loss U

theorem contactEnds_sub (hj : J ∈ q.cyclic) (U) :
    C.contactEnds U ⊆ usable R.graph J U :=
  fun _ hv => q.indexed_pool_core hj (q.indexed_mono C.sub (mem_filter.mp hv).2.symm)

theorem ends_toll (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ q.terminals J, C.toll V U) ≤ ((C.contactEnds U).card:ℝ)*q.loss U + q.extra U := by
  have hs := C.contactEnds_sub hj U
  have h : (∑ V ∈ C.contactEnds U, surcharge x V) ≤ q.extra U :=
    (sum_le_sum_of_subset_of_nonneg hs (fun V _ _ => surcharge_nn _)).trans
      (q.extra_le hj (mem_inter.mp hu).1 (mem_inter.mp hu).2)
  simp only [toll,← sum_filter,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl h

theorem end_charges (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (1-Incidence.paperPolicy.f)*C.hits ≤ (∑ V ∈ q.terminals J, q.reception C.pool V) +
      C.interiorFee + q.overcharge J := by
  rw [hits,Nat.cast_sum,mul_sum,add_assoc,interiorFee,overcharge,← sum_add_distrib]
  refine (sum_le_sum fun _ hv => C.end_face hx hq hj hv).trans ?_
  rw [sum_add_distrib,sum_comm (s := q.terminals J) (t := J ∩ q.ordinary)]
  exact add_le_add le_rfl (sum_le_sum fun _ hu => C.ends_toll hj hu)

def surplus := ∑ U ∈ C.interior, (cutSum x U - 2)

theorem surplus_nn (hx : x ∈ subtourLP n) : 0 ≤ C.surplus := by
  exact sum_nonneg fun U hu =>
    R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))

theorem portion_sub (hs : C.pool ⊆ H) (hf : H ⊆ q.F) :
    C.pool ⊆ q.portion (induced q.F H) J :=
  subset_inter (hs.trans (subset_induced q.F_sub hf)) C.in_block

theorem interior_adj (hj : J ∈ q.cyclic) (hs : C.pool ⊆ H)
    (hu : U ∈ C.interior) (hv : V ∈ q.final) (ha : (q.indexed q.F).Adj U V) :
    (q.indexed (q.portion (induced q.F H) J)).Adj U V := by
  have hJ := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨hw,ho⟩ := mem_inter.mp hu
  have huJ := (mem_filter.mp hw).1
  have hN : V ∈ q.neighbors U := mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩
  have hvJ := q.witness_neighbors (mem_filter.mp hj).1 huJ ho hN
  have h := q.path_inside hj C.sub C.solid hw ho hN
  obtain ⟨i,j,rfl,rfl,ha⟩ := ha
  have hh : (edgeGraph H).Reachable i j := by
    apply q.indexed_reach.mpr
    refine h.mono ?_
    intro _ _ he
    exact ⟨q.indexed_mono hs he.1,hJ he.2.1,hJ he.2.2⟩
  have hf := (edgeGraph_adj.mp ha).1
  exact q.adj_of_mem (inter_subset_right.trans (q.block_sub _))
    (mem_inter.mpr ⟨mem_filter.mpr ⟨hf,hh⟩,q.block_mem.mpr ⟨hf,huJ,hvJ⟩⟩)

def insideLoss := ∑ U ∈ C.interior, q.loss U

theorem inside_bonds (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    2*(C.interior.card:ℝ)+C.surplus ≤
    (∑ U ∈ J ∩ q.ordinary, q.reception (q.portion (induced q.F C.pool) J) U) +
      C.insideLoss := by
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg C.in_subset (fun U _ _ =>
    q.reception_nn hx ..)) le_rfl)
  rw [insideLoss,surplus,mul_comm,← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  have hf := q.ordinary_final (mem_inter.mp hu).2
  have h := q.reception_subset hx _ _ U (fun _ hv ha => C.interior_adj hj
    (show C.pool ⊆ C.pool from Subset.rfl) hu hv ha)
  rw [(q.reception_full U).resolve_right (not_not.mpr hf)] at h
  linarith only [h]

theorem interior_fee_sum :
    (∑ U ∈ C.interior, ((C.contactEnds U).card:ℝ)*q.loss U) = C.interiorFee := by
  refine sum_subset C.in_subset fun U hu hn => ?_
  have hz : C.contactEnds U = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun V hv => hn ?_
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hu).1,V,
      (mem_filter.mp hv).2.symm⟩,(mem_inter.mp hu).2⟩
  rw [hz,card_empty,Nat.cast_zero,zero_mul]

def benefit := C.pressure - (C.insideLoss + C.interiorFee) - q.overcharge J

theorem capture (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hs : C.pool ⊆ H) :
    C.benefit + 2*(C.tree.card:ℝ) + C.surplus ≤
      2 * ∑ e ∈ q.portion (induced q.F H) J, Incidence.mass x q.U e := by
  have sub : q.portion (induced q.F C.pool) J ⊆ q.portion (induced q.F H) J := by
    refine inter_subset_inter ?_ Subset.rfl
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨hf,hr⟩ := mem_filter.mp he
      change (edgeGraph C.pool).Reachable i j at hr
      exact mem_filter.mpr ⟨hf,hr.mono (edgeGraph_mono hs)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub ?_)
    (by norm_num : (0:ℝ) ≤ 2))
  · have hb : (∑ V ∈ q.terminals J, q.reception C.pool V) ≤
        ∑ V ∈ q.terminals J, q.reception (q.portion (induced q.F C.pool) J) V :=
      sum_le_sum fun V _ => q.reception_subset hx _ _ V fun _ _ he =>
        q.indexed_mono (C.portion_sub Subset.rfl C.in_region) he
    rw [benefit,pressure,← q.reception_block (H := q.portion (induced q.F C.pool) J)
      (q.blocks.sub _ (mem_filter.mp hj).1) inter_subset_right,
      ← sum_inter_add_sum_sdiff _ q.ordinary,← terminals]
    linarith only [C.end_charges hx hq hj,C.inside_bonds hx hj,hb]
  intro e _ _
  induction e using Sym2.ind
  exact pairSum_nonneg hx.1 _ _

end CutPool
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CutPool.capture
