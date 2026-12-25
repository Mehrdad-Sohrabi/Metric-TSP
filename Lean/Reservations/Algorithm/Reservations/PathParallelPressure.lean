import Reservations.PathParallelCuts
import Reservations.PathLocalPressure

/-!
# Parallel strings, two copies of the incidence in the cut comparison

A circuit that touches an ordinary interior captures the whole string.
Its two terminal receptions pay the interior cut. Adding the union cut
leaves only two copies of the missing incidence, including at a string
with just one ordinary vertex.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure Paths.Search
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {U V : Piece n}

theorem sum_strings (q : Schedule R R.children) (J : Finset (Piece n))
    {M : Type*} [AddCommMonoid M] (f : Piece n → M) :
    (∑ A ∈ q.strings J, ∑ U ∈ A, f U) = ∑ U ∈ J ∩ q.ordinary, f U := by
  have h := sum_biUnion (f := f) (clusters_disjoint (core R.graph J) (J ∩ q.ordinary))
  rw [clusters_biUnion] at h
  exact h.symm

namespace CycleSet
variable (C : q.CycleSet J)

theorem whole_string (ha : A ∈ q.strings J) (hu : U ∈ A) (hin : U ∈ C.interior) :
    A ⊆ C.interior := by
  intro V hv
  refine propagate_reachable (component_connected ha U hu V hv) (· ∈ C.interior) hin ?_
  intro X Y hX he
  obtain ⟨hj,ho⟩ := mem_inter.mp (component_sub ha he.2.2)
  have hh : Y ∈ J.filter ((q.indexed C.pool).Adj X) := by
    rw [C.full hX]
    exact mem_usable.mpr ⟨hj,he.1⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hj,X,(mem_filter.mp hh).2.symm⟩,ho⟩

theorem hits_strings : C.hits =
    ∑ A ∈ q.strings J, (directed (q.indexed C.pool) A (q.terminals J)).card := by
  simp only [directed_count,sum_strings]
  rw [← directed_count,directed_swap_card,directed_count]
  refine sum_congr rfl fun V hv => ?_
  rw [q.neighbor_valence C.in_block]
  exact congrArg card (Subset.antisymm (fun _ hu => mem_filter.mpr
    ⟨C.opposite hv (mem_filter.mp hu).2,(mem_filter.mp hu).2⟩)
      (filter_subset_filter _ inter_subset_left))

def localLinks := q.portion (induced q.F C.pool) J

theorem local_bond (hj : J ∈ q.cyclic) (hu : U ∈ C.interior) (hv : V ∈ q.terminals J) :
    q.bond C.localLinks V U = q.bond q.F V U := by
  have hv' := q.blocks.sub _ (mem_filter.mp hj).1 (mem_sdiff.mp hv).1
  rw [q.bond_rev _ V U,q.bond_rev q.F V U,bond,bond]
  have h : (q.indexed C.localLinks).Adj U V ↔ (q.indexed q.F).Adj U V :=
    ⟨fun h => q.indexed_mono (inter_subset_right.trans (q.block_sub _)) h,
      C.interior_adj hj Subset.rfl hu hv'⟩
  rw [h]

theorem string_hits (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card) (ha : A ∈ q.strings J) :
    ((directed (q.indexed C.pool) A (q.terminals J)).card:ℝ) ≤
      (∑ U ∈ A, q.loss U) + ∑ V ∈ q.terminals J, ∑ U ∈ A, q.bond C.localLinks V U := by
  rcases (directed (q.indexed C.pool) A (q.terminals J)).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    exact add_nonneg (sum_nonneg fun U hu => q.loss_nn hx
      (q.ordinary_final (mem_inter.mp (component_sub ha hu)).2))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => q.bond_nn hx ..)
  obtain ⟨⟨X,Y⟩,hxy⟩ := he
  obtain ⟨hxA,_,adj⟩ := directed_mem.mp hxy
  have sub := C.whole_string ha hxA (mem_inter.mpr
    ⟨mem_filter.mpr ⟨(mem_inter.mp (component_sub ha hxA)).1,Y,adj⟩,
      (mem_inter.mp (component_sub ha hxA)).2⟩)
  have he : directed (q.indexed C.pool) A (q.terminals J) ⊆ q.ends J A := by
    rintro ⟨W,V⟩ h
    obtain ⟨hw,hv,h₁⟩ := directed_mem.mp h
    exact directed_mem.mpr ⟨hw,hv,(mem_usable.mp (q.indexed_pool_core hj.1
      (q.indexed_mono C.sub h₁))).2⟩
  have hc := card_le_card he
  obtain ⟨p,r,ne,eq⟩ := q.string_ends hj.1 ht.ge ha
  rw [eq,card_pair (fun h => ne (congrArg Prod.snd h))] at hc
  refine le_trans (b := (2:ℝ)) (by exact_mod_cast hc) ((q.parallel_cut hx hj ht hm ha).trans_eq ?_)
  exact congrArg (_ + ·) (sum_congr rfl fun V hv =>
    sum_congr rfl fun U hu => (C.local_bond hj.1 (sub hu) hv).symm)

theorem terminal_hits (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card) :
    (C.hits:ℝ) ≤ q.hardLoss J + ∑ V ∈ q.terminals J, q.reception C.localLinks V := by
  rw [C.hits_strings,Nat.cast_sum]
  refine (sum_le_sum fun _ ha => C.string_hits hx hj ht hm ha).trans ?_
  rw [sum_add_distrib,q.sum_strings,sum_comm (s := q.strings J) (t := q.terminals J),
    q.hard_eq hj,blockLosses]
  refine add_le_add le_rfl (sum_le_sum fun V _ => ?_)
  rw [q.sum_strings]
  exact sum_le_sum_of_subset_of_nonneg
    (inter_subset_left.trans (q.blocks.sub _ (mem_filter.mp hj.1).1))
    (fun _ _ _ => q.bond_nn hx ..)

end CycleSet

theorem parallel_pressure (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card) :
    2*(q.cycles J:ℝ) - 2*q.hardLoss J ≤ q.exposedPressure J := by
  let C := q.circuit J
  have hi := C.interior_bonds hx hj.1 (show C.pool ⊆ C.pool from Subset.rfl)
  have hb := C.terminal_hits hx hj ht hm
  have h₁ : (C.hits:ℝ) + 2*C.interior.card = 2*C.pool.card :=
    by exact_mod_cast C.hits_eq (mem_filter.mp hj.1).1
  have h₂ : (q.cycles J:ℝ) + C.tree.card ≤ C.pool.card := by exact_mod_cast C.captures hj
  have h₃ : 0 ≤ q.overcharge J := sum_nonneg fun _ _ => q.extra_nn _
  rw [exposedPressure,localCapture,← q.reception_block (H := q.portion (induced q.F (q.circuit J).pool) J)
    (q.blocks.sub _ (mem_filter.mp hj.1).1) inter_subset_right,
    ← sum_inter_add_sum_sdiff _ q.ordinary,← terminals]
  unfold CycleSet.localLinks at hb
  dsimp only [C] at hi hb h₁ h₂ ⊢
  linarith only [hi,hb,h₁,h₂,h₃]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.parallel_pressure
