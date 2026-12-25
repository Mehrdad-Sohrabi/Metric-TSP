import Reservations.PathTodayPolesTests
import Reservations.PathTodayPolesCut
import Reservations.PathTriadContacts

/-!
# §6.7. Pressure supplied by the parallel strings at two poles
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

open Paths.Search
namespace CycleSet
variable (C : q.CycleSet J)
theorem poles_string_hits (hx : x ∈ subtourLP n) (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) :
    ((directed (q.indexed C.pool) A (q.terminals J)).card:ℝ) ≤
      (∑ U ∈ A, q.loss U) + ∑ V ∈ q.terminals J, ∑ U ∈ A, q.bond C.localLinks V U := by
  have hj := g.rel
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
  obtain ⟨p,r,ne,eq⟩ := q.string_ends hj.1 (q.relevant_two hj) ha
  rw [eq,card_pair (fun h => ne (congrArg Prod.snd h))] at hc
  refine le_trans (b := (2:ℝ)) (by exact_mod_cast hc) ((g.cut hx hm ha).trans_eq ?_)
  exact congrArg (_ + ·) (sum_congr rfl fun V hv =>
    sum_congr rfl fun U hu => (C.local_bond hj.1 (sub hu) hv).symm)

theorem poles_terminal_hits (hx : x ∈ subtourLP n) (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) :
    (C.hits:ℝ) ≤ q.hardLoss J + ∑ V ∈ q.terminals J, q.reception C.localLinks V := by
  have hj := g.rel
  rw [C.hits_strings,Nat.cast_sum]
  refine (sum_le_sum fun _ ha => C.poles_string_hits hx g hm ha).trans ?_
  rw [sum_add_distrib,q.sum_strings,sum_comm (s := q.strings J) (t := q.terminals J),
    q.hard_eq hj,blockLosses]
  refine add_le_add le_rfl (sum_le_sum fun V _ => ?_)
  rw [q.sum_strings]
  exact sum_le_sum_of_subset_of_nonneg
    (inter_subset_left.trans (q.blocks.sub _ (mem_filter.mp hj.1).1))
    (fun _ _ _ => q.bond_nn hx ..)

end CycleSet

theorem poles_pressure (hx : x ∈ subtourLP n) (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) :
    2*(q.cycles J:ℝ) - 2*q.hardLoss J ≤ q.exposedPressure J := by
  have hj := g.rel
  let C := q.circuit J
  have hi := C.interior_bonds hx hj.1 (show C.pool ⊆ C.pool from Subset.rfl)
  have hb := C.poles_terminal_hits hx g hm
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


theorem TwoPoles.credit (g : q.TwoPoles J) (hx : x ∈ subtourLP n) (hm : 2 ≤ (q.strings J).card) :
    0.586*(q.cycles J:ℝ) - 0.587*q.hardLoss J - 0.060 ≤ q.pressureCredit J := by
  have hw : 0.586 ≤ 2*wi ∧ 2*wi ≤ 0.587 := by
    norm_num [wi,Paths.Price.wi,Column.k,Column.f,Column.sig]
  have hf := q.weight_le_credit J dense_rates.1 le_rfl
  rw [max_eq_left (sub_nonneg.mpr weight_limits.2.1),endFee,← mul_assoc] at hf
  have hp := mul_le_mul_of_nonneg_left (poles_pressure hx g hm) dense_rates.1
  have hh := end_count g.rel.1
  rw [g.size,Nat.cast_add,Nat.cast_ofNat] at hh
  linarith only [hf,hp,hh,
    mul_le_mul_of_nonneg_right hw.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right hw.2 (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right dense_rates.2.2.2.2.2.2
      (Nat.cast_nonneg (α:=ℝ) (q.activeEnds J).card)]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.credit
