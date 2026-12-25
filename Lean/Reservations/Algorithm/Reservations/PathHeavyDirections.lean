import Reservations.PathWitnessWeight

/-!
# Section 6.4, orienting the prescribed edges

Every heavy prescription is assigned to an ordinary end. Selected tests
must be admissible at that end in the path tree. Outside complex blocks
all these edges are tested. On a heavy basis that spans the interiors
first, a choice with these properties exists for every extending tree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H T : Labels q.final.card}
  {J : Finset (Piece n)} {U V : Piece n} {e : Label q.final.card}

structure HeavyDirections (J : Finset (Piece n)) (H T : Labels q.final.card) where
  owner : Label q.final.card → Piece n
  peer : Label q.final.card → Piece n
  ordinary : ∀ e ∈ H, owner e ∈ J ∩ q.ordinary
  usable_end : ∀ e ∈ H, peer e ∈ usable R.graph J (owner e)
  actual : ∀ e ∈ H, Sym2.map q.U e = s(owner e,peer e)
  chosen : Piece n → Finset (Piece n)
  admissible : ∀ U, chosen U ⊆ q.options T J U
  simple : ¬ q.complex J → ∀ e ∈ H, peer e ∈ chosen (owner e)

theorem directions_exist (hj : J ∈ q.cyclic) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    Nonempty (q.HeavyDirections J H T) := by
  choose! u v hv using fun e he => q.good_end hj (h.1.sub (x := e) he) T
  refine ⟨⟨u,v,fun e he => (hv e he).1,fun e he => (hv e he).2.1,
    fun e he => (hv e he).2.2.1,q.options T J,fun _ => Subset.rfl,?_⟩⟩
  intro hn e he
  have ha : q.active J := ⟨u e,(hv e he).1⟩
  exact (hv e he).2.2.2 ((q.all_tried hj ha hn h t keeps).2 he)

namespace HeavyDirections
variable {q} (A : q.HeavyDirections J H T)

def held (U : Piece n) := (H.filter (fun e => A.owner e = U)).image A.peer
def tests (U : Piece n) := A.held U ∩ A.chosen U
def untested (U : Piece n) := A.held U \ A.chosen U

theorem held_mem : V ∈ A.held U ↔ ∃ e ∈ H, A.owner e = U ∧ A.peer e = V := by
  simp only [held,mem_image,mem_filter,and_assoc]

theorem held_sub (U) : A.held U ⊆ usable R.graph J U := by
  intro V hv
  obtain ⟨e,he,rfl,rfl⟩ := A.held_mem.mp hv
  exact A.usable_end e he

theorem tests_sub (U) : A.tests U ⊆ q.options T J U :=
  inter_subset_right.trans (A.admissible U)

theorem held_partition (U) : A.tests U ∪ A.untested U = A.held U := by
  ext V
  simp only [tests,untested,mem_union,mem_inter,mem_sdiff]
  tauto

theorem simple_empty (hn : ¬ q.complex J) (U) : A.untested U = ∅ := by
  apply sdiff_eq_empty_iff_subset.mpr
  intro V hv
  obtain ⟨e,he,rfl,rfl⟩ := A.held_mem.mp hv
  exact A.simple hn e he

theorem peer_injective (U) :
    Set.InjOn A.peer (H.filter fun e => A.owner e = U) := by
  intro e he f hf eq
  obtain ⟨he,h₁⟩ := mem_filter.mp he
  obtain ⟨hf,h₂⟩ := mem_filter.mp hf
  apply Sym2.map.injective q.U_inj
  rw [A.actual e he,A.actual f hf,h₁,h₂,eq]

theorem sum_held (F : Piece n → Piece n → ℝ) :
    (∑ U ∈ J ∩ q.ordinary, ∑ V ∈ A.held U, F U V) =
      ∑ e ∈ H, F (A.owner e) (A.peer e) := by
  rw [← sum_fiberwise_of_maps_to A.ordinary (fun e => F (A.owner e) (A.peer e))]
  refine sum_congr rfl fun U _ => ?_
  rw [held,sum_image (A.peer_injective U)]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

theorem deficit_eq :
    (∑ e ∈ H, (1 - q.cap e)) = ∑ U ∈ J ∩ q.ordinary, testMass x U (A.held U) := by
  rw [show (∑ U ∈ J ∩ q.ordinary, testMass x U (A.held U)) = _ from A.sum_held (face x)]
  refine sum_congr rfl fun e he => ?_
  rw [cap,q.oriented_mass (A.actual e he)]
  rfl

def testSlot (U : Piece n) : ℝ := if (A.tests U).Nonempty then 1 else 0

theorem slots (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    A.testSlot U + (A.untested U).card ≤ 1 + (if q.complex J then (1:ℝ) else 0) := by
  have hs : A.testSlot U ≤ (A.tests U).card := by
    rw [testSlot]
    split
    next he => exact_mod_cast card_pos.mpr he
    exact Nat.cast_nonneg _
  by_cases h : q.complex J
  · have hc := card_le_card (A.held_sub U)
    rw [q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2] at hc
    have he : ((A.tests U).card:ℝ) + (A.untested U).card = (A.held U).card := by
      exact_mod_cast card_inter_add_card_sdiff (A.held U) (A.chosen U)
    have h₂ : ((A.held U).card:ℝ) ≤ 2 := by exact_mod_cast hc
    rw [ite_eq_left h]
    linarith only [hs,he,h₂]
  rw [A.simple_empty h U,card_empty,Nat.cast_zero,ite_eq_right h,testSlot]
  split <;> norm_num

theorem increment_capacity (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ A.tests U, surcharge x V) + (∑ V ∈ A.untested U, surcharge x V) ≤ q.extra U := by
  rw [tests,untested,sum_inter_add_sum_sdiff]
  exact (sum_le_sum_of_subset_of_nonneg (A.held_sub U) (fun _ _ _ => surcharge_nn _)).trans
    (q.extra_le hj (mem_inter.mp hu).1 (mem_inter.mp hu).2)

end HeavyDirections
end Reservations.Bands.Region.Schedule
