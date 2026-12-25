import Reservations.PathUntestedDebits

/-!
# Section 6.4, prescriptions in one block

Collect the actual assigned tests and edges into d_*, Q_test, B_o, U
and D^+. A group assignment may use at most two slots per skipped string.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual Paths.Graphic
set_option maxHeartbeats 2400000

structure TestBill where
  dStar : ℝ
  qTest : ℝ
  blocked : ℝ
  beyond : ℝ
  dPlus : ℝ

namespace TestBill

def unblocked (b : TestBill) := b.dStar - b.qTest
def shared (b : TestBill) := b.unblocked + (Column.f:ℝ)*b.blocked
def net (b : TestBill) := b.shared + b.beyond - b.dPlus

def total {ι : Type*} (I : Finset ι) (b : ι → TestBill) : TestBill where
  dStar := ∑ i ∈ I, (b i).dStar
  qTest := ∑ i ∈ I, (b i).qTest
  blocked := ∑ i ∈ I, (b i).blocked
  beyond := ∑ i ∈ I, (b i).beyond
  dPlus := ∑ i ∈ I, (b i).dPlus

def scale (s : ℝ) (b : TestBill) : TestBill :=
  ⟨s*b.dStar,s*b.qTest,s*b.blocked,s*b.beyond,s*b.dPlus⟩

theorem net_total {ι : Type*} (I : Finset ι) (b : ι → TestBill) :
    (total I b).net = ∑ i ∈ I, (b i).net := by
  simp only [net,shared,unblocked,total,sum_add_distrib,sum_sub_distrib,mul_sum]

theorem net_scale (s : ℝ) (b : TestBill) : (b.scale s).net = s*b.net := by
  simp only [net,shared,unblocked,scale]
  ring

end TestBill

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}

def skipSlots (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n)) : ℝ :=
  if 2 ≤ (q.terminals J).card then ((q.skippedStrings H J).card:ℝ) else 0

structure OrientedBlock (q : Schedule R R.children) (J : Finset (Piece n))
    (H T : Labels q.final.card) where
  dirs : q.HeavyDirections J H T
  group : Piece n → Finset (Piece n)
  main : Piece n → Finset (Piece n)
  bypass : Finset (Piece n)
  slots : (∑ U ∈ J ∩ q.ordinary, ((dirs.grouped group U).card:ℝ)) ≤ 2*q.skipSlots H J

namespace OrientedBlock
variable (B : q.OrientedBlock J H T) (G : Edges n)

def bill : TestBill where
  dStar := ∑ U ∈ J ∩ q.ordinary, B.dirs.unblockedMass G U
  qTest := ∑ U ∈ J ∩ q.ordinary, B.dirs.incidence G U
  blocked := ∑ U ∈ J ∩ q.ordinary, B.dirs.blockedCount G U
  beyond := ∑ U ∈ J ∩ q.ordinary, B.dirs.beyond B.group B.main U
  dPlus := ∑ U ∈ J ∩ q.ordinary, B.dirs.bypassShare G B.bypass U

theorem weight_total (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    (B.bill G).unblocked = ∑ U ∈ J ∩ q.ordinary, B.dirs.weight G U := by
  rw [TestBill.unblocked,bill]
  dsimp only
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ hu => (B.dirs.weight_eq G hx hj hu).symm

theorem shared_total (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    (B.bill G).shared = ∑ U ∈ J ∩ q.ordinary, B.dirs.testCharge G U := by
  rw [TestBill.shared,B.weight_total G hx hj]
  simp only [HeavyDirections.testCharge,bill,sum_add_distrib,mul_sum]

theorem block_cost (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (B.bill G).net + q.blockLosses J + q.hardLoss J +
      q.overcharge J + 2*(Column.f:ℝ)*q.skipSlots H J := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    B.dirs.held_debit B.group B.main G B.bypass hx hq hj hu
  have hm : (∑ U ∈ J ∩ q.ordinary, if q.complex J then q.loss U else 0) ≤ q.hardLoss J := by
    by_cases h : q.complex J
    · refine le_of_eq ?_
      have e : J ∩ q.complexChildren = J ∩ q.ordinary := by
        refine Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _)) ?_
        intro U hu
        obtain ⟨hu,ho⟩ := mem_inter.mp hu
        exact mem_inter.mpr ⟨hu,mem_filter.mpr ⟨ho,J,hj,h,hu⟩⟩
      simp only [hardLoss,e,ite_eq_left h]
    simp only [ite_eq_right h,sum_const_zero]
    exact q.hard_nn hx J
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  rw [B.dirs.deficit_eq,TestBill.net,B.shared_total G hx hj,blockLosses,overcharge]
  simp only [bill]
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  linarith only [hh,hm,mul_le_mul_of_nonneg_left B.slots hf]

/-- Every family of admissible test directions produces a valid bill
with the ungrouped assignments, for any choices of main contacts and
bypass ends. Later local savings may use more specific group choices. -/
def plain (A : q.HeavyDirections J H T) (main : Piece n → Finset (Piece n))
    (bypass : Finset (Piece n)) : q.OrientedBlock J H T where
  dirs := A
  group := fun _ => ∅
  main := main
  bypass := bypass
  slots := by
    simp only [HeavyDirections.grouped,inter_empty,card_empty,Nat.cast_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (ite_nonneg (Nat.cast_nonneg _) le_rfl)

end OrientedBlock
end Reservations.Bands.Region.Schedule
