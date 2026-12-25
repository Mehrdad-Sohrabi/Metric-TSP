import Reservations.TransferFractional

/-!
# Fractional shares indexed by either endpoint

Two opposite listings of an edge each carry half its demand.
Adding the two allocations at the same endpoint gives normalized,
complementary fractions. A zero demand is split equally.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Routing
open Finset Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V L : Type} [Fintype V] [Fintype L]

structure Scheme (V L : Type) where
  weight : V → V → L → ℝ
  capacity : V → ℝ
  nonneg : ∀ a b i, 0 ≤ weight a b i
  sym : ∀ a b i, weight a b i = weight b a i

namespace Scheme
variable (R : Scheme V L)

def demand (e : V × V × L) := R.weight e.1 e.2.1 e.2.2 / 2

def Fits := Hall Prod.fst (fun e => e.2.1) R.demand R.capacity

structure Route where
  part : V → V → L → ℝ
  bounds : ∀ a b i, 0 ≤ part a b i ∧ part a b i ≤ 1
  complement : ∀ a b i, part a b i + part b a i = 1
  budget : ∀ a, (∑ b, ∑ i, R.weight a b i * part a b i) ≤ R.capacity a

theorem sum_load (x : V × V × L → ℝ) (a : V) :
    load Prod.fst (fun e => e.2.1) R.demand x a =
      ∑ b, ∑ i, (x (a,b,i) + (R.demand (b,a,i) - x (b,a,i))) := by
  unfold load
  rw [sum_add_distrib]
  have left : (∑ e : V × V × L, if e.1 = a then x e else 0) =
      ∑ b, ∑ i, x (a,b,i) := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    simp
  have right : (∑ e : V × V × L, if e.2.1 = a then R.demand e - x e else 0) =
      ∑ b, ∑ i, (R.demand (b,a,i) - x (b,a,i)) := by
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    simp
  rw [left,right,← sum_add_distrib]
  simp only [← sum_add_distrib]

theorem route (ok : R.Fits) : Nonempty R.Route := by
  have nn : 0 ≤ R.demand := fun e => div_nonneg (R.nonneg _ _ _) (by norm_num)
  obtain ⟨x,hx,cap⟩ := solve (E:=V × V × L) Prod.fst (fun e : V × V × L => e.2.1) R.demand R.capacity nn ok
  let m := fun a b i => x (a,b,i) + (R.demand (b,a,i) - x (b,a,i))
  have mn (a b i) : 0 ≤ m a b i := add_nonneg
    (show 0 ≤ x (a,b,i) from hx.1 _) (sub_nonneg.mpr (hx.2 _))
  have sum (a b i) : m a b i + m b a i = R.weight a b i := by
    simp only [m,demand,R.sym b a i]
    ring
  let f (a b : V) (i : L) := if R.weight a b i = 0 then (1:ℝ)/2
    else m a b i / R.weight a b i
  refine ⟨f,?_,?_,?_⟩
  · intro a b i
    unfold f
    split
    · norm_num
    next ne =>
      have pos := (R.nonneg a b i).lt_of_ne (Ne.symm ne)
      refine ⟨div_nonneg (mn _ _ _) pos.le,(div_le_iff₀ pos).mpr ?_⟩
      linarith only [sum a b i,mn b a i]
  · intro a b i
    unfold f
    rw [R.sym b a i]
    split
    · norm_num
    next ne => rw [← add_div,sum,div_self ne]
  intro a
  have eq (b : V) (i : L) : R.weight a b i * f a b i = m a b i := by
    unfold f
    split
    next zero => linarith only [congrArg (· * ((1:ℝ)/2)) zero,sum a b i,zero,mn a b i,mn b a i]
    next ne => field_simp
  simp only [eq,m]
  rw [← R.sum_load x a]
  exact cap a

end Scheme
end Reservations.Selection.System.Transfer.Routing
#print axioms Reservations.Selection.System.Transfer.Routing.Scheme.route
