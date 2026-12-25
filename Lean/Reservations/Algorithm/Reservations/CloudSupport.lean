import Reservations.InteriorReduction
import Reservations.Branches

/-! # One positive perturbation, with an explicit cost guarantee

The limit argument in InteriorReduction keeps the full uniform ratio.
For the advertised decimal, one explicit positive point suffices.
The rational construction below forms two sums over the edges and
then updates every coordinate with the same mixing coefficient. -/
namespace Reservations.Manuscript.FullSupport
open Finset TSPGap
set_option maxHeartbeats 600000
variable {n : ℕ} {c x : Vec n}

/-- The rational preprocessing on explicit input arrays. -/
abbrev QVec (n : ℕ) := Label n → ℚ

def rationalCost (c x : QVec n) : ℚ := ∑ e ∈ edgeFinset n, c e * x e

def rationalFlat (n : ℕ) : QVec n := fun _ => 2/((n:ℚ)-1)

def radius : ℚ := 1/100000000000

def rationalWeight (c x : QVec n) : ℚ :=
  let a := rationalCost c x
  let b := rationalCost c (rationalFlat n)
  radius * a / (a+b)

def rationalPoint (c x : QVec n) : QVec n :=
  let t := rationalWeight c x
  fun e => (1-t)*x e+t*rationalFlat n e

noncomputable section

def weight (c x : Vec n) : ℝ :=
  (radius:ℝ) * lpCost c x / (lpCost c x + lpCost c (flat n))

def point (c x : Vec n) : Vec n := spreadLP x (weight c x)

def lift (q : QVec n) : Vec n := fun e => (q e:ℝ)

theorem lift_cost (a b : QVec n) :
    lpCost (lift a) (lift b) = (rationalCost a b:ℝ) := by
  simp only [lpCost,rationalCost,lift,Rat.cast_sum,Rat.cast_mul]

theorem lift_flat (n : ℕ) : lift (rationalFlat n) = flat n := by
  funext e
  simp [lift,flat,rationalFlat]

theorem lift_weight (a b : QVec n) :
    weight (lift a) (lift b) = (rationalWeight a b:ℝ) := by
  rw [weight,←lift_flat,lift_cost,lift_cost]
  simp only [rationalWeight,Rat.cast_div,Rat.cast_add,Rat.cast_mul]

theorem lift_point (a b : QVec n) :
    point (lift a) (lift b) = lift (rationalPoint a b) := by
  rw [point,lift_weight]
  funext e
  simp [spreadLP,lift,rationalPoint,flat,rationalFlat]

theorem point_rational (rc : RationalData c) (rx : RationalData x) :
    RationalData (point c x) := by
  choose a ha using rc
  choose b hb using rx
  have eqc : c = lift a := funext ha
  have eqx : x = lift b := funext hb
  rw [eqc,eqx,lift_point]
  exact fun e => ⟨_,rfl⟩

theorem radius_pos : 0 < (radius:ℝ) :=
  Rat.cast_pos.mpr (by decide +kernel : (0:ℚ) < radius)

theorem radius_lt : (radius:ℝ) < 1 := by
  exact_mod_cast (by decide +kernel : radius < 1)

theorem margin_exact :
    advertised - uniform*(1+(radius:ℝ)) =
      (539218790669:ℝ)/4331720000000000000000 := by
  have h := congrArg (fun q : ℚ => (q:ℝ))
    (by decide +kernel :
      (1499899562692:ℚ)/1000000000000 - (3/2 - Column.margin)*(1+radius) =
        539218790669/4331720000000000000000)
  push_cast at h
  exact h

theorem margin : uniform*(1+(radius:ℝ)) < advertised :=
  sub_pos.mp (by rw [margin_exact]; norm_num)

theorem weight_bounds (hn : 3 ≤ n) (hc : IsMetric c) (hp : 0 < lpCost c x) :
    0 < weight c x ∧ weight c x ≤ radius := by
  have hb := lp_nn hc (flat_feasible hn)
  have h := add_pos_of_pos_of_nonneg hp hb
  exact ⟨div_pos (mul_pos radius_pos hp) h, (div_le_iff₀ h).mpr
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) radius_pos.le)⟩

theorem point_feasible (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hp : 0 < lpCost c x) : point c x ∈ subtourLP n ∧ ∀ e, 0 < point c x e := by
  obtain ⟨lo,hi⟩ := weight_bounds hn hc hp
  exact spread_feasible hn hx lo (hi.trans radius_lt.le)

theorem point_cost_eq :
    lpCost c (point c x) =
      (1-weight c x)*lpCost c x + weight c x * lpCost c (flat n) := by
  simp only [lpCost,point,spreadLP,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  ring

theorem point_cost (hn : 3 ≤ n) (hc : IsMetric c) (hp : 0 < lpCost c x) :
    0 < lpCost c (point c x) ∧ lpCost c (point c x) ≤ (1+(radius:ℝ))*lpCost c x := by
  have hb := lp_nn hc (flat_feasible hn)
  have h := add_pos_of_pos_of_nonneg hp hb
  obtain ⟨lo,hi⟩ := weight_bounds hn hc hp
  have eq : weight c x * (lpCost c x + lpCost c (flat n)) = (radius:ℝ) * lpCost c x :=
    div_mul_cancel₀ _ h.ne'
  rw [point_cost_eq]
  refine ⟨add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr (hi.trans_lt radius_lt)) hp) (mul_nonneg lo.le hb),?_⟩
  linarith only [eq,mul_pos lo hp]

theorem rational_spec (hn : 3 ≤ n) (a b : QVec n)
    (hc : IsMetric (lift a)) (hx : lift b ∈ subtourLP n) (hp : 0 < rationalCost a b) :
    lift (rationalPoint a b) ∈ subtourLP n ∧ (∀ e, 0 < rationalPoint a b e) ∧
    0 < rationalCost a (rationalPoint a b) ∧
    rationalCost a (rationalPoint a b) ≤ (1+radius)*rationalCost a b := by
  have h : 0 < lpCost (lift a) (lift b) := by rw [lift_cost]; exact Rat.cast_pos.mpr hp
  obtain ⟨mem,pos⟩ := point_feasible hn hc hx h
  obtain ⟨lo,hi⟩ := point_cost hn hc h
  rw [lift_point] at mem pos lo hi
  rw [lift_cost] at lo
  rw [lift_cost,lift_cost] at hi
  refine ⟨mem,fun e => Rat.cast_pos.mp (pos e),Rat.cast_pos.mp lo,?_⟩
  exact_mod_cast hi

/-- A tour returned for the perturbed LP meets the advertised strict
bound on the original instance without a further choice of tour. -/
theorem same_tour (hn : 3 ≤ n) (hc : IsMetric c) (hp : 0 < lpCost c x)
    {v : Fin n} {w : (⊤ : SimpleGraph (Fin n)).Walk v v}
    (cost : tourCost c w ≤ uniform * lpCost c (point c x)) :
    tourCost c w < advertised * lpCost c x := by
  apply cost.trans_lt
  refine (mul_le_mul_of_nonneg_left (point_cost hn hc hp).2 uniform_pos.le).trans_lt ?_
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right margin hp

theorem fixed_reduction (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (solve : 0 < lpCost c x → point c x ∈ subtourLP n → (∀ e, 0 < point c x e) →
      TourAt c (uniform * lpCost c (point c x))) : DraftTour c x := by
  rcases (lp_nn hc hx).eq_or_lt with zero|hp
  · exact strict_of_uniform hc hx (zero_cost hn hc hx zero.symm)
  obtain ⟨mem,pos⟩ := point_feasible hn hc hx hp
  obtain ⟨v,w,hw,cost⟩ := solve hp mem pos
  have h := same_tour hn hc hp cost
  exact ⟨v,w,hw,h.le,fun _ => h⟩

theorem rational_reduction (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (rc : RationalData c) (rx : RationalData x)
    (solve : ∀ y ∈ subtourLP n, RationalData y → (∀ e, 0 < y e) →
      TourAt c (uniform * lpCost c y)) : DraftTour c x :=
  fixed_reduction hn hc hx fun _ mem pos => solve _ mem (point_rational rc rx) pos

end
end Reservations.Manuscript.FullSupport
#print axioms Reservations.Manuscript.FullSupport.rational_spec
#print axioms Reservations.Manuscript.FullSupport.rational_reduction
#print axioms Reservations.Manuscript.FullSupport.margin_exact
