import CloudCoverFairHall

/-! Discretized Hall loads give a positive support bound at each
vertex. A split can use arbitrarily many candidate edges but at most
the scaled vertex capacity of them receive a positive payment. -/
noncomputable section
namespace Reservations.Paper.Fair.Grid
open Finset Selection Selection.System Transfer.Routing
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 9000

variable {V E L : Type} [Fintype E] [Fintype V] [Fintype L]

def Tick (q : ℕ) (x : ℝ) : Prop := ∃ n : ℕ, (q:ℝ) * x = n
variable {q : ℕ} {R : Scheme V L}

theorem scaled_hall {a b : E → V} {w : E → ℝ} {c : V → ℝ}
    {d : E → ℕ} {t : V → ℕ}
    (dw : ∀ e, (q:ℝ) * w e = d e) (tc : ∀ v, (q:ℝ) * c v = t v)
    (h : Hall a b w c) : Enough a b d t := by
  intro S
  have hi := mul_le_mul_of_nonneg_left (h S) (Nat.cast_nonneg q)
  simp only [mul_sum,mul_ite,mul_zero,dw,tc] at hi
  exact_mod_cast hi

def Support (p : R.Route) (a : V) :=
  univ.filter (fun r : V × L => 0 < R.weight a r.1 r.2 * p.part a r.1 r.2)

theorem ticks_route (hq : 0 < q) (h : R.Fits)
    (dw : ∀ e, Tick q (R.demand e)) (tc : ∀ v, Tick q (R.capacity v)) :
    ∃ p : R.Route, ∀ a, ((Support p a).card:ℝ) ≤ (q:ℝ) * R.capacity a := by
  choose d hd using dw
  choose t ht using tc
  have sh := scaled_hall (a:=Prod.fst) (b:=fun e : V × V × L => e.2.1) hd ht h
  obtain ⟨n,hn,cap⟩ := sh.split
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  let m (a b : V) (i : L) := n (a,b,i) + (d (b,a,i) - n (b,a,i))
  have total (a b : V) (i : L) :
      (m a b i:ℝ) + (m b a i:ℝ) = (q:ℝ) * R.weight a b i := by
    simp only [m,Nat.cast_add,Nat.cast_sub (hn _),← hd,Scheme.demand,R.sym b a i]
    ring
  let f (a b : V) (i : L) := if R.weight a b i = 0 then (1:ℝ)/2
    else (m a b i:ℝ) / ((q:ℝ) * R.weight a b i)
  have eq (a b : V) (i : L) :
      (q:ℝ) * (R.weight a b i * f a b i) = (m a b i:ℝ) := by
    rw [← mul_assoc]
    unfold f
    split
    next z =>
      rw [z,mul_zero,zero_mul]
      have g := total a b i
      rw [z,mul_zero] at g
      linarith only [g,Nat.cast_nonneg (α:=ℝ) (m a b i),Nat.cast_nonneg (α:=ℝ) (m b a i)]
    next nz => exact mul_div_cancel₀ _ (mul_ne_zero qp.ne' nz)
  have bound (a : V) : (∑ b, ∑ i, R.weight a b i * f a b i) ≤ R.capacity a := by
    apply le_of_mul_le_mul_left _ qp
    simp only [mul_sum,eq,ht]
    have hs : (∑ b, ∑ i, (m a b i:ℝ)) =
        ∑ e : V × V × L, ((if e.1 = a then (n e:ℝ) else 0) +
          if e.2.1 = a then (d e:ℝ) - (n e:ℝ) else 0) := by
      simp only [m,Nat.cast_add,Nat.cast_sub (hn _),Fintype.sum_prod_type,sum_add_distrib]
      have g : (∑ b, ∑ i, ((d (b,a,i):ℝ) - (n (b,a,i):ℝ))) =
          ∑ b, ∑ v, ∑ i, if v = a then (d (b,v,i):ℝ) - (n (b,v,i):ℝ) else 0 := by
        apply sum_congr rfl
        intro b _
        rw [sum_comm (s:=univ) (t:=univ) (f:=fun v i =>
          if v = a then (d (b,v,i):ℝ) - (n (b,v,i):ℝ) else 0)]
        simp
      rw [g]
      congr 1
      symm
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      simp
    rw [hs]
    have hl := (Nat.cast_le (α:=ℝ)).mpr (cap a)
    simpa only [Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
      Nat.cast_sub (hn _)] using hl
  let p : R.Route := {
    part := f
    bounds := by
      intro a b i
      unfold f
      split
      · norm_num
      next ne =>
        have pos := mul_pos qp ((R.nonneg a b i).lt_of_ne (Ne.symm ne))
        refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_iff₀ pos).mpr ?_⟩
        rw [one_mul,← total]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    complement := by
      intro a b i
      unfold f
      rw [R.sym b a i]
      split
      · norm_num
      next ne => rw [← add_div,total,div_self (mul_ne_zero qp.ne' ne)]
    budget := bound }
  refine ⟨p,fun a => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound a) qp.le)
  simp only [Support,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
  split
  next pos =>
    have gt : 0 < (q:ℝ) * (R.weight a b i * f a b i) := mul_pos qp pos
    rw [eq] at gt ⊢
    exact_mod_cast Nat.succ_le_of_lt (show 0 < m a b i by exact_mod_cast gt)
  rw [eq]
  exact Nat.cast_nonneg _

end Reservations.Paper.Fair.Grid
#print axioms Reservations.Paper.Fair.Grid.ticks_route
