import CloudCoverRadix

/-! An arbitrary LP minimizer, even one obtained from a larger flow
formulation, must have integral covering coordinates. Only availability
of a bounded integral optimum for nonnegative costs is used. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
variable {C : Type} [Fintype C] {m : ℕ} {r : C → ℕ} {c : C → ℤ}
  {x y z : C → ℝ}

def BoundedOptima (K : Set (C → ℝ)) :=
  ∀ w : C → ℝ, 0 ≤ w → ∃ x, TDI.minimizes K w x ∧ Digits x

theorem radix_positive (m : ℕ) (r : C → ℕ) (hc : 0 ≤ c) (i : C) :
    1 ≤ decode (radix m r c) i := by
  unfold decode radix
  push_cast
  have h : (0:ℝ) ≤ c i := by exact_mod_cast (show 0 ≤ c i from hc i)
  exact le_add_of_nonneg_of_le (by positivity) (one_le_pow₀ (by norm_num))

theorem radix_score (m : ℕ) (r : C → ℕ) (c : C → ℤ) (x : C → ℝ) :
    decode (radix m r c) ⬝ᵥ x = (3:ℝ)^m * (decode c ⬝ᵥ x) + serial r ⬝ᵥ x := by
  simp only [dotProduct,radix,serial,decode,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem radix_strict (inj : Function.Injective r) (range : ∀ i, r i < m)
    (hx : Digits x) (hy : Digits y) (lt : decode c ⬝ᵥ x < decode c ⬝ᵥ y) :
    decode (radix m r c) ⬝ᵥ x < decode (radix m r c) ⬝ᵥ y := by
  rw [radix_score,radix_score]
  have nonneg : 0 ≤ serial r ⬝ᵥ y :=
    sum_nonneg fun i _ => mul_nonneg (by unfold serial; positivity) (hy.bounds i).1
  have low : serial r ⬝ᵥ x ≤ (3:ℝ)^m-1 := subcode inj hx univ fun i _ => range i
  linarith only [nonneg,low,mul_le_mul_of_nonneg_left (hx.score_step hy lt)
    (show (0:ℝ) ≤ 3^m by positivity)]

theorem radix_injective (inj : Function.Injective r) (range : ∀ i, r i < m)
    (hx : Digits x) (hy : Digits y)
    (same : decode (radix m r c) ⬝ᵥ x = decode (radix m r c) ⬝ᵥ y) : x = y := by
  rcases lt_trichotomy (decode c ⬝ᵥ x) (decode c ⬝ᵥ y) with lt|eq|gt
  · exact ((radix_strict inj range hx hy lt).ne same).elim
  · rw [radix_score,radix_score,eq] at same
    exact serial_inj inj hx hy (add_left_cancel same)
  exact ((radix_strict inj range hy hx gt).ne same.symm).elim

def adjust (w : C → ℝ) (i : C) (t : ℝ) (j : C) :=
  3*w j + if j = i then t else 0

theorem adjust_score (w : C → ℝ) (i : C) (t : ℝ) (x : C → ℝ) :
    adjust w i t ⬝ᵥ x = 3*(w ⬝ᵥ x) + t*x i := by
  simp only [dotProduct,adjust,add_mul,sum_add_distrib,mul_assoc,mul_sum,ite_mul,zero_mul]
  rw [sum_ite_eq' univ i (fun j => t*x j),ite_eq_left (mem_univ _)]

variable {K : Set (C → ℝ)}

theorem perturbation (opt : BoundedOptima K) (inj : Function.Injective r)
    (range : ∀ i, r i < m) (hc : 0 ≤ c)
    (best : TDI.minimizes K (decode (radix m r c)) x) (hx : Digits x)
    (i : C) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    TDI.minimizes K (adjust (decode (radix m r c)) i t) x := by
  have nn : 0 ≤ adjust (decode (radix m r c)) i t := by
    intro j
    change 0 ≤ 3 * decode (radix m r c) j + if j = i then t else 0
    have h := radix_positive m r hc j
    split <;> rcases ht with rfl | rfl <;> linarith
  obtain ⟨y,chosen,hy⟩ := opt _ nn
  have eq : x = y := by
    apply radix_injective (c:=c) inj range hx hy
    rcases (best.2 _ chosen.1).eq_or_lt with eq|lt
    · exact eq
    have bound := chosen.2 x best.1
    rw [adjust_score,adjust_score] at bound
    have gap := hx.score_step hy lt
    rcases ht with rfl|rfl <;> linarith only [bound,gap,(hx.bounds i).1,(hx.bounds i).2,
      (hy.bounds i).1,(hy.bounds i).2]
  exact eq.symm ▸ chosen

theorem decode_optimum (opt : BoundedOptima K) (inj : Function.Injective r)
    (range : ∀ i, r i < m) (hc : 0 ≤ c)
    (solved : TDI.minimizes K (decode (radix m r c)) z) :
    Digits z ∧ TDI.minimizes K (decode c) z := by
  obtain ⟨x,best,hx⟩ := opt (decode (radix m r c)) (fun i => zero_le_one.trans (radix_positive m r hc i))
  have eq : x = z := by
    funext i
    have up := (perturbation opt inj range hc best hx i 1 (.inl rfl)).2 z solved.1
    have dn := (perturbation opt inj range hc best hx i (-1) (.inr rfl)).2 z solved.1
    rw [adjust_score,adjust_score] at up dn
    linarith only [up,dn,best.2 z solved.1,solved.2 x best.1]
  subst z
  obtain ⟨y,h,hy⟩ := opt (decode c) fun i => by change (0 : ℝ) ≤ c i; exact_mod_cast (show 0 ≤ c i from hc i)
  refine ⟨hx,best.1,fun v hv => le_trans ?_ (h.2 v hv)⟩
  exact le_of_not_gt fun lt => (radix_strict inj range hy hx lt).not_ge (best.2 y h.1)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.decode_optimum
