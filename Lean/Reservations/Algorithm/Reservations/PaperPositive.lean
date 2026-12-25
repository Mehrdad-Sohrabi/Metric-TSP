import Reservations.PaperLowerBlock

/-!
# Positive homogeneous conditioning in §13

The extra equation is `[d] = 0`. The acceptance identity is the
counterpart to `picked_homR` for the opposite conditioning.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem fair_three_row (hh : D.Distinct) (complete : D.Coordinates) {d : A} {k o : J}
    (hd : D.Below D.n d) (hd0 : d ≠ 0)
    (hik : d ≠ D.mark k) (hio : d ≠ D.mark o) (hko : k ≠ o) (hx : D.mark o ≠ d + D.mark k) :
    D.E 0 (fun x => miss (d) x * miss (D.mark k) x * miss (D.mark o) x) = 1/8 := by
  have h (x : Mask A) : miss (d) x * miss (D.mark k) x * miss (D.mark o) x =
      (1 + char (d) x + char (D.mark k) x + char (D.mark o) x
        + char (d + D.mark k) x + char (d + D.mark o) x
        + char (D.mark k + D.mark o) x + char (d + D.mark k + D.mark o) x)/8 := by
    simp only [miss_char,char_add]
    ring
  have ne2 {u v : J} (huv : u ≠ v) : D.mark u + D.mark v ≠ 0 :=
    fun e => huv (hh.inj (add_right_cancel (e.trans (double_zero _).symm)))
  have ne3 : d + D.mark k + D.mark o ≠ 0 := by
    intro e
    apply hx
    calc D.mark o = (d + D.mark k + D.mark o) + (d + D.mark k) := by
          rw [add_comm (d + D.mark k) (D.mark o),add_assoc,double_zero,add_zero]
      _ = d + D.mark k := by rw [e,zero_add]
  have bi := hd
  have bk := D.mark_below k
  have bo := D.mark_below o
  have c1 := D.fair_nonzero complete hd hd0
  have c2 := D.fair_mark hh complete k
  have c3 := D.fair_mark hh complete o
  have c4 := D.fair_nonzero complete (D.below_add bi bk) (fun eq => hik (add_right_cancel (eq.trans (double_zero _).symm)))
  have c5 := D.fair_nonzero complete (D.below_add bi bo) (fun eq => hio (add_right_cancel (eq.trans (double_zero _).symm)))
  have c6 := D.fair_nonzero complete (D.below_add bk bo) (ne2 hko)
  have c7 := D.fair_nonzero complete (D.below_add (D.below_add bi bk) bo) ne3
  unfold coeff at c1 c2 c3 c4 c5 c6 c7
  rw [funext h,D.E_div]
  simp only [D.E_add,D.E_const,c1,c2,c3,c4,c5,c6,c7,add_zero]

variable [Fintype J] (ok : J → Bool → Finset I → Prop)
theorem picked_positiveR (hh : D.Distinct) (complete : D.Coordinates) (j : J) (b : Bool) {d : A}
    (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    2 * D.E 0 (fun x => miss d x * D.massR ok x (D.value j b)) =
      samples J / 4 - D.E 0 (fun x => miss d x * (miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.ExclAt ok x s j b))) := by
  have hpt : ∀ x, 2 * D.massR ok x (D.value j b) = miss (D.mark j) x * samples J -
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b) := by
    intro x
    rw [D.mass_pairR ok x _ j]
    rw [sum_congr rfl (fun s _ => by rw [D.slot_pairedR ok x s j b,D.ind_allowedAt ok x s j b])]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,samples]
    ring
  have hfun : (fun x => 2 * (miss d x * D.massR ok x (D.value j b))) =
      fun x => samples J * (miss d x * miss (D.mark j) x) -
        miss d x * (miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b)) := by
    funext x
    have := hpt x
    linear_combination miss d x * this
  have hE := congrArg (D.E 0) hfun
  rw [D.E_mul,D.E_sub,D.E_mul,
    D.fair_pairP complete hd (D.mark_below j) hd0 (hh.nz j) hdj] at hE
  rw [hE]
  ring


omit [Fintype J] in
/-- Additional conditioning cannot increase an unnormalized charge. -/
theorem positive_charge (d : A) (f : Mask A → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.E 0 (fun x => miss d x * f x) ≤ D.E 0 f :=
  D.ev_mono 0 (fun _ => fair) _ fun x => mul_le_of_le_one_left (hf x) (miss_bounds _ _).2

end Reservations.Selection.System
