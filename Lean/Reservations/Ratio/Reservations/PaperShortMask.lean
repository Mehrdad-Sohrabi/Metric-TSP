import Reservations.PaperPartnerTriangle

/-!
# The upper witness below the residual pivot

Write R=U+C and D₀=R+w with the lower witness w strictly below U.
At the lower donor the full regime is available on the two zero tests
J=U=0. The B weight of these tests is 1/16. On C their extra cost
after fixing the two donor planes is at most a factor of four, or
a factor of two when w and C belong to the same slot owner.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (q : D.SinglePair j) (p : D.SinglePair q.k)

structure ShortPanel where
  k : J
  t : J
  d : Bool
  e : Bool
  lt : D.ht t < D.ht k
  wt : D.ht p.i < D.ht k
  row_eq : row q = D.value k d + D.value t e

namespace ShortPanel
variable {q p} (S : ShortPanel q p)

def cover (x : Mask A) : Prop := x (D.mark S.k) = 0 ∧ x (D.value S.k S.d) = 0

theorem top : D.Top (D.ht S.k) (row q) := D.repr_top _ _ S.lt S.row_eq

theorem lower_eq (pk : p.k = q.i) :
    D.mark q.i = D.value S.k S.d + (D.value S.t S.e + D.value p.i p.b) := by
  exact (partner_sum q pk).trans ((congrArg (D.value p.i p.b + ·) S.row_eq).trans (by abel))

theorem lower_top (pk : p.k = q.i) : D.Top (D.ht S.k) (D.mark q.i) := by
  rw [S.lower_eq pk]
  exact top_add_below (D.top _ _) (D.below_add (below_of_top_lt (D.top _ _) S.lt)
    (below_of_top_lt (D.top _ _) S.wt))

theorem lower_off (hh : D.Distinct) (pk : p.k = q.i) :
    D.Nonslot (D.mark q.i + D.value S.k S.d) := by
  rw [cancel_left (S.lower_eq pk)]
  exact fun i b => slot_add_slot_ne hh _ _ i _ _ b

theorem slots_ne (hh : D.Distinct) (pk : p.k = q.i) :
    D.value p.i p.b ≠ D.value S.t S.e := by
  intro eq
  have h := S.lower_eq pk
  rw [eq,double_zero,add_zero] at h
  exact hh.sep _ _ _ h

theorem sum_ne (hh : D.Distinct) (pk : p.k = q.i) :
    D.mark S.k ≠ D.value S.t S.e + D.value p.i p.b := by
  intro eq
  have h := S.lower_eq pk
  rw [←eq,D.mark_partner] at h
  exact hh.sep _ _ _ h

theorem mark_low : D.Below (D.ht S.k) (D.mark S.k) := D.mark_lower _

theorem B_mask (pk : p.k = q.i) (x : Mask A) :
    (1 - miss (row q) x) * (miss (D.mark q.i) x * ind (S.cover x)) =
      miss (D.value S.k S.d) x * (miss (D.mark S.k) x *
        ((1 - miss (D.value S.t S.e) x) * (1 - miss (D.value p.i p.b) x))) := by
  have h₁ : x (row q) = x (D.value S.k S.d) + x (D.value S.t S.e) :=
    (congrArg x S.row_eq).trans (map_add _ _ _)
  have h₂ : x (D.mark q.i) = x (row q) + x (D.value p.i p.b) := by
    rw [partner_sum q pk,map_add,add_comm]
  simp only [cover,miss,ind_and,h₂,h₁]
  by_cases a : x (D.value S.k S.d) = 0
  · rcases binary (x (D.value S.t S.e)) with e|e <;>
      rcases binary (x (D.value p.i p.b)) with f|f <;>
      simp [a,e,f,ind,double_zero]
  simp [a,ind]

theorem fresh_B (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i) :
    D.E 0 (fun x => miss (D.mark S.k) x *
        ((1 - miss (D.value S.t S.e) x) * (1 - miss (D.value p.i p.b) x))) = 1/8 := by
  have h := D.disjoint_char reg.complete (D.mark_below S.k) (D.value_below S.t S.e)
    (D.value_below p.i p.b) (hh.nz _) (D.value_nonzero _ _) (D.value_nonzero _ _)
    (hh.sep _ _ _) (hh.sep _ _ _) (S.slots_ne hh pk).symm (S.sum_ne hh pk)
  have a := mixed_pair reg (D.value_below S.t S.e) (D.mark_below S.k)
    (D.value_nonzero _ _) (hh.nz _) (hh.sep _ _ _).symm
  have b := mixed_pair reg (D.value_below p.i p.b) (D.mark_below S.k)
    (D.value_nonzero _ _) (hh.nz _) (hh.sep _ _ _).symm
  have f (x : Mask A) :
      miss (D.mark S.k) x * ((1 - miss (D.value S.t S.e) x) * (1 - miss (D.value p.i p.b) x)) =
      (1 - miss (D.value S.t S.e) x) * miss (D.mark S.k) x +
      (1 - miss (D.value p.i p.b) x) * miss (D.mark S.k) x -
      miss (D.mark S.k) x +
      miss (D.mark S.k) x * miss (D.value S.t S.e) x * miss (D.value p.i p.b) x := by ring
  rw [funext f,D.E_add,D.E_sub,D.E_add,a,b,h,D.miss_mean,D.fair_mark hh reg.complete]
  norm_num

theorem full_B (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i) :
    D.E 0 (fun x => (1 - miss (row q) x) * (miss (D.mark q.i) x * ind (S.cover x))) = 1/16 := by
  have early : D.Earlier (D.ht S.k) (fun x => miss (D.mark S.k) x *
        ((1 - miss (D.value S.t S.e) x) * (1 - miss (D.value p.i p.b) x))) := by
    intro l hl x
    simp only [D.earlier_miss S.mark_low l hl x,
      D.earlier_miss (below_of_top_lt (D.top _ _) S.lt) l hl x,
      D.earlier_miss (below_of_top_lt (D.top _ _) S.wt) l hl x]
  rw [funext (S.B_mask pk),D.fair_draw (D.top S.k S.d) (D.bound S.k) early,S.fresh_B reg hh pk]
  norm_num

variable [Fintype J]
theorem read (pk : p.k = q.i) :
    D.Readable (D.ht q.i) (fun x (_ : J → Bool) => ind (S.cover x)) := by
  have hi := D.lower_top (S.lower_top pk) (D.mark_lower _)
  exact ((readable_mark (D:=D) S.k).mono hi.le).comp₂
    ((readable_value (D:=D) S.k S.d).mono hi) (fun a b => ind (a = 0 ∧ b = 0))

theorem amount_C (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i) :
    1/32 ≤ PartnerAmount q p true (fun x _ => ind (S.cover x)) := by
  have low : D.Below D.n (row q) := D.below_add (D.mark_below _) (D.value_below _ _)
  have base := late_partner_mask reg hh q pk
  have hal := D.E_halving_three reg.complete low (D.mark_below q.i) (D.mark_below p.i)
    (D.mark_below S.k)
  have hal' := mask_four_half reg low (D.mark_below q.i) (D.mark_below p.i)
    (D.mark_below S.k) (D.value_below S.k S.d)
  simp only [PartnerAmount,↓reduceIte]
  rw [D.mean_ignore]
  change 1/32 ≤ D.E 0 (fun x => miss (row q) x * (miss (D.mark q.i) x *
    (miss (D.mark p.i) x * ind (x (D.mark S.k) = 0 ∧ x (D.value S.k S.d) = 0))))
  simp_rw [ind_and,←mul_assoc]
  simp_rw [←mul_assoc] at base
  unfold miss at base hal hal' ⊢
  linarith only [base,hal,hal']

theorem amount_C_shared (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i)
    (same : p.i = S.t) :
    1/16 ≤ PartnerAmount q p true (fun x _ => ind (S.cover x)) := by
  have low : D.Below D.n (row q) := D.below_add (D.mark_below _) (D.value_below _ _)
  have base := late_partner_mask reg hh q pk
  have hal := D.E_halving_three reg.complete low (D.mark_below q.i) (D.mark_below p.i)
    (D.mark_below S.k)
  have eq (x : Mask A) : miss (row q) x * (miss (D.mark q.i) x *
      (miss (D.mark p.i) x * ind (S.cover x))) =
      miss (row q) x * miss (D.mark q.i) x * miss (D.mark p.i) x * miss (D.mark S.k) x := by
    by_cases a : x (row q) = 0
    · by_cases m : x (D.mark q.i) = 0
      · by_cases z : x (D.mark p.i) = 0
        · have w : x (D.value p.i p.b) = 0 := by
            have h := a
            rw [mark_row q pk,map_add,m,zero_add] at h
            exact h
          have t : x (D.value S.t S.e) = 0 := by rw [←same,active_bit _ p.b z,w]
          have k : x (D.value S.k S.d) = 0 := by
            have h := (congrArg x S.row_eq).symm.trans a
            rw [map_add,t,add_zero] at h
            exact h
          simp [cover,miss,ind,a,m,z,k]
        simp [miss,ind,z]
      simp [miss,ind,m]
    simp [miss,ind,a]
  simp only [PartnerAmount,↓reduceIte]
  rw [D.mean_ignore,funext eq]
  simp_rw [←mul_assoc] at base
  linarith only [base,hal]

end ShortPanel
end Reservations.Selection.System.Transfer
