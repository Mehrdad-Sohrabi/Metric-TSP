import Reservations.TransferSeparateWindow

/-!
# Fourier coefficients below the higher mark top

Apart from the lower mark itself, coefficients on rows below both
the paired slot and the two donor indices are ordinary unbiased
characters. When the lower owner is itself below the paired slot,
we also remove its two slot rows.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

variable [Fintype J]
namespace Window

theorem low_coeff (U : Window q) {m : ℕ} (top : D.Top m (D.mark q.k))
    (lt : D.ht q.i < m) (below : D.Below m a)
    (free : ∀ d, a ≠ D.value q.i d) :
    U.coeff a = D.coeff 0 a + D.coeff 0 (D.mark q.i + a) := by
  have ear : D.Earlier m (char a) := by
    intro l hl x
    simp only [char,LinearMap.add_apply,below l hl,add_zero]
  let d : F := if U.z then 0 else 1
  let S := D.value q.i q.b
  let T := D.mark q.i
  have e (x : Mask A) :
      lowMask q d x * char a x =
      (char a x + char (T + a) x + phase d * char (S+a) x +
          phase d * char (S+T+a) x)/4 := by
    have h : ind (x S = d) = (1 + phase d * char S x)/2 := by
      rcases binary d with t|t <;> rcases binary (x S) with p|p <;> norm_num [t,p,char,phase,ind]
    unfold lowMask
    change ind (x S = d) * miss T x * char a x = _
    rw [h,miss_char]
    simp only [char_add]
    ring
  have n := D.lower_top top (D.mark_lower q.k)
  have ba : D.Below D.n a := fun _ h => below _ ((n.trans (D.bound _)).le.trans h)
  have sa : D.Below D.n (S+a) := D.below_add (D.value_below _ _) ba
  have ta : D.Below D.n (S+T+a) := D.below_add (D.below_add (D.value_below _ _) (D.mark_below _)) ba
  have sn : S+a ≠ 0 := fun h => free q.b (add_left_cancel (h.trans (double_zero _).symm))
  have tn : S+T+a ≠ 0 := by
    rw [show S + T = D.value q.i (!q.b) from D.mark_partner _ _]
    exact fun h => free _ (add_left_cancel (h.trans (double_zero _).symm))
  unfold coeff mu pos key
  rw [low_stage U.reg U.hh q U.hpc top lt U.z (char a) ear U.b U.C]
  change 32 * (1/8 * D.E 0 (fun x => lowMask q d x * char a x)) = _
  simp only [e,D.E_div,D.E_add,D.E_mul]
  have s0 : D.E 0 (char (S+a)) = 0 := D.fair_nonzero U.reg.complete sa sn
  have t0 : D.E 0 (char (S+T+a)) = 0 := D.fair_nonzero U.reg.complete ta tn
  rw [s0,t0]
  unfold System.coeff T
  ring

theorem both_coeff (U : Window q) (hlo : D.Below (D.ht q.i) (D.mark q.k))
    (below : D.Below (D.ht q.i) a) :
    U.coeff a = D.coeff 0 a + D.coeff 0 (D.mark q.k + a) +
     D.coeff 0 (D.mark q.i + a) + D.coeff 0 (D.mark q.k+D.mark q.i+a) := by
  let Y : Draw J A := fun x _ => char a x
  have read : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) :=
    ((readable_markZero (D:=D) (i:=q.i) le_rfl).comp ind).comp₂
      ((Readable.mask below).comp (fun y => if y = 0 then (1:ℝ) else -1)) (· * ·)
  unfold coeff mu pos key
  rw [stage_below U.reg U.hh q U.hpc hlo Y read U.b U.C U.z]
  unfold Y
  simp only [← mul_assoc, D.mean_ignore]
  have e := sliced q a
  unfold slice at e
  rw [e]
  ring

end Window

namespace Frame
variable (g : Frame q) (U : Window q)
theorem characterize (ha : D.Below (D.ht g.p.k) a)
    (ha' : D.ht q.i < D.ht g.p.k → ∀ d, a ≠ D.value q.i d) :
    U.coeff a = D.coeff 0 a + D.coeff 0 (D.mark g.L + a) := by
  rcases lt_or_gt_of_ne (fun h => g.slotSide U.hh (D.inj h)) with lt|lt
  · have b : D.Below (D.ht q.i) a := fun _ h => ha _ (lt.le.trans h)
    have e := U.hh
    have ta : D.Below (D.ht q.i) (D.mark g.H) := fun _ h => g.top.1 _ (lt.trans_le h)
    have sa := g.lower U.reg U.hh
    have tb : D.Below (D.ht q.i) (D.mark g.L) := fun _ h => sa _ (lt.le.trans h)
    have ha0 := D.fair_coeff (top_add_below g.top ha) (D.bound _)
    have hb0 := D.fair_coeff (top_add_below (top_add_below g.top sa) ha) (D.bound _)
    rcases g.sides with side|side
    · rw [U.both_coeff (side.1 ▸ ta) b,← side.1,← side.2.1,ha0,hb0]
      ring
    rw [U.both_coeff (side.2.1 ▸ tb) b,← side.1,← side.2.1,add_comm (D.mark g.L) (D.mark g.H),ha0,hb0]
    ring
  obtain ⟨l,h⟩ := g.slotBound lt
  rw [l]
  exact U.low_coeff (h ▸ g.top) lt ha (ha' lt)

theorem simple (ha : D.Below (D.ht g.p.k) a) (hb : D.Below (D.ht q.i) a) :
    U.coeff a = D.coeff 0 a + D.coeff 0 (D.mark g.L + a) :=
  g.characterize U ha (fun _ d e => by
    have h := hb _ le_rfl
    rw [e,(D.top _ _).2] at h
    exact one_ne_zero h)

theorem unbiased (ha : D.Below (D.ht g.p.k) a)
    (ha' : D.ht q.i < D.ht g.p.k → ∀ d, a ≠ D.value q.i d)
    (no : a ≠ 0) (nl : a ≠ D.mark g.L) : U.coeff a = 0 := by
  have ba : D.Below D.n a := fun _ h => ha _ ((g.p.below.trans (D.bound _)).le.trans h)
  have nn : D.mark g.L + a ≠ 0 := fun h => nl (add_left_cancel (h.trans (double_zero _).symm))
  rw [g.characterize U ha ha',D.fair_nonzero U.reg.complete ba no,
    D.fair_nonzero U.reg.complete (D.below_add (D.mark_below _) ba) nn,add_zero]

end Frame

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Frame.unbiased
