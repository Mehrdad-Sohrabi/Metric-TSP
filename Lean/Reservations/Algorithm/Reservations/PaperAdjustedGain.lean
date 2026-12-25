import Reservations.PaperAdjustedOverlap

/-!
# Adding the higher donor on a free-lower record

The upper orientation is fresh above every lower sign. When its
two possible values offer a total at least 2Y, the clipped sum gains
at least Y times the remaining space. Since the lower orientation
mean is at most one half for each mask, this gains half the mass
of Y, including for a half payment.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family}

def Offers (w : OwnerPlan Z) (q : D.SinglePair j) (k : J) (n : ℕ) (Y : Mask A → ℝ) :=
  ∀ x s, ((Profile.single q).item x s).key = n →
    2 * Y x ≤ w.src j q.k q.c x s + w.src j q.k q.c x (flip k s)

theorem raw_lower (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) {x : Mask A} {s : J → Bool} {n : ℕ}
    (h : n = 55 ∨ n = 33) (a : ((Profile.single q).item x s).key = n) :
    smallDraw (Z q.i) x s ≤ w.src j q.i q.b x s := by
  refine (small_le _ _).trans ?_
  have ha : x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
    rcases h with rfl|rfl
    · obtain ⟨m,_,k⟩ := symbol_five.mp ((key55_iff q x s).mp a).1
      exact ⟨m,k⟩
    obtain ⟨m,_,k⟩ := symbol_three.mp ((key33_iff q x s).mp a).1
    exact ⟨m,k⟩
  have ji := q.earlier.trans q.below
  have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
    apply (readable_read (Z q.i)).2
    intro t ht
    have ne : t ≠ j := by intro eq; rw [eq] at ht;omega
    simp only [flip,ne,↓reduceIte]
  exact src_ge_table_all Z w (D.ht_ne ji) ha.1 ha.2 blind
    (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)

theorem small_gain_exact (w : OwnerPlan Z) (q : D.SinglePair j)
    {n : ℕ}
    (test : n = 55 ∧ number (Z q.i).code = 100 ∨ n = 33)
    {k : J} (lk : D.ht q.i < D.ht k) (ki : D.ht k < D.ht q.k)
    (Y : Mask A → ℝ) (offer : Offers w q k n Y)
    (b C d : Bool) :
    D.stageMean j b C d (fun x s => (Profile.single q).event n x s * smallDraw (Z q.i) x s) +
      D.stageMean j b C d (fun x s => (Profile.single q).event n x s * Y x) -
      D.stageMean j b C d (fun x s =>
        ((Profile.single q).event n x s * Y x) * smallDraw (Z q.i) x s) ≤
    D.stageMean j b C d
      (panelExcess (Profile.single q) n (w.src j q.k q.c) (w.src j q.i q.b)) := by
  let X := panelExcess (Profile.single q) n (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event n
  let T := smallDraw (Z q.i)
  let V := w.src j q.k q.c
  have unit (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = n) :
      T x s + V x s * (1 - T x s) ≤ X x s := by
    have ma := raw_lower Z w q (test.imp And.left id) a
    have vt := w.src_range j q.k q.c x s
    have nn := (w.src_range j q.i q.b x s).1
    unfold X panelExcess Profile.event
    rw [ind_oneP a,one_mul]
    unfold T V
    apply le_min
    · nlinarith only [mul_nonneg (sub_nonneg.mpr vt.2) (sub_nonneg.mpr
        (ma.trans (w.src_range j q.i q.b x s).2))]
    have low : 0 ≤ smallDraw (Z q.i) x s := by
      unfold smallDraw smallPay
      apply div_nonneg _ (by norm_num)
      norm_cast
      dsimp only [smallCell]
      split_ifs <;> first | exact le_rfl | unfold clipZ; omega
    nlinarith only [mul_nonneg vt.1 low,ma]
  have step (x : Mask A) (s : J → Bool) :
      2 * (E x s * T x s + E x s * Y x - (E x s * Y x) * T x s) ≤
        X x s + X x (flip k s) := by
    have e : E x (flip k s) = E x s := event_flip q (D.ht_ne lk) (D.ht_ne ki).symm n x s
    by_cases a : ((Profile.single q).item x s).key = n
    · have a' : ((Profile.single q).item x (flip k s)).key = n := by
        simpa only [single_key,symbol,flip,(D.ht_ne lk).symm,D.ht_ne ki,↓reduceIte] using
          (show ((Profile.single q).item x s).key = n from a)
      have h := add_le_add (unit x s a) (unit x (flip k s) a')
      have t : T x (flip k s) = T x s := by
        unfold T smallDraw
        congr 1
        apply (readable_read (Z q.i)).2
        intro i hi
        have ne : i ≠ k := by rintro rfl;omega
        simp [flip,ne]
      rw [t] at h
      rw [show E x s = 1 from ind_oneP a]
      have lim : T x s ≤ 1 := (raw_lower Z w q (test.imp And.left id) a).trans
        (w.src_range _ _ _ _ _).2
      have extra : 2 * Y x ≤ V x s + V x (flip k s) := offer x s a
      linarith only [mul_le_mul_of_nonneg_right extra (sub_nonneg.mpr lim),h]
    have zero : E x s = 0 := ind_zeroP a
    change 2 * _ ≤ E x s * _ + E x (flip k s) * _
    simp [e,zero]
  have h := D.stage_mono j b C d step
  rw [D.stage_mul,D.stage_sub,D.stage_add,D.stage_add,
    stage_flip (D.ht_ne (ki.trans q.below)).symm b C d X] at h
  unfold E T X at h
  linarith only [h]

theorem small_gain (w : OwnerPlan Z) (q : D.SinglePair j)
    (yes : D.Represented (D.mark q.i)) {n : ℕ}
    (test : n = 55 ∧ number (Z q.i).code = 100 ∨ n = 33)
    {k : J} (lk : D.ht q.i < D.ht k) (ki : D.ht k < D.ht q.k)
    (Y : Mask A → ℝ) (nn : ∀ x, 0 ≤ Y x) (offer : Offers w q k n Y)
    (b C d : Bool) :
    D.stageMean j b C d (fun x s => (Profile.single q).event n x s * smallDraw (Z q.i) x s) +
      (1/2) * D.stageMean j b C d (fun x s => (Profile.single q).event n x s * Y x) ≤
    D.stageMean j b C d
      (panelExcess (Profile.single q) n (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have h := small_gain_exact w q test lk ki Y offer b C d
  have overlapBound := bonus_overlap q (Z q.i) yes test Y nn b C d
  linarith only [h,overlapBound]

end Reservations.Selection.System.Transfer
