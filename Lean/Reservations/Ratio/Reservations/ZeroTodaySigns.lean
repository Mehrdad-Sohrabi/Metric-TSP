import Reservations.ZeroTodayMoments

/-!
# §13. Restricting one or two active triples to the triple regime

The first mark has a fresh pivot. The two lower sign coins give a factor
of four in an intersection. The omitted full regime saves half on each
individual test, with equality on both tests together if the other
residual still has a pivot at or above the common upper index.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e q : Bool}

def ticket (D : System I J A) (r : A) (M u c : J) (p a b : Bool)
    (x : Mask A) (s : J → Bool) : Prop :=
  x (D.mark M) = 0 ∧ x (D.mark u) = 0 ∧ x (D.mark c) = 0 ∧
    x r ≠ 0 ∧ evenSigns M u c p a b s

theorem parity_two (D : System I J A) (p a b q d e : Bool)
    (um : u ≠ M) (cm : c ≠ M) (cu : c ≠ u) (fm : f ≠ M) (fc : f ≠ c)
    (g : Mask A → ℝ) :
    D.mean (fun x s => g x * ind (evenSigns M u c p a b s ∧ evenSigns M u f q d e s)) =
      D.E 0 g / 4 := by
  let Y := fun x s => g x * ind (evenSigns M u c p a b s ∧ evenSigns M u f q d e s)
  have eq (x : Mask A) (s : J → Bool) :
      Y x s + Y x (flip c s) = g x * ind (evenSigns M u f q d e s) := by
    have opp : pop (decide (s c = b)) + pop (decide ((!s c) = b)) = 1 := by
      cases b <;> cases h : s c <;> simp [pop]
    have toggle : evenSigns M u c p a b (flip c s) ↔ ¬evenSigns M u c p a b s := by
      simp only [evenSigns,Nat.even_iff,flip,cm.symm,cu.symm,↓reduceIte]
      omega
    have keep : evenSigns M u f q d e (flip c s) ↔ evenSigns M u f q d e s := by
      simp only [evenSigns,flip,cm.symm,cu.symm,fc,↓reduceIte]
    by_cases h : evenSigns M u c p a b s <;> simp [Y,toggle,keep,h,ind]
  have h := congrArg D.mean (funext fun x => funext fun s => eq x s)
  rw [D.mean_add,D.mean_flip c Y,D.parity_half M u f q d e um fm g] at h
  change D.mean Y = _
  linarith only [h]

theorem drop_owner (top : D.Top (D.ht M) (D.mark j)) {g : Mask A → ℝ}
    (low : D.Earlier (D.ht M) g) :
    D.E 0 (fun x => miss (D.mark j) x * g x) = D.E 0 g / 2 :=
  D.fair_draw top (D.bound M) low

theorem ticket_le (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (lt : D.ht c < D.ht u)
    (lo : D.ht u < D.ht M) (nd : D.mark M ≠ D.mark u + D.mark c)
    {r : A} (hr : D.Below (D.ht M) r) (p a b : Bool) :
    D.chargeMean j (fun x s => ind (ticket D r M u c p a b x s)) ≤ 1/32 := by
  have ne {k l : J} (h : D.ht k < D.ht l) : k ≠ l := fun e => h.ne (congrArg D.ht e)
  let Y := fun x : Mask A => miss (D.mark M) x * miss (D.mark u) x * miss (D.mark c) x
  let g := fun x : Mask A => Y x - Y x * miss r x
  have ey : D.E 0 Y = 1/8 := D.disjoint_char reg.complete
    (D.mark_below M) (D.mark_below u) (D.mark_below c) (hh.nz _) (hh.nz _) (hh.nz _)
    (hh.inj.ne (ne lo).symm) (hh.inj.ne (ne (lt.trans lo)).symm) (hh.inj.ne (ne lt).symm) nd
  have half : D.E 0 Y / 2 ≤ D.E 0 (fun x => Y x * miss r x) :=
    D.E_halving_three reg.complete (D.mark_below M) (D.mark_below u) (D.mark_below c)
      (fun _ h => hr _ ((D.bound M).le.trans h))
  have earlier : D.Earlier (D.ht M) g := by
    intro k hk x
    simp only [g,Y,miss,LinearMap.add_apply,D.mark_lower M k hk,
      D.mark_lower u k (lo.le.trans hk),D.mark_lower c k ((lt.trans lo).le.trans hk),
      hr k hk,add_zero]
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * ind (ticket D r M u c p a b x s) =
       (miss (D.mark j) x * g x) * ind (evenSigns M u c p a b s) := by
    simp only [ticket,ind_and,g,Y,miss]
    by_cases z : x r = 0 <;> simp [ind,z]
  rw [chargeMean,funext (fun x => funext (eq x)),D.parity_half _ _ _ _ _ _ (ne lo)
    (ne (lt.trans lo)) _,drop_owner top earlier]
  unfold g
  rw [D.E_sub]
  linarith only [ey,half]

/-- When both residual tops reach u, the bit r stays fair on all four zeros. -/
theorem off_four (reg : D.Regular)
    {r : A} (ht : D.Top (D.ht u) r) (low : D.ht c < D.ht u)
    (low' : D.ht f < D.ht u) {k : ℕ} (op : D.Top k (r + D.mark M))
    (kl : D.ht u ≤ k) :
    D.E 0 (fun x => miss (D.mark M) x * miss (D.mark u) x * miss (D.mark c) x *
      miss (D.mark f) x * miss r x) =
    D.E 0 (fun x => miss (D.mark M) x * miss (D.mark u) x * miss (D.mark c) x *
      miss (D.mark f) x) / 2 := by
  have bound : D.Below D.n r := fun _ h => ht.1 _ ((D.bound u).trans_le h)
  have kill {v : A} {l : ℕ} (tv : D.Top l v) (lv : D.ht u ≤ l)
      (bv : D.Below D.n v) :
      D.E 0 (fun x => char v x * (miss (D.mark u) x * (miss (D.mark c) x * miss (D.mark f) x))) = 0 := by
    have bc : D.Below l (D.mark c) := fun _ h => D.mark_lower _ _ (low.le.trans (lv.trans h))
    have bf : D.Below l (D.mark f) := fun _ h => D.mark_lower _ _ (low'.le.trans (lv.trans h))
    have bu : D.Below l (D.mark u) := fun _ h => D.mark_lower _ _ (lv.trans h)
    exact char_extend _ (char_pair reg bv (D.mark_below c) (D.mark_below f)
      (high_row_off tv bc bf))
      (char_pair reg (D.below_add bv (D.mark_below u)) (D.mark_below c) (D.mark_below f)
        (high_row_off (top_add_below tv bu) bc bf))
  let g := fun x : Mask A => miss (D.mark M) x * (miss (D.mark u) x *
    (miss (D.mark c) x * miss (D.mark f) x))
  have hz : D.E 0 (fun x => char r x * g x) = 0 :=
    char_extend _ (kill ht le_rfl bound) (kill op kl (D.below_add bound (D.mark_below M)))
  let Y := fun x : Mask A => miss (D.mark M) x * miss (D.mark u) x *
    miss (D.mark c) x * miss (D.mark f) x
  have eq (x : Mask A) : Y x * miss r x = (Y x + char r x * g x)/2 := by
    rw [miss_char r]
    unfold Y g
    ring
  change D.E 0 (fun x => Y x * miss r x) = D.E 0 Y / 2
  rw [funext eq,D.E_div,D.E_add,hz,add_zero]

theorem ticket_overlap (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j))
    (lt : D.ht c < D.ht u) (lt' : D.ht f < D.ht u) (lo : D.ht u < D.ht M)
    (fc : f ≠ c) (nd : D.mark M ≠ D.mark u + D.mark c)
    {r : A} (ht : D.Top (D.ht u) r) {k : ℕ} (op : D.Top k (r + D.mark M))
    (kl : D.ht u ≤ k) (p a b q d e : Bool) :
    1/128 ≤ D.chargeMean j (fun x s =>
      ind (ticket D r M u c p a b x s ∧ ticket D r M u f q d e x s)) := by
  have ne {l h : J} (a : D.ht l < D.ht h) : l ≠ h := fun e => a.ne (congrArg D.ht e)
  let Y := fun x : Mask A => miss (D.mark M) x * miss (D.mark u) x * miss (D.mark c) x
  let U := fun x : Mask A => Y x * miss (D.mark f) x
  let g := fun x : Mask A => U x - U x * miss r x
  have ey : D.E 0 Y = 1/8 := D.disjoint_char reg.complete
    (D.mark_below M) (D.mark_below u) (D.mark_below c) (hh.nz _) (hh.nz _) (hh.nz _)
    (hh.inj.ne (ne lo).symm) (hh.inj.ne (ne (lt.trans lo)).symm) (hh.inj.ne (ne lt).symm) nd
  have half : D.E 0 Y / 2 ≤ D.E 0 U :=
    D.E_halving_three reg.complete (D.mark_below M) (D.mark_below u) (D.mark_below c)
      (D.mark_below f)
  have fair : D.E 0 (fun x => U x * miss r x) = D.E 0 U / 2 :=
    off_four reg ht lt lt' op kl
  have hr : D.Below (D.ht M) r := fun _ h => ht.1 _ (lo.trans_le h)
  have earlier : D.Earlier (D.ht M) g := by
    intro k hk x
    simp only [g,U,Y,miss,LinearMap.add_apply,D.mark_lower M k hk,
      D.mark_lower u k (lo.le.trans hk),D.mark_lower c k ((lt.trans lo).le.trans hk),
      D.mark_lower f k ((lt'.trans lo).le.trans hk),hr k hk,add_zero]
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * ind (ticket D r M u c p a b x s ∧ ticket D r M u f q d e x s) =
      (miss (D.mark j) x * g x) * ind (evenSigns M u c p a b s ∧ evenSigns M u f q d e s) := by
    by_cases m : x (D.mark M) = 0
    swap
    · simp [ticket,g,U,Y,miss,ind,m]
    by_cases w : x (D.mark u) = 0
    swap
    · simp [ticket,g,U,Y,miss,ind,w]
    by_cases z : x r = 0
    · simp [ticket,g,U,Y,miss,ind,z]
    simp only [ticket,m,w,z,ne_eq,not_false_eq_true,true_and,g,U,Y,miss,show ind True = 1 from by simp [ind],
      show ind False = 0 from by simp [ind],one_mul,mul_zero,sub_zero,ind_and]
    ring
  rw [chargeMean,funext (fun x => funext (eq x)),parity_two D _ _ _ _ _ _
    (ne lo) (ne (lt.trans lo)) (ne lt) (ne (lt'.trans lo)) fc _,drop_owner top earlier]
  unfold g
  rw [D.E_sub,fair]
  linarith only [ey,half]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.ticket_le
#print axioms Reservations.Selection.System.Transfer.ZeroData.ticket_overlap
