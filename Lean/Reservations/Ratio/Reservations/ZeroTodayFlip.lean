import Reservations.ZeroTodayPlane

/-!
# §13, pair the two orientations of the upper slot

The union of the two live-edge events costs at most 3/32. In their
intersection, an available triple would consume one orientation. A
second positive bit is therefore sufficient for the bound 11/4.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M u c : J} {p b f t : Bool}

theorem some_sign (M u c : J) (p f t : Bool) (s : J → Bool)
    (mu : M ≠ u) (mc : M ≠ c) :
    evenSigns M u c p f t s ∨ evenSigns M u c p f t (flip M s) := by
  have he : pop (decide (s M = p)) + pop (decide ((!s M) = p)) = 1 := by
    cases p <;> cases h : s M <;> simp [pop]
  simp only [evenSigns,Nat.even_iff,flip,mu.symm,mc.symm,↓reduceIte]
  omega

/-- If both orientations are live, no eligible pair of marks vanishes. -/
theorem not_pair
    {x : Mask A} {s : J → Bool}
    (l : uncovered D j k i b x s) (l' : uncovered D j k i b x (flip M s)) (m : x (D.mark M) = 0)
    (mu : M ≠ u) (mc : M ≠ c) (uc : u ≠ c)
    (h : D.mark j + D.value M p = D.value u f + D.value c t) :
    ¬ (x (D.mark u) = 0 ∧ x (D.mark c) = 0) := by
  rintro ⟨a,d⟩
  have ev (s' : J → Bool) (hs : evenSigns M u c p f t s') : D.TripleEvent x s' j :=
    ⟨l.1.1,M,u,c,p,f,t,mu,mc,uc,from_row h,m,a,d,hs⟩
  rcases some_sign M u c p f t s mu mc with yes|yes
  · exact l.2 (.inr (ev _ yes))
  exact l'.2 (.inr (ev _ yes))

theorem one_live (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.ht i < D.ht M) :
    64 * D.mean (fun x s => ind (uncovered D j k i b x s ∨ uncovered D j k i b x (flip M s))) ≤ 3 := by
  have lo := low.trans (D.lower_top top (D.mark_lower j))
  have h := quiet_mass reg hh top lo b true true
  have test : D.Readable (D.ht j) (quiet D j i b) :=
    (((full_at reg hh (top_le reg hh j)).comp Not).comp₂ (readable_positive lo b) And).comp ind
  rw [stage_charge (early_of_readable test)] at h
  have bound : D.mean (fun x s => ind (uncovered D j k i b x s ∨ uncovered D j k i b x (flip M s))) ≤
      D.mean (fun x s => miss (D.mark j) x * quiet D j i b x s) := by
    apply D.mean_mono
    intro x s
    have pay (s' : J → Bool) (l : uncovered D j k i b x s') (si : s' i = s i) :
        miss (D.mark j) x * quiet D j i b x s = 1 := by
      have off : ¬full D j x :=
        fun a => l.2 (.inl a)
      have pc := l.1.2.2.2
      unfold PositiveC at pc
      rw [si] at pc
      rw [miss,ind_oneP l.1.1,one_mul,quiet]
      exact ind_oneP ⟨off,pc⟩
    by_cases live' : uncovered D j k i b x s ∨ uncovered D j k i b x (flip M s)
    · rw [ind_oneP live']
      rcases live' with l|l
      · exact (pay _ l rfl).ge
      exact (pay _ l (by simp [flip,show i ≠ M from fun e => low.ne (congrArg D.ht e)])).ge
    rw [ind_zeroP live']
    exact mul_nonneg (miss_bounds _ _).1 (ind_nonneg _)
  unfold chargeMean at h
  linarith only [h,bound]

/-- Given both orientations, one extra nonzero row suffices. -/
theorem cost_flipped (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (low : D.ht i < D.ht M)
    {v : A} (hv : D.Below (D.ht M) v)
    (h : outside_two (D.mark j + D.value M p + v) (D.value i b) (D.mark i))
    (h' : outside_two (D.mark j + D.value M (!p) + v) (D.value i b) (D.mark i))
    (extra : ∀ x s, uncovered D j k i b x s → uncovered D j k i b x (flip M s) →
      x (D.mark M) = 0 → x v ≠ 0) : upperCost D j k i b ≤ 11/4 := by
  have other : outside_two (D.mark j + D.value M p + v + D.mark M)
      (D.value i b) (D.mark i) := by
    rw [add_right_comm _ v,add_assoc (D.mark j),D.mark_partner]
    exact h'
  have hz := twice_off_zero reg (value_below_of_lt b low)
    (fun _ ht => D.mark_lower i _ (low.le.trans ht)) top (D.bound M) (D.mark_lower M)
    (D.below_add (D.translate M top p) hv) h other
  have both := mass_five reg hh
    (fun x s => uncovered D j k i b x s ∧ uncovered D j k i b x (flip M s))
    (fun _ _ h => h.1.1) (low.trans (D.lower_top top (D.mark_lower j)))
    (D.below_add (D.mark_below j) (D.value_below M p))
    (fun _ ht => hv _ ((D.bound M).le.trans ht)) hz
    (fun x s a m =>
      ⟨fun v => a.1.2 (.inl ⟨a.1.1.1,M,p,top,v,m⟩),
       extra x s a.1 a.2 m⟩)
  have one := one_live (k:=k) (b:=b) reg hh top low
  let f := fun x s => ind (uncovered D j k i b x s)
  have eq (x : Mask A) (s : J → Bool) :
      ind (uncovered D j k i b x s ∨ uncovered D j k i b x (flip M s)) +
        ind (uncovered D j k i b x s ∧ uncovered D j k i b x (flip M s)) =
      f x s + f x (flip M s) := by
    by_cases l : uncovered D j k i b x s <;> by_cases l' : uncovered D j k i b x (flip M s) <;>
      simp [ind,f,l,l']
  have sum := congrArg D.mean (funext fun x => funext fun s => eq x s)
  rw [D.mean_add,D.mean_add,D.mean_flip M f] at sum
  change 64 * D.mean f ≤ 11/4
  linarith only [one,both,sum]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.cost_flipped
