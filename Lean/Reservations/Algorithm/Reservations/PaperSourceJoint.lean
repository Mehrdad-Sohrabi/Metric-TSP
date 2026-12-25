import Reservations.PaperSourcePair

/-!
# Exact averaging of competing triples

The event key and mask weights are unchanged by either of the
lower witness coins. A single parity test costs one factor of two.
The intersection of two tests with distinct lower witnesses costs
two factors of two, including when the active masks are dependent.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

omit [Fintype J] in
theorem even_toggle {i k t : J} (b d e : Bool) (it : i ≠ t) (kt : k ≠ t)
    (s : J → Bool) :
    ind (evenSigns i k t b d e s) + ind (evenSigns i k t b d e (flip t s)) = 1 := by
  have opp : pop (decide (s t = e)) + pop (decide ((!s t) = e)) = 1 := by
    cases e <;> cases hx : s t <;> simp [pop]
  simp only [evenSigns,Nat.even_iff,flip,it,kt,↓reduceIte]
  unfold ind
  split_ifs <;> norm_num
  all_goals omega

theorem jb_cut_coin (q : D.SinglePair j) {k t : J}
    (lt : D.ht t < D.ht k) (ki : D.ht k < D.ht q.i) (d e b C : Bool)
    (Y : Draw J A) (hy : ∀ x s, Y x (flip t s) = Y x s) :
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s *
      (Y x s * ind (evenSigns q.i k t q.b d e s))) =
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * Y x s) / 2 := by
  let X : Draw J A := fun x s => (Profile.single q).event 33 x s *
    (Y x s * ind (evenSigns q.i k t q.b d e s))
  have ti := lt.trans ki
  have tj := D.ht_ne (ti.trans (q.earlier.trans q.below))
  have eq (x : Mask A) (s : J → Bool) :
      X x s + X x (flip t s) = (Profile.single q).event 33 x s * Y x s := by
    have same : (Profile.single q).event 33 x (flip t s) = (Profile.single q).event 33 x s := by
      apply ind_iff
      exact ⟨fun h => by simpa only [flip_flip] using jb_flip q ti x _ h,jb_flip q ti x s⟩
    unfold X
    rw [same,hy,←mul_add,←mul_add,even_toggle _ _ _ (D.ht_ne ti) (D.ht_ne lt),mul_one]
  have step := congrArg (D.stageMean j b C false) (funext fun x => funext (eq x))
  rw [D.stage_add,stage_flip tj.symm b C false X] at step
  change D.stageMean j b C false X = _
  linarith only [step]

theorem stage_three_mass (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (P : ResidualPair D (row q)) {m : ℕ} (ta : D.Top m (D.mark q.i)) (hm : D.ht P.k ≤ m)
    (b C : Bool) :
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s *
      ind (x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0 ∧ x (D.mark P.z) = 0)) ≤ 1/256 := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have kt := D.lower_top P.top lo
  let Y : Draw J A := fun x _ =>
    ind (x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0 ∧ x (D.mark P.z) = 0)
  have read (i : J) (hi : D.ht i ≤ D.ht q.i) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark i) x) :=
    (Readable.mask (show D.Below (D.ht q.i) (D.mark i) from
      fun l hl => D.mark_lower i l (hi.trans hl))).comp (fun y => ind (y = 0))
  have hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) := by
    simp only [Y,ind_and]
    exact (read q.i le_rfl).comp₂ ((read P.k kt.le).comp₂
      ((read P.t (P.tk.trans kt).le).comp₂ (read P.z (P.zk.trans kt).le)
        (fun a c => a*c)) (fun a c => a*c)) (fun a c => a*c)
  have x := stage_row_B reg hh q hpc lo Y hy b C
  unfold Y at x
  rw [x,D.mean_ignore]
  linarith only [P.joint_mixed reg hh ta hm]

theorem two_triples_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (P : ResidualPair D (row q)) {m : ℕ} (ta : D.Top m (D.mark q.i)) (hm : D.ht P.k ≤ m)
    (off₁ : outside_two (row q + D.mark q.i) (D.mark P.k) (D.mark P.t))
    (off₂ : outside_two (row q + D.mark q.i) (D.mark P.k) (D.mark P.z))
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) : bSide w q b C := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have ki := D.lower_top P.top lo
  let a := fun x : Mask A => x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0
  let c := fun x : Mask A => x (D.mark P.k) = 0 ∧ x (D.mark P.z) = 0
  let both := fun x : Mask A => x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0 ∧ x (D.mark P.z) = 0
  let v := evenSigns q.i P.k P.t q.b P.d P.e
  let u := evenSigns q.i P.k P.z q.b (!P.d) P.f
  let E := (Profile.single q).event 33
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  let A₁ : Draw J A := fun x s => E x s * (ind (a x) * ind (v s))
  let A₂ : Draw J A := fun x s => E x s * (ind (c x) * ind (u s))
  let A₃ : Draw J A := fun x s => E x s * (ind (both x) * ind (u s) * ind (v s))
  have step (x : Mask A) (s : J → Bool) : A₁ x s + A₂ x s - A₃ x s ≤ X x s := by
    have eq : A₁ x s + A₂ x s - A₃ x s = E x s * ind ((a x ∧ v s) ∨ (c x ∧ u s)) := by
      have eq' : both x ↔ a x ∧ c x := by unfold both a c;tauto
      unfold A₁ A₂ A₃
      rw [ind_iff eq']
      by_cases l : a x <;> by_cases r : c x <;> by_cases i : v s <;> by_cases z : u s <;>
        simp [ind,l,r,i,z]
    rw [eq]
    have h0 : number (Z q.k).code = 0 := no_code no
    by_cases h : ((Profile.single q).item x s).key = 33 ∧ ((a x ∧ v s) ∨ (c x ∧ u s))
    · have e : E x s = 1 := ind_oneP h.1
      rw [e,ind_oneP h.2,one_mul]
      obtain ⟨hhit,dis⟩ := h
      rcases dis with ⟨⟨hx,hy⟩,sign⟩|⟨⟨hx,hy⟩,sign⟩
      · exact triple_B_payment reg hh Z w hw ht q h0 P.tk ki P.left x s hx hy hhit sign
      exact triple_B_payment reg hh Z w hw ht q h0 P.zk ki P.right x s hx hy hhit sign
    unfold E Profile.event
    rw [ind_mul_ind,ind_zeroP h]
    exact jb_nonnegative Z w q _ _
  have h₁ : 1/256 ≤ D.stageMean j b C false A₁ := by
    unfold A₁ E v
    rw [jb_cut_coin q P.tk ki P.d P.e b C (fun x _ => ind (a x)) (fun _ _ => rfl)]
    unfold a
    linarith only [stage_two_mass reg hh q hpc top P.tk P.left off₁ b C]
  have h₂ : 1/256 ≤ D.stageMean j b C false A₂ := by
    unfold A₂ E u
    rw [jb_cut_coin q P.zk ki (!P.d) P.f b C (fun x _ => ind (c x)) (fun _ _ => rfl)]
    unfold c
    linarith only [stage_two_mass reg hh q hpc top P.zk P.right off₂ b C]
  have h₃ : D.stageMean j b C false A₃ ≤ 1/1024 := by
    have flipu (x : Mask A) (s : J → Bool) :
        ind (both x) * ind (u (flip P.t s)) = ind (both x) * ind (u s) := by
      simp only [u,evenSigns,flip,D.ht_ne P.tk,D.ht_ne (P.tk.trans ki),(P.distinct hh).symm,↓reduceIte]
    unfold A₃ E v
    rw [jb_cut_coin q P.tk ki P.d P.e b C (fun x s => ind (both x) * ind (u s)) flipu]
    unfold u
    rw [jb_cut_coin q P.zk ki (!P.d) P.f b C (fun x _ => ind (both x)) (fun _ _ => rfl)]
    unfold both
    linarith only [stage_three_mass reg hh q hpc top P ta hm b C]
  have h := D.stage_mono j b C false step
  rw [D.stage_sub,D.stage_add] at h
  unfold X at h
  unfold bSide Totals.takeB
  linarith only [h,h₁,h₂,h₃,hβ]

end Reservations.Selection.System.Transfer
