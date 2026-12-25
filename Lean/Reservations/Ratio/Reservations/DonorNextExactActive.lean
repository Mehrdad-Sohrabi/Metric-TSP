import Reservations.DonorNextExactSelection
import Reservations.ZeroNextRAmplified

/-! # §13. Full active triple charge on the selected high single sheet
The strict owner test and the parity test dominate the union even
when funded omissions are no longer applied to these triples.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact
open Finset Parity Classical LocalBits UpperPanel OneHigh RSingle
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
set_option linter.unusedSectionVars false
section
variable {I J A R : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row q)) (reg : D.Regular) (hh : D.Distinct) (lt : D.ht B.u < D.ht q.i)
    (once : ¬twice D (row q)) (hz : Z j = .single q) (no : ¬owned q)


theorem upper_zero (ev : amplified Z q x s) : x (D.mark q.k) = 0 := by
  rcases ev.2 with h|⟨B,h⟩
  · exact h.1.1
  exact h.1

include hh once hz
theorem realized (ev : amplified Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    hit (observe (rows B) x) (x (D.mark q.i)) (OneHigh.read B s) = 1 := by
  have hrow : x (row q) = x (D.value B.u B.a) + x (D.value B.t B.b) :=
    (congrArg x B.eq).trans (map_add _ _ _)
  have act := upper_zero ev
  unfold hit pass
  apply ite_eq_left
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun cover => ev.1 ?_),Bool.or_eq_true_iff.mpr ?_⟩
  · rw [hz]
    exact owner_paid q x s (hp.trans hrow) (ha.trans hrow) act cover
  rcases ev.2 with ⟨pc,y,owner,off⟩|⟨B',h⟩
  · have mark : x (row q) = 0 := by
      have e := pc.2.1
      rw [←D.mark_partner,map_add,act,add_zero] at e
      exact hp.symm.trans e
    have sign : s q.k ≠ q.c := fun he => (show ∀ b : Bool, b ≠ !b by decide) q.c (he.symm.trans pc.2.2)
    left
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (hrow.symm.trans mark),bool_neg (fun h => sign (of_decide_eq_true h))⟩,
      bool_neg (fun e => off (strict_paid hh Z B once owner.symm x s mark e))⟩
  rw [B'.unique_single hh once B] at h
  right
  have sg := h.2.2.2
  unfold evenSigns at sg
  rw [flip_flag] at sg
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.1,decide_eq_true h.2.2.1⟩,
    beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩

include no in
theorem triple_realized (ev : amplified Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    tripleHit (observe (rows B) x) (x (D.mark q.i)) (OneHigh.read B s) = 1 := by
  have hrow : x (row q) = x (D.value B.u B.a) + x (D.value B.t B.b) :=
    (congrArg x B.eq).trans (map_add _ _ _)
  have act := upper_zero ev
  unfold tripleHit
  apply ite_eq_left
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun cover => ev.1 ?_),?_⟩
  · rw [hz]
    exact owner_paid q x s (hp.trans hrow) (ha.trans hrow) act cover
  rcases ev.2 with ⟨pc,y,owner,off⟩|⟨B',h⟩
  · exact (no ⟨y,owner.symm⟩).elim
  rw [B'.unique_single hh once B] at h
  have sg := h.2.2.2
  unfold evenSigns at sg
  rw [flip_flag] at sg
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.1,decide_eq_true h.2.2.1⟩,
    beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩

include reg lt
omit hh once hz in
theorem transport (fn : Bits → F → Signs → ℕ)
    (test : ∀ {x : Mask A} {s : J → Bool}, amplified Z q x s →
      x (D.value q.k q.c) = x (row q) → x (D.value q.i q.b) = x (row q) →
      fn (observe (rows B) x) (x (D.mark q.i)) (OneHigh.read B s) = 1) [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht q.i) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (rows B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark q.i))
    (k : ℕ) (n : 16384 * 2 / (2:ℝ)^(Fintype.card R+6) = k) :
    16384 * D.chargeMean j (fun x s => ind (amplified Z q x s)) ≤ ((k * ∑ w, ∑ s, fn (z w) (d w) s : ℕ) : ℝ) := by
  let u := fun w => OneHigh.value (z w)
  let g := fun w s => (fn (z w) (d w) s : ℝ)
  have f := D.adjoin_fresh fr (D.top q.i q.b) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ q.earlier
    exact fun l hl => lo i l (q.earlier.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (signs_inj B lt)
    (tags B) (foldRows u g)
  rw [tally_foldRows] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  rw [←norm_count (fun w s => fn (z w) (d w) s) k n]
  erw [← h,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (amplified Z q x s) ≤
    if x (D.value q.k q.c) = u (observe r x) then
      if x (D.value q.i q.b) = u (observe r x) then g (observe r x) (OneHigh.read B s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (OneHigh.read B s) := by unfold g; positivity
  by_cases hact : x (D.mark j) = 0
  swap
  · simp only [miss,ind,ite_eq_right hact,zero_mul]
    split_ifs <;> first | exact nn | exact le_rfl
  by_cases ev : amplified Z q x s
  swap
  · rw [ind,ite_eq_right ev,mul_zero]
    split_ifs <;> first | exact nn | exact le_rfl
  have xa : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,upper_zero ev,zero_add]
  have xp : x (D.value q.k q.c) = x (row q) := by
    have eq := hact
    rw [q.pair,map_add] at eq
    rw [←xa,←cancel_left eq.symm,zero_add]
  have xu : x (row q) = u (observe r x) := by unfold u;rw [he]; exact row_read B x
  rw [ite_eq_left (xp.trans xu),ite_eq_left (xa.trans xu)]
  unfold g
  rw [hd,he,test ev xp xa]
  simp [miss,ind,ev,hact]

end

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)



theorem active_count (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single p) (hi : high p)
    (once : ¬twice D (row p)) {r : Form} {B : RowPair D (row p)} (rel : r.fits B) :
    16384 * D.chargeMean j (fun x s => ind (amplified Z p x s)) ≤
      (r.cap (decide (owned p)):ℝ) := by
  have lt := OneHigh.lower B reg hh hi
  unfold Form.fits at rel
  split at rel
  next e =>
    subst r
    have hl : ∀ i, D.Below (D.ht p.i) (adjoin (D.mark p.i) (OneHigh.rows B) i) := by
      rintro (_|i)
      · exact D.mark_lower _
      exact below_rows B lt i
    by_cases own : owned p
    · have h : 16384 * D.chargeMean j (fun x s => ind (amplified Z p x s)) ≤ (OneHigh.free : ℝ) :=
        transport B reg lt hit (realized B hh once hz) rel hl
          (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
      rw [decide_eq_true own]
      rw [OneHigh.fresh] at h
      exact_mod_cast h
    have h := transport B reg lt tripleHit (triple_realized B hh once hz own) rel hl
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
    rw [decide_eq_false own]
    exact h.trans (by exact_mod_cast free_triple.le)
  next e =>
    obtain ⟨u,v⟩ := r.finite_count e
    let w := r.bits
    let d := lin (w 0) (w 1) (w 2) (w 3)
    by_cases own : owned p
    · have h : 16384 * D.chargeMean j (fun x s => ind (amplified Z p x s)) ≤ (census (w 0) (w 1) (w 2) (w 3) : ℝ) :=
        transport B reg lt hit (realized B hh once hz) (independent B hh) (below_rows B lt) id d
          (fun _ => rfl) (fun x => by rw [rel,observe_lin]) 32 (by norm_num)
      rw [decide_eq_true own,←u]
      exact h
    have h := transport B reg lt tripleHit (triple_realized B hh once hz own) (independent B hh) (below_rows B lt) id d
      (fun _ => rfl) (fun x => by rw [rel,observe_lin]) 32 (by norm_num)
    rw [decide_eq_false own]
    exact h.trans (by exact_mod_cast v.le)


end Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.active_count
