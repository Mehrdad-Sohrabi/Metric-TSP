import Reservations.TransferPrimaryZero

/-!
# The 1024 and 1408 primary-count reductions

In the upper-index branch, flipping the lower orientation gives
another disjoint saving of 1/32. In the represented-mark branch the
simultaneous zero test for six rows and two orientations saves at
least 1/128 conditionally. For the second calculation the rows need
not be linearly independent.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j i M : J} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (hz : Z j = .single q) (hpc : ¬D.pairedChild j)
    (un : ¬D.Represented (row q))

theorem coin_half (D : System I J A) (i : J) (b : Bool) {f : Draw J A} (free : CoinFree i f) :
    D.mean (fun x s => ind (s i = b) * f x s) = D.mean f/2 := by
  let u := fun x s => ind (s i = b) * f x s
  have he : (fun x s => u x s + u x (flip i s)) = f := by
    funext x s
    simp only [u,free x s]
    cases b <;> cases hs : s i <;> simp [ind,hs,flip]
  have h := congrArg D.mean he
  rw [D.mean_add,D.mean_flip] at h
  change D.mean u = _
  linarith

theorem intersection (D : System I J A) (reg : D.Regular) {B : Type}
    (U : Finset B) (r : B → A) (bound : ∀ b, D.Below D.n (r b)) :
    (1/2:ℝ)^U.card ≤ D.E 0 (fun x => ∏ b ∈ U, miss (r b) x) := by
  induction U using Finset.induction_on with
  | empty => simp only [card_empty,pow_zero,prod_empty,D.E_const,le_refl]
  | insert k S off ih =>
    simp only [card_insert_of_notMem off,pow_succ,prod_insert off]
    exact (show (1/2:ℝ)^S.card * (1/2) ≤ D.E 0 (fun x => ∏ i ∈ S, miss (r i) x) / 2
      by linarith).trans (D.E_halving reg.complete S r (fun i _ => bound i) _ (bound k))

def extraHit (M : J) (x : Mask A) (s : J → Bool) :=
  x (D.mark j) = 0 ∧ x (D.mark q.k) = 0 ∧ x (D.value q.i q.b) = 0 ∧
    x (D.mark q.i) = 0 ∧ x (D.mark M) = 0 ∧ x (D.value M true) = 0 ∧
    s q.k = !q.c ∧ s q.i = q.b

include reg in
theorem extra_mass (M : J) :
    1/128 ≤ D.chargeMean j (fun x s => ind (extraHit q M x s)) := by
  let v : Fin 6 → A := ![D.mark j,D.mark q.k,D.value q.i q.b,D.mark q.i,D.mark M,D.value M true]
  have hb : ∀ a, D.Below D.n (v a) := by
    intro a
    fin_cases a <;> simp [v] <;> first | exact D.mark_below _ | exact D.value_below _ _
  let f : Draw J A := fun x _ => ∏ a, miss (v a) x
  let g : Draw J A := fun x s => ind (s q.i = q.b) * f x s
  have ne : q.i ≠ q.k := fun h => q.earlier.ne (congrArg D.ht h)
  have free : CoinFree q.k g := fun x s => by simp [g,f,flip,ne]
  have eq : (fun x s => miss (D.mark j) x * ind (extraHit q M x s)) =
      (fun x s => ind (s q.k = !q.c) * g x s) := by
    funext x s
    simp only [g,f,Fin.prod_univ_succ,v,Finset.univ_eq_empty,prod_empty,Finset.prod_empty,
      Matrix.cons_val_zero,Matrix.cons_val_succ,miss,extraHit,ind_and]
    by_cases h : x (D.mark j) = 0
    · simp only [show ind (x (D.mark j) = 0) = 1 by simp [ind,h]]
      ring
    simp only [show ind (x (D.mark j) = 0) = 0 by simp [ind,h],zero_mul,mul_zero]
  have f0 : CoinFree q.i f := fun _ _ => rfl
  have h := intersection D reg univ v hb
  rw [chargeMean,eq,coin_half D q.k (!q.c) free]
  have g0 : D.mean g = D.mean f / 2 := coin_half D q.i q.b f0
  rw [g0]
  have fh : D.mean f = D.E 0 (fun x => ∏ a, miss (v a) x) := D.mean_ignore _
  rw [fh]
  norm_num at h
  linarith

theorem extra_slot (h : extraHit q M x s) : D.PositiveC x s q.k (!q.c) := by
  obtain ⟨act,hit,slot,_,_,_,coin,_⟩ := h
  have e : x (D.value q.k q.c) = 0 := by
    rw [q.pair,map_add,slot,zero_add] at act
    exact act
  exact ⟨hit,by rw [← D.mark_partner,map_add,e,hit,zero_add],coin⟩

include reg hh hz hpc un in
theorem extra_off (top : D.Top (D.ht M) (row q)) (ev : extraHit q M x s) :
    ¬primary Z j x s := by
  rintro ⟨_,(up|one|three)|⟨k,i,b,hl,h,_,off⟩⟩
  · have h := up.1
    rw [hz,code_single q hpc] at h
    contradiction
  · obtain ⟨_,i,b,a,oa,ns,eq,_⟩ := one
    obtain ⟨rfl,rfl⟩ := single_event_slot reg hh q oa ns eq
    rw [row_identity,cancel_left eq] at top
    obtain ⟨r,rfl⟩ := oa
    obtain ⟨c,ec⟩ := reg.only _ _ top
    exact ns ⟨_,c,ec⟩
  · exact (no_triple hh q un x s three.event).elim
  obtain ⟨rfl,rfl⟩ := strict_slot reg hh q h.2.2.1 hl
  have eq : row q = D.mark k := (row_identity q).trans (cancel_right h.2.2.1)
  rw [eq] at top un
  obtain ⟨_,_,_,act,hm,hb,_⟩ := ev
  exact (off.resolve_left (unlocked hz act)).1 ⟨no_code un,.inl ⟨h.2.1,M,true,top,by rw [map_add,h.2.1,hb,zero_add],hm⟩⟩

include reg hh hz hpc un
theorem save_second (g : Draw J A)
    (ok : ∀ x s, g x s ≠ 0 → g x s ≤ 1 ∧ D.PositiveC x s q.k (!q.c) ∧
      ¬primary Z j x s ∧ ((Profile.single q).item x s).key ≠ 55) :
    primaryCount Z j + 16384 * D.chargeMean j g ≤ 1536 := by
  let m := fun x s => ind (primary Z j x s)
  let f := (Profile.single q).event 55
  have h : D.chargeMean j (fun x s => m x s + f x s + g x s) ≤
      D.chargeMean j (D.singleCharge q.k (!q.c)) := by
    apply D.charge_mono
    intro x s
    by_cases hit : g x s = 0
    swap
    · obtain ⟨le,pc,off,key⟩ := ok x s hit
      simpa [m,f,ind,Profile.event,off,key,charge_unit pc] using le
    rw [hit,add_zero]
    by_cases ev : primary Z j x s
    · rw [charge_unit (primary_slot reg hh q hz hpc un ev)]
      simp [m,f,ind,Profile.event,ev,no_primary55 q hz hpc ev]
    by_cases key : ((Profile.single q).item x s).key = 55
    · rw [charge_unit (key_properties q key).1]
      simp [m,f,ind,Profile.event,ev,key]
    simp only [m,f,ind,Profile.event,ev,key,ite_false,zero_add]
    exact mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
  rw [D.charge_add _ (fun x s => m x s + f x s) g,D.charge_add,D.single_mean hh reg q.below,
      key_cost reg hh q hpc] at h
  change 16384 * D.chargeMean j m + _ ≤ _
  linarith

theorem bound1408 (lt : D.ht q.i < D.height (D.mark q.k))
    (rep : D.Represented (D.mark q.k)) : primaryCount Z j ≤ 1408 := by
  obtain ⟨M,k,c,b,lo,e⟩ := rep
  have ht := D.repr_top c b lo e
  have hm := D.unique_top ht (D.height_top reg (hh.nz q.k))
  have top : D.Top (D.ht M) (row q) :=
    top_add_below ht (value_below_of_lt (D:=D) q.b (lt.trans_eq hm.symm))
  have good (x : Mask A) (s : J → Bool) (hit : ind (extraHit q M x s) ≠ 0) :
      ind (extraHit q M x s) ≤ 1 ∧ D.PositiveC x s q.k (!q.c) ∧
        ¬primary Z j x s ∧ ((Profile.single q).item x s).key ≠ 55 := by
    have ev : extraHit q M x s := by by_contra no; simp [ind,no] at hit
    refine ⟨ind_le_one _,extra_slot q ev,extra_off reg hh q hz hpc un top ev,?_⟩
    exact fun he => (key_properties q he).2.2 ev.2.2.2.2.2.2.2
  have h := save_second reg hh q hz hpc un _ good
  linarith only [h,extra_mass reg q M]

theorem bound1024 (lt : D.height (D.mark q.k) < D.ht q.i) :
    primaryCount Z j ≤ 1024 := by
  let g := fun x s => (Profile.single q).event 55 x (flip q.i s)
  have hg : D.chargeMean j g = 1/32 := by
    have e := D.mean_flip q.i (fun x s => miss (D.mark j) x * (Profile.single q).event 55 x s)
    exact (congrArg ((2:ℝ) * ·) e).trans (key_cost reg hh q hpc)
  have ok (x : Mask A) (s : J → Bool) (hit : g x s ≠ 0) :
      g x s ≤ 1 ∧ D.PositiveC x s q.k (!q.c) ∧
        ¬primary Z j x s ∧ ((Profile.single q).item x s).key ≠ 55 := by
    have key : ((Profile.single q).item x (flip q.i s)).key = 55 := by
      by_contra no
      simp [g,Profile.event,ind,no] at hit
    obtain ⟨pc,act,neg⟩ := key_properties q key
    have ne : q.k ≠ q.i := fun h => q.earlier.ne (congrArg D.ht h.symm)
    refine ⟨ind_le_one _,?_,fun ev => primary_high reg hh q hz hpc un lt ev act,?_⟩
    · simpa [PositiveC,flip,ne] using pc
    intro h
    have no := (key_properties q h).2.2
    cases b : q.b <;> cases o : s q.i <;> simp [b,o,flip] at no neg
  have h := save_second reg hh q hz hpc un g ok
  linarith
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.bound1408
#print axioms Reservations.Selection.System.Transfer.bound1024
