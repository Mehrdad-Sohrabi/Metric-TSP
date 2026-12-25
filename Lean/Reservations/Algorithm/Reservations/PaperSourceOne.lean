import Reservations.PaperSourceMixed

/-!
# A first upper triple and the 32-unit B target

Given a represented residual with a consistent pair of zero tests,
flip its lower witness orientation. One orientation activates the
even-sign triple. The owner, donor states and comparison panel are
unchanged. The mixed mask bound supplies the required factor 1/4.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem flip_even {i k t : J} (b d e : Bool) (ik : i ≠ t) (kt : k ≠ t)
    (s : J → Bool) :
    evenSigns i k t b d e s ∨ evenSigns i k t b d e (flip t s) := by
  have opp : pop (decide (s t = e)) + pop (decide ((!s t) = e)) = 1 := by
    cases e <;> cases hx : s t <;> simp [pop]
  simp only [evenSigns,Nat.even_iff,flip,ik,kt,↓reduceIte]
  omega

theorem jb_flip {j : J} (q : D.SinglePair j) {t : J} (ht : D.ht t < D.ht q.i)
    (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 33) :
    ((Profile.single q).item x (flip t s)).key = 33 := by
  apply (key33_iff q x _).mpr
  simpa only [symbol,flip,D.ht_ne ht,D.ht_ne (ht.trans q.earlier),↓reduceIte] using
    (key33_iff q x s).mp a

variable [Fintype J]

theorem triple_B_payment (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    {j : J} (q : D.SinglePair j) (h0 : number (Z q.k).code = 0)
    {k t : J} {d e : Bool} (lt : D.ht t < D.ht k) (ki : D.ht k < D.ht q.i)
    (eq : row q = D.value k d + D.value t e) (x : Mask A) (s : J → Bool)
    (hk : x (D.mark k) = 0) (hy : x (D.mark t) = 0)
    (a : ((Profile.single q).item x s).key = 33) (sign : evenSigns q.i k t q.b d e s) :
    1 ≤ panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  obtain ⟨l,r⟩ := (key33_iff q x s).mp a
  obtain ⟨act,_,neg⟩ := symbol_three.mp r
  have sum : D.mark q.k = D.value q.i q.b + (D.value k d + D.value t e) := by
    rw [←eq,row,add_comm (D.mark q.k),←add_assoc,double_zero,zero_add]
  have tri : D.TripleEvent x s q.k :=
    ⟨act,q.i,k,t,q.b,d,e,D.ht_ne ki,D.ht_ne (lt.trans ki),D.ht_ne lt,sum,
      (symbol_three.mp l).1,hk,hy,sign⟩
  have high := triple_full reg hh Z w hw ht q h0 act neg tri
  unfold panelExcess Profile.event
  rw [ind_oneP a,one_mul]
  exact le_min le_rfl (le_add_of_le_of_nonneg high (w.src_range _ _ _ _ _).1)

theorem jb_nonnegative (Z : D.Family) (w : OwnerPlan Z) {j : J}
    (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :
    0 ≤ panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s :=
  mul_nonneg (ind_nonneg _) (le_min zero_le_one
    (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1))

theorem one_triple_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    {k t : J} {d e : Bool} (lt : D.ht t < D.ht k)
    (eq : row q = D.value k d + D.value t e)
    (off : outside_two (row q + D.mark q.i) (D.mark k) (D.mark t))
    (hβ : (w.numbers j).β ≤ 32) (b C : Bool) : bSide w q b C := by
  have ki := D.lower_top (D.repr_top d e lt eq) (D.translate _ top q.b)
  have ti := lt.trans ki
  have tj := D.ht_ne (ti.trans (q.earlier.trans q.below))
  have h0 : number (Z q.k).code = 0 := no_code no
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  have step (x : Mask A) (s : J → Bool) :
      (Profile.single q).event 33 x s * ind (x (D.mark k) = 0 ∧ x (D.mark t) = 0) ≤
        X x s + X x (flip t s) := by
    have n : 0 ≤ X x s + X x (flip t s) :=
      add_nonneg (jb_nonnegative Z w q _ _) (jb_nonnegative Z w q _ _)
    by_cases a : ((Profile.single q).item x s).key = 33
    · by_cases f : x (D.mark k) = 0 ∧ x (D.mark t) = 0
      · have pay := triple_B_payment reg hh Z w hw ht q h0 lt ki eq x
        unfold Profile.event
        rw [ind_oneP a,ind_oneP f,one_mul]
        rcases flip_even q.b d e (D.ht_ne ti) (D.ht_ne lt) s with v|v
        · exact le_add_of_le_of_nonneg (pay _ f.1 f.2 a v) (jb_nonnegative Z w q _ _)
        exact le_add_of_nonneg_of_le (jb_nonnegative Z w q _ _)
          (pay _ f.1 f.2 (jb_flip q ti x s a) v)
      rw [ind_zeroP f,mul_zero]
      exact n
    unfold Profile.event
    rw [ind_zeroP a,zero_mul]
    exact n
  have mass := stage_two_mass reg hh q hpc top lt eq off b C
  have bound := D.stage_mono j b C false step
  rw [D.stage_add,stage_flip tj.symm b C false X] at bound
  unfold X at bound
  unfold bSide Totals.takeB
  linarith only [bound,mass,hβ]

theorem plain_triple_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (rep : D.Represented (row q)) (lo : ¬D.Represented (D.mark q.i))
    (hβ : (w.numbers j).β ≤ 32) (b C : Bool) : bSide w q b C := by
  obtain ⟨k,t,d,e,lt,eq⟩ := rep
  exact one_triple_B reg hh Z w hw ht q hpc top no lt eq (off_lower lt eq lo) hβ b C

end Reservations.Selection.System.Transfer
