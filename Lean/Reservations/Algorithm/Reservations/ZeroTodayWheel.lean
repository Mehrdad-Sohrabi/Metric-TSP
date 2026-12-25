import Reservations.ZeroTodayCycle

/-!
# §13. Integrating the four-ticket sign bound over masks

Each test gets its own availability event. Within-side and cross-side
intersections appear with coefficient two in the triple-rate inequality.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p q a b d e : Bool}

def maskProb (D : System I J A) (j : J) (P : Mask A → Prop) :=
  D.E 0 (fun x => miss (D.mark j) x * ind (P x))

def sharedProb (B : Arm D j M p) (C : Arm D j M q) :=
  maskProb D j (fun x => ticketMask B x ∧ ticketMask C x)

theorem sign_charge (P : Mask A → (J → Bool) → Prop) :
    D.chargeMean j (fun x s => ind (P x s)) =
      2 * D.E 0 (fun x => miss (D.mark j) x * Signs.chance (P x)) := by
  simp only [chargeMean,mean,Signs.chance,←mul_sum,mul_div_assoc]

theorem ticket_mean (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p) :
    D.chargeMean j (fun x s => ind (takes B x s)) = maskProb D j (ticketMask B) := by
  have h (x : Mask A) :
      miss (D.mark j) x * Signs.chance (takes B x) =
        miss (D.mark j) x * ind (ticketMask B x) / 2 := by
    have eq : takes B x = fun s => ticketMask B x ∧ ticketSign B s :=
      funext fun s => propext (ticket_parts B x s)
    rw [eq]
    by_cases hit : ticketMask B x
    · simp only [hit,true_and,ind_oneP True.intro,Signs.half (sign_top top B)]
      ring
    simp only [hit,false_and,Signs.chance_empty,ind_zeroP not_false]
    ring
  rw [sign_charge (takes B),funext h,D.E_div,maskProb]
  ring

theorem side_iff (hh : D.Distinct) (B C : Arm D j M p) (ne : B.t ≠ C.t)
    (x : Mask A) (s : J → Bool) :
    panel D j M p x s ↔ takes B x s ∨ takes C x s := by
  constructor
  · rintro ⟨W,w⟩
    by_cases eq : W.a = B.a
    · exact .inl ((W.unique hh B eq) ▸ w)
    have a : B.a ≠ C.a := fun same => ne (congrArg RowPair.t (B.unique hh C same))
    have same : W.a = C.a := by
      rw [bool_neP eq,←bool_neP (Ne.symm a)]
    exact .inr ((W.unique hh C same) ▸ w)
  rintro (t|t)
  · exact ⟨B,t⟩
  exact ⟨C,t⟩

theorem double_arms (hh : D.Distinct) (t : twice D (remRow D j M p)) :
    ∃ B C : Arm D j M p, B.t ≠ C.t := by
  obtain ⟨u,h⟩ := t
  obtain ⟨c,b,lt,r⟩ := h true
  obtain ⟨f,e,lt',r'⟩ := h false
  exact ⟨⟨u,c,true,b,lt,r⟩,⟨u,f,false,e,lt',r'⟩,star_distinct hh lt (star_mark r r')⟩

theorem combine_cycle (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) :
    tripleRate D j + 2 * (sharedProb B C + sharedProb B W + sharedProb C X + sharedProb W X) ≤ 1/2 := by
  let ev := fun x s => panel D j M p x s ∨ panel D j M (!p) x s
  have hits (x) : ev x = fun s =>
      ticketMask B x ∧ ticketSign B s ∨ ticketMask C x ∧ ticketSign C s ∨
      ticketMask W x ∧ ticketSign W s ∨ ticketMask X x ∧ ticketSign X s := by
    ext s
    simp only [ev,side_iff hh B C bc,side_iff hh W X wx,ticket_parts,or_assoc]
  have dom (x : Mask A) : miss (D.mark j) x * Signs.chance (ev x) +
      (miss (D.mark j) x * ind (ticketMask B x ∧ ticketMask C x) +
       miss (D.mark j) x * ind (ticketMask B x ∧ ticketMask W x) +
       miss (D.mark j) x * ind (ticketMask C x ∧ ticketMask X x) +
       miss (D.mark j) x * ind (ticketMask W x ∧ ticketMask X x))/4 ≤
      (miss (D.mark j) x * ind (ticketMask B x) + miss (D.mark j) x * ind (ticketMask C x) +
       miss (D.mark j) x * ind (ticketMask W x) + miss (D.mark j) x * ind (ticketMask X x))/2 := by
    have lt (Y : Arm D j M p) (T : Arm D j M (!p)) : D.ht T.u < D.ht Y.u := by
      rw [arm_height reg hh T,arm_height reg hh Y];exact low
    rw [hits x]
    simp only [←mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (miss_bounds _ x).1
    exact Signs.cycle (sign_top top B) (sign_top top C) (sign_top top W) (sign_top top X)
      (sign_side top B C bc) (sign_cross top B W (lt B W)) (sign_cross top C X (lt C X))
      (sign_side top W X wx) _ _ _ _
  have sum := D.ev_mono 0 (by intro; simp) D.n dom
  change D.E 0 _ ≤ D.E 0 _ at sum
  simp only [D.E_add,D.E_div] at sum
  have ub {q : Bool} (T : Arm D j M q) : maskProb D j (ticketMask T) ≤ 1/32 :=
    (ticket_mean top T).symm.le.trans (arm_upper reg hh top no T)
  have uni := rate_union top p
  rw [sign_charge ev] at uni
  have b := ub B
  have c := ub C
  have w := ub W
  have z := ub X
  unfold sharedProb maskProb at *
  linarith only [sum,uni,b,c,w,z]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.combine_cycle
