import Reservations.ZeroTodayTickets
import Reservations.ZeroTodayStar

/-!
# §13. Pairing the two residual tests for the neighbor estimate
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e q : Bool}

theorem rem_sum (D : System I J A) (j M : J) (p : Bool) :
    remRow D j M p + remRow D j M (!p) = D.mark M := by
  rw [←rem_flip,←add_assoc,double_zero,zero_add]

theorem rem_ge (reg : D.Regular) (hh : D.Distinct) (j M : J) (p : Bool) :
    D.Top (D.height (remRow D j M p)) (remRow D j M p) :=
  D.height_top reg (fun h => hh.sep _ _ _ (add_right_cancel (h.trans (double_zero _).symm)))

theorem arm_height (reg : D.Regular) (hh : D.Distinct) (B : Arm D j M p) :
    D.ht B.u = D.height (remRow D j M p) :=
  D.unique_top (arm_top B) (rem_ge reg hh j M p)

theorem diff_bottom (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (B : Arm D j M p) (C : Arm D j M (!p)) (same : B.u = C.u) : C.t ≠ B.t := by
  intro e
  have sum := (rem_sum D j M p).symm
  rw [B.eq,C.eq,←same,e,add_add_add_comm] at sum
  have ne : M ≠ B.u := fun z => (arm_lt top B).ne (congrArg D.ht z.symm)
  have ne' : M ≠ B.t := fun z => (B.lt.trans (arm_lt top B)).ne (congrArg D.ht z.symm)
  by_cases a : C.a = B.a
  · rw [a,double_zero,zero_add] at sum
    by_cases b : C.b = B.b
    · rw [b,double_zero] at sum
      exact hh.nz M sum
    rw [bool_neP b,D.partner] at sum
    exact ne' (hh.inj sum)
  rw [bool_neP a,D.partner] at sum
  by_cases b : C.b = B.b
  · rw [b,double_zero,add_zero] at sum
    exact ne (hh.inj sum)
  rw [bool_neP b,D.partner] at sum
  exact arm_indep reg hh top no B sum

theorem side_fits (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (le : D.height (remRow D j M p) ≤ D.height (remRow D j M (!p))) :
    rate D j M p ≤ 7/32 := by
  by_cases twice' : twice D (remRow D j M p)
  swap
  · exact (single_bound reg hh top no twice').trans (by norm_num)
  obtain ⟨u,h⟩ := twice'
  obtain ⟨c,b,lt,r⟩ := h true
  obtain ⟨f,e,lt',r'⟩ := h false
  let B : Arm D j M p := ⟨u,c,true,b,lt,r⟩
  let C : Arm D j M p := ⟨u,f,false,e,lt',r'⟩
  have cf : c ≠ f := star_distinct hh lt (star_mark r r')
  have eq (x s) : panel D j M p x s ↔ takes B x s ∨ takes C x s := by
    constructor
    · rintro ⟨W,test⟩
      cases h : W.a
      · exact .inr ((W.unique hh C h) ▸ test)
      exact .inl ((W.unique hh B h) ▸ test)
    rintro (a|a)
    · exact ⟨B,a⟩
    exact ⟨C,a⟩
  simp only [rate,eq]
  exact arm_union reg hh top no B C rfl cf.symm (rem_ge reg hh j M (!p))
    ((arm_height reg hh B).le.trans le)

theorem same_single (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (h : ¬twice D (remRow D j M p)) (g : ¬twice D (remRow D j M (!p))) :
    tripleRate D j ≤ 7/32 := by
  by_cases rp : D.Represented (remRow D j M p)
  swap
  · linarith only [single_bound reg hh top no g,no_rate rp,rate_sum top p]
  by_cases rq : D.Represented (remRow D j M (!p))
  swap
  · linarith only [single_bound reg hh top no h,no_rate rq,rate_sum top p]
  obtain ⟨u,c,a,b,lt,l⟩ := rp
  obtain ⟨v,f,d,e,lt',l'⟩ := rq
  let B : Arm D j M p := ⟨u,c,a,b,lt,l⟩
  let C : Arm D j M (!p) := ⟨v,f,d,e,lt',l'⟩
  have s := D.inj ((arm_height reg hh B).trans (same.trans (arm_height reg hh C).symm))
  have diff := diff_bottom reg hh top no B C s
  have h₀ (x s) : panel D j M p x s ↔ takes B x s :=
    ⟨fun ⟨W,hit⟩ => (W.unique_single hh h B) ▸ hit,fun hit => ⟨B,hit⟩⟩
  have h₁ (x s) : panel D j M (!p) x s ↔ takes C x s :=
    ⟨fun ⟨W,hit⟩ => (W.unique_single hh g C) ▸ hit,fun hit => ⟨C,hit⟩⟩
  have paid := rate_union top p
  simp only [h₀,h₁] at paid
  exact paid.trans (arm_union reg hh top no B C s diff (arm_top C) (congrArg D.ht s).le)

theorem arm_top_split {r : A} {u c f z : J} {a b d e : Bool}
    (uc : u ≠ c) (fz : f ≠ z)
    (left : r = D.value u a + D.value c b) (right : r = D.value f d + D.value z e) :
    u = f ∨ u = z ∨ c = f ∨ c = z := by
  have one {u c : J} {a b : Bool} (uc : u ≠ c) (h : r = D.value u a + D.value c b) :
      D.Top (D.ht u) r ∨ D.Top (D.ht c) r := by
    rcases lt_or_gt_of_ne (show D.ht u ≠ D.ht c from fun t => uc (D.inj t)) with l|l
    · exact .inr (D.repr_top b a l (h.trans (add_comm _ _)))
    exact .inl (D.repr_top a b l h)
  rcases one uc left with l|l <;> rcases one fz right with g|g
  · exact .inl (D.inj (D.unique_top l g))
  · exact .inr (.inl (D.inj (D.unique_top l g)))
  · exact .inr (.inr (.inl (D.inj (D.unique_top l g))))
  exact .inr (.inr (.inr (D.inj (D.unique_top l g))))

theorem no_both_double (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (h : twice D (remRow D j M p)) (g : twice D (remRow D j M (!p))) : False := by
  obtain ⟨u,a⟩ := h
  obtain ⟨v,b⟩ := g
  obtain ⟨c,i,lc,hc⟩ := a true
  obtain ⟨f,k,lf,hf⟩ := a false
  obtain ⟨d,w,ld,hd⟩ := b true
  obtain ⟨e,z,le,he⟩ := b false
  let B : Arm D j M p := ⟨u,c,true,i,lc,hc⟩
  let C : Arm D j M (!p) := ⟨v,d,true,w,ld,hd⟩
  have uv : u = v := D.inj ((arm_height reg hh B).trans (same.trans (arm_height reg hh C).symm))
  subst v
  have cf := star_distinct hh lc (star_mark hc hf)
  have de := star_distinct hh ld (star_mark hd he)
  have shared := arm_top_split cf de (star_mark hc hf) (star_mark hd he)
  have uc (a b : Bool) {k : J} (lk : D.ht k < D.ht u)
      (w : remRow D j M p = D.value u a + D.value k b) {y : Bool}
      (w' : remRow D j M (!p) = D.value u (!a) + D.value k y) : False := by
    let P : Arm D j M p := ⟨u,k,a,b,lk,w⟩
    let Q : Arm D j M (!p) := ⟨u,k,!a,y,lk,w'⟩
    exact diff_bottom reg hh top no P Q rfl rfl
  rcases shared with h|h|h|h
  · subst d
    exact diff_bottom reg hh top no B C rfl rfl
  · subst e
    exact uc true i lc hc he
  · subst d
    exact uc false k lf hf hd
  · subst e
    let P : Arm D j M p := ⟨u,f,false,k,lf,hf⟩
    let Q : Arm D j M (!p) := ⟨u,f,false,z,lf,he⟩
    exact diff_bottom reg hh top no P Q rfl rfl

theorem above_m (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (high : 11/32 < tripleRate D j) : doubleHigher D j := by
  have twice_if (a : Bool)
      (h : D.height (remRow D j M (!a)) ≤ D.height (remRow D j M a)) :
      twice D (remRow D j M a) := by
    by_contra n
    have g := side_fits (p:=!a) reg hh top no (by simpa only [Bool.not_not] using h)
    linarith only [high,rate_sum top a,g,single_bound reg hh top no n]
  have lev := D.unique_top (D.height_top reg (hh.nz j)) top
  rcases lt_trichotomy (D.height (remRow D j M false)) (D.height (remRow D j M true))
    with h|h|h
  · exact ⟨M,true,lev,h,twice_if true h.le⟩
  · exact (no_both_double (p:=false) reg hh top no h (twice_if false h.ge)
      (twice_if true h.le)).elim
  exact ⟨M,false,lev,h,twice_if false h.le⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.above_m
