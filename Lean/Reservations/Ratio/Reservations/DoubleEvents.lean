import Reservations.NeedLocality

/-!
# Doubles never pay an event

In a regular system with distinct marks a doubly represented owner (layouts 3xx) has no
singleton event (`no_single_double`, in `NeedLocality`) and no triple event
(`no_triple_double`), and in each of its shared pairs the partner sees the slot and is not
double (`double_pair_sees`, `double_pair_single`). So any static pair shares can be moved off
the doubles (`PairShares.dropDouble`). Afterwards the requirement of every double is zero
(`requirementS_dropDouble_double`), and the protection hypothesis of `shares_cover_early` is
needed only at layout 200 (`shares_cover_early_two`).

This is the manuscript's exclusion of type 3 events (Draft 6578–6663: a triple "cannot avoid
both top slots", a strict event or a nonslot must use the slot `v`, and represented equal-top
neighbours are never double). It uses only the absence of three-slot dependencies
(`slot_add_slot_ne`), which follows from `Distinct`. A singly represented owner's triple events
use the opposite slot of its upper donor (`single_triple_slot`), as its singleton events do
(`single_event_slot`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

section Slots

/-- **No three-slot dependency**: the sum of two slots is never a slot. -/
theorem slot_add_slot_ne (hh : D.Distinct) (r₁ r₂ i : J) (e₁ e₂ b : Bool) :
    D.value r₁ e₁ + D.value r₂ e₂ ≠ D.value i b := by
  have one : ∀ (r i : J) (e₁ e₂ b : Bool), D.value r e₁ + D.value r e₂ ≠ D.value i b := by
    intro r i e₁ e₂ b h
    by_cases he : e₂ = e₁
    · rw [he, double_zero] at h
      have := (D.top i b).2
      rw [← h, map_zero] at this
      exact zero_ne_one this
    · have he' : e₂ = !e₁ := by revert he; cases e₁ <;> cases e₂ <;> decide
      rw [he', D.partner] at h
      exact hh.sep r i b h
  have above : ∀ (r₁ r₂ i : J) (e₁ e₂ b : Bool), D.ht r₂ < D.ht r₁ →
      D.value r₁ e₁ + D.value r₂ e₂ ≠ D.value i b := by
    intro r₁ r₂ i e₁ e₂ b hlt h
    have T := top_add_below (D.top r₁ e₁) (value_below_of_lt (D := D) e₂ hlt)
    rw [h] at T
    have hi : r₁ = i := D.inj (D.unique_top T (D.top i b))
    rw [← hi] at h
    have h2 : D.value r₂ e₂ = D.value r₁ e₁ + D.value r₁ b := by
      rw [← h, ← add_assoc, double_zero, zero_add]
    exact one r₁ r₂ e₁ b e₂ h2.symm
  by_cases hr : r₁ = r₂
  · rw [hr]
    exact one r₂ i e₁ e₂ b
  · have hne : D.ht r₁ ≠ D.ht r₂ := fun e => hr (D.inj e)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [add_comm]
      exact above r₂ r₁ i e₂ e₁ b hlt
    · exact above r₁ r₂ i e₁ e₂ b hgt

/-- Each top slot of a double owner lies in one of its representations. -/
theorem Doubled.rep_any {j : J} (P : D.Doubled j) (e : Bool) :
    ∃ r f, D.ht r < D.ht P.i ∧ D.mark j = D.value P.i e + D.value r f := by
  by_cases he : e = P.d
  · exact ⟨P.k, P.b, P.lt, by rw [he]; exact P.left⟩
  · have he' : e = !P.d := by
      revert he; generalize P.d = d; cases e <;> cases d <;> decide
    exact ⟨P.l, P.c, P.lt', by rw [he']; exact P.right⟩

/-- Three slots of distinct owners summing to a mark: the mark's top owner is one of them. -/
theorem triple_top_owner {j i k l o : J} {b c e : Bool} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : k ≠ l)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e))
    (ho : D.Top (D.ht o) (D.mark j)) : o = i ∨ o = k ∨ o = l := by
  have hik : D.ht i ≠ D.ht k := fun h => h1 (D.inj h)
  have hil : D.ht i ≠ D.ht l := fun h => h2 (D.inj h)
  have hkl : D.ht k ≠ D.ht l := fun h => h3 (D.inj h)
  by_cases hi : D.ht k < D.ht i ∧ D.ht l < D.ht i
  · have T := top_add_below (D.top i b)
      (below_add (D := D) (value_below_of_lt (D := D) c hi.1) (value_below_of_lt (D := D) e hi.2))
    rw [← eq] at T
    exact Or.inl (D.inj (D.unique_top ho T))
  · by_cases hk : D.ht i < D.ht k ∧ D.ht l < D.ht k
    · have T := top_add_below (D.top k c)
        (below_add (D := D) (value_below_of_lt (D := D) b hk.1) (value_below_of_lt (D := D) e hk.2))
      rw [show D.value k c + (D.value i b + D.value l e) = D.mark j by rw [eq]; abel] at T
      exact Or.inr (Or.inl (D.inj (D.unique_top ho T)))
    · have hl : D.ht i < D.ht l ∧ D.ht k < D.ht l := by omega
      have T := top_add_below (D.top l e)
        (below_add (D := D) (value_below_of_lt (D := D) b hl.1) (value_below_of_lt (D := D) c hl.2))
      rw [show D.value l e + (D.value i b + D.value k c) = D.mark j by rw [eq]; abel] at T
      exact Or.inr (Or.inr (D.inj (D.unique_top ho T)))

end Slots

section Doubles

/-- **A double owner has no triple event.** -/
theorem no_triple_double (hh : D.Distinct) {j : J} (P : D.Doubled j) {i k l : J} {b c e : Bool}
    (h1 : i ≠ k) (h2 : i ≠ l) (h3 : k ≠ l)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) : False := by
  have hm : D.Top (D.ht P.i) (D.mark j) := D.repr_top P.d P.b P.lt P.left
  have key : ∀ (u : J) (f : Bool) (u₁ u₂ : J) (f₁ f₂ : Bool), u = P.i →
      D.mark j = D.value u f + (D.value u₁ f₁ + D.value u₂ f₂) → False := by
    intro u f u₁ u₂ f₁ f₂ hu he
    obtain ⟨r, g, -, hr⟩ := P.rep_any f
    rw [← hu] at hr
    have h' : D.value u₁ f₁ + D.value u₂ f₂ = D.value r g := add_left_cancel (he.symm.trans hr)
    exact slot_add_slot_ne hh u₁ u₂ r f₁ f₂ g h'
  rcases triple_top_owner h1 h2 h3 eq hm with h | h | h
  · exact key i b k l c e h.symm eq
  · exact key k c i l b e h.symm (by rw [eq]; abel)
  · exact key l e i k b c h.symm (by rw [eq]; abel)

/-- In a shared pair of a double owner, the slot lies at most at the partner's top. -/
theorem double_pair_le_top (hh : D.Distinct) {j k i : J} {b : Bool} (P : D.Doubled j)
    (eq : D.mark j = D.mark k + D.value i b) {t : ℕ} (hT : D.Top t (D.mark k)) :
    D.ht i ≤ t := by
  by_contra hc
  have T := top_add_below (D.top i b) (fun l hl => hT.1 l (by omega))
  rw [add_comm, ← eq] at T
  have hi : P.i = i := D.inj (D.unique_top (D.repr_top P.d P.b P.lt P.left) T)
  obtain ⟨r, g, -, hr⟩ := P.rep_any b
  rw [hi] at hr
  have h2 : D.mark k + D.value i b = D.value i b + D.value r g := eq.symm.trans hr
  rw [add_comm] at h2
  exact hh.sep k r g (add_left_cancel h2)

/-- **In a shared pair of a double owner, the partner sees the slot.** -/
theorem double_pair_sees (reg : D.Regular) (hh : D.Distinct) {j k i : J} {b : Bool}
    (P : D.Doubled j) (eq : D.mark j = D.mark k + D.value i b) : D.ht i < D.ht k := by
  obtain ⟨t, hT⟩ := reg.complete (D.mark k) (hh.nz k)
  have h1 := double_pair_le_top hh P eq hT
  have h2 := D.lower_top hT (D.mark_lower k)
  omega

/-- **Two double owners never share a pair.** -/
theorem double_pair_single (hh : D.Distinct) {j k i : J} {b : Bool}
    (P : D.Doubled j) (eq : D.mark j = D.mark k + D.value i b) (Q : D.Doubled k) : False := by
  have hj : D.Top (D.ht P.i) (D.mark j) := D.repr_top P.d P.b P.lt P.left
  have hk : D.Top (D.ht Q.i) (D.mark k) := D.repr_top Q.d Q.b Q.lt Q.left
  have eq' : D.mark k = D.mark j + D.value i b := by
    rw [eq, add_assoc, double_zero, add_zero]
  have sum : D.mark j + D.mark k = D.value i b := by
    rw [eq, add_comm (D.mark k) (D.value i b), add_assoc, double_zero, add_zero]
  have l1 := double_pair_le_top hh P eq hk
  have l2 := double_pair_le_top hh Q eq' hj
  rcases lt_trichotomy (D.ht P.i) (D.ht Q.i) with hlt | heq | hgt
  · have T := top_add_below hk (fun l hl => hj.1 l (by omega))
    rw [add_comm, sum] at T
    have := D.unique_top T (D.top i b)
    omega
  · have ho : Q.i = P.i := D.inj heq.symm
    obtain ⟨r, g, -, hr⟩ := Q.rep_any P.d
    rw [ho] at hr
    have h3 : D.value P.k P.b + D.value r g = D.value i b := by
      rw [← sum, P.left, hr, add_add_add_comm, double_zero, zero_add]
    exact slot_add_slot_ne hh P.k r i P.b g b h3
  · have T := top_add_below hj (fun l hl => hk.1 l (by omega))
    rw [sum] at T
    have := D.unique_top T (D.top i b)
    omega

end Doubles

section Singles

/-- **A singly represented owner's triple events use the opposite slot of its upper donor.** -/
theorem single_triple_slot (hh : D.Distinct) {j : J} (q : D.SinglePair j) {i k l : J}
    {b c e : Bool} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : k ≠ l)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) :
    (i = q.k ∧ b = !q.c) ∨ (k = q.k ∧ c = !q.c) ∨ (l = q.k ∧ e = !q.c) := by
  have hm : D.Top (D.ht q.k) (D.mark j) :=
    D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have key : ∀ (f : Bool) (u₁ u₂ : J) (f₁ f₂ : Bool),
      D.mark j = D.value q.k f + (D.value u₁ f₁ + D.value u₂ f₂) → f = !q.c := by
    intro f u₁ u₂ f₁ f₂ he
    by_contra hf
    have hf' : f = q.c := by
      revert hf; generalize q.c = c; cases f <;> cases c <;> decide
    rw [hf'] at he
    have h' : D.value u₁ f₁ + D.value u₂ f₂ = D.value q.i q.b :=
      add_left_cancel (he.symm.trans (q.pair.trans (add_comm _ _)))
    exact slot_add_slot_ne hh u₁ u₂ q.i f₁ f₂ q.b h'
  rcases triple_top_owner h1 h2 h3 eq hm with h | h | h
  · exact Or.inl ⟨h.symm, key b k l c e (by rw [h]; exact eq)⟩
  · exact Or.inr (Or.inl ⟨h.symm, key c i l b e (by rw [h, eq]; abel)⟩)
  · exact Or.inr (Or.inr ⟨h.symm, key e i k b c (by rw [h, eq]; abel)⟩)

end Singles

section Drop
variable [Fintype J]

/-- Move every shared pair off the doubles: a double's share becomes zero and its partner, which
sees the slot and is not double, takes the whole pair. -/
def PairShares.dropDouble (reg : D.Regular) (hh : D.Distinct) (S : D.PairShares) :
    D.PairShares where
  σ j k i b := if D.Double j then 0
    else if D.Double k then (if D.ht i < D.ht j then 1 else 0) else S.σ j k i b
  nonneg j k i b := by
    split_ifs <;> first | exact S.nonneg _ _ _ _ | norm_num
  le_one j k i b := by
    split_ifs <;> first | exact S.le_one _ _ _ _ | norm_num
  sees j k i b eq h := by
    by_cases hj : D.Double j
    · simp only [hj, ↓reduceIte]
    · by_cases hk : D.Double k
      · simp only [hj, hk, h, ↓reduceIte]
      · simp only [hj, hk, ↓reduceIte]
        exact S.sees j k i b eq h
  cover j k i b eq := by
    have eq' : D.mark k = D.mark j + D.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    by_cases hj : D.Double j
    · obtain ⟨P⟩ := D.doubled hh hj
      have hk : ¬ D.Double k := fun hk => by
        obtain ⟨Q⟩ := D.doubled hh hk
        exact double_pair_single hh P eq Q
      have hs : D.ht i < D.ht k := double_pair_sees reg hh P eq
      norm_num [hj, hk, hs]
    · by_cases hk : D.Double k
      · obtain ⟨Q⟩ := D.doubled hh hk
        have hs : D.ht i < D.ht j := double_pair_sees reg hh Q eq'
        norm_num [hj, hk, hs]
      · simp only [hj, hk, ↓reduceIte]
        exact S.cover j k i b eq

theorem PairShares.dropDouble_σ (reg : D.Regular) (hh : D.Distinct) (S : D.PairShares)
    (j k i : J) (b : Bool) : (S.dropDouble reg hh).σ j k i b =
      if D.Double j then 0
      else if D.Double k then (if D.ht i < D.ht j then 1 else 0) else S.σ j k i b := rfl

/-- **After moving the pairs off the doubles, a double owner's requirement is zero.** -/
theorem requirementS_dropDouble_double (reg : D.Regular) (hh : D.Distinct) (S : D.PairShares)
    {j : J} (P : D.Doubled j) (x : Mask A) (s : J → Bool) :
    requirementS (S.dropDouble reg hh) j x s = 0 := by
  have hj : D.Double j := P.double
  have h1 : ¬ D.SingleEvent x s j := by
    rintro ⟨-, i, b, a, ha, ns, eq, -⟩
    exact no_single_double reg hh P ha ns eq
  have h2 : ¬ D.TripleEvent x s j := by
    rintro ⟨-, i, k, l, b, c, e, h1, h2, h3, eq, -⟩
    exact no_triple_double hh P h1 h2 h3 eq
  have h3 : pairShare (S.dropDouble reg hh) j x s = 0 := by
    unfold pairShare
    have : Nonempty (J × J × Bool) := ⟨(j, j, true)⟩
    have hz : ∀ w : J × J × Bool, (if D.PairEventAt x s j w.1 w.2.1 w.2.2 then
        (S.dropDouble reg hh).σ j w.1 w.2.1 w.2.2 else 0) = 0 := by
      intro w
      split_ifs
      · simp only [PairShares.dropDouble_σ, hj, ↓reduceIte]
      · rfl
    simp only [hz, ciSup_const]
  simp [requirementS, ind, h1, h2, h3]

variable {Z : D.Family}

/-- **The event cover and `early` with protection needed only at layout 200.** For any static
pair shares, the plan whose needs are the requirements with the pairs moved off the doubles
covers every event and satisfies `early`, provided each paired-child owner (layout 200) is
protected wherever its requirement is positive. -/
theorem shares_cover_early_two (reg : D.Regular) (hh : D.Distinct) (S : D.PairShares)
    (w : OwnerPlan Z)
    (hz : ∀ j, w.zeroNeed j = requirementS (S.dropDouble reg hh) j)
    (hn : ∀ j C, w.need j C =
      fun x s => (Z j).eligible x s * requirementS (S.dropDouble reg hh) j x s)
    (two : ∀ j (q : D.SinglePair j), Z j = .single q → D.pairedChild j → ∀ x s,
      0 < requirementS (S.dropDouble reg hh) j x s → (Z j).protectedAt x s) :
    EventCoverPlan w ∧ EarlyBounds w := by
  refine shares_cover_early (S := S.dropDouble reg hh) reg hh w hz hn ?_
  intro j h0 h1 x s hpos
  have key : ∀ p : D.Profile j, Z j = p → (Z j).protectedAt x s := by
    intro p hp
    cases p with
    | empty no => exact absurd (by rw [hp]; exact code_empty no) h0
    | single q =>
      by_cases hc : D.pairedChild j
      · exact two j q hp hc x s hpos
      · exact absurd (by rw [hp]; exact code_single q hc) h1
    | double P =>
      rw [requirementS_dropDouble_double reg hh S P x s] at hpos
      exact absurd hpos (lt_irrefl 0)
  exact key (Z j) rfl

end Drop

end Reservations.Selection.System
