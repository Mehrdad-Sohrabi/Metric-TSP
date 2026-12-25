import Reservations.DonorArms

/-!
# §13, distinct group numbers at turns of a path

Distinct neighboring vertices determine different singleton slots.
A group is allowed to identify them only in a multiple-pair row,
or when the upper mark is represented. The geometric obstruction
then shows that the two vertices cannot both occur.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.DonorGeometry
open Finset Parity Classical FixedShares DonorTickets
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l : J} {p : D.SinglePair j}

def multiple (p : D.SinglePair j) : Prop :=
  twice D (row p) ∨ (D.Represented (row p) ∧ ∃ M, D.mark M = row p) ∨
    D.Represented (D.mark p.k)

theorem nonsingleton (hh : D.Distinct) (ne : k ≠ l) :
    singletonRow D j k ≠ singletonRow D j l :=
  fun e => ne (hh.inj (add_left_cancel e))

theorem complete_pair (reg : D.Regular) (hh : D.Distinct)
    (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l) (un : ¬D.Represented (row p)) :
    row p = singletonRow D j k + singletonRow D j l := by
  obtain ⟨i,b,_,e⟩ := singleMark hh p h reg
  obtain ⟨m,c,_,u⟩ := singleMark hh p g reg
  obtain ⟨q,_⟩ := h.symm.is_single
  obtain ⟨r,_⟩ := g.symm.is_single
  have m₁ := (EmptyRow.complete reg hh h q un
    (show D.mark j = D.mark k + D.value i b by
      rw [←e,singletonRow,add_comm (D.mark j),←add_assoc,double_zero,zero_add])).2.2
  have m₂ := (EmptyRow.complete reg hh g r un
    (show D.mark j = D.mark l + D.value m c by
      rw [←u,singletonRow,add_comm (D.mark j),←add_assoc,double_zero,zero_add])).2.2
  obtain rfl := hh.inj (m₁.symm.trans m₂)
  have diff : b ≠ c := fun he => nonsingleton (j:=j) hh ne (e.trans ((congrArg _ he).trans u.symm))
  have co : c = !b := by cases b <;> cases c <;> simp_all
  rw [m₁,e,u,co,D.partner]

variable (reg : D.Regular) (hh : D.Distinct)
    (h : Adj Z j k) (g : Adj Z j l)
    (pair : row p = singletonRow D j k + singletonRow D j l)
    [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)

include reg hh h g pair hg
theorem no_additional (rep : D.Represented (row p)) {M : J} (mark : D.mark M = row p) :
    False := by
  have seen := fork_of_pair reg hh h g pair (fun _ => false)
  rcases lt_trichotomy (D.ht M) (D.ht p.k) with lt|eq|gt
  · have choose (b : Bool) :
        D.value M b = singletonRow D j k ∨ D.value M b = singletonRow D j l := by
      by_contra! neg
      have rowM : row p = D.value M (!b) + D.value M b := by rw [add_comm,D.partner,mark]
      exact no_beside reg hh h g pair hg ⟨_,_,lt,rfl⟩ ⟨_,_,lt,rfl⟩ rowM neg.1 neg.2
    have orient : ∃ b, singletonRow D j k = D.value M b ∧ singletonRow D j l = D.value M (!b) := by
      have ne : D.value M false ≠ D.value M true := fun e => Bool.false_ne_true (value_inj hh e).2
      rcases choose false with l₁|r₁ <;> rcases choose true with l₂|r₂
      · exact (ne (l₁.trans l₂.symm)).elim
      · exact ⟨false,l₁.symm,r₂.symm⟩
      · exact ⟨true,l₂.symm,r₁.symm⟩
      exact (ne (r₁.trans r₂.symm)).elim
    obtain ⟨b,e,u⟩ := orient
    obtain ⟨t,v,a,c,tv,r⟩ := rep
    have up := all_upper reg hh h g pair hg ⟨t,v,a,c,tv,r⟩
    rw [e,u] at up
    rw [pair,e,u] at r
    rcases up with ua|ua
    · have lo := add_left_cancel (show D.value t a + D.value M (!b) = D.value t a + D.value v c
        by rw [←r,←ua])
      exact tv.ne (congrArg D.ht ((value_inj hh lo).1.symm.trans (value_inj hh ua).1.symm))
    · have lo := add_left_cancel (show D.value t a + D.value M b = D.value t a + D.value v c
        by rw [←r,add_comm (D.value M b),←ua])
      exact tv.ne (congrArg D.ht ((value_inj hh lo).1.symm.trans (value_inj hh ua).1.symm))
  · obtain rfl := D.inj eq
    have bad : D.value p.i p.b = 0 := add_left_cancel (show D.mark p.k + D.value p.i p.b =
        D.mark p.k + 0 from mark.symm.trans (add_zero _).symm)
    exact D.slot_neP _ _ bad
  apply seen.absent hg
  rw [←pair,←mark]
  apply D.mark_present _ gt
  rw [mark]
  exact fun n hn => rowLow p n (by omega)

theorem no_multiple (m : multiple p) : False := by
  rcases m with tw|⟨rep,M,mark⟩|yes
  · exact no_twice reg hh h g pair hg tw
  · exact no_additional reg hh h g pair hg rep mark
  exact no_upper reg hh h g pair hg yes

omit pair in
theorem empty_degree (un : ¬D.Represented (row p)) (yes : D.Represented (D.mark p.k)) :
    k = l := by
  by_contra ne
  exact no_upper reg hh h g (complete_pair reg hh h g ne un) hg yes

omit pair in
theorem distinct {id : J → J → ℕ}
    (rule : ∀ {a b}, Adj Z j a → Adj Z j b → id j a = id j b →
      singletonRow D j a = singletonRow D j b ∨
      (row p = singletonRow D j a + singletonRow D j b ∧ multiple p)) (ne : k ≠ l) :
    id j k ≠ id j l := by
  intro eq
  rcases rule h g eq with same|⟨same,m⟩
  · exact nonsingleton hh ne same
  exact no_multiple reg hh h g same hg m

end Reservations.Selection.System.Transfer.DonorGeometry
#print axioms Reservations.Selection.System.Transfer.DonorGeometry.empty_degree
#print axioms Reservations.Selection.System.Transfer.DonorGeometry.distinct
