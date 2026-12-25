import Reservations.Envelope

/-!
# Sufficiency of the exceptional source inequalities
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1500000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j i k : J} {x : Mask A} {s : J → Bool} {b c : Bool}
  {Z : D.Family} {v : Statements Z}

theorem Support.from_parent (h : Support Z v) (reg : D.Regular) (hh : D.Distinct)
    (P : D.Doubled j) (hz : Z j = Profile.double P)
    (act : x (D.mark j) = 0) (eq : D.mark j = D.value P.i b+D.value k c)
    (same : D.preferred x s (D.value P.i b) = D.preferred x s (D.value k c)) :
    0 ≤ (v j).payment x s + spread Z v P.i b x s + surplus Z v k c x s := by
  have low := surplus_nonneg Z v reg hh k c x s
  by_cases hd : D.Double P.i
  · exact add_nonneg (add_nonneg (plain_nonnegative Z v P hz
        (by have h := ((Z P.i).number_double).mpr hd; omega) x s)
      (P.no_loss Z v hh act hd b)) low
  have small : number (Z P.i).code < 300 := lt_of_not_ge (fun e => hd (((Z P.i).number_double).mp e))
  by_cases big : 200 ≤ number (Z P.i).code
  · exact add_nonneg (add_nonneg (plain_nonnegative Z v P hz big x s)
      (plain_spread Z v big small x s b)) low
  obtain ⟨q,hq⟩ : ∃ q : D.SinglePair P.i, Z P.i = Profile.single q := by
    cases eq : Z P.i with
    | empty no => exact (no P.parent_repr).elim
    | double r => exact (hd r.double).elim
    | single q => exact ⟨q,rfl⟩
  obtain ⟨t,hv⟩ : ∃ t : SingleSources (Z P.i), v P.i = .single t := by
    have pos : 0 < number (Z P.i).code := by rw [hq]; simp only [Profile.code]; split <;> decide
    cases v P.i with
    | zero a => have h := a.layout; omega
    | single a => exact ⟨a,rfl⟩
    | child a => have h := a.layout; omega
    | plain _ _ => contradiction
  have linkC : Ckey ((Profile.double P).item x s).key ↔ ((Z P.i).item x s).key = 55 := by
    rw [hq]
    exact P.C_equiv x s q hh act
  have linkB : Bkey ((Profile.double P).item x s).key ↔ ((Z P.i).item x s).key = 33 := by
    rw [hq]
    exact P.B_equiv x s q hh act
  by_cases ec : ((Z P.i).item x s).key = 55
  · obtain ⟨hm,hb,hn⟩ := P.paid_C hh act eq same (linkC.mpr ec)
    have h₁ := h.rebate _ P hz t hv x s k b c act eq hn ec
    rw [spread_C Z v t hv ec hm hb hn]
    linarith only [h₁]
  by_cases eb : ((Z P.i).item x s).key = 33
  · obtain ⟨hm,hb,hn⟩ := P.paid_B hh act eq same (linkB.mpr eb)
    have h₁ := h.child _ P hz t hv x s k b c act eq hn eb
    rw [spread_B Z v t hv eb hm hb hn]
    linarith only [h₁]
  have off : ¬ Ckey ((Z j).item x s).key := by rw [hz,linkC]; exact ec
  exact add_nonneg (add_nonneg (pay_nonexception Z v reg hh act P.double off)
    (spread_nonexception Z v reg hh small ec eb b)) low

theorem Support.pair (h : Support Z v) (reg : D.Regular) (hh : D.Distinct) :
    PairSupport Z v := by
  intro x s j i k b c act hk eq same
  split
  next hd =>
    intro _
    obtain ⟨P,hz⟩ : ∃ P : D.Doubled j, Z j = Profile.double P := by
      cases Z j with
      | empty no => exact (no (D.double_repr _ hd)).elim
      | single r => exact (r.single hd).elim
      | double P => exact ⟨P,rfl⟩
    have he := D.inj (D.unique_top (D.repr_top _ _ hk eq) (D.repr_top _ _ P.lt P.left))
    subst i
    exact h.from_parent reg hh P hz act eq same
  next hd =>
    intro hc
    have lo : number (Z j).code < 300 :=
      lt_of_not_ge (fun e => hd (((Z j).number_double).mp e))
    cases hv : v j with
    | zero a =>
      rw [hv] at hc
      exact (lt_irrefl _ hc).elim
    | single t => exact h.sources j t hv x s i k b c act hk eq
    | child t => have h := t.layout; omega
    | plain _ _ =>
      rw [hv] at hc
      exact (lt_irrefl _ hc).elim

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Support.pair
