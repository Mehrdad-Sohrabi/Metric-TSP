import Reservations.PaperRuleChild

/-!
# Full type-two credit at both orientations

The four opposite-bit mask/sign combinations are checked against
the actual layout 200 cells. Both entries pay for either orientation
of the owner, including all padding choices.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

def ruleKey (u : F) (s : Bool) := 10 * digit u 0 s + digit u 0 s

def ruleEntry (w u : F) (s t : Bool) : Cell :=
  let k := ruleKey u s
  (((Reservations.Selection.table .l200 (w,0,t)).find? (fun z => z.key == k)).getD ⟨k,0,0,[]⟩)

theorem rule_entry (w u : F) (s t : Bool) :
    retrieve .l200 ⟨w,0,t,ruleKey u s⟩ = ruleEntry w u s t := by
  let k := ruleKey u s
  let v : Data := (w,0,t)
  change lookup (Reservations.Selection.table .l200 v) k =
    ((Reservations.Selection.table .l200 v).find? (fun z => z.key == k)).getD ⟨k,0,0,[]⟩
  cases h : (Reservations.Selection.table .l200 v).find? (fun z => z.key == k) with
  | none =>
    have miss : ¬ ∃ c ∈ Reservations.Selection.table .l200 v, c.key = k := by
      rintro ⟨c,hc,e⟩
      exact List.find?_eq_none.mp h c hc (by simp [e])
    rw [lookup,dite_eq_right miss]
    rfl
  | some c =>
    have e : c.key = k := eq_of_beq (List.find?_some (p:=fun z : Cell => z.key == k) h)
    have h₁ := lookup_mem (actual_checked .l200) v (List.mem_of_find?_eq_some h)
    rw [e] at h₁
    exact h₁

theorem rule_entry_bound : ∀ (w u : F) (s t : Bool), w ≠ u →
    40000000000 ≤ (ruleEntry w u s t).left ∧
    40000000000 ≤ (ruleEntry w u s t).right := by decide +kernel

theorem funded_read (Z : D.Family) {x : Mask A} {s : J → Bool}
    (act : x (D.mark j) = 0) (code : (Z j).code = .l200)
    {w u : F} {n t : Bool} (read : (Z j).read x s = ⟨w,0,t,ruleKey u n⟩)
    (opp : w ≠ u) (b : Bool) : funded Z j b x s := by
  have key : (Z j).item x s = ruleEntry w u n t := by
    unfold Profile.item
    rw [read,code,rule_entry]
  obtain ⟨l,r⟩ := rule_entry_bound w u n t opp
  have bound (a : Fin 3) : 40000000000 ≤ ((Z j).ledger Z x s a b : ℝ) := by
    have e : (40000000000 : Int) ≤ (Z j).ledger Z x s a b := by
      unfold Profile.ledger
      rw [active_full ((Z j).state_ne s act),key]
      unfold Selection.debit
      split
      · apply le_add_of_le_of_nonneg _ (Int.natCast_nonneg _)
        unfold Cell.neg
        split <;> assumption
      unfold Cell.pos
      split <;> assumption
    exact_mod_cast e
  have booked_ok : 2/3 ≤ booked Z j b x s := by
    norm_num [booked,padding,unit]
    linarith only [bound 0,bound 1,bound 2]
  have raw := booked_ok.trans (payment_ge Z 0 j b x s)
  left
  apply le_max_of_le_right
  have rebate : (Z j).rebateCap (decide (s j = b)) x s = 0 := by
    norm_num [Profile.rebateCap,code,number]
  rw [rebate]
  linarith only [raw]

end Reservations.Selection.System.Transfer
