import Reservations.TransferSeparateSingle

/-!
# Realization of the single lower donor on a distinct-top pair

For both codes 100 and 200 the six covered keys supply the indicated
fractions of a unit. Their two signs are below the fixed pivots.
Averaging over the signs gives the conditional lower-panel estimate
even if the higher witness uses one of those orientations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

theorem single_prices (L : Layout) (ok : L = .l100 ∨ L = .l200)
    (v : F) (t : Bool) (k : ℕ) :
    (rateS k : ℝ)/4 ≤ tableSource L ⟨v,0,t,k⟩ := by
  by_cases hit : k = 16 ∨ k = 61 ∨ k = 55 ∨ k = 66 ∨ k = 33 ∨ k = 44
  · rcases binary v with rfl|rfl
    · rw [table_C_probe,div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm _ (4:ℝ)]
      have bound : (rateS k : ℤ) * 50000000000 ≤ 4*probe L t k := by
        rcases ok with rfl|rfl <;> rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;>
          cases t <;> decide +kernel
      exact_mod_cast bound
    rw [table_B_probeB,div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm _ (4:ℝ)]
    have bound : (rateS k : ℤ) * 50000000000 ≤ 4*probeB L t k := by
      rcases ok with rfl|rfl <;> rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;>
        cases t <;> decide +kernel
    exact_mod_cast bound
  push Not at hit
  have val : rateS k = 0 := by simp [rateS,hit]
  rw [val,Nat.cast_zero,zero_div]
  exact (tableSource_range _ _).1

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j i : J} {q : D.SinglePair j} {Z : D.Family} {P : OwnerPlan Z}

theorem single_unblocked (p : D.SinglePair i) (x : Mask A) (s : J → Bool)
    (off : blockedS (Joint.key p x s) = false) :
    ¬ (Profile.single p).protectedAt x s := by
  intro h
  rw [Profile.protectedAt,single_key] at h
  have yes : protectedPair 100 (Joint.key p x s) := by
    by_cases two : D.pairedChild i
    · rw [code_single_paired p two] at h
      simpa [Joint.key,protectedPair] using h
    rw [code_single p two] at h
    exact h
  exact Bool.false_ne_true (off.symm.trans ((blockedS_iff _).mpr yes))

namespace Frame
variable (g : Frame q) (U : Window q) (p : D.SinglePair g.L)

theorem lower_level (reg : D.Regular) (hh : D.Distinct) :
    D.ht p.k = level D g.L :=
  D.unique_top (D.repr_top _ _ p.earlier (p.pair.trans (add_comm _ _)))
    (D.height_top reg (hh.nz _))

theorem single_invariant (reg : D.Regular) (hh : D.Distinct)
    (x : Mask A) (s : J → Bool) (t : Bool) :
    Joint.key p x (writeBit g.p.k g.p.c t s) = Joint.key p x s := by
  have low := (g.lower_level p reg hh).trans_lt g.low
  simp only [Joint.key,symbol,readOther (D.ht_ne low).symm,
    readOther (D.ht_ne (p.earlier.trans low)).symm]

theorem single_reward (gd : Good g P) (hp : Z g.L = .single p)
    (x : Mask A) (s : J → Bool) (t : Bool) (on : ((Profile.single q).item x s).key = U.key) :
    (rateS (Joint.key p x s) : ℝ)/4 ≤ P.src j g.L g.l x (writeBit g.p.k g.p.c t s) := by
  obtain ⟨_,_,al,nl⟩ := g.sides_active U on
  have lo := table_src gd.readable g.belowL al
    (k:=g.L) (b:=g.l) (s:=writeBit g.p.k g.p.c t s)
    (by rw [readOther (g.diff U.hh).symm];exact nl)
  rw [hp] at lo
  refine le_trans ?_ lo
  rw [←g.single_invariant p U.reg U.hh x s t]
  simp only [Profile.read,singlePanel,al,Joint.key]
  exact single_prices _ (single_layout p) _ _ _

def lower_single (x : Mask A) (s : J → Bool) :=
  rebate (x g.w) true ((rateS (Joint.key p x s) : ℝ)/4) (blockedS (Joint.key p x s))

theorem lower_signs {x : Mask A} (act : x (D.mark g.L) = 0)
    (s : J → Bool) (l r : Bool) :
    g.lower_single p x (writeBit p.i p.b l (writeBit p.k p.c r s)) =
      chargeS (x g.w) (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.mark p.k)) l r := by
  have eq : x (D.value p.k p.c) = x (D.value p.i p.b) := by
    rw [p.pair,map_add] at act
    exact add_left_cancel (act.trans (double_zero _).symm)
  simp only [lower_single,Joint.key,symbol,readBit,readOther (D.ht_ne p.earlier),eq]
  rfl

theorem lower_single_average :
    1/16 ≤ U.mu (g.lower_single p) := by
  have lt := (g.lower_level p U.reg U.hh).trans_lt (g.belowI U.reg U.hh)
  rw [← U.average (freeBelow (p.earlier.trans lt)) p.b,
      ← U.average (freeBelow lt) p.c]
  refine (g.single_bound U p).trans (U.mono ?_)
  intro x s on
  have act := (g.sides_active U on).2.2.1
  simp only [avg,g.lower_signs p act]
  exact le_rfl

end Frame

theorem single_paid (g : Frame q) (U : Window q) (gd : Good g P)
    (p : D.SinglePair g.L) (hp : Z g.L = .single p) : 1/2 ≤ U.mu (original q P) := by
  let Y : Draw J A := fun x s => (rateS (Joint.key p x s) : ℝ) / 4
  let B := fun x s => blockedS (Joint.key p x s)
  have clear (x : Mask A) (s : J → Bool) (_ : ((Profile.single q).item x s).key = U.key)
      (off : B x s = false) : ¬ (Z g.L).protectedAt x (writeBit g.p.k g.p.c false s) := by
    rw [hp]
    apply single_unblocked
    rw [g.single_invariant p U.reg U.hh]
    exact off
  have pay := g.offer U gd Y B (g.single_reward U p gd hp) clear
  have bound : U.mu (g.lower_single p) ≤
      U.mu (fun x s => Frame.rebate (x g.w) (decide (g.win x s)) (Y x s) (B x s)) := by
    apply U.mono
    intro x s _
    change Frame.rebate (x g.w) true (Y x s) (B x s) ≤ _
    have nn : 0 ≤ Y x s := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    unfold Frame.rebate
    split_ifs <;> first | contradiction | linarith only [nn]
  linarith only [pay,bound,g.lower_single_average U p]

end Reservations.Selection.System.Transfer.Separate
#print axioms Reservations.Selection.System.Transfer.Separate.single_paid
