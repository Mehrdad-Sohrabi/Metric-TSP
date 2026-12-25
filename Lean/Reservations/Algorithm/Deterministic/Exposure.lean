module

public import Deterministic.NormalizeTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
## Conditional expectations for the exterior comparisons

A state is the reverse list of revealed binary decisions. The two numbers
returned by the scoring function are the mass of completions and their
weighted sum of objective values. The latter may be negative. Impossible
branches have both numbers zero.

The runtime theorem compiles the entire loop given a polynomial-time score
routine and a polynomial-time unary decision count. The score routine itself
has to be supplied for each exterior comparison.
-/

@[expose] public section

namespace Reservations.Exposure
open Turing Turing.MultiTapeTM

abbrev Stats := ℚ × ℚ
abbrev Score (α : Type) := α × List Bool → Stats

def Consistent (a : Stats) : Prop := 0 ≤ a.1 ∧ (a.1 = 0 → a.2 = 0)
def Meets (a : Stats) (B : ℚ) : Prop := 0 < a.1 ∧ a.2 ≤ B * a.1

def pick (a b : Stats) : Bool :=
  if a.1 = 0 then true else if b.1 = 0 then false else decide (a.1 * b.2 ≤ b.1 * a.2)

theorem pick_spec {a b : Stats} (ha : Consistent a) (hb : Consistent b)
    {B : ℚ} (h : Meets (a.1 + b.1, a.2 + b.2) B) :
    Meets (if pick a b then b else a) B := by
  unfold Meets at h
  dsimp only at h
  by_cases h₁ : a.1 = 0
  · simp only [h₁, ha.2 h₁, zero_add] at h
    simpa only [pick, h₁, ite_true, Meets] using h
  by_cases h₂ : b.1 = 0
  · simp only [h₂, hb.2 h₂, add_zero] at h
    simpa only [pick, h₁, h₂, Bool.false_eq_true, ite_false, ite_true, Meets] using h
  have hpa := lt_of_le_of_ne ha.1 (Ne.symm h₁)
  have hpb := lt_of_le_of_ne hb.1 (Ne.symm h₂)
  simp only [pick, h₁, h₂, ite_false, decide_eq_true_eq]
  split
  · rename_i hle
    refine ⟨hpb, le_of_mul_le_mul_right ?_ h.1⟩
    linarith only [mul_le_mul_of_nonneg_left h.2 hb.1, hle]
  · rename_i hgt
    refine ⟨hpa, le_of_mul_le_mul_right ?_ h.1⟩
    linarith only [mul_le_mul_of_nonneg_left h.2 ha.1, lt_of_not_ge hgt]

variable {α : Type}

def advance (F : Score α) (p : α) (s : List Bool) : List Bool :=
  pick (F (p, false :: s)) (F (p, true :: s)) :: s

def run (F : Score α) (count : α → ℕ) (p : α) : List Bool :=
  (advance F p)^[count p] []

def Splits (F : Score α) (p : α) (k : ℕ) : Prop :=
  ∀ s : List Bool, s.length < k → 0 < (F (p, s)).1 →
    let a := F (p, false :: s)
    let b := F (p, true :: s)
    Consistent a ∧ Consistent b ∧ F (p, s) = (a.1 + b.1, a.2 + b.2)

theorem run_spec {F : Score α} {count : α → ℕ} {p : α} {B : ℚ}
    (hs : Splits F p (count p)) (h0 : Meets (F (p, [])) B) :
    (run F count p).length = count p ∧ Meets (F (p, run F count p)) B := by
  suffices aux : ∀ k ≤ count p,
      let s := (advance F p)^[k] []
      s.length = k ∧ Meets (F (p, s)) B from aux _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨rfl, h0⟩
  | succ k ih =>
    intro hk
    let s := (advance F p)^[k] []
    obtain ⟨hlen, hcur⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨ha, hb, heq⟩ := hs s (hlen.symm ▸ hk) hcur.1
    rw [heq] at hcur
    have hp := pick_spec ha hb hcur
    rw [Function.iterate_succ_apply']
    change (advance F p s).length = k + 1 ∧ Meets (F (p, advance F p s)) B
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    unfold advance
    cases h : pick (F (p, false :: s)) (F (p, true :: s)) <;> simpa only [h, Bool.false_eq_true,
      ite_false, ite_true] using hp

theorem run_score {F : Score α} {count : α → ℕ} {p : α} {B : ℚ}
    (hs : Splits F p (count p)) (h0 : Meets (F (p, [])) B)
    (value : List Bool → ℚ)
    (hterminal : ∀ s : List Bool, s.length = count p → 0 < (F (p, s)).1 →
      (F (p, s)).2 = value s * (F (p, s)).1) :
    0 < (F (p, run F count p)).1 ∧ value (run F count p) ≤ B := by
  obtain ⟨hlen, hpos, hb⟩ := run_spec hs h0
  rw [hterminal _ hlen hpos] at hb
  exact ⟨hpos, le_of_mul_le_mul_right hb hpos⟩

abbrev statsEncoding := encPair encRat encRat

theorem pick_poly :
    ComputableInPolyTime (fun p : Stats × Stats => pick p.1 p.2)
      (encPair statsEncoding statsEncoding) encBool := by
  open ComputableInPolyTime in
    have ha := fst statsEncoding statsEncoding
    have hb := snd statsEncoding statsEncoding
    have h₀ := rat_isZero' ha.fst'
    have h₁ := rat_isZero' hb.fst'
    have hle := rat_le' (rat_mul' ha.fst' hb.snd') (rat_mul' hb.fst' ha.snd')
    exact ite_decide h₀ (const true) (ite_decide h₁ (const false) hle)

theorem advance_poly {enc : α ↪ List Bool} {F : Score α}
    (hf : ComputableInPolyTime F (encPair enc encBits) statsEncoding) :
    ComputableInPolyTime (fun p : α × List Bool => advance F p.1 p.2)
      (encPair enc encBits) encBits := by
  open ComputableInPolyTime in
    have hi := fst enc encBits
    have hs := snd enc encBits
    have ha := hf.comp (hi.prod (bitsCons (const false) hs))
    have hb := hf.comp (hi.prod (bitsCons (const true) hs))
    exact bitsCons (pick_poly.comp (ha.prod hb)) hs

theorem run_poly {enc : α ↪ List Bool} {F : Score α} {count : α → ℕ}
    (hf : ComputableInPolyTime F (encPair enc encBits) statsEncoding)
    (hk : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (run F count) enc encBits := by
  exact ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (step := advance F) hk (ComputableInPolyTime.const []) (advance_poly hf)
    (growth := fun _ => 1) ⟨.const 1, fun _ _ => by simp [advance]⟩

theorem run_machine {enc : α ↪ List Bool} {F : Score α} {count : α → ℕ}
    (hf : ComputableInPolyTime F (encPair enc encBits) statsEncoding)
    (hk : ComputableInPolyTime count enc encUnary) :
    Machine enc encBits (run F count) :=
  compile (run_poly hf hk)

end Reservations.Exposure
