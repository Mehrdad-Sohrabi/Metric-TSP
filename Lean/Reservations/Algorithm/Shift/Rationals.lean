import PrimGridDefect
import Reservations.MetricGrid

/-!
# Exact rational operations for the common shift

The signed sum argument uses one product of denominators for positive
parts, and another for negative parts. The bit-complexity proof therefore
needs no a priori restriction on the individual rational denominators.
-/

namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM

def pos (q : ℚ) := if 0 ≤ q then q else 0

def positiveSum (xs : List ℚ) :=
  let ys := xs.map pos
  (((ys.map (clearEntry (multiplier ys))).sum : ℕ) : ℚ) / multiplier ys

theorem positiveSum_spec (xs : List ℚ) :
    positiveSum xs = (xs.map pos).sum := by
  let ys := xs.map pos
  let D := multiplier ys
  have hp : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (multiplier_pos _).ne'
  have hq : ∀ q ∈ ys, 0 ≤ q := by
    intro q h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    unfold pos
    split <;> first | assumption | exact le_rfl
  have hcap (l : List ℚ) (hl : l ⊆ ys) :
      ((l.map (clearEntry D)).sum : ℚ) = (D : ℚ) * l.sum := by
    induction l with
    | nil => simp
    | cons q qs ih =>
      have hmem := hl (List.mem_cons_self ..)
      have ht : qs ⊆ ys := fun _ h => hl (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.sum_cons,Nat.cast_add,ih ht,List.sum_cons,mul_add]
      exact congrArg (· + (D : ℚ) * qs.sum) (clearEntry_spec (hq _ hmem) hmem)
  exact (div_eq_iff hp).mpr ((hcap ys (List.Subset.refl _)).trans (mul_comm _ _))

theorem signed_sum (xs : List ℚ) :
    positiveSum xs - positiveSum (xs.map (fun q => -q)) = xs.sum := by
  rw [positiveSum_spec,positiveSum_spec]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have he : pos x - pos (-x) = x := by
      unfold pos
      split_ifs <;> linarith
    linarith only [he,ih]

def pushUnique (xs : List ℚ) (q : ℚ) : List ℚ := if xs.contains q then xs else q :: xs
def unique (xs : List ℚ) := xs.foldl pushUnique []

theorem unique_spec (xs : List ℚ) :
    (unique xs).Nodup ∧ (∀ q, q ∈ unique xs ↔ q ∈ xs) := by
  have gen (l a : List ℚ) (ha : a.Nodup) :
      (l.foldl pushUnique a).Nodup ∧ (∀ q, q ∈ l.foldl pushUnique a ↔ q ∈ l ∨ q ∈ a) := by
    induction l generalizing a with
    | nil => simp [ha]
    | cons x l ih =>
      have hd : (pushUnique a x).Nodup := by
        by_cases h : x ∈ a <;> simp [pushUnique,h,ha]
      obtain ⟨h₁,h₂⟩ := ih _ hd
      refine ⟨h₁,fun q => ?_⟩
      rw [List.foldl_cons,h₂,List.mem_cons]
      by_cases h : x ∈ a
      · simp [pushUnique,h]
        grind
      · simp [pushUnique,h]
        tauto
  simpa only [unique,List.not_mem_nil,or_false] using gen xs [] List.nodup_nil

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem pos_poly : ComputableInPolyTime pos encRat encRat :=
  ite_decide (rat_le' (const 0) id') id' (const 0)

theorem positiveSum_poly : ComputableInPolyTime positiveSum vectorEncoding encRat := by
  have hy := ComputableInPolyTime.map pos_poly
  have hd := multiplier_poly.comp hy
  have hn := binary_sum.comp (mapWith clearEntry_poly hd hy)
  exact rat_div' (rat_natCast.comp hn) (rat_natCast.comp hd)

theorem sum_poly : ComputableInPolyTime List.sum vectorEncoding encRat := by
  have hs := rat_sub' positiveSum_poly
    (positiveSum_poly.comp (ComputableInPolyTime.map rat_neg))
  exact hs.of_enc_eq fun xs => congrArg encRat (signed_sum xs).symm

theorem push_poly :
    ComputableInPolyTime (fun x : List ℚ × ℚ => pushUnique x.1 x.2)
      (encPair vectorEncoding encRat) vectorEncoding := by
  have ha := fst vectorEncoding encRat
  have hq := snd vectorEncoding encRat
  exact ComputableInPolyTime.ite (contains ha hq) ha ((ComputableInPolyTime.cons encRat).comp (hq.prod ha))

theorem unique_poly : ComputableInPolyTime unique vectorEncoding vectorEncoding := by
  have hp := (fst (encPair vectorEncoding vectorEncoding) encRat).snd'
  have hq := snd (encPair vectorEncoding vectorEncoding) encRat
  have hId : ComputableInPolyTime (fun x : List ℚ => x) vectorEncoding vectorEncoding := id'
  refine foldlWith_of_bounded_growth (step := fun _ => pushUnique) hId hId (const [])
    (push_poly.comp (hp.prod hq)) hId.polyBounded_length ?_
  intro xs state q hq
  unfold pushUnique
  split
  · exact Nat.le_add_right _ _
  have hle := length_encList_sublist encRat (List.singleton_sublist.mpr hq)
  simp only [vectorEncoding, encList_cons,List.length_append,length_frame,encList_nil,
    List.length_nil] at hle ⊢
  omega

end

end Reservations.ShiftMachine
