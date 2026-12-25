import Shift.Rank

/-! # Polynomial-time conversion of ordered keys into a tree -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair Prim.pairs

abbrev keyEnc := encPair encRat (encPair encNat (encPair encNat encRat))

theorem leKey_poly :
    ComputableInPolyTime (fun p : Key × Key => leKey p.1 p.2) (encPair keyEnc keyEnc) encBool := by
  have ha := fst keyEnc keyEnc
  have hb := snd keyEnc keyEnc
  have h1 := rat_le' ha.snd'.snd'.snd' hb.snd'.snd'.snd'
  have h2 := bool_or' (binary_lt' ha.snd'.snd'.fst' hb.snd'.snd'.fst')
    (bool_and' (ha.snd'.snd'.fst'.beq hb.snd'.snd'.fst') h1)
  have h3 := bool_or' (binary_lt' ha.snd'.fst' hb.snd'.fst')
    (bool_and' (ha.snd'.fst'.beq hb.snd'.fst') h2)
  exact bool_or' (rat_lt' ha.fst' hb.fst') (bool_and' (ha.fst'.beq hb.fst') h3)

attribute [local irreducible] leKey

variable {α : Type} {E : α ↪ List Bool} {n : α → ℕ} {f : α → Prim.Pair → Key}

theorem countBelow_poly (hn : ComputableInPolyTime n E encUnary)
    (hf : ComputableInPolyTime (fun p : α × Prim.Pair => f p.1 p.2)
      (encPair E Price.pairEnc) keyEnc) :
    ComputableInPolyTime (fun p : α × Prim.Pair => countBelow (Prim.pairs (n p.1)) (f p.1) p.2)
      (encPair E Price.pairEnc) encNat := by
  let K := encPair E Price.pairEnc
  have hl := Prim.pairs_poly.comp (hn.comp (fst E Price.pairEnc))
  have hp := fst K Price.pairEnc
  have hq := snd K Price.pairEnc
  have hb := leKey_poly.comp ((hf.comp (hp.fst'.prod hq)).prod (hf.comp hp))
  have hc := filterWith hb id' hl
  have hlen := length_list Price.pairEnc
  exact unary_to_binary.comp (unary_add' (hlen.comp hl) (hlen.comp hc))

attribute [local irreducible] countBelow

theorem matrix_poly (hn : ComputableInPolyTime n E encUnary)
    (hf : ComputableInPolyTime (fun p : α × Prim.Pair => f p.1 p.2)
      (encPair E Price.pairEnc) keyEnc) :
    ComputableInPolyTime (fun p => matrix (n p) (f p)) E natEncoding := by
  have ht := mapWith (countBelow_poly (f := f) hn hf) id' (Prim.pairs_poly.comp hn)
  exact (ComputableInPolyTime.cons encNat).comp ((unary_to_binary.comp hn).prod ht)

theorem rank_machine (hn : ComputableInPolyTime n E encUnary)
    (hf : ComputableInPolyTime (fun p : α × Prim.Pair => f p.1 p.2)
      (encPair E Price.pairEnc) keyEnc) :
    Machine E edgesEncoding (fun p => Prim.tree (matrix (n p) (f p))) ∧
    ∀ p, 0 < n p → ∀ k : Sym2 (Fin (n p)) → OrderKey, Evaluates (f p) k →
      ∃ T : Prim.Links (n p), Represents (Prim.tree (matrix (n p) (f p))) T.val ∧
        Bands.Greedy k T :=
  ⟨compile (Prim.tree_poly.comp (matrix_poly (f := f) hn hf)),fun _ hp _ h => rank_tree hp h⟩

end Reservations.ShiftMachine
