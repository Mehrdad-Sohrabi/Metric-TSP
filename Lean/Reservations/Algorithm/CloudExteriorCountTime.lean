import CloudExteriorLoop
import CloudExteriorMatrix
import CloudSideTimePrice

/-! The fitting program takes the number of internal cities in unary
and the original LP entries in edge-pair order. Both the step count and
the list of histories remain polynomially bounded on all inputs. -/
namespace Reservations.Exterior.Code
open TSPGap Finset Trees
open MetricTSP (edgePairs edgeEntry edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 440000
set_option maxRecDepth 9000
attribute [local irreducible] iterations increment denominator
variable {n : ℕ}

abbrev Input := ℕ × List ℚ
abbrev pairEnc := encPair encUnary encUnary
abbrev bookEnc := encList pairEnc
abbrev inputEnc := encPair encUnary (encList encRat)
abbrev counterEnc := encPair encUnary (encList encNat)

def ask (p : Input × Pair) := edgeEntry (p.1.1+1) p.1.2 p.2.1 p.2.2

def check (counter : Counter) : Check Input Pair :=
  fun p => evaluate counter p.1.1.1 p.1.2 p.2

def updates (counter : Counter) := fit Prod.fst (fun p : Input => edgePairs p.1) ask (check counter)

def search (counter : Counter) (n : ℕ) (xs : List ℚ) :=
  detector (order n) (target xs)
    (fun l e => evaluate counter n (l.map code) (code e))

theorem search_valid {counter : Counter} (spec : Counts counter) (hn : 2 ≤ n)
    (xs : List ℚ) (μ : TreeDist n (internal (edgeVec (n+1) xs))) :
    Detects hn μ (search counter n xs) :=
  detector_spec hn μ (fun e => (in_order e).mpr) (fun e => (in_order e).mp)
    (fun e _ => target_cast xs e) (fun l e _ => evaluate_eq spec l e)

theorem updates_eq (counter : Counter) (n : ℕ) (xs : List ℚ) :
    updates counter (n,xs) = (history (search counter n xs)).map code := by
  let machine := scan Prod.fst (fun p : Input => edgePairs p.1) ask (check counter) (n,xs)
  have step (l : List (Edge n)) : machine (l.map code) = (search counter n xs l).map code := by
    unfold machine scan
    change (edgePairs n).find? _ = _
    rw [← code_order,List.find?_map]
    rfl
  suffices ∀ k : ℕ, (Law.advance machine)^[k] [] =
      ((Law.advance (search counter n xs))^[k] []).map code from this (iterations n)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    generalize (Law.advance (search counter n xs))^[k] [] = acc
    unfold Law.advance
    rw [step]
    cases search counter n xs acc <;> rfl

section
attribute [local irreducible] encUnary encNat encRat encIntBin encList encPair

theorem ask_time : ComputableInPolyTime ask (encPair inputEnc pairEnc) encRat := by
  have input := fst inputEnc pairEnc
  have pair := snd inputEnc pairEnc
  exact Paper.SmallCut.edge_poly (unary_add' input.fst' (const 1)) input.snd' pair.fst' pair.snd'

theorem product_time {α : Type} {enc : α ↪ List Bool} {size : α → ℕ} {l : α → List Pair} {e : α → Pair}
    (hn : ComputableInPolyTime size enc encUnary)
    (hl : ComputableInPolyTime l enc bookEnc)
    (he : ComputableInPolyTime e enc pairEnc) :
    ComputableInPolyTime (fun x => ((l x).map (fun a => if e x = a then size x else size x + 1)).prod) enc encNat := by
  have input := fst enc pairEnc
  have a := snd enc pairEnc
  have hd := hn.comp input
  have bit := ite_decide (decide_eq' (he.comp input) a)
    (unary_to_binary.comp hd) (unary_to_binary.comp (unary_add' hd (const 1)))
  exact binary_prod.comp (mapWithInput (f := fun x a => if e x = a then size x else size x + 1) hl bit)

theorem weight_time {α : Type} {enc : α ↪ List Bool} {size : α → ℕ} {l : α → List Pair} {e : α → Pair}
    (hn : ComputableInPolyTime size enc encUnary)
    (hl : ComputableInPolyTime l enc bookEnc)
    (he : ComputableInPolyTime e enc pairEnc) :
    ComputableInPolyTime (fun x => weight (size x) (l x) (e x)) enc encNat := by
  exact product_time (denominator_time.comp hn) hl he

variable {counter : Counter} (time : ComputableInPolyTime counter counterEnc encIntBin)
include time

theorem check_time :
    ComputableInPolyTime (check counter) (encPair (encPair inputEnc bookEnc) pairEnc) encRat := by
  let cfg := encPair (encPair inputEnc bookEnc) pairEnc
  have first := fst (encPair inputEnc bookEnc) pairEnc
  have size := first.fst'.fst'
  have l := first.snd'
  have e := snd (encPair inputEnc bookEnc) pairEnc
  have all := Paper.SmallCut.pairs_poly.comp size
  have input := fst cfg pairEnc
  have a := snd cfg pairEnc
  have w := weight_time (size.comp input) (l.comp input) a
  have hfull := mapWithInput (f := fun p => weight p.1.1.1 p.1.2) all w
  have hcut := mapWithInput (f := fun p i => if i = p.2 then 0 else weight p.1.1.1 p.1.2 i)
    all (ite_decide (decide_eq' a (e.comp input)) (const 0) w)
  have total := rat_intCast.comp (time.comp (size.prod hfull))
  have gone := rat_intCast.comp (time.comp (size.prod hcut))
  exact rat_div' (rat_sub' total gone) total

theorem updates_time : ComputableInPolyTime (updates counter) inputEnc bookEnc :=
  fit_time (fst encUnary (encList encRat))
    (Paper.SmallCut.pairs_poly.comp (fst encUnary (encList encRat))) ask_time (check_time time)

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.search_valid
#print axioms Reservations.Exterior.Code.updates_time
