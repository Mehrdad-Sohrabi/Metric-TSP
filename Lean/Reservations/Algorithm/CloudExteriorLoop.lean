import Reservations.CloudExteriorFit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! A time bound for the rational spanning tree update loop. At each
iteration at most one label from the original list can be prepended.
The growth proof therefore applies on every input, including malformed
rational arrays and arbitrary outputs of the marginal evaluator. -/
namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Trees

set_option maxHeartbeats 2200000
variable {α I : Type}
abbrev Check (α I : Type) := (α × List I) × I → ℚ

def scan (n : α → ℕ) (order : α → List I) (target : α × I → ℚ)
    (eval : Check α I) (p : α) (l : List I) : Option I :=
  (order p).find? (fun e => decide (target (p,e) + increment (n p) < eval ((p,l),e)))

def fit (n : α → ℕ) (order : α → List I) (target : α × I → ℚ)
    (eval : Check α I) (p : α) :=
  (Law.advance (scan n order target eval p))^[iterations (n p)] []

section
attribute [local irreducible] encRat encPair encNat encUnary encList encOption

theorem denominator_time : ComputableInPolyTime denominator encUnary encUnary :=
  unary_mul' (const (10^14)) ((unary_pow 5).comp (unary_add' id' (const 1)))

theorem increment_time : ComputableInPolyTime increment encUnary encRat :=
  rat_div' (const 1) (rat_natCast.comp (unary_to_binary.comp denominator_time))

theorem iterations_time : ComputableInPolyTime iterations encUnary encUnary :=
  unary_add' (unary_mul' (unary_mul' (const 4) ((unary_pow 2).comp (unary_add' id' (const 1))))
    ((unary_pow 2).comp denominator_time)) (const 1)

variable {src : α ↪ List Bool} {lab : I ↪ List Bool} {n : α → ℕ} {order : α → List I}
    {target : α × I → ℚ} {eval : Check α I}
    (hn : ComputableInPolyTime n src encUnary)
    (ho : ComputableInPolyTime order src (encList lab))
    (ht : ComputableInPolyTime target (encPair src lab) encRat)
    (he : ComputableInPolyTime eval (encPair (encPair src (encList lab)) lab) encRat)
include hn ho ht he

theorem scan_time :
    ComputableInPolyTime (fun p : α × List I => scan n order target eval p.1 p.2)
      (encPair src (encList lab)) (encOption lab) := by
  have input := fst src (encList lab)
  have table := fst (encPair src (encList lab)) lab
  have item := snd (encPair src (encList lab)) lab
  have limit := rat_add' (ht.comp (table.fst'.prod item)) (increment_time.comp (hn.comp table.fst'))
  exact findWithInput (test := fun p e => decide
      (target (p.1,e) + increment (n p.1) < eval (p,e)))
    (ho.comp input) (rat_lt' limit he)

theorem advance_time :
    ComputableInPolyTime (fun p : α × List I => Law.advance (scan n order target eval p.1) p.2)
      (encPair src (encList lab)) (encList lab) := by
  have table := fst (encPair src (encList lab)) lab
  have item := snd (encPair src (encList lab)) lab
  have step := (scan_time hn ho ht he).optionElimWithInput
    (body := fun (p : α × List I) (e : I) => e :: p.2) (snd src (encList lab)) ((cons lab).comp (item.prod table.snd'))
  refine step.of_enc_eq fun p => ?_
  unfold Law.advance
  cases scan n order target eval p.1 p.2 <;> rfl

theorem fit_time : ComputableInPolyTime (fit n order target eval) src (encList lab) := by
  refine iterateWithInput_of_bounded_growth (step := fun p => Law.advance (scan n order target eval p))
    (iterations_time.comp hn) (const []) (advance_time hn ho ht he)
    (growth := fun p => (encList lab (order p)).length) ⟨ho.polyBounded_length,?_⟩
  intro p state
  unfold Law.advance
  cases h : scan n order target eval p state with
  | none => exact Nat.le_add_right _ _
  | some e =>
    have hm : e ∈ order p := List.mem_of_find?_eq_some h
    have hb : 2*(lab e).length+1 ≤ (encList lab (order p)).length := by
      rw [length_encList]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hm)
    rw [length_encList,length_encList lab state,List.map_cons,List.sum_cons]
    omega

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.fit_time
