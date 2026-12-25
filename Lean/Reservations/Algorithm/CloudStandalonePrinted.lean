import CloudStandaloneGraph
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every finite occurrence graph admits a layout. Every rational objective
can be printed as a book in that layout, including repeated occurrences. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10500

variable {X E : Type} [Fintype X] [Fintype E] {G : MGraph X E}

theorem layout_exists (G : MGraph X E) : ∃ n k, Nonempty (Layout G n k) := by
  have pairs (a : Sym2 X) : ∃ x y, a = s(x,y) := by
    induction a using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,rfl⟩
  choose src dst he using fun e => pairs (G.ends e)
  exact ⟨Fintype.card X,Fintype.card E,⟨⟨Fintype.equivFin X,Fintype.equivFin E,src,dst,he⟩⟩⟩

variable {I J A : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J]
    {n m k : ℕ}

omit [Fintype X] in
theorem rational_book (D : System I J A) (B : Layout G n k) (edge : E ↪ I)
    (e : J ≃ Fin m) (u : I → ℚ) (r t w : J → ℚ) :
    ∃ p : Book, ∃ (row : I → Row) (own : J → Owner),
    Reads p D e B edge (D.ordinary (fun i => (u i : ℝ)) (fun j => (r j : ℝ))
      (fun j => (t j : ℝ))) (fun j => (w j : ℝ)) row own := by
  let price (i : I) := u i + (∑ j, if D.p j = i then r j else 0) +
    (∑ j, if D.v j = i then t j else 0)
  let row (i : I) : Row := ((Fintype.equivFin I i).val,query D i,price i)
  let own (j : J) : Owner := ((D.n+(e j).val,w j),row (D.p j),row (D.v j))
  let link (a : E) : Link :=
    (((B.pos a).val,(B.box (B.src a)).val,(B.box (B.dst a)).val),row (edge a))
  let p : Book := ((D.n+m,n),((univ.toList.map row),(univ.toList.map own)),univ.toList.map link)
  refine ⟨p,row,own,rfl,rfl,List.Perm.refl _,List.Perm.refl _,List.Perm.refl _,?_,
    fun _ => rfl,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · exact fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)
  intro i
  simp only [row,price,System.ordinary,Parity.collect]
  push_cast
  simp only [apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_zero]

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.layout_exists
#print axioms Reservations.Paper.Fair.Search.rational_book
