import CloudProjectionChooseTime
import CloudActiveRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Emitting the two test lists for each owner and each designation -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500
set_option linter.unusedSectionVars false

def testsAt (p : Book) (j : Owner) (b : Bool) :=
  twoTests p j (opposites p (activeRows p) j b)

def projectSide (p : Book) (j : Owner) (b : Bool) : Reduction :=
  (testsAt p j b).map (fun v => ((j.1.1,b),v))

def projectRows (p : Book) : Reduction :=
  p.2.1.2.flatMap fun j => projectSide p j true ++ projectSide p j false

section
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
    activeRows opposites twoTests

theorem projectSide_poly (b : Bool) :
    ComputableInPolyTime (fun t : Book × Owner => projectSide t.1 t.2 b) examEnc reductionEnc := by
  have p := fst bookEnc ownEnc
  have j := snd bookEnc ownEnc
  have op := opposites_time p (activeRows_poly.comp p) j (const b)
  have u := twoTests_time p j op
  exact mapWith (id' (encIn:=encPair keyEnc nodeCode)) (j.fst'.fst'.prod (const b)) u

attribute [local irreducible] projectSide
theorem projectRows_poly : ProjectionPoly projectRows := by
  have sides := (listAppend (encPair keyEnc nodeCode)).comp
    ((projectSide_poly true).prod (projectSide_poly false))
  exact flatMapWith sides id' (id' (encIn:=bookEnc)).snd'.fst'.snd'
end

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner} {j : J} {b : Bool}
    {H : Finset A} {L : Rows} {x y d : A}

namespace Reads
variable (h : Reads p D e B edge w r row own)
include h

theorem projectRows_iff (j : J) (b : Bool) (u : Bits) :
    (((own j).1.1,b),u) ∈ projectRows p ↔ u ∈ testsAt p (own j) b := by
  have index (k : J) : (own k).1.1 = (own j).1.1 ↔ k = j := by
    rw [h.coin,h.coin,Nat.add_left_cancel_iff,Fin.val_inj,e.injective.eq_iff]
  simp only [projectRows,List.mem_flatMap,h.owner_mem,List.mem_append,projectSide,
    List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,⟨v,hv,⟨he,rfl⟩,rfl⟩|⟨v,hv,⟨he,rfl⟩,rfl⟩⟩
    · exact (index k).mp he ▸ hv
    exact (index k).mp he ▸ hv
  intro hu
  refine ⟨_,⟨j,rfl⟩,?_⟩
  cases b
  · exact .inr ⟨_,hu,⟨rfl,rfl⟩,rfl⟩
  exact .inl ⟨_,hu,⟨rfl,rfl⟩,rfl⟩
end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.projectRows_poly
#print axioms Reservations.Paper.Fair.Search.Reads.projectRows_iff
