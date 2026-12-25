import CloudEarlierTime
import CloudProjectionOracleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The two outward tests
A nonempty list of opposite slots allows repetition to represent a single test.
A row omitted by the pair must pass a bridge check and cannot lead to a mark.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500
set_option linter.unusedSectionVars false

def leadsToMark (p : Book) (j : Owner) (d : Bits) :=
  p.2.1.2.any fun k => xorBits p.1.1 (markWord p.1.1 j) d == markWord p.1.1 k

def betweenRows (p : Book) (j : Owner) (x d : Bits) :=
  Affine.oracle p.1.1 x d (markWord p.1.1 j) (Search.earlier p j)

def acceptsRow (p : Book) (j : Owner) (a : Bits × Bits) (d : Bits) :=
  d == a.1 || d == a.2 || (!leadsToMark p j d &&
    (betweenRows p j a.1 d || betweenRows p j a.2 d))

def matchesAll (p : Book) (j : Owner) (U : Rows) (a : Bits × Bits) :=
  U.all (acceptsRow p j a)

def passedPairs (p : Book) (j : Owner) (U : Rows) :=
  (U.flatMap fun x => U.map fun y => (x,y)).filter (matchesAll p j U)

def twoTests (p : Book) (j : Owner) (U : Rows) : Rows :=
  ((passedPairs p j U).map (fun a => [a.1,a.2])).headD []

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner} {j : J} {b : Bool}
    {H : Finset A} {L : Rows} {x y d : A}

def CoversBoth (D : System I J A) (j : J) (x y d : A) : Prop :=
  d = x ∨ d = y ∨ (¬ ∃ k, D.mark j + d = D.mark k) ∧
    ((∃ C : D.BridgeCut j x, d ∈ C.far) ∨ ∃ C : D.BridgeCut j y, d ∈ C.far)

theorem opposite_bounded {K : Set A} (h : x ∈ D.opposite K j b) : D.Below D.n x := by
  obtain ⟨k,u,_,rfl⟩ := h.1
  exact D.value_below k u

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i))
include h hc hb

theorem leadsToMark_iff (j : J) (hd : D.Below D.n d) :
    leadsToMark p (own j) (queryAt D D.n d) = true ↔ ∃ k, D.mark j + d = D.mark k := by
  rw [leadsToMark,List.any_eq_true]
  constructor
  · rintro ⟨o,ho,eq⟩
    obtain ⟨k,rfl⟩ := (h.owner_mem o).mp ho
    rw [beq_iff_eq,h.markWord_eq hb,h.markWord_eq hb,h.width,
      query_sum (D.mark_below _) hd,query_eq_iff hc (below_sum (D.mark_below _) hd)
        (D.mark_below _)] at eq
    exact ⟨k,eq⟩
  rintro ⟨k,hk⟩
  refine ⟨own k,(h.owner_mem _).mpr ⟨k,rfl⟩,?_⟩
  rw [beq_iff_eq,h.markWord_eq hb,h.markWord_eq hb,h.width,
    query_sum (D.mark_below _) hd,hk]

theorem betweenRows_iff (j : J) (hx : D.Below D.n x) (hd : D.Below D.n d) :
    betweenRows p (own j) (queryAt D D.n x) (queryAt D D.n d) = true ↔
      ∃ C : D.BridgeCut j x, d ∈ C.far := by
  rw [betweenRows,h.markWord_eq hb]
  exact Affine.oracle_spec (by rw [h.width];omega) hc hb hx hd (h.earlier_iff hb j)

theorem acceptsRow_iff (j : J) (hx : D.Below D.n x) (hy : D.Below D.n y) (hd : D.Below D.n d) :
    acceptsRow p (own j) (queryAt D D.n x,queryAt D D.n y) (queryAt D D.n d) = true ↔
    CoversBoth D j x y d := by
  simp only [acceptsRow,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    beq_iff_eq,h.leadsToMark_iff hc hb j hd,h.betweenRows_iff hc hb j hx hd,
    h.betweenRows_iff hc hb j hy hd,query_eq_iff hc hd hx,query_eq_iff hc hd hy,CoversBoth,or_assoc]

theorem matchesAll_iff (hL : Words D H L) (hx : x ∈ D.opposite (↑H) j b)
    (hy : y ∈ D.opposite (↑H) j b) :
    matchesAll p (own j) (opposites p L (own j) b) (queryAt D D.n x,queryAt D D.n y) = true ↔
      ∀ d ∈ D.opposite (↑H) j b, CoversBoth D j x y d := by
  rw [matchesAll,List.all_eq_true]
  constructor
  · intro g d hd
    exact (h.acceptsRow_iff hc hb _ (opposite_bounded hx) (opposite_bounded hy)
      (opposite_bounded hd)).mp (g _ ((h.opposites_iff hc hb hL _ _ _).mpr ⟨_,hd,rfl⟩))
  intro g u hu
  obtain ⟨d,hd,rfl⟩ := (h.opposites_iff hc hb hL _ _ _).mp hu
  exact (h.acceptsRow_iff hc hb j (opposite_bounded hx) (opposite_bounded hy)
      (opposite_bounded hd)).mpr (g _ hd)

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.matchesAll_iff
