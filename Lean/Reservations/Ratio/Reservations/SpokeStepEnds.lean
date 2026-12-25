import Reservations.SwitchesSequential

/-!
# The local fields of a sequential spoke step, from where its labels end

In §11 every label handled at a scheduled piece `K_i` is a spoke: it leaves the piece and
ends in the far part (the large members of the branch). The replaced spoke leaves `K_i`
anywhere, the near candidate at the good contact `v_i`, the far candidate at another
contact. `StepEnds` records exactly these endpoint facts for a step function, together
with where the contacts and the ordinary tested members lie. From them five fields of
`SwitchesSeq` follow (`StepEnds.first`, `second`, `nondiag`, `later`, `ordinary`); the
remaining two, `mem` and `reconnect`, depend on the current forest itself
(`reconnect_of_piece` reduces the latter to the piece being joined and the branch).
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

theorem pair_not_cut {S : Finset (Fin n)} {a b : Fin n} (h : a ∈ S ↔ b ∈ S) :
    s(a,b) ∉ cutEdges S := by
  rw [mem_cutEdges_pair]
  tauto

/-- Endpoint data of a sequential spoke step. -/
structure StepEnds (E : Interleaved P k)
    (step : Edges n → Fin k → Label n × Label n × Label n) where
  piece : Fin k → Finset (Fin n)
  far : Fin k → Finset (Fin n)
  contact : Fin k → Fin n
  test : ∀ i, E.U i = {contact i}
  contact_mem : ∀ i, contact i ∈ piece i
  apart : ∀ i, Disjoint (piece i) (far i)
  oldEnds : ∀ M i, ∃ a ∈ piece i, ∃ b ∈ far i, (step M i).1 = s(a,b)
  nearEnds : ∀ M i, ∃ b ∈ far i, (step M i).2.1 = s(contact i,b)
  farEnds : ∀ M i, ∃ a ∈ piece i, a ≠ contact i ∧ ∃ b ∈ far i, (step M i).2.2 = s(a,b)
  laterAway : ∀ i j : Fin k, j < i → contact j ∉ piece i ∧ contact j ∉ far i
  ordinaryAway : ∀ (i : Fin k) (j : Fin m), ∀ a ∈ piece i, ∀ b ∈ far i, (a ∈ P.U j ↔ b ∈ P.U j)

namespace StepEnds
variable {step : Edges n → Fin k → Label n × Label n × Label n} (D : StepEnds E step)
include D

theorem far_ne {i : Fin k} {b : Fin n} (hb : b ∈ D.far i) : b ≠ D.contact i := by
  rintro rfl
  exact disjoint_left.mp (D.apart i) (D.contact_mem i) hb

/-- The near candidate crosses its own test. -/
theorem first (F : Fin k → Label n) (i : Fin k) : seqNear E step F i ∈ cutEdges (E.U i) := by
  obtain ⟨b,hb,he⟩ := D.nearEnds (seqCur E step F i.val) i
  unfold seqNear
  rw [he,D.test i,mem_cutEdges_pair]
  exact .inl ⟨mem_singleton_self _,fun h => D.far_ne hb (mem_singleton.mp h)⟩

/-- The far candidate does not cross its own test. -/
theorem second (F : Fin k → Label n) (i : Fin k) : seqFar E step F i ∉ cutEdges (E.U i) := by
  obtain ⟨a,-,ha,b,hb,he⟩ := D.farEnds (seqCur E step F i.val) i
  unfold seqFar
  rw [he,D.test i]
  apply pair_not_cut
  simp only [mem_singleton]
  exact ⟨fun h => absurd h ha,fun h => absurd h (D.far_ne hb)⟩

/-- The far candidate is not a loop. -/
theorem nondiag (F : Fin k → Label n) (i : Fin k) : ¬ (seqFar E step F i).IsDiag := by
  obtain ⟨a,haK,-,b,hb,he⟩ := D.farEnds (seqCur E step F i.val) i
  unfold seqFar
  rw [he,Sym2.mk_isDiag_iff]
  rintro rfl
  exact disjoint_left.mp (D.apart i) haK hb

theorem away_of_ends {i j : Fin k} (hj : j < i) {a b : Fin n} (ha : a ∈ D.piece i)
    (hb : b ∈ D.far i) : s(a,b) ∉ cutEdges (E.U j) := by
  obtain ⟨h1,h2⟩ := D.laterAway i j hj
  rw [D.test j]
  apply pair_not_cut
  simp only [mem_singleton]
  constructor
  · rintro rfl
    exact absurd ha h1
  · rintro rfl
    exact absurd hb h2

/-- **No step touches an earlier contact.** -/
theorem later (F : Fin k → Label n) (i j : Fin k) (hj : j < i) :
    seqOld E step F i ∉ cutEdges (E.U j) ∧ seqNear E step F i ∉ cutEdges (E.U j) ∧
      seqFar E step F i ∉ cutEdges (E.U j) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha,b,hb,he⟩ := D.oldEnds (seqCur E step F i.val) i
    unfold seqOld
    rw [he]
    exact D.away_of_ends hj ha hb
  · obtain ⟨b,hb,he⟩ := D.nearEnds (seqCur E step F i.val) i
    unfold seqNear
    rw [he]
    exact D.away_of_ends hj (D.contact_mem i) hb
  · obtain ⟨a,ha,-,b,hb,he⟩ := D.farEnds (seqCur E step F i.val) i
    unfold seqFar
    rw [he]
    exact D.away_of_ends hj ha hb

/-- **No step crosses an ordinary tested member.** -/
theorem ordinary (F : Fin k → Label n) (i : Fin k) (j : Fin m) :
    seqOld E step F i ∉ cutEdges (P.U j) ∧ seqNear E step F i ∉ cutEdges (P.U j) ∧
      seqFar E step F i ∉ cutEdges (P.U j) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha,b,hb,he⟩ := D.oldEnds (seqCur E step F i.val) i
    unfold seqOld
    rw [he]
    exact pair_not_cut (D.ordinaryAway i j a ha b hb)
  · obtain ⟨b,hb,he⟩ := D.nearEnds (seqCur E step F i.val) i
    unfold seqNear
    rw [he]
    exact pair_not_cut (D.ordinaryAway i j _ (D.contact_mem i) b hb)
  · obtain ⟨a,ha,-,b,hb,he⟩ := D.farEnds (seqCur E step F i.val) i
    unfold seqFar
    rw [he]
    exact pair_not_cut (D.ordinaryAway i j a ha b hb)

/-- **A sequential spoke step from its endpoint data**, once the replaced spoke lies in the
current core and the candidates reconnect it. -/
def toSeq
    (mem : ∀ F, seqLegal E step F → ∀ i, seqOld E step F i ∈ seqCur E step F i.val)
    (reconnect : ∀ F, seqLegal E step F → ∀ i u v, seqOld E step F i = s(u,v) →
      ∃ a b, F i = s(a,b) ∧
        (support ((seqCur E step F i.val).erase (seqOld E step F i) + fixedLinks E)).Reachable u a ∧
        (support ((seqCur E step F i.val).erase (seqOld E step F i) + fixedLinks E)).Reachable v b) :
    SwitchesSeq E where
  step := step
  mem := mem
  reconnect := reconnect
  first := D.first
  second := D.second
  nondiag := D.nondiag
  later := D.later
  ordinary := D.ordinary

end StepEnds
end Reservations.Incidence.Plan.Interleaved
