import CloudCoverChain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Opposite directions can be recovered from the printed head and
opposite side alone, even when the route table is in arbitrary order.
Two mutual containments supply a common eligible label. -/
namespace Reservations.Paper.DirectedLP
open Finset Flex SmallCut TSPGap Laminar Purchase Bands Grid RecursiveTSP
set_option maxHeartbeats 1650000
set_option maxRecDepth 8400

def matchHeads (n : ℕ) (D : Sides) (p : Pair) :=
  let x := D.getD p.1 ([],[])
  let y := D.getD p.2 ([],[])
  contained n x.1 y.2 && contained n y.1 x.2

def partners (n : ℕ) (D : Sides) :=
  (indices D.length).filter (matchHeads n D)

noncomputable section
open scoped Classical
variable {n m : ℕ} {L : Family n} {D : Sides}
    {heads : Fin m → Heads L}
    {labels : Fin m → Finset (Label n)}
    {a : Dir (Fin m) ≃ Fin D.length}
    {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

def Exclusive (labels : Fin m → Finset (Label n)) :=
  ∀ i j e, e ∈ labels i → e ∈ labels j → i = j

theorem full_exclusive (C : ChildTrees d) (hc : IsMetric c) :
    Exclusive (fullLabels d C (T:=T)) := by
  intro i j e
  let Z := zeroEdges c T
  have positive (i : Fin (Fintype.card C.Edge))
      (he : e ∈ (paidAdj C i).labels) : 0 < c e :=
    lt_of_lt_of_le (lt_of_lt_of_le (d.positive _)
      (paidAdj C i).range.1) ((paidAdj C i).cheapest.2 e he)
  have free (k : Fin Z.card) (he : e = (Z.equivFin.symm k).val) : c e = 0 := by
    rw [he]
    exact (mem_filter.mp (Z.equivFin.symm k).property).2
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [fullLabels,Fin.addCases_left,Fin.castAdd_inj]
      intro h h'
      exact (Fintype.equivFin C.Edge).symm.injective (C.adj_inj
        ((paidAdj C i).same (b:=paidAdj C j) hc h h'))
    | right j =>
      simp only [fullLabels,Fin.addCases_left,Fin.addCases_right,mem_singleton]
      intro h h'
      exact False.elim ((positive i h).ne' (free j h'))
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [fullLabels,Fin.addCases_left,Fin.addCases_right,mem_singleton]
      intro h h'
      exact False.elim ((positive j h').ne' (free i h))
    | right j =>
      simp only [fullLabels,Fin.addCases_right,mem_singleton]
      intro h h'
      exact congrArg (Fin.natAdd _) (Z.equivFin.symm.injective (Subtype.ext (h.symm.trans h')))

theorem identify_mate (h : Channels heads D a) (ok : CompleteLabels heads labels)
    (ex : Exclusive labels) (i j : Dir (Fin m)) :
    matchHeads n D ((a i).val,(a j).val) = true ↔ j = (i.1,!i.2) := by
  simp only [matchHeads,Bool.and_eq_true,contained_iff,(h i).1,(h i).2,(h j).1,(h j).2]
  constructor
  · rintro ⟨sub,back⟩
    obtain ⟨u,hu⟩ := L.ne _ ((heads i.1).head i.2).property
    obtain ⟨v,hv⟩ := L.ne _ ((heads j.1).head j.2).property
    have eq : j.1 = i.1 := ex j.1 i.1 s(v,u) (ok _ _ _ _ hv (sub hu))
      (by rw [Sym2.eq_swap];exact ok _ _ _ _ hu (back hv))
    refine Prod.ext eq ?_
    have left := (heads i.1).inside i.2 hu
    have right := sub hu
    rw [eq] at right
    have apart := disjoint_left.mp (heads i.1).apart
    cases hi : i.2 <;> cases hj : j.2 <;> simp only [hi,hj,Bool.not_true,Bool.not_false] at left right ⊢
    all_goals first | rfl | exact False.elim (apart left right) | exact False.elim (apart right left)
  · rintro rfl
    simp only [Bool.not_not]
    exact ⟨(heads i.1).inside i.2,(heads i.1).inside _⟩

def mateId (a : Dir (Fin m) ≃ Fin D.length) (i : Dir (Fin m)) :=
  ((a i).val,(a (i.1,!i.2)).val)

theorem partners_listed (h : Channels heads D a) (ok : CompleteLabels heads labels)
    (ex : Exclusive labels) : Lists (partners n D) (mateId a) := by
  apply lists_of_nodup ((indices_nodup _).filter _)
    (fun i j e => a.injective (Fin.ext (congrArg Prod.fst e)))
  intro p
  rw [List.mem_filter,indices_iff]
  constructor
  · rintro ⟨⟨hi,hj⟩,mate⟩
    obtain ⟨i,ei⟩ := a.surjective ⟨p.1,hi⟩
    obtain ⟨j,ej⟩ := a.surjective ⟨p.2,hj⟩
    have eq : ((a i).val,(a j).val) = p := Prod.ext (congrArg Fin.val ei) (congrArg Fin.val ej)
    have same := (identify_mate h ok ex i j).mp (by rw [eq];exact mate)
    subst j
    exact ⟨i,eq⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨(a i).isLt,(a _).isLt⟩,(identify_mate h ok ex _ _).mpr rfl⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.full_exclusive
#print axioms Reservations.Paper.DirectedLP.partners_listed
