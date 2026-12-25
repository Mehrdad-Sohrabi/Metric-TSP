import CloudCoverAgenda

/-! A flow token is identified by its parent, omitted child, requested
child and the two endpoints. Its first position in the agenda gives an
address in a block disjoint from all physical copies. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
variable {P C : Type} {V : P → Type} [Fintype P] [Fintype C]
  [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {adj : ∀ p, V p → V p → Prop} {arcs : LocalArcs V C}
  {m : ℕ} {a : C ≃ Fin m} {u : P → ℕ} {r : ∀ p, V p → ℕ}

theorem key_inj {L : List Key} {k j : Key} (hk : k ∈ L) (hj : j ∈ L)
    (e : L.idxOf k = L.idxOf j) : k = j := by
  have hs : L[L.idxOf k]? = some k := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hk),List.getElem_idxOf]
  rw [e,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hj),List.getElem_idxOf] at hs
  exact Option.some.inj hs.symm

theorem address_equiv (a : C ≃ Fin m)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C)
    (hu : Function.Injective u) (hr : ∀ p, Function.Injective (r p)) :
    let L := keys (agenda a u r adj arcs)
    ∃ e : Coord V C ≃ Fin (m + L.length),
      (∀ i, ordinal e i = (a i).val) ∧
      (∀ q, (e (.inr q)).val = position (m,L) (token u r q)) := by
  intro L
  have mem (q : Pipe V) : token u r q ∈ L := contains_token q
  let f : Coord V C → Fin (m + L.length) := Sum.elim
    (fun i => Fin.castAdd L.length (a i))
    (fun q => Fin.natAdd m ⟨_,List.idxOf_lt_length_of_mem (mem q)⟩)
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (a.injective (Fin.ext (congrArg (fun z : Fin (m+L.length) => z.val) h)))
    · have ne := congrArg Fin.val h
      change (a i).val = m + L.idxOf (token u r j) at ne
      omega
    · have ne := congrArg Fin.val h
      change m + L.idxOf (token u r i) = (a j).val at ne
      omega
    · have eq := congrArg Fin.val h
      change m + L.idxOf (token u r i) = m + L.idxOf (token u r j) at eq
      exact congrArg Sum.inr (token_inj hu hr (key_inj (mem i) (mem j) (Nat.add_left_cancel eq)))
  have count : Fintype.card (Coord V C) = Fintype.card (Fin (m+L.length)) := by
    have hc : Fintype.card C = m := by simpa using Fintype.card_congr a
    rw [Fintype.card_fin,Fintype.card_sum,hc]
    exact congrArg (m+·) (keys_count a u r adj arcs).symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,count⟩),
    fun _ => rfl, fun _ => rfl⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.address_equiv
