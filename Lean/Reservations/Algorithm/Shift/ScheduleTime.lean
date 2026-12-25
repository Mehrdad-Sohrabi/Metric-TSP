import Shift.Schedule
import Shift.TrialTime

/-!
# Turing time of the full deletion loop

The live list only shrinks. Every round records a sublist of the live
vertices and two of its entries, together with the current live list.
The invariant is independent of metric or feasibility hypotheses.
-/

namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime

abbrev recordEnc := encPair toursEncoding proposalEnc
abbrev historyEnc := encList recordEnc
abbrev stateEnc := encPair toursEncoding historyEnc
abbrev scheduleEnc := encPair envEnc toursEncoding

lemma winner_in (A : Pool) {r : Rated} {rs : Pool} (he : winners A = r :: rs) : r ∈ A := by
  have hm : r ∈ restricted A := (winners_perm A).mem_iff.mp (he.symm ▸ List.mem_cons_self ..)
  unfold restricted at hm
  split at hm
  · exact (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  · exact (List.mem_filter.mp hm).1

lemma gather_sublist {L : Nodes} {a : Node} (ha : a ∈ L) (q : Cells.Query) :
    (gather q L a).Sublist L := by
  have h (k : ℕ) : (reach q L a k).Sublist L := by
    cases k with
    | zero => exact List.singleton_sublist.mpr ha
    | succ k =>
      rw [reach,Function.iterate_succ_apply',extend]
      exact List.filter_sublist
  exact h _

lemma record_length {q : Cells.Query} {L : Nodes} {r : Proposal} (hp : r ∈ triples q L) :
    (recordEnc (L,r)).length ≤ 9 * (toursEncoding L).length + 4 := by
  obtain ⟨hu,hv,a,ha,he⟩ := triples_iff.mp hp
  have hsub : r.2.Sublist L := he ▸ (gather_sublist ha q).trans (rest_sublist _ _)
  have h₁ := length_encList_sublist natEncoding (List.singleton_sublist.mpr hu)
  have h₂ := length_encList_sublist natEncoding (List.singleton_sublist.mpr hv)
  have h₃ := length_encList_sublist natEncoding hsub
  simp only [recordEnc,proposalEnc,pairEnc,length_encPair,toursEncoding,encList_cons,
    List.length_append,length_frame,encList_nil,List.length_nil] at h₁ h₂ h₃ ⊢
  omega

lemma advance_growth (p : Environment) (s : State) :
    (toursEncoding (advance p s).1).length ≤ (toursEncoding s.1).length ∧
    (historyEnc (advance p s).2).length ≤
      (historyEnc s.2).length + (18 * (toursEncoding s.1).length + 9) := by
  obtain ⟨L,H⟩ := s
  cases he : winners (listing p L) with
  | nil =>
    rw [advance]
    simp [he]
  | cons r rs =>
    have hm := winner_in _ he
    obtain ⟨a,ha,h⟩ := List.mem_map.mp hm
    have ht : r.1 ∈ triples p.1 L := h ▸ (List.mem_filter.mp ha).1
    have hle := record_length ht
    rw [cons_step he]
    refine ⟨length_encList_sublist natEncoding (rest_sublist _ _),?_⟩
    simp only [historyEnc,encList_cons,List.length_append,length_frame]
    omega

section
attribute [local irreducible] encUnary encRat encNat encList encPair winners listing rest

theorem update_poly :
    ComputableInPolyTime (fun p : State × Proposal => update p.1 p.2)
      (encPair stateEnc proposalEnc) stateEnc := by
  have hs := fst stateEnc proposalEnc
  have hp := snd stateEnc proposalEnc
  have hr := rest_poly.comp (hs.fst'.prod hp.fst')
  have hh := (ComputableInPolyTime.cons recordEnc).comp ((hs.fst'.prod hp).prod hs.snd')
  exact hr.prod hh

theorem advance_poly :
    ComputableInPolyTime (fun p : Environment × State => advance p.1 p.2)
      (encPair envEnc stateEnc) stateEnc := by
  have hp := fst envEnc stateEnc
  have hs := snd envEnc stateEnc
  have hw := winners_poly.comp (listing_poly.comp (hp.prod hs.fst'))
  have hz := (listIsEmpty' ratedEnc).comp hw
  have hb := (ComputableInPolyTime.headD (encA := ratedEnc) (encL := poolEnc) default).comp hw
  exact (ComputableInPolyTime.ite hz hs (update_poly.comp (hs.prod hb.fst'))).of_enc_eq
    fun p => by simp only [Function.comp_apply,advance]

attribute [local irreducible] advance

private def inv (x : Environment × Nodes) (k : ℕ) (s : State) :=
  (toursEncoding s.1).length ≤ (toursEncoding x.2).length ∧
  (historyEnc s.2).length ≤ k * (18 * (toursEncoding x.2).length + 9)

private def size (x : Environment × Nodes) :=
  (2 * (toursEncoding x.2).length + 1) + x.2.length * (18 * (toursEncoding x.2).length + 9)

theorem schedule_poly :
    ComputableInPolyTime (fun p : Environment × Nodes => schedule p.1 p.2)
      scheduleEnc stateEnc := by
  have hp := fst envEnc toursEncoding
  have hl := snd envEnc toursEncoding
  have hk := (length_list natEncoding).comp hl
  have hlen : PolyBounded (fun x => (scheduleEnc x).length)
      (fun p : Environment × Nodes => p.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using hk.polyBounded_length
  have he := hl.polyBounded_length
  have hsize : PolyBounded (fun x => (scheduleEnc x).length) size :=
    (((PolyBounded.const 2).mul he).add (.const 1)).add
      (hlen.mul (((PolyBounded.const 18).mul he).add (.const 9)))
  refine (iterateWith_spec (step := advance) hp hk (hl.prod (const []))
    advance_poly inv ?_ ?_ hsize ?_).1
  · intro x
    simp [inv,historyEnc]
  · intro x i s _ hs
    obtain ⟨hl,hh⟩ := advance_growth x.1 s
    unfold inv at hs ⊢
    refine ⟨hl.trans hs.1,?_⟩
    rw [Nat.succ_mul]
    omega
  · intro x i s hi hs
    change i ≤ x.2.length at hi
    have hmul := Nat.mul_le_mul_right (18 * (toursEncoding x.2).length + 9) hi
    unfold inv at hs
    unfold size
    rw [length_encPair]
    omega

end
end Reservations.ShiftMachine
