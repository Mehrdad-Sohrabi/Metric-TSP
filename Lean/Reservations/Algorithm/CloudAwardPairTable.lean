import CloudAwardPairCost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Classifying the actual optional witness supplied by the table.
The only random input to this witness is its own biased bit. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}
    {j i k l r : J} {b c e : Bool} {d : Option A} {a : A}
    (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))


theorem witness_extra (p : D.Doubled j) {S : Finset A} (hc : S.card = 2) (b : Bool) :
    ∃ r e, j ≠ r ∧ ∀ ω y, y ∈ p.witnesses S ω b →
      y ∈ S ∨ (S ≠ p.partners ∧ TrialWords.includeExtra ω j b ∧ y = D.value r e) := by
  by_cases left : S ⊆ p.firstPair
  · have eq := eq_of_subset_of_card_le left
      (by rw [hc]; exact card_le_two)
    refine ⟨p.i,p.d,D.ht_ne p.top,fun ω y hy => .inl ?_⟩
    rw [Doubled.witnesses,ite_eq_left left] at hy
    rwa [eq]
  by_cases right : S ⊆ p.otherPair
  · have eq := eq_of_subset_of_card_le right
      (by rw [hc]; exact card_le_two)
    refine ⟨p.i,p.d,D.ht_ne p.top,fun ω y hy => .inl ?_⟩
    rw [Doubled.witnesses,ite_eq_right left,ite_eq_left right] at hy
    rwa [eq]
  cases h : p.supplement S with
  | none =>
    refine ⟨p.i,p.d,D.ht_ne p.top,fun ω y hy => .inl ?_⟩
    simpa only [Doubled.witnesses,ite_eq_right left,ite_eq_right right,h] using hy
  | some pair =>
    obtain ⟨r,e⟩ := pair
    have ne : S ≠ p.partners := by
      intro he
      rw [Doubled.supplement,ite_eq_left he] at h
      contradiction
    refine ⟨r,e,D.ht_ne (p.optional_mem h).1,fun ω y hy => ?_⟩
    simp only [Doubled.witnesses,ite_eq_right left,ite_eq_right right,h] at hy
    split at hy
    next hw =>
      rcases mem_insert.mp hy with eq|hy
      · exact .inr ⟨ne,hw,eq⟩
      exact .inl hy
    exact .inl hy

theorem forced_fails (hd : D.Double j) (b : Bool)
    (hc : (D.forcedW (C.δ.red j b) j).card = 2) :
    let p := (D.doubled C.hh hd).some
    let S := D.forcedW (C.δ.red j b) j
    ∃ r e, j ≠ r ∧ ∀ z, lost C j b z →
      (∃ y ∈ S, C.inSpan z y) ∨
      (S ≠ p.partners ∧ added D j b r e z) ∨
      (wants D p.k p.b z ∧ wants D p.l p.c z) := by
  let p := (D.doubled C.hh hd).some
  let S := D.forcedW (C.δ.red j b) j
  obtain ⟨r,e,ne,hs⟩ := witness_extra p hc b
  refine ⟨r,e,ne,fun z hz => ?_⟩
  let T := C.δ.tests C.hh z.ω
  have he : T.wit j b = p.witnesses S z.ω b := by
    simp only [T,Descending.tests,dite_eq_left hd,p,S]
  have hE (U : Finset A) (hU : U ∈ T.excl j) : D.mark p.i ∈ U := by
    rw [D.common_double hd (D.repr_top _ _ p.lt p.left) hU]
    exact mem_insert_self ..
  have hW (a : A) (ha : a ∈ T.opp j b) : D.mark j + a ∈ T.wit j b := by
    rw [he]
    exact p.includes_forced _ _ _ (D.forced_allP (C.δ.red_two j b) hc a ha)
  rcases D.excl_doubleP C.hh T C.δ.toDescentM (fun _ _ => Subset.rfl)
      j b p.lt p.lt' p.left p.right hE hW z.x z.s hz.2 with ⟨y,hy,hf⟩|⟨hk,hl⟩
  · rw [he] at hy
    rcases hs z.ω y hy with hS|⟨hn,hw,rfl⟩
    · exact .inl ⟨y,hS,hf⟩
    exact .inr (.inl ⟨hn,hw,hz.1,D.falls_designP _ hf⟩)
  exact .inr (.inr ⟨D.falls_designP _ hk,D.falls_designP _ hl⟩)

theorem forced_four (C : Source D) (p : D.Doubled j) (b : Bool)
    (y : A) (hy : y ∈ D.forcedW (C.δ.red j b) j) :
    y = D.value p.i p.d ∨ y = D.value p.k p.b ∨
      y = D.value p.i (!p.d) ∨ y = D.value p.l p.c := by
  obtain ⟨⟨a,ha,rfl⟩,k,e,hke⟩ := D.mem_forcedW.mp hy
  obtain ⟨t,d,htj,rfl⟩ := C.δ.slots j b a ha
  rw [hke]
  exact D.double_slotsP C.hh p htj (sum_cancelP' hke)

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.forced_fails
#print axioms Reservations.Paper.Fair.Search.Select.Award.forced_four
