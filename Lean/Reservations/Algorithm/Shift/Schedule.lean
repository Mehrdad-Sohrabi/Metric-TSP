import Shift.Winners

/-!
# Repeated ordered-pair removals

The output keeps the live set at each removal. The list is newest
first. The correctness proof implements the inductive assembly of
Schedules in Reservations.PairOrder with the computed choices.
-/

namespace Reservations.ShiftMachine
open MetricTSP Finset Bands.Region

abbrev Record := Nodes × Proposal
abbrev History := List Record
abbrev State := Nodes × History

def update (s : State) (r : Proposal) : State := (rest s.1 r.1,(s.1,r) :: s.2)
def advance (p : Environment) (s : State) : State :=
  let ws := winners (listing p s.1)
  if ws.isEmpty then s else update s (ws.headD default).1
def schedule (p : Environment) (L : Nodes) :=
  (advance p)^[L.length] (L,[])

open Classical

noncomputable def recordSet (n : ℕ) (H : History) :=
  (H.map (fun r => interpret n r.1 r.2)).toFinset

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {q : Cells.Query} {R : Bands.Region d}
  {L : Nodes}

lemma nil_step {p : Environment} {H : History} (k : ℕ)
    (h : winners (listing p L) = []) :
    (advance p)^[k] (L,H) = (L,H) := by
  apply Function.iterate_fixed
  simp [advance,h]

lemma cons_step {p : Environment} {H : History} {r : Rated} {rs : Pool}
    (h : winners (listing p L) = r :: rs) :
    advance p (L,H) = (rest L r.1.1,(L,r.1) :: H) := by
  simp [advance,h,update]

lemma prepend {s : Step n} (hc : s.Chosen R)
    (p : Schedule R s.rest) (good : p.Full) :
    ∃ q : Schedule R s.live, q.Full ∧ q.final = p.final ∧ q.steps = insert s p.steps := by
  refine ⟨⟨insert s p.steps,p.final,?_,?_,p.final_sub.trans s.rest_sub,?_,?_,?_⟩,
    ⟨?_,good.2⟩,rfl,rfl⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hc.choice
    · exact p.selected t ht
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact Subset.rfl
    · exact (p.initial _ ht).trans s.rest_sub
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact p.final_sub
    · exact p.after _ ht
  · intro u hu v hv hne
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact (hne rfl).elim
    · exact .inl (p.initial _ hv)
    · exact .inr (p.initial _ hu)
    · exact p.order _ hu _ hv hne
  · intro U hu
    by_cases he : U ∈ s.ends
    · exact .inr ⟨s,mem_insert_self _ _,he⟩
    have hr : U ∈ s.rest := by
      simp only [Step.ends,mem_insert,mem_singleton,not_or] at he
      exact mem_erase.mpr ⟨he.2,mem_erase.mpr ⟨he.1,hu⟩⟩
    rcases p.cover _ hr with h|⟨t,ht,he⟩
    · exact .inl h
    · exact .inr ⟨t,mem_insert_of_mem ht,he⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hc
    · exact good.1 _ ht

theorem schedule_trace (hq : Ready q R) (k : ℕ)
    (hL : ValidNodes n L) (hsub : family n L ⊆ R.children)
    (H : History) (hk : (family n L).card ≤ k) :
    let out := (advance (q,xs))^[k] (L,H)
    ∃ p : Schedule R (family n L), p.Full ∧
      family n out.1 = p.final ∧ recordSet n out.2 = p.steps ∪ recordSet n H := by
  dsimp only
  induction k using Nat.strong_induction_on generalizing L H with
  | ind k ih =>
    cases he : winners (listing (q,xs) L) with
    | nil =>
      rw [nil_step k he]
      refine ⟨⟨∅,family n L,by simp,by simp,Subset.rfl,by simp,by simp,fun _ h => .inl h⟩,
        ⟨by simp,exhausted hq hL hsub he⟩,rfl,?_⟩
      exact (empty_union _).symm
    | cons r rs =>
      obtain ⟨hc,hu,hv⟩ := chosen_step hq hL hsub he
      let s := interpret n L r.1
      have hrest : family n (rest L r.1.1) = s.rest := rest_family hL hu hv
      have hlt : (family n (rest L r.1.1)).card < (family n L).card := by
        rw [hrest]
        exact card_lt_card (Step.rest_strict hc.1)
      have hsub' : family n (rest L r.1.1) ⊆ R.children := by
        rw [hrest]
        exact s.rest_sub.trans hsub
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [Function.iterate_succ_apply,cons_step he]
      have hi := ih i (by omega) (valid_rest hL r.1.1) hsub' ((L,r.1)::H) (by omega)
      rw [hrest] at hi
      obtain ⟨p,hp,hfin,hsteps⟩ := hi
      obtain ⟨z,hz,hfinal,hins⟩ := prepend hc p hp
      refine ⟨z,hz,hfin.trans hfinal.symm,?_⟩
      rw [hsteps,hins]
      simp only [recordSet,List.map_cons,List.toFinset_cons]
      ext f
      simp only [mem_union,mem_insert]
      tauto

def Realizes (out : State) (R : Bands.Region d) : Prop :=
  ∃ p : Schedule R R.children, p.Full ∧ family n out.1 = p.final ∧ recordSet n out.2 = p.steps

theorem schedule_spec (hq : Ready q R) (hL : ValidNodes n L) (heq : family n L = R.children) :
    Realizes (schedule (q,xs) L) R := by
  have hk : (family n L).card ≤ L.length := by
    simpa only [family,List.length_map] using List.toFinset_card_le (l := L.map (decode n))
  have h := schedule_trace hq L.length hL heq.le [] hk
  dsimp only at h
  rw [heq] at h
  obtain ⟨p,hp,hfin,hsteps⟩ := h
  refine ⟨p,hp,hfin,?_⟩
  simpa only [schedule,recordSet,List.map_nil,List.toFinset_nil,union_empty] using hsteps

end Reservations.ShiftMachine
