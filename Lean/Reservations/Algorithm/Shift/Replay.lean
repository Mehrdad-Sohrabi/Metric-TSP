import Shift.Move

/-!
# The replayed ordered schedules and their executable encoding

The assembly argument adapts Reservations.PairSkip to the deterministic
maximizers computed by the program. The exact move is retained so both
directions of coverage can be proved for the emitted records.
-/
namespace Reservations.ShiftMachine
open MetricTSP Bands Region Region.Schedule Finset Classical

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {R : Bands.Region d}
  {hw : edgeVec n xs ∈ TSPGap.subtourLP n} {P : Schedules d hw}
  {s t : Step n} {a b : Event} {L : List Event} {S : Selection d} {data : Layout}

lemma assemble_moves {q : Schedule R R.children} {S : Finset (Step n)}
    (hsub : S ⊆ q.steps) (move : Step n → Step n)
    (hm : ∀ s ∈ S, Replayed R S s (move s)) :
    ∃ p : Replay q S, p.move = move := by
  have order (s) (hs : s ∈ S) (t) (ht : t ∈ S) (hl : s.live ⊆ t.rest) :
      (move s).live ⊆ (move t).rest := by
    intro U hu
    rw [(hm _ hs).1] at hu
    obtain ⟨hU,hU'⟩ := mem_filter.mp hu
    rw [Step.rest_iff,(hm _ ht).1,(hm _ ht).2.2.1]
    exact ⟨mem_filter.mpr ⟨hU,fun a ha h => hU' a ha (hl.trans (t.rest_sub.trans h))⟩,hU' t ht hl⟩
  refine ⟨⟨⟨S.image move,residual (R := R) S,?_,?_,filter_subset _ _,?_,?_,?_⟩,
    move,rfl,fun s hs => (hm _ hs).2.2.1,fun s hs => (hm _ hs).2.2.2⟩,rfl⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (hm _ hs).2.1
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    rw [(hm _ hs).1]
    exact filter_subset _ _
  · intro t ht U hU
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hU,h⟩ := mem_filter.mp hU
    rw [Step.rest_iff,(hm _ hs).1,(hm _ hs).2.2.1]
    exact ⟨mem_filter.mpr ⟨hU,fun a ha _ => h a ha⟩,h s hs⟩
  · intro t ht u hu hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact (q.order a (hsub ha) b (hsub hb) (fun h => hne (congrArg move h))).imp
      (order b hb a ha) (order a ha b hb)
  · intro U hU
    by_cases he : ∃ t ∈ S, U ∈ t.ends
    · obtain ⟨t,ht,h⟩ := he
      exact .inr ⟨move t,mem_image_of_mem _ ht,by rw [(hm _ ht).2.2.1]; exact h⟩
    · exact .inl (mem_filter.mpr ⟨hU,fun t ht h => he ⟨t,ht,h⟩⟩)

lemma replay_schedule (h : ReplayInput c xs) (hr : Retained P S L) (R : Bands.Region d) :
    ∃ p : Replay (P.localPlan R) (S R),
      ∀ s ∈ S R, ∀ a, Carries R s a →
        p.move s = readRecord n (reapply (input c,xs) L a) := by
  have aux (s : Step n) : ∃ t : Step n, s ∈ S R →
      Replayed R (S R) s t ∧
      ∀ a, Carries R s a → t = readRecord n (reapply (input c,xs) L a) := by
    by_cases hs : s ∈ S R
    · obtain ⟨a,_,ha⟩ := hr.complete _ _ hs
      exact ⟨_,fun _ => ⟨reapply_spec h hr ha hs,
        fun _ hb => congrArg _ (reapply_eq L ha hb)⟩⟩
    exact ⟨s,fun h => (hs h).elim⟩
  choose move hm using aux
  obtain ⟨p,hp⟩ := assemble_moves (hr.sub R) move (fun s hs => (hm s hs).1)
  refine ⟨p,?_⟩
  rw [hp]
  exact fun s hs => (hm s hs).2

def Replays (P : Schedules d hw) (S : Selection d) (P' : Schedules d hw) : Prop :=
  ∀ R, ∃ p : Replay (P.localPlan R) (S R), p.plan = P'.localPlan R

theorem replay_coverage (h : ReplayInput c xs) (hr : Retained P S L)
    (hL : L ⊆ historyRows data) :
    ∃ P' : Schedules d hw, Replays P S P' ∧
      Coverage P' (replayLayout (input c,xs) data L) := by
  choose p hp using replay_schedule h hr
  let P' : Schedules d hw := ⟨fun R => (p R).plan⟩
  refine ⟨P',fun R => ⟨p R,rfl⟩,Coverage.of_all ⟨fun _ => Subset.rfl,?_,?_⟩⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := (replay_events _ hL).mp hb
    obtain ⟨R,s,hs,ha'⟩ := hr.sound _ ha
    have hm : (p R).move s ∈ (p R).plan.steps := by
      rw [(p R).steps]
      exact mem_image_of_mem _ hs
    exact ⟨R,_,hm,ha'.1,(hp R s hs a ha').symm⟩
  · intro R t ht
    change t ∈ (p R).plan.steps at ht
    rw [(p R).steps] at ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨a,ha,ha'⟩ := hr.complete R s hs
    exact ⟨_,(replay_events _ hL).mpr ⟨a,ha,rfl⟩,ha'.1,(hp R s hs a ha').symm⟩

end Reservations.ShiftMachine
