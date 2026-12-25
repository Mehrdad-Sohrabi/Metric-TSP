import CloudFlexWalkGuard
import CloudFlexQuality
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Computing the contributors of a regional deletion schedule

An anchor is checked against the final set and against every pair
deleted in that region. An additional distinct final neighbor witnesses
the block-size condition without constructing a block decomposition.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 8900

abbrev History := (Rate × Cells) × List Location

def neighbor (v : Rate) (a : Arc) (B : Cell) :=
  !(equalCity v.1.1 B a.2) && adjacent v (a.1,B)

def anchor (H : History) (a : Arc) :=
  let v := H.1.1
  let F := H.1.2
  adjacent v a && (sees F (neighbor v a) && (protectedAt v F F a &&
    !(sees H.2 (fun p => !(safeStep v a p)))))

def counted (H : History) (U : Cell) :=
  let v := H.1.1
  let F := H.1.2
  decide (border v.1 U - 2 ≤ Column.y) && (decide (loss v F U < 1) &&
    sees F (fun A => anchor H (U,A)))

def contributors (H : History) := H.1.2.filter (counted H)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F : Cells} {U : Cell} {a : Arc}
    {q : Region.Schedule R R.children} {P : List Location}

structure StepsFor (q : Region.Schedule R R.children) (P : List Location) : Prop where
  sound : ∀ p ∈ P, ∃ t ∈ q.steps, AtStep t p
  complete : ∀ t ∈ q.steps, ∃ p ∈ P, AtStep t p

local notation "rate" => ((n,cs,xs),s)
local notation "book" => ((rate,F),P)

theorem Context.secondNeighbor (h : Context R cs xs s) (hf : reads n F = q.final) (a : Arc) :
    sees F (neighbor rate a) = true ↔ ∃ B ∈ q.final, B ≠ members n a.2 ∧
      R.graph.Adj (members n a.1) B := by
  simp only [sees_iff,neighbor,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    equalCity_iff,h.adjacent_iff,← hf,reads_iff]
  constructor
  · rintro ⟨B,hB,he⟩
    exact ⟨_,⟨B,hB,rfl⟩,he⟩
  rintro ⟨_,⟨B,hB,rfl⟩,he⟩
  exact ⟨B,hB,he⟩

theorem Context.history_iff (h : Context R cs xs s) (hp : StepsFor q P)
    (ha : members n a.2 ∈ q.final) (e : R.graph.Adj (members n a.1) (members n a.2)) :
    (!(sees P (fun p => !(safeStep rate a p)))) = true ↔
      ∀ t ∈ q.steps, ∀ B ∈ t.ends, R.graph.Adj (members n a.1) B →
        (remaining R.graph (t.live.erase (members n a.1))).Reachable (members n a.2) B := by
  rw [all_pass]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,not_not]
  constructor
  · intro test t ht
    obtain ⟨p,hm,hp⟩ := hp.complete _ ht
    exact (h.safeStep_iff (q.selected t ht).toAvailable hp (t.rest_sub (q.after t ht ha)) e).mp
      (test p hm)
  intro test p hm
  obtain ⟨t,ht,hp⟩ := hp.sound _ hm
  exact (h.safeStep_iff (q.selected t ht).toAvailable hp (t.rest_sub (q.after t ht ha)) e).mpr
    (test t ht)

theorem Context.anchor_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hp : StepsFor q P) (hu : members n a.1 ∈ q.final) (ha : members n a.2 ∈ q.final) :
    anchor book a = true ↔ q.Safe (members n a.1) (members n a.2) ∧
      ∃ B ∈ q.final, B ≠ members n a.2 ∧ R.graph.Adj (members n a.1) B := by
  simp only [anchor,Bool.and_eq_true,h.adjacent_iff,h.secondNeighbor hf]
  constructor
  · rintro ⟨e,hb,hs,hl⟩
    have st := (h.protectedAt_iff (K:=F) (T:=F) (hf.symm ▸ ha) e).mp hs
    rw [hf] at st
    exact ⟨⟨hu,ha,e,st,(h.history_iff hp ha e).mp hl⟩,hb⟩
  rintro ⟨safe,hb⟩
  refine ⟨safe.edge,hb,?_,(h.history_iff hp ha safe.edge).mpr safe.lost⟩
  apply (h.protectedAt_iff (K:=F) (hf.symm ▸ ha) safe.edge).mpr
  rw [hf]
  exact safe.stable

theorem Context.contributors_eq (h : Context R cs xs s) (hf : reads n F = q.final)
    (hp : StepsFor q P) :
    reads n (contributors book) = q.contributes := by
  have test (U : Cell) (hu : members n U ∈ q.final) :
      counted book U = true ↔ members n U ∈ q.contributes := by
    simp only [counted,Bool.and_eq_true,decide_eq_true_eq,contributes_simple,hu,true_and,sees_iff]
    rw [← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),Rat.cast_sub,Rat.cast_ofNat,
      border_eq h.solution,h.loss_eq hf hu,Rat.cast_one]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨A,ha,ok⟩
      have mem : members n A ∈ q.final := hf ▸ (reads_iff.mpr ⟨A,ha,rfl⟩)
      exact ⟨_,(h.anchor_iff (a:=(U,A)) hf hp hu mem).mp ok⟩
    rintro ⟨A,hs,hb⟩
    have mem := hs.anchor
    rw [← hf,reads_iff] at mem
    obtain ⟨V,hv,rfl⟩ := mem
    exact ⟨V,hv,(h.anchor_iff (a:=(U,V)) hf hp hu hs.anchor).mpr ⟨hs,hb⟩⟩
  ext B
  constructor
  · intro mem
    obtain ⟨U,hu,rfl⟩ := reads_iff.mp mem
    obtain ⟨hU,hc⟩ := List.mem_filter.mp hu
    exact (test U (hf ▸ (reads_iff.mpr ⟨U,hU,rfl⟩))).mp hc
  intro hb
  have hm := (mem_filter.mp hb).1
  rw [← hf,reads_iff] at hm
  obtain ⟨U,hU,rfl⟩ := hm
  exact reads_iff.mpr ⟨U,List.mem_filter.mpr ⟨hU,(test U (mem_filter.mp hb).1).mpr hb⟩,rfl⟩

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.contributors_eq
