import CloudKeepMeasures
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Testing whether a removal increases the component count

A scan of the two neighbourhoods suffices. The component count
is unchanged exactly when both ends have no remaining neighbour
outside the designated component.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Bands.Residual Bands.Region.Step
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

abbrev Location := Arc × Cells × Cells

def outside (v : Rate) (p : Location) (Y : Cell) :=
  !(listedIn v.1.1 p.2.2 Y) &&
    (adjacent v (Y,p.1.1) || adjacent v (Y,p.1.2))

def primary (v : Rate) (p : Location) := (p.2.1.filter (outside v p)).isEmpty

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {p : Location} {t : Region.Step n}

theorem primary_condition (h : t.Available R) :
    t.increase R = 0 ↔ ∀ B ∈ t.rest, ∀ Y ∈ t.ends, R.graph.Adj B Y → B ∈ t.C := by
  refine ⟨fun zero _ hB _ hY hadj => h.single zero hB hY hadj,?_⟩
  intro cover
  have identifies {B : Piece n} (hb : B ∈ t.rest) {Y} (hy : Y ∈ t.ends)
      (adj : R.graph.Adj B Y) : cluster R.graph t.rest B = t.C := by
    have bc := cover _ hb _ hy adj
    obtain ⟨A,_,eq⟩ := h.comp
    rw [eq] at bc ⊢
    exact (cluster_eq (show B ∈ cluster R.graph t.rest A from bc)).symm
  have lift {A B : Piece n} (ha : A ∈ t.rest) (hb : B ∈ t.rest)
      (reach : (Exposure.remaining R.graph t.live).Reachable A B) :
      cluster R.graph t.rest A = cluster R.graph t.rest B := by
    let Q := fun Y => (Y ∈ t.rest ∧ cluster R.graph t.rest A = cluster R.graph t.rest Y) ∨
      (Y ∈ t.ends ∧ cluster R.graph t.rest A = t.C)
    have found : Q B := by
      refine propagate_reachable reach Q (.inl ⟨ha,rfl⟩) ?_
      intro U V hu edge
      by_cases hv : V ∈ t.ends
      · refine .inr ⟨hv,?_⟩
        rcases hu with ⟨hu,eq⟩|⟨_,eq⟩
        · exact eq.trans (identifies hu hv edge.1)
        exact eq
      have vr : V ∈ t.rest := by
        simp only [Region.Step.ends,mem_insert,mem_singleton,not_or] at hv
        exact mem_erase.mpr ⟨hv.2,mem_erase.mpr ⟨hv.1,edge.2.2⟩⟩
      refine .inl ⟨vr,?_⟩
      rcases hu with ⟨hu,eq⟩|⟨hu,eq⟩
      · have uv : (Exposure.remaining R.graph t.rest).Adj U V := ⟨edge.1,hu,vr⟩
        exact eq.trans (cluster_eq (mem_cluster.mpr ⟨vr,uv.reachable⟩))
      exact eq.trans (identifies vr hu edge.1.symm).symm
    exact (found.resolve_right fun v => disjoint_left.mp t.disjoint_ends v.1 hb).2
  have inj : Set.InjOn (previous R t) (clusters R.graph t.rest) := by
    intro P hp Q hq eq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    rw [previous_eq ha,previous_eq hb] at eq
    have hB := cluster_self R.graph (t.rest_sub hb)
    rw [← eq] at hB
    exact lift ha hb (mem_cluster.mp hB).2
  have count := card_image_iff.mpr inj
  rw [h.previous_image,h.count] at count
  omega

structure AtStep (t : Region.Step n) (p : Location) : Prop where
  first : members n p.1.1 = t.U
  second : members n p.1.2 = t.V
  rest : (p.2.1.map (members n)).toFinset = t.rest
  component : (p.2.2.map (members n)).toFinset = t.C

theorem Context.primary_iff (h : Context R cs xs s) (ht : t.Available R) (hp : AtStep t p) :
    primary ((n,cs,xs),s) p = true ↔ t.increase R = 0 := by
  have inside (Y : Cell) : listedIn n p.2.2 Y = true ↔ members n Y ∈ t.C := by
    rw [listedIn_iff,← hp.component,List.mem_toFinset,List.mem_map]
  rw [primary,List.isEmpty_iff,List.filter_eq_nil_iff,primary_condition ht]
  simp only [outside,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    inside,Bool.or_eq_true,h.adjacent_iff,hp.first,hp.second]
  constructor
  · intro test B hb Y hy edge
    rw [← hp.rest,List.mem_toFinset,List.mem_map] at hb
    obtain ⟨Z,hz,rfl⟩ := hb
    by_contra out
    apply test _ hz
    refine ⟨out,?_⟩
    rcases mem_insert.mp hy with rfl|hh
    · exact Or.inl edge
    obtain rfl := mem_singleton.mp hh
    exact Or.inr edge
  rintro all Z hz ⟨out,edge⟩
  have mem : members n Z ∈ t.rest := by
    rw [← hp.rest,List.mem_toFinset]
    exact List.mem_map.mpr ⟨Z,hz,rfl⟩
  apply out
  rcases edge with a|b
  · exact all _ mem _ (mem_insert_self _ _) a
  exact all _ mem _ (mem_insert_of_mem (mem_singleton_self _)) b

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.primary_iff
