import CloudFlexYFree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Testing the maximal side contribution with a fixed tie rule

For an endpoint, scan its final links. A strictly positive link that
dominates every truncated side capacity witnesses a maximal endpoint.
If both endpoints pass we use the first.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2300000
set_option maxRecDepth 8600

def underCap (g : Evaluation) (m : ℚ) (U : Cell) :=
  !(sees g.2.2.2 fun V => decide (m < min 1 (link g.1 (U,V))))

def meetsCap (g : Evaluation) (U V : Cell) :=
  let m := link g.1 (U,V)
  decide (0 < m) && (underCap g m g.2.1.1.1 && underCap g m g.2.1.1.2)

def leading (g : Evaluation) (b : Bool) :=
  sees g.2.2.2 (meetsCap g (member g b))

def sideSign (g : Evaluation) (K : Cells) (b : Bool) :=
  shareTest g K && (leading g b && !(b && leading g false))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}

def TopSide (L : d.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) :=
  ∃ V ∈ (L.localPlan (L.site i)).final, (L.site i).graph.Adj U V ∧
    sideBest L i ≤ (L.site i).link U V

def FirstSource (L : d.Schedules hx) :=
  ∀ i, sideAvailable L i → sideSource L i =
    if TopSide L i (L.U i) then L.U i else L.V i

theorem preferred_top (ok : sideAvailable L i) :
    TopSide L i (if TopSide L i (L.U i) then L.U i else L.V i) := by
  split
  next h => exact h
  next no =>
    obtain ⟨U,hu,hv⟩ := ok.2
    rcases mem_insert.mp hu with rfl|h
    · exact (no hv).elim
    rw [mem_singleton.mp h] at hv
    exact hv

theorem lead_chosen (rule : FirstSource L) (b : Bool) :
    sideSharing L i ∧ (0 < sideBest L i ∧ TopSide L i (Sign.corner L i b)) ∧
      ¬(b = true ∧ 0 < sideBest L i ∧ TopSide L i (L.U i)) ↔
      0 < sideOutput L i (Sign.corner L i b) := by
  have ne : L.V i ≠ L.U i := (L.avail i).adj.ne.symm
  constructor
  · rintro ⟨hs,⟨hp,ht⟩,no⟩
    have ok : sideAvailable L i := ⟨hs,_,Sign.corner_mem L i b,ht⟩
    have eq : Sign.corner L i b = sideSource L i := by
      rw [rule i ok]
      cases b
      · exact (ite_eq_left ht).symm
      exact (ite_eq_right fun h => no ⟨rfl,hp,h⟩).symm
    rw [sideOutput,ite_eq_left (And.intro ok eq)]
    exact hp
  intro pos
  obtain ⟨ok,eq⟩ := side_output_pos pos
  rw [sideOutput,ite_eq_left (And.intro ok eq)] at pos
  refine ⟨ok.1,⟨pos,eq.symm ▸ (show TopSide L i (sideSource L i) from
    (side_source_spec ok).2)⟩,?_⟩
  rintro ⟨rfl,_,left⟩
  rw [rule i ok,ite_eq_left left] at eq
  exact ne eq

theorem best_iff (L : d.Schedules hx) (i : Fin L.m) {m : ℝ} (pos : 0 < m) :
    sideBest L i ≤ m ↔ ∀ U ∈ (L.step i).ends, ∀ V ∈ (L.localPlan (L.site i)).final,
      min 1 ((L.site i).link U V) ≤ m := by
  constructor
  · intro best U hu V hv
    exact (le_max' (sideChoices L i) _ (mem_insert_of_mem (mem_image.mpr
      ⟨(U,V),mem_product.mpr ⟨hu,hv⟩,rfl⟩))).trans best
  intro all
  have mem : sideBest L i ∈ sideChoices L i := max'_mem ..
  rcases mem_insert.mp mem with eq|mem
  · exact eq.trans_le pos.le
  obtain ⟨⟨U,V⟩,hm,eq⟩ := mem_image.mp mem
  exact eq.symm.trans_le (all U (mem_product.mp hm).1 V (mem_product.mp hm).2)

local notation "𝕢" => L.localPlan (L.site i)
namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem underCap_iff (m : ℚ) (U : Cell) :
    underCap g m U = true ↔ ∀ V ∈ (𝕢).final,
      min 1 ((L.site i).link (members (n+1) U) V) ≤ (m:ℝ) := by
  rw [underCap,all_pass]
  simp only [decide_eq_true_eq,not_lt,← Rat.cast_le (K:=ℝ),Rat.cast_min,Rat.cast_one,h.arc_amount]
  rw [← h.final]
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro hit _ ⟨V,hv,rfl⟩
    exact hit V hv
  exact fun all V hv => all _ ⟨V,hv,rfl⟩

theorem meetsCap_iff (U V : Cell) :
    meetsCap g U V = true ↔
      let m := (L.site i).link (members (n+1) U) (members (n+1) V)
      0 < m ∧ sideBest L i ≤ m := by
  simp only [meetsCap,Bool.and_eq_true,decide_eq_true_eq,h.underCap_iff,h.atStep.first,
    h.atStep.second,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,h.arc_amount]
  apply and_congr_right
  intro pos
  rw [best_iff L i pos]
  constructor
  · rintro ⟨u,v⟩ W hw
    rcases mem_insert.mp hw with rfl|hw
    · exact u
    rw [mem_singleton.mp hw]
    exact v
  exact fun all => ⟨all _ (mem_insert_self ..),all _ (mem_insert_of_mem (mem_singleton_self _))⟩

theorem leading_iff (b : Bool) :
    leading g b = true ↔ 0 < sideBest L i ∧ TopSide L i (Sign.corner L i b) := by
  simp only [leading,sees_iff,h.meetsCap_iff,h.member_eq]
  constructor
  · rintro ⟨V,hv,pos,cap⟩
    have mem : members (n+1) V ∈ (𝕢).final := by
      rw [← h.final,List.mem_toFinset,List.mem_map]
      exact ⟨V,hv,rfl⟩
    have edge : (L.site i).graph.Adj (Sign.corner L i b) (members (n+1) V) :=
      Classical.byContradiction fun hn => pos.ne ((L.site i).link_zero hn).symm
    refine ⟨(lt_min zero_lt_one pos).trans_le ?_,_,mem,edge,cap⟩
    exact le_max' (sideChoices L i) _ (mem_insert_of_mem (mem_image.mpr
      ⟨(_, _),mem_product.mpr ⟨Sign.corner_mem L i b,mem⟩,rfl⟩))
  rintro ⟨pos,V,hv,_,le⟩
  rw [← h.final,List.mem_toFinset,List.mem_map] at hv
  obtain ⟨W,hw,rfl⟩ := hv
  exact ⟨W,hw,pos.trans_le le,le⟩

theorem sideSign_iff (hk : reads (n+1) K = (𝕢).contributes)
    (r : FirstOwner L) (s : FirstSource L) (rx : RationalData x) (b : Bool) :
    sideSign g K b = true ↔ 0 < sideOutput L i (Sign.corner L i b) := by
  simp only [sideSign,Bool.and_eq_true,h.shareTest_iff hk r rx,Bool.not_eq_true',
    ← Bool.not_eq_true,h.leading_iff]
  exact lead_chosen s b
end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.sideSign_iff

