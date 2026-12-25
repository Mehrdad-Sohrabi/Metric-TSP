import CloudFlexWiringRaw
import CloudFlexWiringJoin
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Common cover from logs referring only to city sets -/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Assembly
open Bands Bands.Region Grid Laminar SmallCut Flex
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def linksFrom (n : ℕ) (D : List RegionData) := Attach.assemble (D.map (regional n))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {ι : Type} [Fintype ι] {P : ContactPlan L ι}
    {B : ∀ R, (L.localPlan R).BlockTrees} {R : d.Region} {D : RegionData}

structure RegionLog (P : ContactPlan L ι) (B : ∀ R, (L.localPlan R).BlockTrees)
    (R : d.Region) (D : RegionData) : Prop where
  labels : (D.1.1.map (members n)).toFinset = R.children
  full : ListsEdges R R.fullEdges D.1.2
  base : ListsEdges R ((L.localPlan R).liftEdges (B R).all) D.2.1.1
  wants : ∀ u v, Identifies n D.2.1.2 (R.childAt u) (R.childAt v) ↔
      ∃ i : P.regional R, P.source i.val = R.childAt u ∧ P.target i.val = R.childAt v
  listed : ∀ a ∈ D.2.2, ∃ s ∈ (L.localPlan R).steps, DeleteFor s a
  complete : ∀ s ∈ (L.localPlan R).steps, ∃ a ∈ D.2.2, DeleteFor s a

theorem RegionLog.matches (h : RegionLog P B R D) : Matches P B R (regional n D) := by
  obtain ⟨σsize,σ,hσ⟩ := numbering h.labels
  obtain ⟨Q,hQ⟩ := P.timed_regional_contacts R
  let U := distinctCells n D.1.1
  have idx : Indexing R U σ := ⟨σsize,hσ⟩
  have req (i : P.regional R) :
      P.source i.val = R.childAt (Q.source i) ∧ P.target i.val = R.childAt (Q.target i) := by
    have eq := (hQ i).2
    rw [Schedule.TimedContacts.link,Sym2.map_mk] at eq
    rcases Sym2.eq_iff.mp eq with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · exact ⟨hs.symm,ht.symm⟩
    have hm := Q.starts i
    rw [hs,(hQ i).1] at hm
    exact (disjoint_left.mp (L.step _).disjoint_ends hm (P.remaining _)).elim
  have good : Requests Q D.2.1.2 := by
    intro u v
    rw [h.wants]
    apply exists_congr
    intro i
    rw [(req i).1,(req i).2,R.childAt_inj.eq_iff,R.childAt_inj.eq_iff]
  refine ⟨σ,Q,⟨σsize,idx.edges h.full,idx.edges h.base,?_,?_⟩,hσ,hQ⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨s,hs,hs'⟩ := h.listed _ hb
    exact ⟨s,hs,idx.describes good hs hs'⟩
  · intro s hs
    obtain ⟨b,hb,hb'⟩ := h.complete _ hs
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,idx.describes good hs hb'⟩

theorem linksFrom_spec {I : List d.Region} {V : d.Region → RegionData}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hv : ∀ R, RegionLog P B R (V R)) :
    ∃ C : ChildTrees d, ReadsTree C (linksFrom n (I.map V)) ∧ ReverseCover L C ∧
      (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
      (∀ k, P.onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) ∧
      Nonempty (P.Placed C) := by
  rw [linksFrom,List.map_map]
  exact attachment_machine_spec hi hall (fun R => (hv R).matches)

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.linksFrom_spec
