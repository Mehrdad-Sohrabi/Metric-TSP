import CloudFlexYSigns
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Normalizing duplicate site descriptions

A removed endpoint belongs to exactly one step. The input may describe
that step repeatedly, using different orders of its remaining children.
We consistently use the first representative of its first endpoint.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid Bands
open SmallCut MetricTSP Assembly
set_option maxHeartbeats 1900000
set_option maxRecDepth 9100

def sameSite (n : ℕ) (U : Cell) (g : Evaluation) := equalCity n U g.2.1.1.1
def sampleAt (n : ℕ) (G : List Evaluation) (U : Cell) :=
  (G.filter (sameSite n U)).headD default
def signedAt (P : List Location) (g : Evaluation) : Entry :=
  let K := activeAt P g
  ((g,K),signList P g K)
def entries (n : ℕ) (G : List Evaluation) : List Entry :=
  G.map fun g => signedAt (locations G) (sampleAt n G g.2.1.1.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {G : List Evaluation}

theorem sampleAt_eq (n : ℕ) (G : List Evaluation) {U V : Cell}
    (h : members n U = members n V) : sampleAt n G U = sampleAt n G V := by
  have eq : sameSite n U = sameSite n V := by
    funext g
    apply Bool.eq_iff_iff.mpr
    rw [sameSite,sameSite,equalCity_iff,equalCity_iff,h]
  rw [sampleAt,sampleAt,eq]

theorem Summaries.sample (h : Summaries L G) (hm : g ∈ G) (hg : Snapshot L i g) :
    Snapshot L i (sampleAt (n+1) G g.2.1.1.1) := by
  have self : g ∈ G.filter (sameSite (n+1) g.2.1.1.1) :=
    List.mem_filter.mpr ⟨hm,(equalCity_iff _ _ _).mpr rfl⟩
  unfold sampleAt
  cases eq : G.filter (sameSite (n+1) g.2.1.1.1) with
  | nil => simp [eq] at self
  | cons a as =>
    have head : a ∈ G.filter (sameSite (n+1) g.2.1.1.1) := by simp [eq]
    obtain ⟨ha,he⟩ := List.mem_filter.mp head
    obtain ⟨j,hj⟩ := h.sound a ha
    have both : (L.step i).U = (L.step j).U :=
      hg.atStep.first.symm.trans (((equalCity_iff _ _ _).mp he).trans hj.atStep.first)
    have mem : (L.step i).U ∈ (L.step j).ends := by rw [both];exact mem_insert_self ..
    have ij := L.no_repeat (mem_insert_self ..) mem
    rw [ij]
    exact hj

theorem Summaries.enumerate (h : Summaries L G) :
    ∃ (J : List (Fin L.m)) (E : Fin L.m → Evaluation),
      (∀ j, j ∈ J) ∧ (∀ i, Snapshot L i (E i)) ∧
      entries (n+1) G = J.map fun i => signedAt (locations G) (E i) := by
  choose idx snap using (fun k : {g // g ∈ G} => h.sound k.val k.property)
  choose rep mem valid using h.complete
  let E := fun i => sampleAt (n+1) G (rep i).2.1.1.1
  refine ⟨G.attach.map idx,E,?_,fun i => h.sample (mem i) (valid i),?_⟩
  · intro j
    refine List.mem_map.mpr ⟨⟨rep j,mem j⟩,List.mem_attach ..,?_⟩
    exact (snap _).unique (valid j)
  have eq : entries (n+1) G = G.attach.map (fun k =>
      signedAt (locations G) (sampleAt (n+1) G k.val.2.1.1.1)) := by
    let f := fun g : Evaluation => signedAt (locations G) (sampleAt (n+1) G g.2.1.1.1)
    change G.map f = G.attach.map (f ∘ Subtype.val)
    rw [← List.map_map,List.attach_map_subtype_val]
  rw [eq,List.map_map]
  apply List.map_congr_left
  intro k _
  exact congrArg (signedAt (locations G)) (sampleAt_eq (n+1) G
    ((snap k).atStep.first.trans (valid (idx k)).atStep.first.symm))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Summaries.enumerate

