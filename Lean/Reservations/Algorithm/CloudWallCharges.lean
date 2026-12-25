import CloudWallTrace
import CloudWallDecode
import Reservations.ProposalLesser
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Lesser pole shares by opposite source for a sublist of oriented rows. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

def normal (G : Graph) (D : Cell) :=
  min 1 (154 * (if equalCity G.1 D (List.range G.1) then 0 else terrain G D))

def partialShare (G : Graph) (r : ℕ) (M : Priority) (D U V : Cell) (v : InputRow) :=
  let z := normal G D
  (v.1.2,min (rowShare G r M v D U / z) (rowShare G r M v D V / z))

def sharesAt (G : Graph) (r : ℕ) (M : Priority) (D U V : Cell) (I : List InputRow) : Shares :=
  I.map (partialShare G r M D U V)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {hx : x ∈ subtourLP n} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {r : Fin n} {M : Priority} {i : Rows C} {v : InputRow}
    {P : d.Region} {D U V : Cell} {u w : Fin P.children.card}
    {xs : List ℚ}
local notation "flow" => HeadSite.Access.amount hn C L hc hK (T:=T) r P
local notation "small" => HeadSite.Access.less hn C L hc hK (T:=T) r P u w
variable (data : edgeVec n xs = x)
    (hd : members n D = P.P) (hu : members n U = P.kid u) (hw : members n V = P.kid w)
    (hz : ∀ B, B ∈ L.removals ↔ ∃ q ∈ M.2, members n q = B)

include data hd

theorem normal_eq : (normal (n,xs) D:ℝ) = Child.distribution (Grid.excess x P.P) := by
  unfold normal Child.distribution Grid.excess
  simp only [equalCity_iff,hd,members_all,Rat.cast_min,Rat.cast_one,Rat.cast_mul,
    Rat.cast_ofNat,apply_ite Rat.cast,terrain_eq,data,Rat.cast_zero]

include hu hw hz

theorem partialShare_eq (h : Frames hn C L hc hK T r M i v) :
    ((partialShare (n,xs) r.val M D U V v).2:ℝ) = small i := by
  have subU : members n U ⊆ P.P := hu.symm ▸ (P.mem_children.mp (P.kid_mem u)).2
  have subV : members n V ⊆ P.P := hw.symm ▸ (P.mem_children.mp (P.kid_mem w)).2
  simp only [partialShare,Rat.cast_min,Rat.cast_div,normal_eq data hd,
    rowShare_eq hz h data hd subU,rowShare_eq hz h data hd subV,hu,hw]
  rfl

theorem sharesAt_eq {I : List (Rows C)} {S : Finset (Rows C)} {f : Rows C → InputRow}
    (nd : I.Nodup) (set : I.toFinset = S) (fr : ∀ i, Frames hn C L hc hK T r M i (f i))
    (A : Finset (Fin n)) :
    amountAt n (sharesAt (n,xs) r.val M D U V (I.map f)) A = flow S u w A := by
  rw [amountAt,sharesAt,List.map_map,List.map_map,← List.sum_toFinset _ nd,set]
  trans ∑ i ∈ S.filter (fun i => source C i ⊆ A), small i
  · rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have hi : members n (partialShare (n,xs) r.val M D U V (f i)).1 = source C i :=
      (fr i).input.opposite
    simp only [Function.comp_def,hi,partialShare_eq data hd hu hw hz (fr i)]
  symm
  unfold HeadSite.Access.amount HeadSite.Access.sources
  apply sum_subset
  · exact filter_subset_filter _ (filter_subset _ _)
  intro i hi no
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  have hle : ¬0 < small i := fun pos => no (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,pos⟩,hs⟩)
  exact le_antisymm (le_of_not_gt hle)
    (HeadSite.Access.less_nn hn C L hc hK r P u w i)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.sharesAt_eq
