import CloudFlexWiringSheet
import CloudFlexWiringRegional
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Input records for the common covering

Each supplied history row contains the current live set, both removed
ends and the selected component. The algorithm recovers all final sets,
eligibility tests and capacities internally, preserving the input order
of the rows. No child permutation is required.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Bands Laminar Assembly
open MetricTSP SmallCut Flex Flex.Measure
set_option maxHeartbeats 1900000
set_option maxRecDepth 8600

abbrev RawSite := Logged × Fees

def endsAt (z : RawSite) := [z.1.2.2.1.1,z.1.2.2.1.2]

def activation (A : Archive) (P : List Location) (z : RawSite) : Measure.Entry :=
  let g := readEvent A z.1
  ((g,activeAt P g),z.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {R : D.Region} {cs xs : List ℚ} {B : List Cluster} {K : Cells}
  {F : Grid.Blocks L} {T : D.Region → BlockRow} {I : List D.Region}
  {Z : SiteRequests L} {a : Fin L.m → ℝ} {A : ExtraAttachments L}
  {S : Fin L.m → RawSite} {J : List (Fin L.m)}

structure RatesFor (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (S : Fin L.m → RawSite) : Prop where
  event : ∀ i, extract (n+1) (S i).1 = L.step i
  left : ∀ i, 0 < (S i).2.1.1.1 ↔ 0 < Z.pool i (L.U i)
  right : ∀ i, 0 < (S i).2.1.2.1 ↔ 0 < Z.pool i (L.V i)
  leftExtra : ∀ i, 0 < (S i).2.1.1.2 ↔ 0 < A.out i (L.U i)
  rightExtra : ∀ i, 0 < (S i).2.1.2.2 ↔ 0 < A.out i (L.V i)
  witness : ∀ i, 0 < (S i).2.2.1 ↔ 0 < Z.witness i
  far : ∀ i, 0 < (S i).2.2.2.1 ↔ 0 < a i
  dormant : ∀ i, (S i).2.2.2.2 = true ↔ Cheap.support L i

theorem names_from_blocks (h : ∀ R, BlockRowFor F R (T R)) (hi : I.toFinset = univ) :
    Clusters D ((I.map T).map Prod.fst) := by
  constructor
  · intro b hb
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨R,(h R).names⟩
  intro R
  have hr : R ∈ I := List.mem_toFinset.mp (by rw [hi];exact mem_univ _)
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨R,hr,rfl⟩,rfl⟩,(h R).names⟩

theorem RatesFor.ended (h : RatesFor Z a A S) (hj : ∀ j, j ∈ J) (U : Piece (n+1)) :
    (∃ E ∈ (J.map S).flatMap endsAt, members (n+1) E = U) ↔ U ∈ L.removals := by
  have eq (i : Fin L.m) : reads (n+1) (endsAt (S i)) = (L.step i).ends := by
    rw [← h.event i]
    simp [endsAt,reads,extract,Region.Step.ends]
  constructor
  · rintro ⟨E,hE,rfl⟩
    obtain ⟨_,hm,he⟩ := List.mem_flatMap.mp hE
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [← eq i];exact reads_iff.mpr ⟨E,he,rfl⟩⟩
  intro hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  rw [← eq i,reads_iff] at hi
  obtain ⟨E,he,hu⟩ := hi
  exact ⟨E,List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨i,hj i,rfl⟩,he⟩,hu⟩

theorem RatesFor.recovering (h : RatesFor Z a A S) (hj : ∀ j, j ∈ J)
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x) (hb : Clusters D B) :
    let W := ((n+1,cs,xs),(J.map S).flatMap endsAt,B)
    let G := recover W ((J.map S).map Prod.fst)
    Summaries L G ∧ SiteRates Z a A (activation W (locations G) ∘ S) := by
  intro W G
  have ev (i : Fin L.m) : Snapshot L i (readEvent W (S i).1) :=
    readEvent_spec hb hc hx' (h.ended hj) (h.event i)
  have good : Summaries L G := by
    apply recover_spec hb hc hx' (h.ended hj)
    · intro z hz
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact ⟨i,h.event i⟩
    intro i
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,hj i,rfl⟩,rfl⟩,h.event i⟩
  exact ⟨good,ev,fun i => (ev i).activeAt good,h.left,h.right,h.leftExtra,h.rightExtra,
    h.witness,h.far,h.dormant⟩

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.RatesFor.recovering
