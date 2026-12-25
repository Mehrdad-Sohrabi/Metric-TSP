import CloudKeepDraw
import CloudKeepOpenOrder
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Combining regional price searches with opening tickets -/
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid Grid.PriceFamily
open Bands Region.Schedule SmallCut MetricTSP Flex Flex.Measure
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

abbrev Opened := Report × List Pairs.Ticket

def publish (d : Desk) (b : Cluster) : Opened :=
  (produce d b, Pairs.prepare (((d.1.1.1,b.1),d.2.1), b.2.2.length,(history d.1 b).2))

def drawOpened (j : Journal) (D : Sides) : List Opened :=
  let g := recover j.1 j.2
  let b := Proposals.Site.uniqueRecords j.1.1.1 j.1.2.2
  let z := ((j.1.1,j.1.2.1),locations g)
  b.map (publish (z,b.map (lower z),D))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {cs xs : List ℚ}
    {K : Cells} {U : List Cluster} {Y : List Logged} {D : Sides}
    {C : ChildTrees d} {A : Grid.Blocks L}
local notation "𝔽₀" => PriceFamily L (L.quoted (paperChords L))

def ReportsOpened (P : 𝔽₀) (V : List Opened) : Prop :=
  ∃ (I : List d.Region) (f : d.Region → Opened), I.Nodup ∧ I.toFinset = univ ∧
    V = I.map f ∧ ∀ R, ClusterFor R (f R).1.1 ∧ Describes (P.search R) (f R).1.2 ∧
      Pairs.Packed L R (f R).2

theorem drawOpened_spec (hu : Clusters d U) (hc : edgeVec (n+1) cs = c)
    (hx' : edgeVec (n+1) xs = x)
    (hk : ∀ V, (∃ D ∈ K, members (n+1) D = V) ↔ V ∈ L.removals)
    (hsound : ∀ e ∈ Y, ∃ i, extract (n+1) e = L.step i)
    (hall : ∀ i, ∃ e ∈ Y, extract (n+1) e = L.step i)
    (full : ∀ R, (L.localPlan R).Full) (optimal : ∀ R, Optimal (L.localPlan R) (A R))
    (hd : ReadsTree C D) (sub : ∀ R, (A R).lift ⊆ C.tree R) :
    ∃ P : 𝔽₀, (∀ R, (P.bases R).Optimizes (A R)) ∧ (∀ R, (P.search R).Bound) ∧
      ReportsOpened P (drawOpened (((n+1,cs,xs),K,U),Y) D) := by
  let g := recover ((n+1,cs,xs),K,U) Y
  let z := (((n+1,cs,xs),K),locations g)
  have src : Sources L cs xs K g := ⟨recover_spec hu hc hx' hk hsound hall,hc,hx',hk⟩
  obtain ⟨I,f,nd,cover,eq,ok⟩ := Proposals.Site.uniqueRecords_spec hu
  have all : I.toFinset = univ := eq_univ_of_forall (fun R => List.mem_toFinset.mpr (cover R))
  let M := (I.map f).map (lower z)
  let output := publish (z,M,D) ∘ f
  have result (R : d.Region) :
      ∃ B : (L.localPlan R).BlockTrees, ∃ P : PriceRun (L.quoted (paperChords L) R) B,
        (∀ J ∈ (L.localPlan R).blocks.blocks, B.locked J = (A R).locked J) ∧
        P.Bound ∧ Describes P (output R).1.2 := by
    obtain ⟨σ,h⟩ := information src (ok R) (surcharge_ledger src f nd all ok R)
    exact emit_spec h hd (sub R) hx (full R) (optimal R).1
  choose B P lock bound label using result
  have tickets (R : d.Region) : Pairs.Packed L R (output R).2 := by
    have hb := ok R
    have w : R.children.card ≤ (f R).2.2.length := by
      rw [← hb.child]
      exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map ..))
    exact Pairs.prepare_spec w (src.status.records hb.child)
      ⟨src.metric,src.solution,hb.price⟩ (surcharge_ledger src f nd all ok R)
  refine ⟨⟨B,P⟩,fun R => (optimal R).2 (B R) (lock R),bound,I,output,nd,all,?_,
    fun R => ⟨ok R,label R,tickets R⟩⟩
  rw [drawOpened,eq,List.map_map]

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.drawOpened_spec
