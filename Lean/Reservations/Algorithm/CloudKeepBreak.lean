import CloudKeepReserve
import CloudKeepDrawOpened
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A complete directional entry for every region -/
namespace Reservations.Paper.Basis.Sections
open ScanPrice
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid Grid.PriceFamily
open Bands Region.Schedule SmallCut MetricTSP Flex Flex.Measure
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

abbrev Entry := (Tender × Opened) × List Block

def issue (d : Desk) (b : Cluster) : Entry :=
  let H := history d.1 b
  let a := publish d b
  (((H,d.2.1),a), divide H a.1.2)

def dispatch (j : Journal) (D : Sides) : List Entry :=
  let g := recover j.1 j.2
  let b := Proposals.Site.uniqueRecords j.1.1.1 j.1.2.2
  let z := ((j.1.1,j.1.2.1),locations g)
  b.map (issue (z,b.map (lower z),D))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {cs xs : List ℚ}
    {K : Cells} {U : List Cluster} {Y : List Logged} {D : Sides}
    {C : ChildTrees d} {A : Grid.Blocks L}
local notation "𝔽₀" => PriceFamily L (L.quoted (paperChords L))

structure EntryFor (P : 𝔽₀) (A : P.Directions) (R : d.Region) (e : Entry) : Prop where
  size : e.1.1.1.1.1.1.1 = n+1
  info : ∃ σ, Info (L.quoted (paperChords L) R) e.1.1.1 e.1.1.2 σ
  cluster : ClusterFor R e.1.2.1.1
  description : Describes (P.search R) e.1.2.1.2
  packed : Pairs.Packed L R e.1.2.2
  division : Division (P.search R) (A R) e.2

def Entries (P : 𝔽₀) (A : P.Directions) (V : List Entry) : Prop :=
  ∃ (I : List d.Region) (f : d.Region → Entry),
    I.Nodup ∧ I.toFinset = univ ∧ V = I.map f ∧ ∀ R, EntryFor P A R (f R)

theorem dispatch_spec (hu : Clusters d U) (hc : edgeVec (n+1) cs = c)
    (hx' : edgeVec (n+1) xs = x)
    (hk : ∀ V, (∃ D ∈ K, members (n+1) D = V) ↔ V ∈ L.removals)
    (hsound : ∀ e ∈ Y, ∃ i, extract (n+1) e = L.step i)
    (hall : ∀ i, ∃ e ∈ Y, extract (n+1) e = L.step i)
    (full : ∀ R, (L.localPlan R).Full) (optimal : ∀ R, Optimal (L.localPlan R) (A R))
    (hd : ReadsTree C D) (sub : ∀ R, (A R).lift ⊆ C.tree R) :
    ∃ P : 𝔽₀, (∀ R, (P.bases R).Optimizes (A R)) ∧ (∀ R, (P.search R).Bound) ∧
      ∃ A : P.Directions, P.admissible A ∧ (∀ R, (A R).Saturated) ∧
        (∀ R, (A R).AllShares) ∧ (∀ R, (A R).Parallel) ∧ Entries P A (dispatch (((n+1,cs,xs),K,U),Y) D) := by
  let g := recover ((n+1,cs,xs),K,U) Y
  let z := (((n+1,cs,xs),K),locations g)
  have src : Sources L cs xs K g := ⟨recover_spec hu hc hx' hk hsound hall,hc,hx',hk⟩
  obtain ⟨I,f,nd,cover,eq,ok⟩ := Proposals.Site.uniqueRecords_spec hu
  have all : I.toFinset = univ := eq_univ_of_forall (fun R => List.mem_toFinset.mpr (cover R))
  let M := (I.map f).map (lower z)
  let output := issue (z,M,D) ∘ f
  have result (R : d.Region) :
      ∃ B : (L.localPlan R).BlockTrees, ∃ P : PriceRun (L.quoted (paperChords L) R) B,
        (∀ J ∈ (L.localPlan R).blocks.blocks, B.locked J = (A R).locked J) ∧
        P.Bound ∧ Describes P (output R).1.2.1.2 := by
    obtain ⟨σ,h⟩ := information src (ok R) (surcharge_ledger src f nd all ok R)
    exact emit_spec h hd (sub R) hx (full R) (optimal R).1
  choose B P lock bound label using result
  have tickets (R : d.Region) : Pairs.Packed L R (output R).1.2.2 := by
    have hb := ok R
    have w : R.children.card ≤ (f R).2.2.length := by
      rw [← hb.child]
      exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map ..))
    exact Pairs.prepare_spec w (src.status.records hb.child)
      ⟨src.metric,src.solution,hb.price⟩ (surcharge_ledger src f nd all ok R)
  have localData (R : d.Region) :
      ∃ A : RegionalDirections (B R) (P R).tree, A.funded (L.quoted (paperChords L) R).book ∧
      A.Saturated ∧ A.AllShares ∧ A.Parallel ∧ Division (P R) A (output R).2 := by
    have hb := ok R
    exact divide_spec hx (full R) ⟨src.metric,src.solution,hb.price⟩ (src.final hb)
      (src.status.records hb.child) (label R)
  choose D fund sat shares par div using localData
  refine ⟨⟨B,P⟩,fun R => (optimal R).2 (B R) (lock R),bound,D,fund,sat,shares,par,
    I,output,nd,all,?_,fun R => ⟨rfl,information src (ok R) (surcharge_ledger src f nd all ok R),
      ok R,label R,tickets R,div R⟩⟩
  rw [dispatch,eq,List.map_map]

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.dispatch_spec
