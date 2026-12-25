import CloudKeepSides
import CloudKeepCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Building every wall record from the two global direction tables -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite HeadSite.Access
set_option maxHeartbeats 900000
set_option maxRecDepth 6500

abbrev Cluster := ℚ × Cell × Cells
abbrev Record := Cell × Tree × List Signal × ℚ
abbrev Sources := ((ℕ × ℕ) × Marks) × Volumes × List Route

def entry (p : Sources) (b : Cluster) : Record :=
  let n := p.1.1.1
  let r := p.1.1.2
  let U := p.2.2
  (b.2.1,edgeTable n b.2.2 (U.map Prod.fst),signals n r b.2.1 U,
    gateAmount n r p.1.2 b.2.1 p.2.1)

def entries (p : Sources) (B : List Cluster) : List Record := B.map (entry p)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {C : ChildTrees d} {M : d.Schedules hx}
    {r : Fin n} {en : Piece n → Prop} {m : Piece n → ℝ}
    {P : Marks} {V : Volumes} {U : List Route} {T : Finset (Label n)}
    {hn : 0 < n}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {b : Cluster} {R : d.Region}

structure ClusterFor (R : d.Region) (b : Cluster) : Prop where
  price : (b.1:ℝ) = R.price
  parent : members n b.2.1 = R.P
  child : (b.2.2.map (members n)).toFinset = R.children

structure Clusters (d : Bands c x) (B : List Cluster) : Prop where
  sound : ∀ b ∈ B, ∃ R : d.Region, ClusterFor R b
  complete : ∀ R : d.Region, ∃ b ∈ B, ClusterFor R b

structure RecordFor (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (r : Fin n) (a : Piece n → ℝ) (R : d.Region) (e : Record) : Prop where
  parent : members n e.1 = R.P
  tree : ∃ σ, Numbered C R e.2.1 σ
  signals : Static hn C por r R.P e.2.2.1
  incoming : (e.2.2.2:ℝ) = a R.P

structure Records (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (r : Fin n) (a : Piece n → ℝ) (A : List Record) : Prop where
  sound : ∀ e ∈ A, ∃ R, RecordFor hn C por r a R e
  complete : ∀ R, ∃ e ∈ A, RecordFor hn C por r a R e

theorem entry_spec (hu : Routed hn C por r U) (hm : Marked M en m P)
    (hv : ListsVolumes C V) (hb : ClusterFor R b) :
    RecordFor hn C por r (offered C M r en m) R (entry (((n,r.val),P),V,U) b) := by
  have hs := signals_static hn C por r hu (D:=b.2.1) (hb.parent.symm ▸ R.upper.nonempty)
  have hi := gateAmount_eq hm hv r b.2.1
  rw [hb.parent] at hs hi
  exact ⟨hb.parent,edgeTable_spec hb.child hu.sides,hs,hi⟩

theorem entries_spec {B : List Cluster} (hu : Routed hn C por r U) (hm : Marked M en m P)
    (hv : ListsVolumes C V) (hb : Clusters d B) :
    Records hn C por r (offered C M r en m) (entries (((n,r.val),P),V,U) B) := by
  constructor
  · intro e he
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp he
    obtain ⟨R,hr⟩ := hb.sound b hb'
    exact ⟨R,entry_spec hu hm hv hr⟩
  intro R
  obtain ⟨b,hb',hr⟩ := hb.complete R
  exact ⟨_,List.mem_map.mpr ⟨b,hb',rfl⟩,entry_spec hu hm hv hr⟩

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.entries_spec
