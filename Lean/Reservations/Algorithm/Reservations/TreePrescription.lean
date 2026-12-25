import Reservations.RegionalCompletion
import Reservations.LabelLedger

/-!
# One list of common links for all regions

Each entry is either a genuine adjacency in the completed regional tree
or an explicitly supplied free label. Its parent and endpoints determine
the paid entry uniquely, even across different levels of the hierarchy.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx}

namespace Bands.Schedules
theorem final_iff_not_removed (L : d.Schedules hx) {R : d.Region} {U : Piece n}
    (hu : U ∈ R.children) : U ∈ (L.localPlan R).final ↔ U ∉ L.removals := by
  constructor
  · intro hf hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    have h : R = L.site i := Grid.child_unique hu (L.removal_parent i hi)
    subst R
    exact disjoint_left.mp (L.localPlan _).final_disjoint hf
      (mem_biUnion.mpr ⟨L.step i,L.in_plan i,hi⟩)
  intro hn
  rcases (L.localPlan R).cover U hu with h|⟨s,hs,he⟩
  · exact h
  obtain ⟨i,hi⟩ := L.enum.surjective ⟨R,s,hs⟩
  have eq : L.step i = s := congrArg (fun a : L.Site => a.2.val) hi
  exact (hn (mem_biUnion.mpr ⟨i,mem_univ i,by rw [eq]; exact he⟩)).elim
end Bands.Schedules

namespace Grid.Adjacency
variable {R : d.Region} {e : Label R.children.card}

def onEdge (R : d.Region) (e : Label R.children.card) (he : e ∈ R.fullEdges) : Adjacency d :=
  ⟨R,R.childAt e.out.1,R.childAt e.out.2,R.childAt_mem _,R.childAt_mem _,
    R.mem_fullEdges.mp (by rw [Sym2.mk_fst_out_snd_out]; exact he)⟩

theorem onEdge_pair (he : e ∈ R.fullEdges) :
    s((onEdge R e he).U,(onEdge R e he).V) = Sym2.map R.childAt e :=
  congrArg (Sym2.map R.childAt) (Sym2.mk_fst_out_snd_out e)

theorem pair_of_endpoints {a b : Adjacency d} (h : a.endpoints = b.endpoints) :
    s(a.U,a.V) = s(b.U,b.V) := by
  symm
  apply (Sym2.mem_and_mem_iff a.adjacent.ne).mp
  rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,Sym2.toFinset_mk_eq]
  change a.U ∈ b.endpoints ∧ a.V ∈ b.endpoints
  rw [← h]
  simp [endpoints]

theorem parent_of_endpoints {a b : Adjacency d} (h : a.endpoints = b.endpoints) :
    a.parent = b.parent := by
  have hu : a.U ∈ b.endpoints := h ▸ (show a.U ∈ a.endpoints from mem_insert_self _ _)
  apply child_unique a.left
  rcases mem_insert.mp hu with eq|eq
  · rw [eq]; exact b.left
  rw [mem_singleton.mp eq]; exact b.right

theorem onEdge_inj {f : Label R.children.card} {he : e ∈ R.fullEdges}
    {hf : f ∈ R.fullEdges}
    (h : (onEdge R e he).endpoints = (onEdge R f hf).endpoints) : e = f :=
  Sym2.map.injective R.childAt_inj
    ((onEdge_pair he).symm.trans ((pair_of_endpoints h).trans (onEdge_pair hf)))

theorem onEdge_accept (L : d.Schedules hx) (he : e ∈ R.fullEdges) :
    (onEdge R e he).accept L ↔ ∀ i ∈ e, R.childAt i ∈ (L.localPlan R).final := by
  have heq : (onEdge R e he).endpoints = (Sym2.map R.childAt e).toFinset := by
    rw [← onEdge_pair he,Sym2.toFinset_mk_eq]
    rfl
  rw [accept,heq,disjoint_left]
  constructor
  · intro h i hi
    exact (L.final_iff_not_removed (R.childAt_mem i)).mpr
      (h (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨i,hi,rfl⟩)))
  intro h U hu
  obtain ⟨i,hi,rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hu)
  exact (L.final_iff_not_removed (R.childAt_mem i)).mp (h i hi)

theorem onEdge_mass (he : e ∈ R.fullEdges) :
    (∑ a ∈ (onEdge R e he).labels, x a) = Incidence.mass x R.childAt e := by
  rw [labels,sum_betweenEdges x (onEdge R e he).sep]
  have hm := congrArg (Incidence.mass x R.childAt) (Sym2.mk_fst_out_snd_out e)
  exact hm

end Grid.Adjacency

namespace Grid
/-- The family retains the block choices as data so later reservations
and covering comparisons can use exactly the same heavy basis. -/
structure TreeFamily (L : d.Schedules hx) where
  block : ∀ R : d.Region, (L.localPlan R).BlockTrees
  chosen : ∀ R : d.Region, Bands.Region.Schedule.Completion (block R)

namespace TreeFamily
variable (A : TreeFamily L)

def ofBlocks (B : ∀ R : d.Region, (L.localPlan R).BlockTrees) : TreeFamily L :=
  ⟨B,fun R => Classical.choice (B R).complete⟩

def defaultTrees (L : d.Schedules hx) : TreeFamily L :=
  ofBlocks fun R => Classical.choice (L.localPlan R).block_trees

abbrev Slot := Σ R : d.Region, ↥(A.chosen R).edges

def adj (i : A.Slot) : Adjacency d :=
  Adjacency.onEdge i.1 i.2.val ((A.chosen i.1).full.sub i.2.property)

theorem adj_unique {i j : A.Slot} (h : (A.adj i).endpoints = (A.adj j).endpoints) : i = j := by
  obtain ⟨R,e⟩ := i
  obtain ⟨S,f⟩ := j
  have eq : R = S := Adjacency.parent_of_endpoints h
  subst S
  exact congrArg (Sigma.mk R) (Subtype.ext (Adjacency.onEdge_inj h))

/-- Mid links are the ordinary–ordinary prescriptions in the chosen heavy forests. -/
def middle (i : A.Slot) : Prop :=
  i.2.val ∈ (L.localPlan i.1).liftEdges (A.block i.1).fixed ∧
    ∀ v ∈ i.2.val, i.1.childAt v ∈ (L.localPlan i.1).ordinary

variable (Z : Labels n) (hZ : ∀ e ∈ Z, c e = 0)

abbrev Entry := A.Slot ⊕ ↥Z
def decode := (Fintype.equivFin (A.Entry Z)).symm

def entry : A.Entry Z → Link d
  | .inl i => .paid (A.adj i)
  | .inr e => .free e.val (hZ _ e.property)

def isMiddle : A.Entry Z → Prop
  | .inl i => A.middle i
  | .inr _ => False

theorem unique_paid {i j : A.Entry Z} {a b : Adjacency d}
    (hi : A.entry Z hZ i = .paid a) (hj : A.entry Z hZ j = .paid b)
    (h : a.endpoints = b.endpoints) : i = j := by
  cases i with
  | inr => cases hi
  | inl i =>
    cases j with
    | inr => cases hj
    | inl j =>
      cases hi
      cases hj
      exact congrArg Sum.inl (A.adj_unique h)

theorem by_entries {M : Type*} [AddCommMonoid M] (f : A.Entry Z → M) :
    (∑ i, f (A.decode Z i)) =
      (∑ R : d.Region, ∑ e : (A.chosen R).edges, f (.inl ⟨R,e⟩)) +
      ∑ e : Z, f (.inr e) := by
  rw [Equiv.sum_comp (A.decode Z) f,Fintype.sum_sum_type,Fintype.sum_sigma]

theorem count_parent (R : d.Region) :
    (univ.filter fun i => (A.entry Z hZ (A.decode Z i)).parent = some R).card + 1 =
      R.children.card := by
  have h : (∑ i, if (A.entry Z hZ (A.decode Z i)).parent = some R then (1:ℕ) else 0) =
      (A.chosen R).edges.card := by
    rw [A.by_entries Z (fun a => if (A.entry Z hZ a).parent = some R then (1:ℕ) else 0)]
    simp [entry,Link.parent,adj,Adjacency.onEdge]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  rw [h,(A.chosen R).size]

def prescribe : Prescription d where
  count := Fintype.card (A.Entry Z)
  link i := A.entry Z hZ (A.decode Z i)
  mid := univ.filter fun i => A.isMiddle Z (A.decode Z i)
  distinct _ _ _ _ hi hj h := (A.decode Z).injective (A.unique_paid Z hZ hi hj h)
  size := A.count_parent Z hZ

theorem sum_links {M : Type*} [AddCommMonoid M] (f : Link d → M) :
    (∑ i, f ((A.prescribe Z hZ).link i)) =
      (∑ R : d.Region, ∑ e : (A.chosen R).edges, f (.paid (A.adj ⟨R,e⟩))) +
      ∑ e : Z, f (.free e.val (hZ _ e.property)) :=
  A.by_entries Z fun i => f (A.entry Z hZ i)

end TreeFamily
end Grid
end Reservations
