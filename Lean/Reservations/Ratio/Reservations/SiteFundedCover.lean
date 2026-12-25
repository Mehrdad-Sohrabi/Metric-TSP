import Reservations.SiteAllCover
import Reservations.SiteHighNet
import Reservations.PathCoveringComparison

/-!
# Covering all chosen pools in the presence of prescribed block trees

The lower large-member claim can be used simultaneously with the small-member
one, since the two sources differ. Each prescribed pool is realized by a
nonaccepted edge of the same covering tree. This also works for the optimized
block trees required by the path comparison.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x}
  {r : Fin L.m → ℝ} {p : Fin L.m → Piece (n+1) → ℝ} {t l : Fin L.m → ℝ}

def withLargePool (L : D.Schedules hx) (r : Fin L.m → ℝ) (p : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if highSingle L i ∧ U = largerEnd L i then l i else allContactPool L r p t i U

def withLargeTarget (L : D.Schedules hx) (i : Fin L.m) (U V : Piece (n+1)) : Prop :=
  if highSingle L i ∧ U = largerEnd L i then V ∈ (L.localPlan (L.site i)).highPositive (L.step i) ∧
    0 < (L.localPlan (L.site i)).largeRise (L.step i) U V
  else assignmentTarget L i U V

theorem withLarge_final {i : Fin L.m} {U V : Piece (n+1)}
    (h : withLargeTarget L i U V) : V ∈ (L.localPlan (L.site i)).final := by
  rw [withLargeTarget] at h
  split at h
  · exact (mem_filter.mp (mem_filter.mp h.1).1).1
  · exact assignment_final h

def ChosenAt (L : D.Schedules hx) (i : Fin L.m) (U : Piece (n+1))
    (A : Adjacency D) : Prop :=
  A.parent = L.site i ∧ A.U = U ∧ withLargeTarget L i U A.V

theorem prescribed_funded (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p) (ht : HighDirections L t)
    (hl : LargeDirections L rx l)
    {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hpos : 0 < withLargePool L r p t l i U) :
    ∃ (A : Adjacency D) (a : Label (n+1) → ℝ),
      ChosenAt L i U A ∧ ExactDirection A (withLargePool L r p t l i U) a := by
  rw [withLargePool] at hpos ⊢
  by_cases hh : highSingle L i ∧ U = largerEnd L i
  · rw [ite_eq_left hh] at hpos ⊢
    have hneed : usesLarge L rx i := by
      by_contra hn
      exact hpos.ne ((hl i).2 hn).symm
    rcases ((hl i).1 hneed).1 with h|⟨v,hv,hrise,_,_,A,a,hA,hU,hV,hd⟩
    · exact (hpos.ne h.1.symm).elim
    refine ⟨A,a,⟨hA,hU.trans hh.2.symm,?_⟩,hd⟩
    rw [withLargeTarget,ite_eq_left hh,hV,hh.2]
    exact ⟨hv,hrise⟩
  rw [ite_eq_right hh] at hpos ⊢
  obtain ⟨A,a,hA,hd⟩ := prescribed_all full hr hp ht hu hpos
  refine ⟨A,a,⟨hA.1,hA.2.1,?_⟩,hd⟩
  rw [withLargeTarget,ite_eq_right hh]
  exact hA.2.2

theorem funded_completion (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (R : D.Region) (B : (L.localPlan R).BlockTrees) :
    ∃ E : Completion B, ∀ i, L.site i = R → ∀ U ∈ (L.step i).ends, 0 < withLargePool L r p t l i U →
      ∃ (A : Adjacency D) (a : Label (n+1) → ℝ),
        ChosenAt L i U A ∧ ExactDirection A (withLargePool L r p t l i U) a ∧
        ∃ e ∈ E.added, Sym2.map R.childAt e = s(A.U,A.V) := by
  let I := {j : Fin L.m × Piece (n+1) // L.site j.1 = R ∧ j.2 ∈ (L.step j.1).ends ∧
    0 < withLargePool L r p t l j.1 j.2}
  have contacts (i : I) :
      ∃ A a, ChosenAt L i.val.1 i.val.2 A ∧ ExactDirection A (withLargePool L r p t l i.val.1 i.val.2) a :=
    prescribed_funded full hr hp ht hl i.property.2.1 i.property.2.2
  choose A a hA using contacts
  have src (i : I) : (A i).U ∈ (L.step i.val.1).ends := by
    rw [(hA i).1.2.1]
    exact i.property.2.1
  have target (i : I) : (A i).V ∈ (L.localPlan R).final := by
    rw [← i.property.1]
    exact withLarge_final (hA i).1.2.2
  have coord (i : I) : ∃ u v, R.childAt u = (A i).U ∧ R.childAt v = (A i).V := by
    have hu := L.removal_parent i.val.1 (src i)
    rw [i.property.1] at hu
    obtain ⟨u,hu⟩ := R.childAt_onto hu
    obtain ⟨v,hv⟩ := R.childAt_onto ((L.localPlan R).final_sub (target i))
    exact ⟨u,v,hu,hv⟩
  choose u v huv using coord
  have fresh (i : I) : R.childAt (u i) ∉ (L.localPlan R).final := by
    rw [(huv i).1]
    have hs := L.in_plan i.val.1
    rw [i.property.1] at hs
    exact (L.localPlan R).end_not_final hs (src i)
  have dest (i : I) : R.childAt (v i) ∈ (L.localPlan R).final := by
    rw [(huv i).2]
    exact target i
  have inj : Function.Injective u := by
    intro i j he
    have heq : (A i).U = (A j).U := (huv i).1.symm.trans
      ((congrArg R.childAt he).trans (huv j).1)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact L.no_repeat (src i) (heq.symm ▸ src j)
    · exact (hA i).1.2.1.symm.trans (heq.trans (hA j).1.2.1)
  have edge (i : I) : s(u i,v i) ∈ R.fullEdges := by
    rw [R.mem_fullEdges,(huv i).1,(huv i).2]
    have he := (hA i).1.1.trans i.property.1
    rw [← he]
    exact (A i).adjacent
  obtain ⟨E,hE⟩ := (L.localPlan R).keep_contacts B u v fresh dest inj edge
  refine ⟨E,fun i hi U hu ha => ?_⟩
  let j : I := ⟨(i,U),hi,hu,ha⟩
  refine ⟨A j,a j,(hA j).1,(hA j).2,_,hE j,?_⟩
  rw [Sym2.map_mk,(huv j).1,(huv j).2]

theorem funded_cover (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p) (ht : HighDirections L t) (hl : LargeDirections L rx l) (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ C : ChildTrees D, (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
    ∀ i, ∀ U ∈ (L.step i).ends, 0 < withLargePool L r p t l i U →
      ∃ (e : ↥(C.tree (L.site i))) (a : Label (n+1) → ℝ), let A := C.adj (L.site i) e
        ¬A.accept L ∧ ExactDirection A (withLargePool L r p t l i U) a ∧
        ∃ V, withLargeTarget L i U V ∧
          s(A.U,A.V) = s(U,V) := by
  choose E hE using fun R => funded_completion full hr hp ht hl R (B R)
  let C : ChildTrees D := ⟨fun R => (E R).edges,fun R => (E R).full⟩
  refine ⟨C,fun R => (E R).keeps,fun i U hu hi => ?_⟩
  obtain ⟨A,a,hA,hdir,e,he,heq⟩ := hE (L.site i) i rfl U hu hi
  let edge : ↥(C.tree (L.site i)) := ⟨e,(mem_sdiff.mp he).1⟩
  let F := C.adj (L.site i) edge
  have eq : s(F.U,F.V) = s(A.U,A.V) := by
    refine Eq.trans ?_ heq
    exact congrArg (Sym2.map (L.site i).childAt) (C.ends_mk (L.site i) edge)
  have hmem : U ∈ F.endpoints := by
    change U ∈ ({F.U,F.V} : Finset _)
    rw [← Sym2.toFinset_mk_eq,eq,Sym2.toFinset_mk_eq,hA.2.1]
    exact mem_insert_self _ _
  refine ⟨edge,a,?_,direction_same (B := F) hA.1 eq.symm hdir,A.V,hA.2.2,?_⟩
  · intro accepted
    exact disjoint_left.mp accepted hmem (L.removed_of_step (L.in_plan i) hu)
  · rw [← hA.2.1]
    exact eq

def SupportsPools (L : D.Schedules hx) (r : Fin L.m → ℝ) (p : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (C : ChildTrees D) : Prop :=
  ∀ i, ∀ U ∈ (L.step i).ends, 0 < withLargePool L r p t l i U →
    ∃ (e : ↥(C.tree (L.site i))) (a : Label (n+1) → ℝ), let A := C.adj (L.site i) e
      ¬A.accept L ∧ ExactDirection A (withLargePool L r p t l i U) a ∧
      ∃ V, withLargeTarget L i U V ∧ s(A.U,A.V) = s(U,V)

def CoverReady (L : D.Schedules hx) (r : Fin L.m → ℝ) (p : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) : Prop :=
  ∀ F : Grid.Blocks L, ∃ C : ChildTrees D,
    (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ SupportsPools L r p t l C

theorem cover_ready (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p) (ht : HighDirections L t)
    (hl : LargeDirections L rx l) : CoverReady L r p t l := by
  intro F
  exact funded_cover full hr hp ht hl F.optimized

end Reservations.Assembly
