import Reservations.SiteLowJoint
import Reservations.SiteMediumCover

/-!
# One covering tree for the assigned low and medium directions

The source of every prescribed contact is a removed member and the
target is a final child. Both low-site assignments can occur in the
same tree. At a medium site only the selected end needs a contact.
The extension retains every prescribed final block tree.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x}
  {r : Fin L.m → ℝ} {p : Fin L.m → Piece (n+1) → ℝ}

def contactPool (L : D.Schedules hx) (r : Fin L.m → ℝ) (p : Fin L.m → Piece (n+1) → ℝ)
    (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if (L.trial i).z < (k0:ℝ) then p i U else if U = smallerEnd L i then r i else 0

def PrescribedAt (L : D.Schedules hx) (i : Fin L.m) (U : Piece (n+1))
    (A : Adjacency D) : Prop :=
  A.parent = L.site i ∧ A.U = U ∧ (L.localPlan (L.site i)).canAssign (L.step i) U A.V

theorem prescribed_contact (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p)
    {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hpos : 0 < contactPool L r p i U) :
    ∃ (A : Adjacency D) (a : Label (n+1) → ℝ),
      PrescribedAt L i U A ∧ ExactDirection A (contactPool L r p i U) a := by
  rw [contactPool] at hpos ⊢
  by_cases hz : (L.trial i).z < (k0:ℝ)
  · rw [ite_eq_left hz] at hpos ⊢
    rcases ((hp i).2 hz).1 U hu with h|⟨V,hv,_,_,A,a,hA,hU,hV,hd⟩
    · exact (hpos.ne h.1.symm).elim
    have ha := ((L.localPlan (L.site i)).low_assigned hx (full _) (L.in_plan i) hz hv).2.1
    refine ⟨A,a,⟨hA,hU,?_⟩,hd⟩
    rw [hV]
    exact ha
  rw [ite_eq_right hz] at hpos ⊢
  by_cases he : U = smallerEnd L i
  · rw [ite_eq_left he] at hpos ⊢
    have hm : isMedium L i := by
      by_contra hn
      exact hpos.ne (hr.1 i hn).symm
    rcases hr.2 i hm with h|⟨A,a,hA,hU,hV,hd⟩
    · exact (hpos.ne h.1.symm).elim
    rw [he]
    exact ⟨A,a,⟨hA,hU,hV⟩,hd⟩
  rw [ite_eq_right he] at hpos
  exact (lt_irrefl _ hpos).elim

theorem low_medium_complete (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p)
    (R : D.Region) (B : (L.localPlan R).BlockTrees) :
    ∃ E : Completion B, ∀ i, L.site i = R → ∀ U ∈ (L.step i).ends, 0 < contactPool L r p i U →
      ∃ (A : Adjacency D) (a : Label (n+1) → ℝ),
        PrescribedAt L i U A ∧ ExactDirection A (contactPool L r p i U) a ∧
        ∃ e ∈ E.added, Sym2.map R.childAt e = s(A.U,A.V) := by
  let I := {j : Fin L.m × Piece (n+1) // L.site j.1 = R ∧ j.2 ∈ (L.step j.1).ends ∧
    0 < contactPool L r p j.1 j.2}
  have contacts (i : I) :
      ∃ A a, PrescribedAt L i.val.1 i.val.2 A ∧ ExactDirection A (contactPool L r p i.val.1 i.val.2) a :=
    prescribed_contact full hr hp i.property.2.1 i.property.2.2
  choose A a hA using contacts
  have src (i : I) : (A i).U ∈ (L.step i.val.1).ends := by
    rw [(hA i).1.2.1]
    exact i.property.2.1
  have target (i : I) : (A i).V ∈ (L.localPlan R).final := by
    rw [← i.property.1]
    exact (mem_filter.mp (hA i).1.2.2.1).1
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

theorem low_medium_cover (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx p) (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ C : ChildTrees D, (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
    ∀ i, ∀ U ∈ (L.step i).ends, 0 < contactPool L r p i U →
      ∃ (e : ↥(C.tree (L.site i))) (a : Label (n+1) → ℝ), let A := C.adj (L.site i) e
        ¬A.accept L ∧ ExactDirection A (contactPool L r p i U) a ∧
        ∃ V, (L.localPlan (L.site i)).canAssign (L.step i) U V ∧
          s(A.U,A.V) = s(U,V) := by
  choose E hE using fun R => low_medium_complete full hr hp R (B R)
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

end Reservations.Assembly
