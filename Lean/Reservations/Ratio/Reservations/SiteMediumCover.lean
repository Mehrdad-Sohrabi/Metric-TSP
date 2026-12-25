import Reservations.SiteMediumTree

/-! # One covering tree for all medium assignments (§12)

The selected attachments are supported by supplementary portions in a
single family of children trees, for any prescribed final block trees.
The orientations in the index of ChildTrees may be reversed, since the
underlying label set of a paid adjacency is symmetric.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {p : Fin L.m → ℝ} {a : Fin L.m → Label (n+1) → ℝ}

theorem direction_same {A B : Adjacency D} {m : ℝ} {portion : Label (n+1) → ℝ}
    (hh : A.parent = B.parent) (hs : s(A.U,A.V) = s(B.U,B.V)) (h : ExactDirection A m portion) :
    ExactDirection B m portion := by
  have hl : A.labels = B.labels := by
    rw [Adjacency.labels,Adjacency.labels]
    rcases Sym2.eq_iff.mp hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,Bands.Region.swap_between]
  have hm : lowAll A = lowAll B := by rw [lowAll,lowAll,hl,hh]
  have hp (e) : allPortion A e = allPortion B e := by
    have hm' : lowAllMass A = lowAllMass B := by rw [lowAllMass,lowAllMass,hm]
    rw [allPortion,allPortion,allFactor,allFactor,hm',hm]
  refine ⟨h.1,fun e => ?_,fun e he => ?_,B.cheapest⟩
  · rw [← hp]
    exact h.2.1 e
  · rw [← hl,← hh]
    exact h.2.2.1 e he

/-- The medium part of the cover. Each used edge is a supplementary
adjacency with the exact prescribed portions, and the old block edges
are all retained. -/
structure MediumCover (L : D.Schedules hx) (p : Fin L.m → ℝ) (a : Fin L.m → Label (n+1) → ℝ)
    (B : ∀ R, (L.localPlan R).BlockTrees) (C : ChildTrees D) : Prop where
  feasible : MediumFeasible L p a
  blocks : ∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R
  attached : ∀ i, a i ≠ (fun _ => 0) →
    ∃ e : ↥(C.tree (L.site i)), let A := C.adj (L.site i) e
      ¬A.accept L ∧ ExactDirection A (p i) (a i) ∧
      ∃ V, (L.localPlan (L.site i)).canAssign (L.step i) (smallerEnd L i) V ∧
        s(A.U,A.V) = s(smallerEnd L i,V)

theorem MediumFeasible.cover (h : MediumFeasible L p a) (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ C, MediumCover L p a B C := by
  choose E hE using fun R => h.complete R (B R)
  let C : ChildTrees D := ⟨fun R => (E R).edges,fun R => (E R).full⟩
  refine ⟨C,h,fun R => (E R).keeps,fun i hi => ?_⟩
  obtain ⟨A,hA,hdir,e,he,heq⟩ := hE (L.site i) i rfl hi
  let edge : ↥(C.tree (L.site i)) := ⟨e,(mem_sdiff.mp he).1⟩
  let F := C.adj (L.site i) edge
  have eq : s(F.U,F.V) = s(A.U,A.V) := by
    refine Eq.trans ?_ heq
    exact congrArg (Sym2.map (L.site i).childAt) (C.ends_mk (L.site i) edge)
  have hu : smallerEnd L i ∈ F.endpoints := by
    change smallerEnd L i ∈ ({F.U,F.V} : Finset _)
    rw [← Sym2.toFinset_mk_eq,eq,Sym2.toFinset_mk_eq,hA.2.1]
    exact mem_insert_self _ _
  refine ⟨edge,?_,direction_same (B := F) hA.1 eq.symm hdir,A.V,hA.2.2,?_⟩
  · intro accepted
    exact disjoint_left.mp accepted hu
      (L.removed_of_step (L.in_plan i) (smallerEnd_spec L i).1)
  · rw [← hA.2.1]
    exact eq

theorem MediumDirections.cover (h : MediumDirections L p) (hc : IsMetric c)
    (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ a C, MediumCover L p a B C := by
  obtain ⟨a,ha⟩ := h.feasible hc
  exact ⟨a,ha.cover B⟩

/-- Locate the exact pool on an attachment of the full prescription.
Its common mass is zero, so the selected direction is supplementary. -/
theorem MediumCover.paid {B : ∀ R, (L.localPlan R).BlockTrees} {C : ChildTrees D}
    (h : MediumCover L p a B C) (hc : IsMetric c) {K : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K) {i : Fin L.m} (hi : 0 < p i) :
    ∃ j, Attach (T := K) C L j ∧
      ((C.fullPrescription K).links L hc ht).ledger.m j = 0 ∧
      (∀ e, a i e ≤ sitePortion (T := K) C j e) ∧
      p i ≤ ∑ e, sitePortion (T := K) C j e := by
  have hn : a i ≠ (fun _ => 0) := by
    intro hz
    have hp := h.feasible.amount i
    simp only [hz,sum_const_zero] at hp
    exact hi.ne hp
  obtain ⟨e,ha,hp,_⟩ := h.attached i hn
  let j := (Fintype.equivFin C.Edge) ⟨L.site i,e⟩
  have he : (Fintype.equivFin C.Edge).symm j = ⟨L.site i,e⟩ :=
    Equiv.symm_apply_apply _ _
  have atch : Attach (T := K) C L (Fin.castAdd _ j) := by
    refine ⟨j,rfl,?_⟩
    rw [he]
    exact ha
  have le (f) : a i f ≤ sitePortion (T := K) C (Fin.castAdd _ j) f := by
    rw [sitePortion_paid,he]
    exact (hp.2.1 f).2.1
  exact ⟨_,atch,ledger_attach C L hc ht _ atch,le,
    (h.feasible.amount i).symm.trans_le (sum_le_sum fun f _ => le f)⟩

end Reservations.Assembly
