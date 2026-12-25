import CloudKeepEdges
import CloudFlexRoute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The original orientation list already determines each child tree -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {U : List Route}

private theorem actual_edge (C : ChildTrees d) (R : d.Region)
    (i j : Fin R.children.card) (e : C.Edge) (b : Bool)
    (u : sideOf (C.adj e.1 e.2) b = R.kid i)
    (v : sideOf (C.adj e.1 e.2) (!b) = R.kid j) :
    s(i,j) ∈ C.tree R ∧ i ≠ j := by
  obtain ⟨P,e⟩ := e
  have hm : sideOf (C.adj P e) b ∈ P.children := by
    cases b
    · exact (C.adj P e).left
    exact (C.adj P e).right
  rw [u] at hm
  have eq := child_unique hm (R.kid_mem i)
  subst P
  have edge : s(i,j) ∈ C.tree R := by
    cases b
    · have h₁ : (C.ends R e).1 = i := R.kid_inj u
      have h₂ : (C.ends R e).2 = j := R.kid_inj v
      rw [←h₁,←h₂,C.ends_mk]
      exact e.property
    have h₁ : (C.ends R e).2 = i := R.kid_inj u
    have h₂ : (C.ends R e).1 = j := R.kid_inj v
    rw [←h₁,←h₂,Sym2.eq_swap,C.ends_mk]
    exact e.property
  exact ⟨edge,fun eq => (R.mem_full.mp ((C.forest R).sub edge)).ne (congrArg R.kid eq)⟩

theorem Routed.sides (h : Routed hn C por r U) : RepresentsSides C (U.map Prod.fst) := by
  obtain ⟨I,f,-,all,rfl,hf⟩ := h
  intro R i j
  constructor
  · rintro ⟨q,hq,u,v⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    exact actual_edge C R i j ((Fintype.equivFin C.Edge).symm a.1) a.2
      ((hf a).start.symm.trans u) ((hf a).opposite.symm.trans v)
  rintro ⟨he,-⟩
  let e : ↥(C.tree R) := ⟨s(i,j),he⟩
  let k := (Fintype.equivFin C.Edge) ⟨R,e⟩
  have pk : paidAdj C k = C.adj R e := by
    exact congrArg (fun a : C.Edge => C.adj a.1 a.2)
      ((Fintype.equivFin C.Edge).symm_apply_apply ⟨R,e⟩)
  have choose (b : Bool) (u : sideOf (C.adj R e) b = R.kid i)
      (v : sideOf (C.adj R e) (!b) = R.kid j) :
      ∃ q ∈ (I.map f).map Prod.fst,
        members n q.1 = R.kid i ∧ members n q.2 = R.kid j := by
    have mem : (k,b) ∈ I := by
      rw [←List.mem_toFinset,all]
      exact mem_univ _
    refine ⟨_,List.mem_map_of_mem (List.mem_map_of_mem mem),?_,?_⟩
    · exact (hf (k,b)).start.trans ((congrArg (fun A => sideOf A b) pk).trans u)
    exact (hf (k,b)).opposite.trans ((congrArg (fun A => sideOf A (!b)) pk).trans v)
  have eq : s((C.ends R e).1,(C.ends R e).2) = s(i,j) := C.ends_mk R e
  rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨v,u⟩
  · exact choose false (congrArg R.kid u) (congrArg R.kid v)
  exact choose true (congrArg R.kid u) (congrArg R.kid v)

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.Routed.sides
