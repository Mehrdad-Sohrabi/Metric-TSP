import Reservations.SiteMediumPhysical
import Reservations.PairCompletion
import Reservations.TreePrescription

/-! # Keeping all medium directions in a regional spanning tree (§§10,12)

Start with arbitrary prescribed trees of the final blocks. A chosen
medium contact joins a distinct removed child to a final child. This
makes every prescribed attachment a leaf edge of the enlarged forest,
so all the contacts can be kept when extending that forest.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {I : Type} [Fintype I]

theorem keep_contacts (B : q.BlockTrees) (a b : I → Fin R.children.card)
    (fresh : ∀ i, R.childAt (a i) ∉ q.final) (dest : ∀ i, R.childAt (b i) ∈ q.final)
    (unique : Function.Injective a) (edge : ∀ i, s(a i,b i) ∈ R.fullEdges) :
    ∃ E : Completion B, ∀ i, s(a i,b i) ∈ E.added := by
  have unused (i) {e} (he : e ∈ q.liftEdges B.all) : a i ∉ e := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp he
    intro hm
    obtain ⟨j,_,hj⟩ := Sym2.mem_map.mp hm
    apply fresh i
    rw [← hj,q.reinsert_eq]
    exact q.U_mem j
  let link (i : I) := s(a i,b i)
  have owns {i j : I} (h : a i ∈ link j) : i = j := by
    rcases Sym2.mem_iff.mp h with h|h
    · exact unique h
    exact (fresh i (h.symm ▸ dest j)).elim
  have good (S : Finset I) : (edgeGraph (q.liftEdges B.all ∪ S.image link)).IsAcyclic := by
    induction S using Finset.induction_on with
    | empty =>
      rw [image_empty,union_empty]
      exact q.lift_acyclic B.forest.acyclic
    | @insert i S hn ih =>
      have ne : a i ≠ b i := (R.fullEdges_adj.mpr (R.mem_fullEdges.mp (edge i))).ne
      have hh : ¬(edgeGraph (q.liftEdges B.all ∪ S.image link)).Reachable (a i) (b i) := by
        rintro ⟨p⟩
        obtain ⟨k,hk,_⟩ := p.exists_eq_cons_of_ne ne
        rcases mem_union.mp (edgeGraph_adj.mp hk).1 with h|h
        · exact unused i h (Sym2.mem_mk_left ..)
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        have heq := owns (show a i ∈ link j by rw [he]; exact Sym2.mem_mk_left ..)
        exact hn (heq.symm ▸ hj)
      refine IsAcyclic.anti ?_ (ih.sup_edge_of_not_reachable hh)
      rw [image_insert,union_insert]
      intro u v h
      obtain ⟨he,hne⟩ := edgeGraph_adj.mp h
      rw [sup_adj,edge_adj]
      rcases mem_insert.mp he with he|he
      · exact Or.inr ⟨Sym2.eq_iff.mp he,hne⟩
      exact Or.inl (edgeGraph_adj.mpr ⟨he,hne⟩)
  have sub : q.liftEdges B.all ∪ univ.image link ⊆ R.fullEdges :=
    union_subset (q.lift_sub B.sub) (image_subset_iff.mpr fun i _ => edge i)
  obtain ⟨A,hA,hs⟩ := Paths.Graphic.extend R.fullEdges_sub sub (good univ)
  refine ⟨⟨A,hA,subset_union_left.trans hs⟩,fun i => mem_sdiff.mpr ⟨hs ?_,?_⟩⟩
  · exact mem_union_right _ (mem_image_of_mem link (mem_univ i))
  · exact fun he => unused i he (Sym2.mem_mk_left ..)

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {p : Fin L.m → ℝ} {a : Fin L.m → Label (n+1) → ℝ}

/-- The chosen supplementary portions at all medium sites of a region
can be carried by added edges in a single completion. -/
theorem MediumFeasible.complete (h : MediumFeasible L p a) (R : D.Region)
    (B : (L.localPlan R).BlockTrees) :
    ∃ E : Completion B, ∀ i, L.site i = R → a i ≠ (fun _ => 0) →
      ∃ A : Adjacency D, UsesMediumLink L i A ∧ ExactDirection A (p i) (a i) ∧
        ∃ e ∈ E.added, Sym2.map R.childAt e = s(A.U,A.V) := by
  let I := {i : Fin L.m // L.site i = R ∧ a i ≠ (fun _ => 0)}
  have contacts (i : I) :
      ∃ A, UsesMediumLink L i.val A ∧ ExactDirection A (p i.val) (a i.val) :=
    ((h.supported i.val).resolve_left i.property.2).2
  choose A hA using contacts
  have src (i : I) : (A i).U ∈ (L.step i.val).ends := by
    rw [(hA i).1.2.1]
    exact (smallerEnd_spec L i.val).1
  have target (i : I) : (A i).V ∈ (L.localPlan R).final := by
    rw [← i.property.1]
    exact (mem_filter.mp (hA i).1.2.2.1).1
  have coord (i : I) : ∃ u v, R.childAt u = (A i).U ∧ R.childAt v = (A i).V := by
    have hu := L.removal_parent i.val (src i)
    rw [i.property.1] at hu
    obtain ⟨u,hu⟩ := R.childAt_onto hu
    obtain ⟨v,hv⟩ := R.childAt_onto ((L.localPlan R).final_sub (target i))
    exact ⟨u,v,hu,hv⟩
  choose u v huv using coord
  have fresh (i : I) : R.childAt (u i) ∉ (L.localPlan R).final := by
    rw [(huv i).1]
    have hs := L.in_plan i.val
    rw [i.property.1] at hs
    exact (L.localPlan R).end_not_final hs (src i)
  have dest (i : I) : R.childAt (v i) ∈ (L.localPlan R).final := by
    rw [(huv i).2]
    exact target i
  have inj : Function.Injective u := by
    intro i j he
    apply Subtype.ext
    have heq : (A i).U = (A j).U := (huv i).1.symm.trans
      ((congrArg R.childAt he).trans (huv j).1)
    exact L.no_repeat (src i) (heq.symm ▸ src j)
  have edge (i : I) : s(u i,v i) ∈ R.fullEdges := by
    rw [R.mem_fullEdges,(huv i).1,(huv i).2]
    have he := (hA i).1.1.trans i.property.1
    rw [← he]
    exact (A i).adjacent
  obtain ⟨E,hE⟩ := (L.localPlan R).keep_contacts B u v fresh dest inj edge
  refine ⟨E,fun i hi ha => ?_⟩
  let j : I := ⟨i,hi,ha⟩
  refine ⟨A j,(hA j).1,(hA j).2,_,hE j,?_⟩
  rw [Sym2.map_mk,(huv j).1,(huv j).2]

end Reservations.Assembly
