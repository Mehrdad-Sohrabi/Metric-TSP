import CloudKeepSearchRow
import CloudKeepIdentify
import Reservations.ChildEmbedding
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recover the active locked links from the actual paid tree -/
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price
open Purchase Purchase.Offer Bands Region.Schedule Grid Cover Twins SmallCut Flex SimpleGraph
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

def both (D : Sides) := D ++ D.map Prod.swap

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {A : q.BlockTrees}
    {C : ChildTrees d} {D : Sides}

theorem both_mem (U V : Piece n) :
    (∃ a ∈ both D, members n a.1 = U ∧ members n a.2 = V) ↔
    ∃ a ∈ D, (members n a.1 = U ∧ members n a.2 = V) ∨
      (members n a.1 = V ∧ members n a.2 = U) := by
  constructor
  · rintro ⟨a,ha,u,v⟩
    rcases List.mem_append.mp ha with ha|ha
    · exact ⟨_,ha,.inl ⟨u,v⟩⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,hb,.inr ⟨v,u⟩⟩
  rintro ⟨a,ha,⟨u,v⟩|⟨v,u⟩⟩
  · exact ⟨_,List.mem_append.mpr (.inl ha),u,v⟩
  exact ⟨a.swap,List.mem_append.mpr (.inr (List.mem_map_of_mem ha)),u,v⟩

theorem seen (C : ChildTrees d) (R : d.Region)
    (i j : Fin R.children.card) (e : C.Edge)
    (h : ((C.adj e.1 e.2).U = R.kid i ∧ (C.adj e.1 e.2).V = R.kid j) ∨
      ((C.adj e.1 e.2).U = R.kid j ∧ (C.adj e.1 e.2).V = R.kid i)) :
    s(i,j) ∈ C.tree R ∧ i ≠ j := by
  obtain ⟨P,e⟩ := e
  have hm : R.kid i ∈ P.children := by
    rcases h with ⟨u,_⟩|⟨_,u⟩
    · exact u ▸ (C.adj P e).left
    exact u ▸ (C.adj P e).right
  have eq := child_unique hm (R.kid_mem i)
  subst P
  have edge : s(i,j) ∈ C.tree R := by
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · have h₁ : (C.ends R e).1 = i := R.kid_inj u
      have h₂ : (C.ends R e).2 = j := R.kid_inj v
      rw [← h₁,← h₂,C.ends_mk]
      exact e.property
    have h₁ : (C.ends R e).1 = j := R.kid_inj u
    have h₂ : (C.ends R e).2 = i := R.kid_inj v
    rw [← h₁,← h₂,Sym2.eq_swap,C.ends_mk]
    exact e.property
  exact ⟨edge,fun eq => (R.mem_full.mp ((C.forest R).sub edge)).ne (congrArg R.kid eq)⟩

theorem all_sides (hd : ReadsTree C D) : RepresentsSides C (both D) := by
  obtain ⟨I,f,-,all,rfl,hf⟩ := hd
  intro R i j
  rw [both_mem]
  constructor
  · rintro ⟨a,ha,hit⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    apply seen C R i j ((Fintype.equivFin C.Edge).symm k)
    change ((paidAdj C k).U = R.kid i ∧ (paidAdj C k).V = R.kid j) ∨
      ((paidAdj C k).U = R.kid j ∧ (paidAdj C k).V = R.kid i)
    rcases hf k with ⟨u,v⟩|⟨u,v⟩ <;> rcases hit with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨u.symm.trans a,v.symm.trans b⟩
    · exact .inr ⟨u.symm.trans a,v.symm.trans b⟩
    · exact .inr ⟨v.symm.trans b,u.symm.trans a⟩
    exact .inl ⟨v.symm.trans b,u.symm.trans a⟩
  rintro ⟨he,-⟩
  let e : ↥(C.tree R) := ⟨s(i,j),he⟩
  let k := (Fintype.equivFin C.Edge) ⟨R,e⟩
  have pk : paidAdj C k = C.adj R e :=
    congrArg (fun a : C.Edge => C.adj a.1 a.2)
      ((Fintype.equivFin C.Edge).symm_apply_apply ⟨R,e⟩)
  have mem : k ∈ I := List.mem_toFinset.mp (all.symm ▸ mem_univ k)
  refine ⟨_,List.mem_map_of_mem mem,?_⟩
  have eq : s((C.ends R e).1,(C.ends R e).2) = s(i,j) := C.ends_mk R e
  have hk := hf k
  rw [pk] at hk
  change (members n (f k).1 = R.kid (C.ends R e).1 ∧ members n (f k).2 = R.kid (C.ends R e).2) ∨
    (members n (f k).1 = R.kid (C.ends R e).2 ∧ members n (f k).2 = R.kid (C.ends R e).1) at hk
  rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at hk
  · exact hk
  exact hk.symm

theorem included (sub : A.lift ⊆ C.tree R) {i j : Fin q.final.card}
    (he : s(i,j) ∈ q.F) :
    (s(q.reinsert i,q.reinsert j) ∈ C.tree R ∧ q.reinsert i ≠ q.reinsert j) ↔
      s(i,j) ∈ A.all := by
  have ne : i ≠ j := fun h => (q.mem_F.mp he).ne (congrArg q.U h)
  have sub' : q.liftEdges A.all ⊆ C.tree R := sub
  constructor
  · rintro ⟨edge,nn⟩
    have hr : (edgeGraph A.all).Reachable i j := by
      rw [A.reach]
      exact (edgeGraph_adj.mpr ⟨he,ne⟩).reachable
    have mem := old_edge_of_reach (C.forest R).acyclic sub' (edgeGraph_adj.mpr ⟨edge,nn⟩)
      (image_reach q.reinsert_inj hr)
    obtain ⟨e,he,eq⟩ := mem_image.mp mem
    exact (Sym2.map.injective q.reinsert_inj (show Sym2.map q.reinsert e =
      Sym2.map q.reinsert s(i,j) from eq)) ▸ he
  exact fun h => ⟨sub' (mem_image_of_mem (Sym2.map q.reinsert) h),q.reinsert_inj.ne ne⟩

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.included
