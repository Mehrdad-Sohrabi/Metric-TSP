import Reservations.CloudKruskalPath

/-! # An omitted edge and two associated links at the opposite terminal -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Search
variable {r z : Label q.final.card}

def Sibling (q : Schedule R R.children) (J : Finset (Piece n))
    (p e : Label q.final.card) :=
  ∃ A ∈ q.strings J, p ∈ q.rimLinks J A ∧ e ∈ q.rimLinks J A

theorem paired_terminal (hj : q.relevant J) (h : q.First H J)
    (hp : p ∈ q.poolOmitted H J) :
    ∃ V ∈ q.terminals J, ∃ e ∈ q.linksAt H V, ∃ r ∈ q.linksAt H V,
      e ≠ r ∧ q.Sibling J p e ∧ ¬Paths.Search.joined (H.erase e) p ∧ ¬Paths.Search.joined (H.erase r) p := by
  obtain ⟨A,ha,ha'⟩ := mem_biUnion.mp (q.omitted_cover hj.1 hp)
  obtain ⟨ha,_⟩ := mem_filter.mp ha
  obtain ⟨pa,ph⟩ := mem_sdiff.mp ha'
  have pr : p ∈ q.rimLinks J A :=
    mem_sdiff.mpr ⟨pa,fun hi => ph (q.no_internal_cycle hj h hi)⟩
  obtain ⟨i,j,rfl,hij⟩ := q.rim_orientation hj.1 ha pr
  obtain ⟨a,b,ne,eq⟩ := q.string_ends hj.1 (q.rim_two hj) ha
  have other : ∃ y ∈ q.ends J A, y.2 ≠ q.U j := by
    rw [eq]
    by_cases he : a.2 = q.U j
    · exact ⟨b,by simp,ne.symm.trans_eq he⟩
    exact ⟨a,by simp,he⟩
  obtain ⟨⟨X,Y⟩,hxy,yj⟩ := other
  obtain ⟨hx,hy,adj⟩ := directed_mem.mp hxy
  have hj' := q.blocks.sub _ (mem_filter.mp hj.1).1
  obtain ⟨u,rfl⟩ := q.U_onto (hj' (mem_inter.mp (component_sub ha hx)).1)
  obtain ⟨v,rfl⟩ := q.U_onto (hj' (mem_sdiff.mp hy).1)
  have vn : v ∉ s(i,j) := by
    rw [Sym2.mem_iff]
    refine not_or.mpr ⟨?_,fun z => yj (congrArg q.U z)⟩
    rintro rfl
    exact (mem_sdiff.mp hy).2 (mem_inter.mp (component_sub ha (directed_mem.mp hij).1)).2
  obtain ⟨uj,uo⟩ := mem_inter.mp (component_sub ha hx)
  have ep := q.core_pool hj.1 uj (mem_sdiff.mp hy).1 uo adj
  have er : s(u,v) ∈ q.rimLinks J A := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨ep,u,Sym2.mem_mk_left _ _,hx⟩,fun hi =>
      (mem_sdiff.mp hy).2 ((mem_filter.mp hi).2 _ (Sym2.mem_mk_right _ _))⟩
  have eh : s(u,v) ∈ H := by
    by_contra hn
    have g := q.string_omitted_le_one hj.1 h.1 ha
      (mem_sdiff.mpr ⟨(mem_sdiff.mp er).1,hn⟩) (mem_sdiff.mpr ⟨pa,ph⟩)
    exact vn (g ▸ Sym2.mem_mk_right u v)
  have sep := q.rim_separates hj ha er pr h.1.sub eh ph
  have jp : Paths.Search.joined H s(i,j) := by
    change (edgeGraph H).Reachable i j
    rw [h.1.reach]
    exact (edgeGraph_adj.mpr ⟨(mem_sdiff.mp hp).1,(q.pool_ends (mem_sdiff.mp hp).1).1⟩).reachable
  obtain ⟨r,hr,vr,ne',sr⟩ := second_crossing h.1.acyclic jp sep (Sym2.mem_mk_right _ _) vn
  refine ⟨_,hy,_,mem_filter.mpr ⟨eh,Sym2.mem_mk_right _ _⟩,
    r,mem_filter.mpr ⟨hr,?_⟩,ne'.symm,⟨A,ha,pr,er⟩,sep,sr⟩
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp vr
  exact Sym2.mem_mk_left _ _

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.paired_terminal
