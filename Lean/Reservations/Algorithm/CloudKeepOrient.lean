import CloudKeepAim
import Reservations.PathTriadContacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Orienting the test graph while preserving each actual tree label -/
noncomputable section
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Classical Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 2300000
set_option maxRecDepth 9300

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {T : Labels q.final.card} {rows : List Row}
    {e : Label q.final.card} {r : Row}

structure Named (P : PriceRun S B) (A : RegionalDirections B P.tree)
    (J : Finset (Piece n)) (b : Block) : Prop where
  clean : (b.1.map (members n)).Nodup
  read : reads n b.1 = J
  tree : Plan P J b.2.1
  pairs : ∀ U V, (∃ p ∈ b.2.2, members n p.1 = U ∧ members n p.2 = V) ↔
    ∃ hj : J ∈ q.cyclic, V ∈ (A.blocks J hj).dirs.tests U

theorem row_map (h : RowFor P e r) :
    Sym2.map q.U e = s(members n r.1.1.1,members n r.1.1.2) := by
  obtain ⟨i,j,rfl,u,v⟩ := h.ends
  rw [u,v]
  rfl

theorem Plan.presents (h : Plan P J rows) :
    Ribbon.Presents n (links rows) (q.indexed (q.portion P.tree J)) := by
  intro u v
  rw [Ribbon.adjacent_iff]
  constructor
  · rintro ⟨a,ha,ends⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,ok⟩ := h.sound hr
    obtain ⟨i,j,rfl,hi,hj⟩ := ok.ends
    have adj := q.adj_of_mem (inter_subset_right.trans (q.block_sub J)) he
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,hi,hj]
      exact adj
    rw [a,b,hi,hj]
    exact adj.symm
  rintro ⟨i,j,hi,hj,adj⟩
  obtain ⟨I,f,nd,eq,rfl,ok⟩ := h
  have he := (edgeGraph_adj.mp adj).1
  have mem : s(i,j) ∈ I := List.mem_toFinset.mp (eq.symm ▸ he)
  refine ⟨_,List.mem_map_of_mem (List.mem_map_of_mem mem),?_⟩
  have a : s(q.U i,q.U j) = s(members n (f s(i,j)).1.1.1,members n (f s(i,j)).1.1.2) :=
    row_map (ok _ he)
  rw [hi,hj] at a
  exact Sym2.eq_iff.mp a

theorem portion_heavy (hj : J ∈ q.blocks.blocks) (he : e ∈ q.portion P.tree J)
    (hr : RowFor P e r) : r.2.1.1 = true ↔ e ∈ B.heavy J := by
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have sub := B.fixed_on (subset_union_left.trans P.contains) hj
  rw [hr.heavy]
  exact ⟨fun m => tree_fixed_of_pool (B.basis J hj) (q.portion_forest ht hj) sub he
    (mem_inter.mpr ⟨m,(mem_inter.mp he).2⟩),fun m => (mem_inter.mp ((B.basis _ hj).sub m)).1⟩

theorem cyclic_of_heavy (hj : J ∈ q.blocks.blocks)
    (he : e ∈ B.heavy J) : J ∈ q.cyclic := by
  by_contra no
  have h := (B.basis _ hj).sub he
  rw [q.without_ordinary hj no] at h
  exact notMem_empty _ h

theorem trial_iff (he : e ∈ T) (hr : RowFor P e r) :
    e ∈ q.trialEdges T J ↔
      members n r.1.1.2 ∈ q.options T J (members n r.1.1.1) ∨
      members n r.1.1.1 ∈ q.options T J (members n r.1.1.2) := by
  rw [trialEdges,mem_filter,and_iff_right he,row_map hr]
  constructor
  · rintro ⟨U,V,m,e⟩
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact .inl m
    exact .inr m
  rintro (m|m)
  · exact ⟨_,_,m,rfl⟩
  exact ⟨_,_,m,Sym2.eq_swap ..⟩

end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.Plan.presents
