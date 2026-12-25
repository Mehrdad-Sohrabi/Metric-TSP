import CloudBypassShortest
import CloudJointParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Finite certificates for edits. The crossing label in each output is
the actual cheap edge used by the jump. For completeness only the two
endpoint cells of the bypass need to agree. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U p t : Piece n} {l : Label q.final.card → Label n}

theorem named_jump {z : Label n} {A B : Piece n} (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t)
    (ha : A ∈ J.erase U) (hb : B ∈ J.erase U) (he : R.graph.Adj A B)
    (sep : ¬ (remaining (q.indexed H) (J.erase U)).Reachable A B)
    (hz : z ∈ betweenEdges A B ∩ d.F (R.level+1)) :
    ∃ f : q.Jump H J U, f.link ∈ betweenEdges A B ∧ f.link = z := by
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ tree.member (mem_erase.mp ha).2)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ tree.member (mem_erase.mp hb).2)
  obtain ⟨hz,hm⟩ := mem_inter.mp hz
  refine ⟨⟨⟨z,⟨_,ha,_,hb,he.ne,hz⟩,?_,?_⟩,s(i,j),
    q.block_mem.mpr ⟨q.mem_F.mpr he,(mem_erase.mp ha).2,(mem_erase.mp hb).2⟩,hz,?_⟩,hz,rfl⟩
  · have hcost : c z < d.s (R.level+1) := (mem_filter.mp hm).2
    rw [d.succ,Bands.factor] at hcost
    exact hcost.le
  · intro C l hL hh h0 h1
    have connect := fun {X Y} hr => q.rest_agree hL hh h0 (V := X) (W := Y) hr
    have h := (hh _ (mem_erase.mp ha).2).equal (hh _ (mem_erase.mp hb).2) hz h1
    have both : See C p = See C t := by
      rcases a.either tree.connect ha with h₂|h₂ <;> rcases a.either tree.connect hb with h₃|h₃
      · exact (sep (h₂.symm.trans h₃)).elim
      · exact (connect h₂).trans (h.trans (connect h₃).symm)
      · exact (connect h₃).trans (h.symm.trans (connect h₂).symm)
      exact (sep (h₂.symm.trans h₃)).elim
    have same (v : Piece n) (h' : v ∈ J.erase U) : See C p = See C v :=
      (a.either tree.connect h').elim (fun h => connect h) (fun h => both.trans (connect h))
    exact fun v hv w hw => (same _ hv).symm.trans (same _ hw)
  intro hr
  have h' := q.block_reach ((filter_subset _ _).trans tree.forest.sub)
    (show (edgeGraph (q.restEdges H U)).Reachable i j from hr)
  exact sep (h'.mono (q.rest_smaller U))

end Reservations.Bands.Region.Schedule
end

namespace Reservations.Paper.Basis.Bypass
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
open SimpleGraph MetricTSP
set_option maxHeartbeats 2600000
set_option maxRecDepth 9600

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J D : Finset (Piece n)} {K F : Cells}
    {cs xs : List ℚ} {s : ℚ} {L : List Location} {E : List Arc}
    {T : Labels q.final.card} {U W : Cell} {a b : Arc}
    {l : Label q.final.card → Label n}

local notation "v₀" => ((n,cs,xs),s)
local notation "h₀" => ((v₀,F),L)
local notation "z₀" => (h₀,K,E)
local notation "M" => members n
local notation "Q" => q.indexed T


structure Listed (q : Region.Schedule R R.children) (T : Labels q.final.card)
    (J : Finset (Piece n)) (U : Piece n) (A : List Choice) : Prop where
  sound : ∀ e ∈ A,
    Interior R.graph (q.indexed T) J U (members n e.1.1.1) (members n e.1.1.2) ∧
    ∃ y : q.EditJump T J U, members n e.1.2.1 = y.route.a ∧ members n e.1.2.2 = y.route.b ∧
      Cable.Names y.jump.link e.2
  complete : ∀ p t, Interior R.graph (q.indexed T) J U p t → ∀ y : q.EditJump T J U,
    ∃ e ∈ A, members n e.1.1.1 = p ∧ members n e.1.1.2 = t ∧
      members n e.1.2.1 = y.route.a ∧ members n e.1.2.2 = y.route.b

theorem all_entries (h : Context R cs xs s) (hf : reads n F = q.final)
    (hk : reads n K = J) (he : Ribbon.Presents n E Q) (tree : q.OnTree T J l)
    (hj : J ∈ q.cyclic) (ho : M U ∈ q.ordinary) (hu : M U ∈ J) :
    Listed q T J (M U) (entries z₀ U) := by
  constructor
  · rintro ⟨⟨a,b⟩,e⟩ good
    obtain ⟨both,ok⟩ := List.mem_filter.mp good
    obtain ⟨cuts,range⟩ := List.mem_product.mp both
    obtain ⟨ha,hb⟩ := List.mem_product.mp cuts
    have r := (pairs_iff h hf hk he hj ho hu).mp ha
    obtain ⟨_,_,v,left,right⟩ := (shortest_iff h hk he tree).mp hb
    obtain ⟨lo,hi⟩ := mem_edgePairs_prod.mp range
    let i : Fin n := ⟨_,lo.trans hi⟩
    let j : Fin n := ⟨_,hi⟩
    have key := (low_edge h b i j (ne_of_lt lo)).mp ok
    rw [left,right] at key
    obtain ⟨f,hf,eq⟩ := named_jump tree r.2.2 v.left v.right v.link v.split key
    exact ⟨r.2.2,⟨v,f,hf⟩,left,right,i,j,eq,rfl⟩
  intro p t a y
  have cell (X : Piece n) (hx : X ∈ J) : ∃ w ∈ K, M w = X := reads_iff.mp (hk.symm ▸ hx)
  obtain ⟨P,hP,ep⟩ := cell p (mem_erase.mp a.flip.right.1).2
  obtain ⟨V,hV,et⟩ := cell t (mem_erase.mp a.right.1).2
  obtain ⟨A,hA,ea⟩ := cell y.route.a (mem_erase.mp y.route.left).2
  obtain ⟨B,hB,eb⟩ := cell y.route.b (mem_erase.mp y.route.right).2
  have hp : (P,V) ∈ pairs z₀ U := (pairs_iff h hf hk he hj ho hu).mpr
    ⟨hP,hV,by dsimp only; rw [ep,et]; exact a⟩
  have hr : (A,B) ∈ shortest z₀ U := (shortest_iff h hk he tree).mpr ⟨hA,hB,y.route,ea,eb⟩
  have adj := y.route.link
  rw [← ea,← eb] at adj
  have act := (h.adjacent_iff (A,B)).mpr adj
  have nz := (Bool.and_eq_true _ _).mp act |>.2
  have imp : ((edgePairs n).filter (below v₀ (A,B))) ≠ [] := by
    intro empty
    change (!((edgePairs n).filter (below v₀ (A,B))).isEmpty) = true at nz
    simp [empty] at nz
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ imp
  obtain ⟨hm,hb⟩ := List.mem_filter.mp he
  exact ⟨(((P,V),(A,B)),e),List.mem_filter.mpr
    ⟨List.mem_product.mpr ⟨List.mem_product.mpr ⟨hp,hr⟩,hm⟩,hb⟩,ep,et,ea,eb⟩

theorem options_spec {p : History} {ledger : Ledger} {σ : Equiv.Perm (Fin q.final.card)}
    (hi : Info S p ledger σ) (size : p.1.1.1.1 = n) (hk : reads n K = J)
    {rows : List Row} (ht : Sections.Plan P J rows)
    (hj : J ∈ q.cyclic) (ho : M U ∈ q.ordinary) (hu : M U ∈ J) :
    Listed q (q.portion P.tree J) J (M U) (options p K rows U) := by
  rcases p with ⟨⟨⟨⟨m,cs,xs⟩,s⟩,F⟩,L⟩
  change m = n at size
  subst m
  exact all_entries hi.status hi.final hk ht.presents (P.atTree (mem_filter.mp hj).1) hj ho hu

end
end Reservations.Paper.Basis.Bypass
#print axioms Reservations.Paper.Basis.Bypass.options_spec
