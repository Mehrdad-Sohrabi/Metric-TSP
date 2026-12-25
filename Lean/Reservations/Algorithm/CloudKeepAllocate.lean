import CloudKeepOrient
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Every selected test is realized by an orientation

When both ends of a labelled edge pass, use its first endpoint in the
price table. An untested edge has no effect on the list of tests and
can be assigned to either eligible ordinary endpoint.
-/
noncomputable section
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Classical Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 2700000
set_option maxRecDepth 9700
set_option quotPrecheck false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F K : Cells} {L : List Location}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {rows : List Row}
    {e : Label q.final.card} {r : Row}

local notation "h₀" => ((((n,cs,xs),s),F),L)
local notation "z₀" => (h₀,K,links rows)
local notation "H₀" => (B.heavy J)
local notation "T₀" => (q.portion P.tree J)
local notation "α₀" => (direction z₀ r)

theorem oriented (h : Context R cs xs s) (hf : reads n F = q.final) (hl : StepsFor q L)
    (hp : Plan P J rows) (hk : reads n K = J) (hj : J ∈ q.blocks.blocks)
    (he : e ∈ T₀) (hr : RowFor P e r) :
    (fired z₀ r = true ↔ e ∈ H₀ ∧ e ∈ q.trialEdges T₀ J) ∧
    (fired z₀ r = true → members n α₀.2 ∈ q.options T₀ J (members n α₀.1) ∧
      Sym2.map q.U e = s(members n α₀.1,members n α₀.2)) := by
  have heavy := portion_heavy hj he hr
  by_cases yes : e ∈ H₀
  · have cyc := cyclic_of_heavy hj yes
    have ends : members n r.1.1.1 ∈ J ∧ members n r.1.1.2 ∈ J := by
      obtain ⟨i,j,rfl,u,v⟩ := hr.ends
      rw [u,v]
      exact (q.block_mem.mp (mem_inter.mp he).2).2
    have left := aim_iff (a:=r.1.1) h hf hl hk hp.presents cyc ends.1 ends.2
    have right := aim_iff (a:=r.1.1.swap) h hf hl hk hp.presents cyc ends.2 ends.1
    have iff' : fired z₀ r = true ↔ e ∈ q.trialEdges T₀ J := by
      rw [fired,Bool.and_eq_true,and_iff_right (heavy.mpr yes),Bool.or_eq_true,
        left,right,trial_iff he hr]
      rfl
    refine ⟨iff'.trans (and_iff_right yes).symm,fun live => ?_⟩
    by_cases hit : aim (z₀,r.1.1) = true
    · rw [direction,ite_eq_left hit]
      exact ⟨left.mp hit,row_map hr⟩
    rw [direction,ite_eq_right hit]
    exact ⟨((trial_iff he hr).mp (iff'.mp live)).resolve_left (mt left.mpr hit),
      (row_map hr).trans (Sym2.eq_swap ..)⟩
  simp [fired,mt heavy.mp yes,yes]

def Listed (D : q.HeavyDirections J H₀ T₀) (U : List Arc) :=
  ∀ X Y, (∃ p ∈ U, members n p.1 = X ∧ members n p.2 = Y) ↔ Y ∈ D.tests X

theorem allocate (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : Context R cs xs s) (hf : reads n F = q.final) (hl : StepsFor q L)
    (hp : Plan P J rows) (hk : reads n K = J) (hj : J ∈ q.cyclic) :
    ∃ D : q.HeavyDirections J H₀ T₀, D.Saturated ∧ Listed D (tests h₀ K rows) := by
  have hb := (mem_filter.mp hj).1
  have priority := P.order.priority hx hq J hb
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have tree := q.portion_forest ht hb
  have sub : H₀ ⊆ T₀ := B.fixed_on (subset_union_left.trans P.contains) hb
  have out {e} {r} (he : e ∈ T₀) (hr : RowFor P e r) := oriented h hf hl hp hk hb he hr
  obtain ⟨I,f,nd,eq,out',ok⟩ := hp
  have resolve (e) (he : e ∈ H₀) :
      ∃ U V, U ∈ J ∩ q.ordinary ∧ V ∈ Residual.usable R.graph J U ∧
        Sym2.map q.U e = s(U,V) ∧ (e ∈ q.trialEdges T₀ J →
          V ∈ q.options T₀ J U ∧
          members n (direction z₀ (f e)).1 = U ∧ members n (direction z₀ (f e)).2 = V) := by
    by_cases yes : e ∈ q.trialEdges T₀ J
    · have a := out (sub he) (ok _ (sub he))
      obtain ⟨hit,map⟩ := a.2 (a.1.mpr ⟨he,yes⟩)
      obtain ⟨_,ho,_,t,_⟩ := q.options_mem.mp hit
      exact ⟨_,_,mem_inter.mpr ⟨t.inside,ho⟩,q.options_sub hit,map,fun _ => ⟨hit,rfl,rfl⟩⟩
    obtain ⟨u,v,hu,hv,eq⟩ := q.heavy_end hj ((B.basis J hb).sub he)
    exact ⟨u,v,hu,hv,eq,fun hh => (yes hh).elim⟩
  choose! u v info using resolve
  have simple (hn : ¬ q.complex J) (e) (he : e ∈ H₀) :
      v e ∈ q.options T₀ J (u e) :=
    ((info e he).2.2.2 ((q.all_tried hj ⟨u e,(info e he).1⟩ hn priority tree sub).2 he)).1
  let D : q.HeavyDirections J H₀ T₀ :=
    ⟨u,v,fun e he => (info e he).1,fun e he => (info e he).2.1,
      fun e he => (info e he).2.2.1,q.options T₀ J,fun _ => Subset.rfl,simple⟩
  refine ⟨D,fun e he hh => ((info e he).2.2.2 hh).1,?_⟩
  intro U V
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hr,hit⟩ := List.mem_filter.mp hr
    rw [out'] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have t : e ∈ T₀ := eq ▸ List.mem_toFinset.mpr he
    obtain ⟨heavy,test⟩ := (out t (ok _ t)).1.mp hit
    obtain ⟨hv,a,b⟩ := (info _ heavy).2.2.2 test
    exact mem_inter.mpr ⟨D.held_mem.mpr ⟨_,heavy,a.symm,b.symm⟩,(a.symm ▸ b.symm ▸ hv)⟩
  intro hm
  obtain ⟨held,hv⟩ := mem_inter.mp hm
  obtain ⟨e,heavy,rfl,rfl⟩ := D.held_mem.mp held
  have test : e ∈ q.trialEdges T₀ J :=
    mem_filter.mpr ⟨sub heavy,_,_,hv,D.actual _ heavy⟩
  have hit := (out (sub heavy) (ok _ (sub heavy))).1.mpr ⟨heavy,test⟩
  have hr : f e ∈ rows := by
    rw [out']
    exact List.mem_map_of_mem (List.mem_toFinset.mp (eq.symm ▸ sub heavy))
  refine ⟨direction z₀ (f e),?_,((info _ heavy).2.2.2 test).2⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,hit⟩)

end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.allocate
