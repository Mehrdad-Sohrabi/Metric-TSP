import CloudBypassGrid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Soundness and completeness of the two finite filters. -/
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


theorem pairs_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hk : reads n K = J) (he : Ribbon.Presents n E Q)
    (hj : J ∈ q.cyclic) (ho : M U ∈ q.ordinary) (hu : M U ∈ J) :
    a ∈ pairs z₀ U ↔ a.1 ∈ K ∧ a.2 ∈ K ∧ Interior R.graph Q J (M U) (M a.1) (M a.2) := by
  have grid : a ∈ K.product K ↔ a.1 ∈ K ∧ a.2 ∈ K := by cases a; exact List.mem_product
  simp only [pairs,List.mem_filter,grid,and_assoc]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  have hm : M a.1 ∈ J := hk ▸ reads_iff.mpr ⟨_,ha,rfl⟩
  have hn : M a.2 ∈ J := hk ▸ reads_iff.mpr ⟨_,hb,rfl⟩
  have l := Sections.use_iff (a:=(U,a.1)) h hf hj hu hm ho
  have r := Sections.use_iff (a:=(U,a.2)) h hf hj hu hn ho
  have d₁ := Sections.limited_iff (cs:=cs) (xs:=xs) (s:=s) (F:=F) (L:=L) (a:=(U,a.1)) hk he a.2
  have split (p : M a.1 ∈ Residual.usable R.graph J (M U)) :=
    Pendant.branch_iff (U:=U) (V:=a.1) hk he hm (mem_usable.mp p).2.1.ne.symm a.2
  simp only [pivot,Bool.and_eq_true,l,r,d₁,Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff]
  constructor
  · rintro ⟨p,t,ne,lim,sep⟩
    have cnt := ((ordinary_iff q (mem_filter.mp ho).1).mp ho).2
    obtain ⟨hb,bic⟩ := mem_filter.mp hj
    rw [neighborhood q (mem_filter.mp ho).1 hb bic hu] at cnt
    have both : {M a.1,M a.2} ⊆ Residual.usable R.graph J (M U) := by
      intro X hx
      rcases mem_insert.mp hx with rfl|hx
      · exact p
      exact mem_singleton.mp hx ▸ t
    have eq := eq_of_subset_of_card_le both (show _ ≤ ({M a.1,M a.2} : Finset _).card by
      rw [cnt,card_pair ne])
    exact ⟨hu,eq.symm,ne,lim,fun h => sep ((split p).mpr h)⟩
  intro t
  have p : M a.1 ∈ Residual.usable R.graph J (M U) := by rw [t.full]; simp
  exact ⟨p,by rw [t.full]; simp,t.different,t.limited,fun a => t.separated ((split p).mp a)⟩

theorem chords_iff (h : Context R cs xs s) (hk : reads n K = J)
    (he : Ribbon.Presents n E Q) :
    a ∈ chords z₀ U ↔ a.1 ∈ K ∧ a.2 ∈ K ∧ M a.1 ∈ J.erase (M U) ∧ M a.2 ∈ J.erase (M U) ∧
      R.graph.Adj (M a.1) (M a.2) ∧ ¬(remaining Q (J.erase (M U))).Reachable (M a.1) (M a.2) := by
  have grid : a ∈ K.product K ↔ a.1 ∈ K ∧ a.2 ∈ K := by cases a; exact List.mem_product
  simp only [chords,List.mem_filter,grid,and_assoc]
  exact and_congr_right fun ha => and_congr_right fun hb => crossing_iff (a:=a) h hk he ha hb

theorem shortest_iff (h : Context R cs xs s) (hk : reads n K = J)
    (he : Ribbon.Presents n E Q) (tree : q.OnTree T J l) :
    a ∈ shortest z₀ U ↔ a.1 ∈ K ∧ a.2 ∈ K ∧
      ∃ r : Shortest R.graph Q J (M U), M a.1 = r.a ∧ M a.2 = r.b := by
  simp only [shortest,List.mem_filter,all_pass,decide_eq_true_eq,not_lt]
  have hf := q.indexed_forest tree.forest.acyclic
  constructor
  · rintro ⟨good,lo⟩
    obtain ⟨ha,hb,hu,hv,e,sep⟩ := (chords_iff h hk he).mp good
    obtain ⟨D,sub,seg⟩ := segment_of_reachable (mem_erase.mp hu).2 (mem_erase.mp hv).2
      (tree.connect _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2)
    have center : M U ∈ D := by_contra fun off => sep
      ((seg.connected _ seg.left _ seg.right).mono (remaining_mono _ (subset_erase.mpr ⟨sub,off⟩)))
    refine ⟨ha,hb,⟨_,_,hu,hv,e,sep,D,sub,center,seg,?_⟩,rfl,rfl⟩
    rintro C sj ⟨conn,X,hx,Y,hy,adj,apart⟩
    obtain ⟨V,hV,rfl⟩ := reads_iff.mp (hk.symm ▸ sj (mem_erase.mp hx).2)
    obtain ⟨W,hW,rfl⟩ := reads_iff.mp (hk.symm ▸ sj (mem_erase.mp hy).2)
    have ok : (V,W) ∈ chords z₀ U := (chords_iff h hk he).mpr
      ⟨hV,hW,erase_subset_erase _ sj hx,erase_subset_erase _ sj hy,adj,apart⟩
    have cmp := lo _ ok
    obtain ⟨A,sa,g⟩ := segment_of_reachable (mem_erase.mp hx).2 (mem_erase.mp hy).2
      (conn _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2)
    rw [measure_segment (a:=a) hk he hf sub seg e.ne,
      measure_segment (a:=(V,W)) hk he hf (sa.trans sj) g adj.ne] at cmp
    exact cmp.trans (card_le_card sa)
  rintro ⟨ha,hb,r,ea,eb⟩
  have e : R.graph.Adj (M a.1) (M a.2) := by rw [ea,eb]; exact r.link
  have sg : Segment Q r.path (M a.1) (M a.2) := by rw [ea,eb]; exact r.seg
  refine ⟨(chords_iff h hk he).mpr ⟨ha,hb,by rw [ea]; exact r.left,by rw [eb]; exact r.right,
    e,by rw [ea,eb]; exact r.split⟩,?_⟩
  intro b good
  obtain ⟨_,_,hu,hv,adj,sep⟩ := (chords_iff h hk he).mp good
  obtain ⟨D,sub,seg⟩ := segment_of_reachable (mem_erase.mp hu).2 (mem_erase.mp hv).2
    (tree.connect _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2)
  rw [measure_segment (a:=a) hk he hf r.sub sg e.ne,measure_segment (a:=b) hk he hf sub seg adj.ne]
  exact r.shortest _ sub ⟨seg.connected,_,mem_erase.mpr ⟨(mem_erase.mp hu).1,seg.left⟩,
    _,mem_erase.mpr ⟨(mem_erase.mp hv).1,seg.right⟩,adj,sep⟩

end
end Reservations.Paper.Basis.Bypass
#print axioms Reservations.Paper.Basis.Bypass.shortest_iff
