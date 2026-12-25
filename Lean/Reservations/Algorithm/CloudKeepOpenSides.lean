import CloudKeepOpenLabels
import CloudFlexWalk
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # One opening link per adjacent nonprincipal component -/
namespace Reservations.Paper.Basis.Pairs
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Laminar
open Bands Region Region.Step Region.Schedule Schedules Grid Route Residual Paths.Pairs
open Paper.Cable Flex Flex.Measure SmallCut MetricTSP
open ScanPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600

def sideCity (v : Rate) (p : Location) (U : Cell) : Cell :=
  (access v p.2.1 U).flatten

def sideCities (v : Rate) (p : Location) :=
  distinctCells v.1.1 ((p.2.1.filter (outside v p)).map (sideCity v p))

def attachment (v : Rate) (p : Location) (W : Cell) :=
  let a := (v,p.1.1 ++ p.1.2,W)
  winner a (first a)

def attachments (v : Rate) (p : Location) :=
  (sideCities v p).map (attachment v p)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {R : d.Region} {cs xs : List ℚ} {s : ℚ}
    {p : Location} {t : Region.Step n} {M : ScanPrice.Ledger}
    {a : Item} {U V : Piece n} {D E : Finset (Piece n)}

local notation "v₀" => ((n,cs,xs),s)

def group (D : Finset (Piece n)) := D.biUnion id

theorem sideCity_spec (h : Context R cs xs s) (hp : AtStep t p)
    {W : Cell} (hw : W ∈ p.2.1) :
    members n (sideCity v₀ p W) = group (cluster R.graph t.rest (members n W)) := by
  have hm : members n W ∈ reads n p.2.1 := reads_iff.mpr ⟨W,hw,rfl⟩
  rw [sideCity,flatten_eq,group]
  apply congrArg (fun A : Finset (Piece n) => A.biUnion id)
  have eq : reads n p.2.1 = t.rest := hp.rest
  rw [← eq]
  ext V
  rw [h.access_iff hm,mem_cluster]
  refine ⟨fun r => ⟨?_,r⟩,And.right⟩
  exact propagate_reachable r (fun Z => Z ∈ reads n p.2.1) hm (fun _ _ _ e => e.2.2)

theorem outside_spec (h : Context R cs xs s) (hp : AtStep t p) (W : Cell) :
    outside v₀ p W = true ↔ members n W ∉ t.C ∧
      ∃ U ∈ t.ends, R.graph.Adj U (members n W) := by
  have eq : reads n p.2.2 = t.C := hp.component
  simp only [Measure.outside,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    listedIn_iff,← reads_iff,eq,Bool.or_eq_true,h.adjacent_iff,hp.first,hp.second,
    Step.ends,mem_insert,mem_singleton]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (e|e)
    · exact ⟨_,.inl rfl,e.symm⟩
    exact ⟨_,.inr rfl,e.symm⟩
  rintro ⟨_,rfl|rfl,e⟩
  · exact .inl e.symm
  exact .inr e.symm

theorem list_sides (h : Context R cs xs s) (hp : AtStep t p) (ha : t.Available R) :
    ((sideCities v₀ p).map (members n)).Nodup ∧
      ((sideCities v₀ p).map (members n)).toFinset = (t.sides R).image group := by
  let W := (p.2.1.filter (outside v₀ p)).map (sideCity v₀ p)
  have spec := distinct_spec n W [] (by simp)
  refine ⟨spec.1,?_⟩
  change reads n (distinctCells n W) = _
  ext V
  rw [reads,List.mem_toFinset,distinctCells,spec.2,List.map_nil,or_iff_left List.not_mem_nil]
  rw [List.mem_map,mem_image]
  have eq : reads n p.2.1 = t.rest := hp.rest
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hA
    obtain ⟨hb,ok⟩ := List.mem_filter.mp hb
    obtain ⟨off,U,hu,edge⟩ := (outside_spec h hp B).mp ok
    have rest : members n B ∈ t.rest := eq ▸ (reads_iff.mpr ⟨_,hb,rfl⟩)
    have hit := cluster_self R.graph rest
    refine ⟨_,side_iff.mpr ⟨fun hc => off (hc ▸ hit),mem_image_of_mem _ rest,
      U,hu,_,hit,edge⟩,(sideCity_spec h hp hb).symm⟩
  rintro ⟨D,hd,rfl⟩
  obtain ⟨ne,cl,U,hu,V,hv,edge⟩ := side_iff.mp hd
  have hv' := in_rest cl hv
  rw [← eq] at hv'
  obtain ⟨B,hb,rfl⟩ := reads_iff.mp hv'
  have off : members n B ∉ t.C := fun hc => ne ((cluster_at cl hv).trans
    (cluster_at ha.principal hc).symm)
  refine ⟨_,List.mem_map.mpr ⟨B,List.mem_filter.mpr ⟨hb,
    (outside_spec h hp B).mpr ⟨off,U,hu,edge⟩⟩,rfl⟩,?_⟩
  rw [sideCity_spec h hp hb,← cluster_at cl hv]

theorem group_inj (ha : t.Available R) :
    Set.InjOn (@group n) ↑(t.sides R) := by
  intro D hd E he eq
  obtain ⟨_,cd,_,_,U,hu,_⟩ := side_iff.mp hd
  have ce := (side_iff.mp he).2.1
  have up := ha.sub (t.rest_sub (in_rest cd hu))
  obtain ⟨i,hi⟩ := (R.mem_children.mp up).1.nonempty
  have hit : i ∈ group E := eq ▸ (mem_biUnion.mpr ⟨U,hu,hi⟩ : i ∈ group D)
  obtain ⟨V,hv,hj⟩ := mem_biUnion.mp hit
  have same : U = V := Classical.byContradiction fun ne => disjoint_left.mp
    (R.children_disjoint up (ha.sub (t.rest_sub (in_rest ce hv))) ne) hi hj
  subst V
  exact (cluster_at cd hu).trans (cluster_at ce hv).symm

theorem between_group {b : Label n} :
    b ∈ betweenEdges (group E) (group D) ↔
      ∃ U ∈ E, ∃ V ∈ D, b ∈ betweenEdges U V := by
  induction b using Sym2.ind with
  | _ i j =>
    simp only [group,mem_betweenEdges_pair,mem_biUnion,id_eq]
    constructor
    · rintro (⟨⟨U,hu,hi⟩,⟨V,hv,hj⟩⟩|⟨⟨U,hu,hj⟩,⟨V,hv,hi⟩⟩)
      · exact ⟨U,hu,V,hv,.inl ⟨hi,hj⟩⟩
      exact ⟨U,hu,V,hv,.inr ⟨hj,hi⟩⟩
    rintro ⟨U,hu,V,hv,⟨hi,hj⟩|⟨hj,hi⟩⟩
    · exact .inl ⟨⟨U,hu,hi⟩,⟨V,hv,hj⟩⟩
    exact .inr ⟨⟨U,hu,hj⟩,⟨V,hv,hi⟩⟩

theorem attachment_spec (h : Context R cs xs s) (hp : AtStep t p) (ha : t.Available R)
    {W : Cell} (hw : members n W = group D) (hd : D ∈ t.sides R) :
    ∃ b, Names b (attachment v₀ p W) ∧ c b ≤ (Column.mu:ℝ)*R.price ∧
      ∃ U ∈ t.ends, ∃ V ∈ D, R.graph.Adj U V ∧ b ∈ betweenEdges U V := by
  obtain ⟨_,cl,U,hu,V,hv,edge⟩ := side_iff.mp hd
  obtain ⟨e,he⟩ := edge.2
  obtain ⟨hit,low⟩ := mem_inter.mp he
  have mem := between_group.mpr ⟨U,hu,V,hv,hit⟩
  let w := (p.1.1 ++ p.1.2,W)
  have sep (a b) (ha' : a ∈ t.ends) (hb' : b ∈ D) : Disjoint a b :=
    R.children_disjoint (ha.sub (ends_sub ha ha')) (ha.sub (t.rest_sub (in_rest cl hb')))
      (fun h => (rest_iff.mp (in_rest cl hb')).2 (h ▸ ha'))
  have valid : MarketFor (group t.ends) (group D) (v₀,w) := by
    refine ⟨rfl,?_,hw,?_,e,mem⟩
    · ext i
      simp only [w,mem_members,List.mem_append,group,Step.ends,mem_biUnion,mem_insert,mem_singleton,id_eq]
      rw [← mem_members (i:=i),← mem_members (i:=i),hp.first,hp.second]
      simp only [or_and_right,exists_or,exists_eq_left]
    rw [disjoint_left]
    intro i h₁ h₂
    obtain ⟨a,ha',hi⟩ := mem_biUnion.mp h₁
    obtain ⟨b,hb',hj⟩ := mem_biUnion.mp h₂
    exact disjoint_left.mp (sep _ _ ha' hb') hi hj
  obtain ⟨b,hb,nm,_,least⟩ := valid.cheapest _ c (original h w)
  have lt : c b < d.s (R.level+1) := (least _ mem).trans_lt (mem_filter.mp low).2
  obtain ⟨a,ha',b',hb',hit⟩ := between_group.mp hb
  have ne : a ≠ b' := fun eq => (rest_iff.mp (in_rest cl hb')).2 (eq ▸ ha')
  have hnd := Route.apart_edge (sep _ _ ha' hb') hit
  refine ⟨b,nm,by rw [Region.price,← d.upper];exact lt.le,a,ha',b',hb',⟨ne,b,?_⟩,hit⟩
  exact mem_inter.mpr ⟨hit,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hnd⟩,lt⟩⟩

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.attachment_spec
