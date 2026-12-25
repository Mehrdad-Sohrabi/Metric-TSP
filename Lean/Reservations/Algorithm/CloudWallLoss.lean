import CloudWallProfileProgram
import CloudKeepMargins
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The extra gate uses the site walk with its actual continuation,
including a possible continuation to a removed child. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 7300
set_option quotPrecheck false

def nextDebit (G : Graph) (r : ℕ) (M : Priority) (v : InputRow) (D : Cell) (k : ℕ) :=
  let T := trail G.1 r M v
  let z := mass G.1 (ledger r v.1.2 v.2.2) (stepAt G.1 T (k+1))
  visit G T D z k

def continuation (G : Graph) (r : ℕ) (M : Priority) (v : InputRow) (D : Cell) :=
  if cleared r v then 0 else
    ((List.range (depth G.1 v.1.1)).map (nextDebit G r M v D)).sum

def leftChildren (n : ℕ) (M : Priority) (H : Cells) :=
  H.filter fun U => !(Flex.omitted n M.2 U)

def liveDebit (b : Base) (D : Cell) (H : Cells) (v : InputRow) :=
  let G := b.1.1
  let r := b.1.2
  let M := b.2
  let c := distinctCells G.1 (leftChildren G.1 M H)
  let before := (c.map (rowShare G r M v D)).sum
  (before - continuation G r M v D) / normal G D

def liveLoss (a : Audit) (q : Cluster) :=
  let I := useRows a.1.1.1.1 a.1.1.2 a.1.2 a.2.1.2.1 q.2.1 (true,0) a.2.2.2
  (I.map (liveDebit a.1 q.2.1 q.2.2)).sum

def canPay (a : Audit) (q : Cluster) :=
  let g := a.1.1.1
  let e := if equalCity g.1 q.2.1 (List.range g.1) then 0 else terrain g q.2.1
  decide (e ≤ liveLoss a q)

def lossCells (p : Material) : Cells :=
  let v := p.1.1.1
  let n := v.1
  let g := (n,v.2.2)
  let r := p.1.1.2
  let P := p.1.2.1
  let M := (p.1.2.2,P.1)
  let B := p.2.2.1
  let J := paidLinks v (identify n B p.2.2.2)
  let I := inputs n r p.2.1 J
  let a : Audit := (((g,r),M),P,amountsOf J,I)
  (B.filter (canPay a)).map (fun b => b.2.1)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {hx : x ∈ subtourLP n} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {r : Fin n} {M : Priority} {i : Rows C} {v : InputRow} {P : d.Region} {D : Cell}
    {xs : List ℚ} {b : Cluster}
local notation "𝕎" => siteWeights C L hc hK (T:=T) r
local notation "𝔻" => cellOf hn C 𝕎 i.1 i.2
local notation "zone" => site_lossCell hn C L hc hK (T:=T) r P
local notation "factor" => Child.distribution (Grid.excess x P.P)

variable (hz : ∀ B, B ∈ L.removals ↔ ∃ q ∈ M.2, members n q = B)
    (h : Frames hn C L hc hK T r M i v) (data : edgeVec n xs = x)
include hz

theorem children_correct (desc : ClusterFor P b) :
    ((leftChildren n M b.2.2).map (members n)).toFinset = (L.localPlan P).final := by
  ext A
  simp only [leftChildren,List.mem_toFinset,List.mem_map,List.mem_filter,
    Bool.not_eq_true',← Bool.not_eq_true,Flex.omitted_iff,← hz]
  constructor
  · rintro ⟨U,⟨hu,keep⟩,rfl⟩
    have hc' : members n U ∈ P.children := by
      rw [← desc.child,List.mem_toFinset]
      exact List.mem_map.mpr ⟨U,hu,rfl⟩
    exact (L.final_iff_not_removed hc').mpr keep
  intro ha
  have hA := (L.localPlan P).final_sub ha
  have keep := (L.final_iff_not_removed hA).mp ha
  rw [← desc.child,List.mem_toFinset,List.mem_map] at hA
  obtain ⟨U,hu,rfl⟩ := hA
  exact ⟨U,⟨hu,keep⟩,rfl⟩

include h data

theorem continuation_eq (hd : members n D = P.P) :
    (continuation (n,xs) r.val M v D : ℝ) =
      site_rowTake hn C L hc hK (T:=T) r P i := by
  unfold continuation site_rowTake site_visitRow
  simp only [clears_iff h]
  split
  · exact Rat.cast_zero
  rename_i free
  simp only [Rat.cast_list_sum,List.map_map,depth_eq,h.input.start]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun k _ => ?_
  change (nextDebit (n,xs) r.val M v D k:ℝ) = _
  unfold nextDebit visit
  have hit : equalCity n (stepAt n (trail n r.val M v) k) D = true ↔ 𝔻 k = regionNode hn P := by
    rw [equalCity_iff,stepAt_eq hz h,hd]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp only [hit]
  split
  · have sub : members n (stepAt n (trail n r.val M v) (k+1)) ⊆ sideOf (adjOf C i.1) i.2 := by
      rw [stepAt_eq hz h]
      exact Family.freeSeq_le _ _
    rw [Rat.cast_mul,Rat.cast_min,Rat.cast_max,Rat.cast_zero,Rat.cast_one,
      cutoff_actual hz h data free,mass_eq,row_ledger h sub,stepAt_eq hz h]
  exact Rat.cast_zero

theorem liveDebit_eq (desc : ClusterFor P b) :
    (liveDebit (((n,xs),r.val),M) b.2.1 b.2.2 v:ℝ) =
    (∑ u ∈ (zone).rem, (zone).share i u) - (zone).kept i := by
  let f := site_rowShare hn C L hc hK (T:=T) r P i
  have total := Flex.Measure.distinct_sums _ (children_correct hz desc)
    (rowShare (n,xs) r.val M v b.2.1) f (fun U hU =>
      rowShare_eq hz h data desc.parent (P.mem_children.mp ((L.localPlan P).final_sub hU)).2)
  simp only [liveDebit,Rat.cast_div]
  change (↑(((distinctCells n (leftChildren n M b.2.2)).map
    (rowShare (n,xs) r.val M v b.2.1)).sum - continuation (n,xs) r.val M v b.2.1) : ℝ)
      / (normal (n,xs) b.2.1:ℝ) =
    (∑ u ∈ HeadTripod.remaining L P, f (P.kid u) / factor) -
      site_rowTake hn C L hc hK (T:=T) r P i / factor
  rw [Rat.cast_sub,total,normal_eq data desc.parent,continuation_eq hz h data desc.parent,
    ← sum_div,rem_sum L P f,sub_div]

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.continuation_eq
#print axioms Reservations.Paper.Proposals.Site.liveDebit_eq

/-! Polynomial time for the loss part of the retention gate. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

abbrev nextCode := encPair originCode nodeCode
abbrev debitCode := encPair baseCode (encPair nodeCode nodesCode)
abbrev cardCode := encPair auditCode clusterCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair siteTransitions mass charge
  trail cleared depth stepAt visit rowShare normal distinctCells Flex.omitted useRows equalCity
  terrain paidLinks identify inputs amountsOf

theorem nextDebit_poly :
    ComputableInPolyTime
      (fun p : (Origin × Cell) × ℕ =>
        nextDebit p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair nextCode encUnary) encRat := by
  have a := fst nextCode encUnary
  have p := a.fst'
  have g := p.fst'.fst'.fst'
  have r := p.fst'.fst'.snd'
  have v := p.snd'
  have k := snd nextCode encUnary
  have t := trail_poly.comp (((g.fst'.prod r).prod p.fst'.snd').prod v)
  have u := stepAt_poly.comp ((g.prod t).prod (unary_add' k (const 1)))
  have l := mapWith deposit_poly (r.prod v.fst'.snd') v.snd'.snd'
  have z := mass_poly.comp ((g.fst'.prod u).prod l)
  exact visit_poly.comp (((g.prod t).prod (a.snd'.prod z)).prod k)

attribute [local irreducible] nextDebit

theorem continuation_poly :
    ComputableInPolyTime
      (fun p : Origin × Cell =>
        continuation p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      nextCode encRat := by
  have p := fst originCode nodeCode
  have h := cleared_poly.comp (p.fst'.fst'.snd'.prod p.snd')
  have n := depth_poly.comp (p.fst'.fst'.fst'.fst'.prod p.snd'.fst'.fst')
  exact ComputableInPolyTime.ite h (const 0)
    (rationalSum_poly.comp (mapWith nextDebit_poly id' (range.comp n)))

attribute [local irreducible] continuation

theorem liveDebit_poly :
    ComputableInPolyTime
      (fun p : (Base × Cell × Cells) × InputRow =>
        liveDebit p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair debitCode inputRowCode) encRat := by
  have a := fst debitCode inputRowCode
  have g := a.fst'.fst'.fst'
  have r := a.fst'.fst'.snd'
  have m := a.fst'.snd'
  have d := a.snd'.fst'
  have v := snd debitCode inputRowCode
  have x := a.fst'.prod v
  have inside := fst bookCode nodeCode
  have isMissing := Flex.omitted_poly.comp
    ((inside.fst'.prod (snd bookCode nodeCode)).prod inside.snd')
  have left := filterWith (bool_not.comp isMissing) (g.fst'.prod m.snd') a.snd'.snd'
  have h := distinctCells_poly.comp (g.fst'.prod left)
  have q := fst nextCode nodeCode
  have amount := rowShare_poly.comp (q.fst'.prod (q.snd'.prod (snd nextCode nodeCode)))
  have z := rationalSum_poly.comp (mapWith amount (x.prod d) h)
  have w := continuation_poly.comp (x.prod d)
  exact rat_div' (rat_sub' z w) (normal_poly.comp (g.prod d))

attribute [local irreducible] liveDebit

theorem liveLoss_poly :
    ComputableInPolyTime (fun p : Audit × Cluster => liveLoss p.1 p.2)
      cardCode encRat := by
  have a := fst auditCode clusterCode
  have q := (snd auditCode clusterCode).snd'
  have d := q.fst'
  have g := a.fst'.fst'.fst'
  have r := a.fst'.fst'.snd'
  have m := a.fst'.snd'
  have ctl := ((g.fst'.prod r).prod m).prod (a.snd'.fst'.snd'.fst'.prod d)
  have t := const (encIn:=cardCode) (encOut:=maskCode) (true,(0:ℕ))
  have i := useRows_poly.comp ((ctl.prod t).prod a.snd'.snd'.snd')
  exact rationalSum_poly.comp (mapWith liveDebit_poly (a.fst'.prod q) i)

attribute [local irreducible] liveLoss

theorem canPay_poly :
    ComputableInPolyTime (fun p : Audit × Cluster => canPay p.1 p.2)
      cardCode encBool := by
  have g := (fst auditCode clusterCode).fst'.fst'.fst'
  have d := (snd auditCode clusterCode).snd'.fst'
  have eq := equalCity_poly.comp ((g.fst'.prod d).prod (binary_range.comp g.fst'))
  have e := ComputableInPolyTime.ite eq (const 0) (terrain_poly.comp (g.prod d))
  exact rat_le' e liveLoss_poly

attribute [local irreducible] canPay

theorem lossCells_poly : ComputableInPolyTime lossCells materialCode nodesCode := by
  have a := fst featuresCode tableCode
  have t := snd featuresCode tableCode
  have p := a.snd'.fst'
  have b := t.snd'.fst'
  have v := a.fst'.fst'
  have n := v.fst'
  have g := n.prod v.snd'.snd'
  have r := a.fst'.snd'
  have m := a.snd'.snd'.prod p.fst'
  have price := identify_poly.comp ((n.prod b).prod t.snd'.snd')
  have j := paidLinks_poly.comp (v.prod price)
  have I := inputs_poly.comp (((n.prod r).prod t.fst').prod j)
  have volume := amountsOf_poly.comp j
  have ctl := ((g.prod r).prod m).prod (p.prod (volume.prod I))
  have good := filterWith canPay_poly ctl b
  exact (ComputableInPolyTime.map (id' (encIn:=clusterCode)).snd'.fst').comp good

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.lossCells_poly

/-! Reading the optional retention gate from the original data. -/
noncomputable section
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 7400
set_option quotPrecheck false
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
    {hn : 0 < n+1} {C : ChildTrees d} {hx : x ∈ subtourLP (n+1)} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label (n+1))} {hK : IsKruskal (-c) K₀}
    {cs xs : List ℚ} {P : d.Region} {b : Cluster} {orientation : Bool}
    {Q : Marks} {V : Volumes} {Y : List InputRow}
    {X : Cells} {catalogue : List Cluster} {branches : Sides}
    {en : Piece (n+1) → Prop} {m : Piece (n+1) → ℝ}
local notation "r₀" => Fin.last n
local notation "𝕄" => (orientation,Q.1)
local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK
local notation "audit" => (((((n+1,xs),n),𝕄),Q,V,Y) : Audit)
local notation "zone" => HeadSite.Access.actual hn C L hc hK (T:=T) en P
local notation "instanceData" => ((((n+1,cs,xs),n),Q,orientation),X,catalogue,branches)
variable (data : edgeVec (n+1) xs = x) (mark : Marked L en m Q)
    (route : Convention hn C (portionAt (T:=T) C (everyEdge d hx) hc hK)
      (Fin.last n) (orientation,Q.1) L.removals)
    (rows : Enumerated hn C L hc hK T (Fin.last n) (orientation,Q.1) Y)
    (desc : ClusterFor P b)
include data mark route rows desc

theorem liveLoss_eq : (liveLoss (audit) b:ℝ) = (zone).loss := by
  have hz : ∀ A, A ∈ L.removals ↔ ∃ q ∈ (𝕄).2, members (n+1) q = A :=
    fun A => (mark.removed A).symm
  have src : ∀ A ∈ L.removals, en A ↔ ∃ q ∈ Q.2.1, members (n+1) q = A :=
    fun A ha => (mark.sources A ha).symm
  obtain ⟨I,f,nd,all,rfl,fr⟩ := rows
  obtain ⟨J,nd',set,eq⟩ := useRows_eq hz desc.parent src route nd all fr (true,0)
  have full : J.toFinset = (zone).live := by rw [set]; simp [mask]
  change (((useRows (n+1) n 𝕄 Q.2.1 b.2.1 (true,0) (I.map f)).map
    (liveDebit (((n+1,xs),n),𝕄) b.2.1 b.2.2)).sum:ℝ) = _
  rw [eq,Rat.cast_list_sum,List.map_map,List.map_map,← List.sum_toFinset _ nd',full]
  unfold HeadTripod.Cell.loss
  refine sum_congr rfl fun i _ => ?_
  have debit := liveDebit_eq hz (fr i) data desc
  unfold HeadSite.Access.actual
  split <;> exact debit

theorem canPay_iff :
    canPay (audit) b = true ↔ Grid.excess x P.P ≤ (zone).loss := by
  have h : (↑(if equalCity (n+1) b.2.1 (List.range (n+1)) then 0 else
      terrain (n+1,xs) b.2.1) : ℝ) = Grid.excess x P.P := by
    simp only [Grid.excess,equalCity_iff,desc.parent,members_all,apply_ite Rat.cast,
      Rat.cast_zero,terrain_eq,data]
  rw [canPay,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),h,liveLoss_eq data mark route rows desc]

omit rows desc in
theorem lossCells_spec (cost : edgeVec (n+1) cs = c)
    (hierarchy : Clusters d catalogue) (tree : ReadsTree C branches)
    (family : ListsFamily (ofBands d hn) X) (first : FirstRule (ofBands d hn))
    (U : Piece (n+1)) :
    (∃ E ∈ lossCells (instanceData), members (n+1) E = U) ↔
      ∃ R : d.Region, R.P = U ∧
        Grid.excess x R.P ≤ (HeadSite.Access.actual hn C L hc hK (T:=T) en R).loss := by
  have hj := (identify_spec hierarchy tree).originals cost data
  have frames := inputs_spec (T:=T) (r:=r₀) (M:=𝕄)
    (L:=L) (hc:=hc) (hK:=hK) hj family first
  let a : Audit := (((((n+1,xs),n),𝕄)),Q,amountsOf (paidLinks (n+1,cs,xs)
    (identify (n+1) catalogue branches)),inputs (n+1) n X (paidLinks (n+1,cs,xs)
    (identify (n+1) catalogue branches)))
  change (∃ E ∈ (catalogue.filter (canPay a)).map (fun b => b.2.1),
    members (n+1) E = U) ↔ _
  constructor
  · rintro ⟨E,hE,rfl⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hE
    obtain ⟨hb,test⟩ := List.mem_filter.mp hb
    obtain ⟨R,desc⟩ := hierarchy.sound _ hb
    exact ⟨R,desc.parent.symm,(canPay_iff data mark route frames desc).mp test⟩
  rintro ⟨R,rfl,pass⟩
  obtain ⟨b,hb,desc⟩ := hierarchy.complete R
  exact ⟨b.2.1,List.mem_map.mpr ⟨b,List.mem_filter.mpr
    ⟨hb,(canPay_iff data mark route frames desc).mpr pass⟩,rfl⟩,desc.parent⟩

end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.lossCells_spec
