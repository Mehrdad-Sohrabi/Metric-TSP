import CloudWallPioneerTime
import CloudJointMateTime
import CloudWallPrefixTime
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! For every active site and each child with positive large-end weight,
record the level, point, order, contracted part and actual prefix. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable
open Spokes Cable.OldRows
set_option maxHeartbeats 700000
set_option maxRecDepth 10800

abbrev Trial := OldRows.Program × ℚ
abbrev Entry := (Mate.Contact × ℚ × ℕ) × (Cell × Cell) × Rows × Bool × ℚ

def fee (p z : ℚ) := max 0 (z/p-1-Column.u)/(1+Column.u)
def cityMin (n : ℕ) (U : Cell) := (points n U).getD 0 0

def atRow (b : Trial) (s : OldRows.Sample) :=
  (arranged b.1.2).getD s.1.1.1 default

def actual (b : Trial) (s : OldRows.Sample) :=
  let g := atRow b s
  if selected g then distinctCells b.1.1.1.1 (charged (arranged b.1.2) g) else []

def form (b : Trial) (s : OldRows.Sample) (U : Cell) : Entry :=
  let g := atRow b s
  let v := b.1.1.1
  let l := g.1.2
  let p := pioneer v U (greater g)
  let a := ask v p
  let t := limit l b.2
  let G := OldRows.lower v (OldRows.sequence b.1.2) s t
  (((l,s.1.1.1,p),fee l a,cityMin v.1 U),
    (U,PathBoard.span v.1 G U),G,decide (a < t),largePart g U)

def entries (b : Trial) :=
  (OldRows.sequence b.1.2).flatMap fun s => (actual b s).map (form b s)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {b : Trial} {rx : RationalData x} {h : ℝ} {s : OldRows.Sample}
  {i : Fin L.m} {j : ℤ} {U : Cell} {A : Board L j} {e : Edge L}
  {hh : h ∈ Set.Ioc 0 0.07204}

structure Fits (A : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (e : Edge L) (a : Entry) : Prop where
  mem : e ∈ A.P.contacts
  level : (a.1.1.1:ℝ) = d.s j
  site : a.1.1.2.1 = e.1.val
  label : a.1.1.2.2 = names (A.point e)
  premium : (a.1.2.1:ℝ) = A.premium e
  key : a.1.2.2 = Incidence.pieceIndex e.2
  child : members (n+1) a.2.1.1 = e.2
  chamber : members (n+1) a.2.1.2 = part L (ceiling d j h) e.2
  graph : Records (L.lowPrefix (ceiling d j h)) a.2.2.1
  cheap : a.2.2.2.1 = true ↔ e ∈ (A.data hh).below
  weight : (a.2.2.2.2:ℝ) = A.amount e

theorem cityMin_eq (m : ℕ) (V : Cell) (live : (members m V).Nonempty) :
    cityMin m V = Incidence.pieceIndex (members m V) := by
  let K := members m V
  let i := K.min' live
  have hi : i ∈ K := min'_mem _ _
  have hit : i.val ∈ points m V := List.mem_filter.mpr
    ⟨List.mem_range.mpr i.isLt,List.contains_iff_mem.mpr (mem_members.mp hi)⟩
  have sorted : (points m V).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have bound (j : ℕ) (hj : j ∈ points m V) : i.val ≤ j := by
    obtain ⟨lt,mem⟩ := List.mem_filter.mp hj
    exact K.min'_le ⟨j,List.mem_range.mp lt⟩ (mem_members.mpr (List.contains_iff_mem.mp mem))
  rw [Incidence.pieceIndex,dite_eq_left live]
  change (points m V).getD 0 0 = i.val
  generalize points m V = l at sorted bound hit ⊢
  cases l with
  | nil => contradiction
  | cons a l =>
    have le := bound a (List.mem_cons_self ..)
    change a = _
    rcases List.mem_cons.mp hit with e|e
    · exact e.symm
    exact (((List.pairwise_cons.mp sorted).1 _ e).le).antisymm le

theorem cheap_iff (hc : IsMetric c) (he : e ∈ A.P.contacts)
    (hh : h ∈ Set.Ioc 0 0.07204) :
    c (A.label e) < ceiling d j h ↔ e ∈ (A.data hh).below := by
  have lb : Windows.floorPrice d j < ceiling d j h :=
    lt_mul_of_one_lt_right (Windows.floor_pos d j) (by linarith only [hh.1])
  have cmp := Windows.threshold_clipped d hc lb (window d j hh).2 (A.label e)
  change c (A.label e) < ceiling d j h ↔
    e ∈ A.P.contacts.filter (fun a => A.premium a < h)
  rw [mem_filter,and_iff_right he,←not_le,←cmp,not_le,A.exact_price he,ceiling,
    mul_lt_mul_iff_right₀ (Windows.floor_pos d j),add_lt_add_iff_left]

attribute [local irreducible] charged selected arranged OldRows.sequence
attribute [local irreducible] limit largePart ask pioneer PathBoard.span OldRows.lower greater
variable (ok : OldRows.Good W b.1) (atS : OldRows.At W (OldRows.code L) i s)
include ok atS

theorem atRow_spec : Snapshot L i (atRow b s) := by
  have ord : Ordered L (arranged b.1.2) := ⟨ok.table.arranged⟩
  rw [atRow,atS.rank]
  exact ord.atIndex i

attribute [local irreducible] atRow

theorem actual_iff (rx : RationalData x) (V : Piece (n+1)) :
    V ∈ reads (n+1) (actual b s) ↔
      i ∈ Assembly.Discount.activeSpokes L rx ∧ V ∈ Assembly.Discount.children L i := by
  have ord : Ordered L (arranged b.1.2) := ⟨ok.table.arranged⟩
  have v := atRow_spec ok atS
  simp only [actual]
  rw [← Valid.selected_iff v rx,← Valid.charged_eq v ord.summaries,ok.count]
  by_cases sel : selected (atRow b s) = true
  · simp only [sel,↓reduceIte,true_and,reads,List.mem_toFinset,distinctCells,
      (distinct_spec (n+1) (charged (arranged b.1.2) (atRow b s)) [] (by simp)).2 V,List.map_nil,List.not_mem_nil,or_false]
  simp [sel,reads]

attribute [local irreducible] actual

theorem form_spec (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (hh : h ∈ Set.Ioc 0 0.07204)
    (sim : Simulates d (Assembly.Discount.levels L rx) h b.2) (hu : U ∈ actual b s) :
    Fits (board L rx full (L.site i).level) hh (i,members (n+1) U) (form b s U) := by
  let j := (L.site i).level
  let e : Edge L := (i,members (n+1) U)
  let A := board L rx full j
  let v := b.1.1.1
  let g := atRow b s
  obtain ⟨hi,hU⟩ := (actual_iff ok atS rx _).mp (reads_iff.mpr ⟨_,hu,rfl⟩)
  have mem : j ∈ Assembly.Discount.levels L rx := mem_image_of_mem _ hi
  have he : e ∈ A.P.contacts := A.P.mem_contacts.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,hU⟩
  have snap := atRow_spec ok atS
  have rate : (g.1.2:ℝ) = d.s j := snap.ctx.level
  have name : pioneer v U (greater g) = names (A.point e) :=
    pioneer_spec (v:=v) (U:=U) (V:=greater g) ok.count ok.cost he rfl snap.greater_eq
  have paid : (ask v (pioneer v U (greater g)):ℝ) = c (A.label e) := by
    rw [name]
    exact price_name (v:=v) ok.count ok.cost (A.point e)
  have graph := simulated_prefix ok hh sim (i:=i) rfl mem rate atS
  dsimp only [form]
  refine ⟨he,rate,atS.rank,name,?_,?_,rfl,?_,graph,?_,?_⟩
  · change (fee g.1.2 (ask v (pioneer v U (greater g))):ℝ) = A.premium e
    rw [fee,Rat.cast_div,Rat.cast_max,Rat.cast_sub,Rat.cast_sub,Rat.cast_div,
        Rat.cast_add,Rat.cast_zero,Rat.cast_one,paid,rate,(A.point_spec he).2.2.1]
    rfl
  · change cityMin b.1.1.1.1 U = _
    rw [ok.count]
    exact cityMin_eq _ _ (A.cell he).nonempty
  · rw [ok.count]
    exact PathBoard.span_eq (i:=i) (window _ _ hh) graph (A.cell he)
      (fun _ => mem_members.symm)
  · change decide (ask v (pioneer v U (greater g)) < limit g.1.2 b.2) = true ↔ _
    rw [decide_eq_true_eq,←Rat.cast_lt (K:=ℝ),paid,←(sim _ mem g.1.2 rate _).1]
    exact cheap_iff hc he hh
  · have final : members (n+1) U ∈ (L.localPlan (L.site i)).final := A.stays e he
    exact snap.largePart_eq (U:=U) final

end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.form_spec
