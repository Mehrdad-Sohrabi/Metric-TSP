import CloudKeepSearchRow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Rational quotations and minimization on the labels of a child adjacency -/
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap RecursiveTSP RecursiveTSP.Price
open Paths.Search Paths.Polygon.Problem Bands Region.Schedule
open SmallCut MetricTSP Flex Flex.Measure
set_option maxHeartbeats 2000000
set_option maxRecDepth 8800

abbrev Item := Rate × Arc
abbrev Ledger := List (ℚ × Cells)
abbrev Lot := Item × Ledger × Bool

def sale (v : Item) := (edgePairs v.1.1.1).filter (acrossRow (0,v.2))

def winner (v : Item) (f : Index → ℚ) :=
  let Z := sale v
  (Z.filter fun i => (Z.filter fun j => decide (f j < f i)).isEmpty).headD (0,0)

def first (v : Item) (e : Index) :=
  edgeEntry v.1.1.1 v.1.1.2.1 e.1 e.2

def flat (v : Item) (e : Index) :=
  min Column.rho (first v e / v.1.2 - 1)

def unit (v : Item) (e : Index) :=
  edgeEntry v.1.1.1 v.1.1.2.2 e.1 e.2 * flat v e

def mean (v : Item) := ((sale v).map (unit v)).sum / pair v.1.1 v.2

def lowerOne (t : ℚ) (e : Index) (W : Cell) :=
  if W.contains e.1 || W.contains e.2 then t else 0

def lowerGroup (s : ℚ) (e : Index) (v : ℚ × Cells) :=
  if v.1 < s then (v.2.map (lowerOne v.1 e)).sum else 0

def retained (s : ℚ) (M : Ledger) (e : Index) :=
  Column.B * ((M.map (lowerGroup s e)).sum / s)

def surcharge (v : Lot) (e : Index) :=
  max 0 (first v.1 e / v.1.1.2 - Column.mu) + retained v.1.1.2 v.2.1 e

def total (v : Lot) (e : Index) := flat v.1 e + surcharge v e

def raw (v : Lot) (e : Index) :=
  if v.2.2 then (1-Paths.Price.η)*flat v.1 e + surcharge v e else total v e

def cap := Column.rho + Column.chi * Column.B

def capped (v : Lot) := min cap (raw v (winner v.1 (raw v)))

def buy (v : Lot) (locked : Bool) :=
  if locked then winner v.1 (total v)
  else if capped v < cap then winner v.1 (raw v) else winner v.1 (first v.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {e : Label q.final.card}
    {v : Item} {w : Lot} {i j : Fin q.final.card}

structure LotFor (q : Region.Schedule R R.children) (e : Label q.final.card) (v : Item) : Prop where
  size : v.1.1.1 = n
  metric : edgeVec n v.1.1.2.1 = c
  solution : edgeVec n v.1.1.2.2 = x
  level : (v.1.2 : ℝ) = R.price
  face : ∃ i j, e = s(i,j) ∧ members n v.2.1 = q.U i ∧ members n v.2.2 = q.U j
  adj : e ∈ q.F

theorem LotFor.across (h : LotFor q e v) (i j : Fin n) :
    acrossRow (0,v.2) (i.val,j.val) = true ↔ s(i,j) ∈ labels q.U e := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.face
  simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    ← mem_members (i:=i),← mem_members (i:=j),labels,Sym2.lift_mk,
    mem_betweenEdges_pair,ha,hb]

theorem LotFor.distinct (h : LotFor q e v) {i j : Fin n}
    (hb : s(i,j) ∈ labels q.U e) : i ≠ j := by
  obtain ⟨a,b,rfl,_,_⟩ := h.face
  have sep := disjoint_left.mp (q.adjacency_apart a b h.adj)
  rintro rfl
  rcases mem_betweenEdges_pair.mp hb with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact sep ha hb
  exact sep hb ha

theorem LotFor.sale_iff (h : LotFor q e v) (a : Index) :
    a ∈ sale v ↔ ∃ i j : Fin n, a = (i.val,j.val) ∧ i < j ∧ s(i,j) ∈ labels q.U e := by
  rw [sale,List.mem_filter,h.size]
  constructor
  · rintro ⟨hit,ac⟩
    obtain ⟨lt,hi⟩ := mem_edgePairs_prod.mp hit
    exact ⟨⟨a.1,lt.trans hi⟩,⟨a.2,hi⟩,rfl,lt,(h.across _ _).mp ac⟩
  rintro ⟨i,j,rfl,lt,hit⟩
  exact ⟨mem_edgePairs_prod.mpr ⟨lt,j.isLt⟩,(h.across _ _).mpr hit⟩

theorem LotFor.occurs (h : LotFor q e v) {b : Label n} (hb : b ∈ labels q.U e) :
    ∃ i j : Fin n, (i.val,j.val) ∈ sale v ∧ b = s(i,j) := by
  induction b using Sym2.ind with
  | _ i j =>
    rcases lt_or_gt_of_ne (h.distinct hb) with lt|lt
    · exact ⟨i,j,(h.sale_iff _).mpr ⟨i,j,rfl,lt,hb⟩,rfl⟩
    exact ⟨j,i,(h.sale_iff _).mpr ⟨j,i,rfl,lt,by rwa [Sym2.eq_swap]⟩,Sym2.eq_swap⟩

theorem LotFor.best (h : LotFor q e v) (f : Index → ℚ) (z : Vec n)
    (repr : ∀ i j : Fin n, (f (i.val,j.val) : ℝ) = z s(i,j)) :
    ∃ i j : Fin n, winner v f = (i.val,j.val) ∧ s(i,j) ∈ labels q.U e ∧
      ∀ b ∈ labels q.U e, z s(i,j) ≤ z b := by
  let A := (sale v).filter fun i => ((sale v).filter fun j => decide (f j < f i)).isEmpty
  have test (a : Index) : a ∈ A ↔ a ∈ sale v ∧ ∀ b ∈ sale v, f a ≤ f b := by
    simp [A,List.filter_eq_nil_iff]
  obtain ⟨b,hb,_⟩ := q.label_upper h.adj
  obtain ⟨i₀,j₀,ha,_⟩ := h.occurs hb
  obtain ⟨t,ht,lo⟩ := exists_min_image (sale v).toFinset f ⟨_,List.mem_toFinset.mpr ha⟩
  have mt := (test t).mpr ⟨List.mem_toFinset.mp ht,fun b hb => lo b (List.mem_toFinset.mpr hb)⟩
  have ok : winner v f ∈ A := by
    change A.headD (0,0) ∈ A
    cases eq : A with
    | nil => simp [eq] at mt
    | cons => simp
  obtain ⟨win,lowest⟩ := (test _).mp ok
  obtain ⟨i,j,eq,_,hb⟩ := (h.sale_iff _).mp win
  refine ⟨i,j,eq,hb,?_⟩
  intro b hh
  obtain ⟨u,v,he,rfl⟩ := h.occurs hh
  rw [← repr,← repr,← eq,Rat.cast_le]
  exact lowest _ he
theorem LotFor.mass (h : LotFor q e v) :
    (pair v.1.1 v.2 : ℝ) = Incidence.mass x q.U e := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.face
  have hw : v.1.1 = (n,v.1.1.2.1,v.1.1.2.2) := Prod.ext h.size rfl
  rw [hw,pair_eq h.solution _ (by rw [ha,hb];exact q.adjacency_apart a b h.adj),ha,hb]
  rfl

theorem LotFor.first_eq (h : LotFor q e v) (a b : Fin n) :
    (first v (a.val,b.val):ℝ) = c s(a,b) := by rw [first,h.size,← h.metric];rfl

theorem LotFor.flat_eq (h : LotFor q e v) (S : q.PriceSeed) (a b : Fin n) :
    (flat v (a.val,b.val):ℝ) = S.book.a s(a,b) := by
  rw [flat,Rat.cast_min,Rat.cast_sub,Rat.cast_div,h.first_eq,h.level,Rat.cast_one]
  rfl

theorem LotFor.mean_eq (h : LotFor q e v) (S : q.PriceSeed) :
    (mean v : ℝ) = S.book.average x e := by
  rw [mean,Rat.cast_div,h.mass,Book.average]
  apply congrArg (· / Incidence.mass x q.U e)
  have sub : labels q.U e ⊆ completeEdges (Fin n) := by
    intro b hb
    induction b using Sym2.ind with
    | _ i j => simpa [completeEdges] using h.distinct hb
  have eq : (completeEdges (Fin n)).filter (fun b => b ∈ labels q.U e) = labels q.U e := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  conv_rhs => rw [← eq,sum_filter,sum_completeEdges_eq_sum_fin_edgePairs n,
    ← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  have filtereq (K : List Index) :
      ((K.filter (acrossRow (0,v.2))).map (unit v)).sum =
        (K.map fun b => if acrossRow (0,v.2) b then unit v b else 0).sum := by
    induction K with
    | nil => simp
    | cons b K ih => cases hv : acrossRow (0,v.2) b <;> simp [hv,ih]
  rw [sale,h.size,filtereq,rat_sum,List.map_map]
  conv_lhs => rw [← List.map_get_finRange (edgePairs n)]
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have b := mem_edgePairs_prod.mp (List.get_mem (edgePairs n) j)
  let u : Fin n := ⟨_,b.1.trans b.2⟩
  let z : Fin n := ⟨_,b.2⟩
  change ((if acrossRow (0,v.2) (u.val,z.val) then unit v (u.val,z.val) else 0:ℚ):ℝ) =
    if s(u,z) ∈ labels q.U e then x s(u,z)*S.book.a s(u,z) else 0
  rw [apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,unit,Rat.cast_mul,h.flat_eq S,h.size,← congrFun h.solution s(u,z)]
  exact if_congr (h.across u z) rfl rfl

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.LotFor.mean_eq
