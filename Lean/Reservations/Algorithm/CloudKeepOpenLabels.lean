import CloudFlexWalk
import CloudKeepPrimary
import CloudKeepQuoteBuy
import CloudBlockPrincipal
import Reservations.PathSearchReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing the principal labels and both parity menus -/
namespace Reservations.Paper.Basis.Pairs
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Laminar
open Bands Region Region.Step Region.Schedule Schedules Grid Route Residual Paths.Pairs
open Paper.Cable Flex Flex.Measure SmallCut MetricTSP
open ScanPrice
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

abbrev Offer := Item × ScanPrice.Ledger

def mateFee (z : Offer) (e : Index) :=
  first z.1 e + z.1.1.2 * retained z.1.1.2 z.2 e

def takeMate (z : Offer) :=
  let a := winner z.1 (mateFee z)
  let b := winner z.1 (first z.1)
  if mateFee z a - Column.B * z.1.1.2 ≤ first z.1 b then a else b

def menus (v : Rate) (M : ScanPrice.Ledger) (p : Location) : Form × Form :=
  let left := (v,p.1.1,p.2.2.flatten)
  let right := (v,p.1.2,p.2.2.flatten)
  let b := winner left (first left)
  let a := takeMate ((v,p.1),M)
  let t := winner right (first right)
  let m := sale left
  ((a,b,p.1.1,m),(t,b,p.1.1,m ++ sale (v,p.1)))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {R : d.Region} {cs xs : List ℚ} {s : ℚ}
    {p : Location} {t : Region.Step n} {M : ScanPrice.Ledger}
    {a : Item} {U V : Piece n}

structure MarketFor (U V : Piece n) (a : Item) : Prop where
  size : a.1.1.1 = n
  u : members n a.2.1 = U
  v : members n a.2.2 = V
  sep : Disjoint U V
  hit : (betweenEdges U V).Nonempty

theorem MarketFor.distinct (h : MarketFor U V a) {i j : Fin n}
    (hb : s(i,j) ∈ betweenEdges U V) : i ≠ j := by
  rintro rfl
  rcases mem_betweenEdges_pair.mp hb with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    exact disjoint_left.mp h.sep hu hv

theorem MarketFor.sale_iff (h : MarketFor U V a) (i j : Fin n) :
    (i.val,j.val) ∈ sale a ↔ i < j ∧ s(i,j) ∈ betweenEdges U V := by
  rw [sale,List.mem_filter,h.size,mem_edgePairs_prod,and_iff_left j.isLt]
  simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    ← mem_members (i:=i),← mem_members (i:=j),h.u,h.v,mem_betweenEdges_pair]
  rfl

theorem MarketFor.menu (h : MarketFor U V a) :
    Marks (betweenEdges U V) (sale a) := by
  intro i j
  rw [h.sale_iff,h.sale_iff,Sym2.eq_swap (a:=j)]
  constructor
  · exact fun p => p.elim And.right And.right
  intro e
  exact (lt_or_gt_of_ne (h.distinct e)).imp (fun lt => ⟨lt,e⟩) (fun lt => ⟨lt,e⟩)

theorem MarketFor.occurs (h : MarketFor U V a) {b : Label n} (hb : b ∈ betweenEdges U V) :
    ∃ i j : Fin n, (i.val,j.val) ∈ sale a ∧ b = s(i,j) := by
  induction b using Sym2.ind with
  | _ i j =>
    rcases (h.menu i j).mpr hb with he|he
    · exact ⟨i,j,he,rfl⟩
    exact ⟨j,i,he,Sym2.eq_swap⟩

theorem MarketFor.cheapest (h : MarketFor U V a) (f : Index → ℚ) (z : Vec n)
    (repr : ∀ i j : Fin n, (f (i.val,j.val) : ℝ) = z s(i,j)) :
    ∃ b ∈ betweenEdges U V, Names b (winner a f) ∧
      (f (winner a f) : ℝ) = z b ∧ ∀ e ∈ betweenEdges U V, z b ≤ z e := by
  let A := (sale a).filter fun i => ((sale a).filter fun j => decide (f j < f i)).isEmpty
  have test (t : Index) : t ∈ A ↔ t ∈ sale a ∧ ∀ b ∈ sale a, f t ≤ f b := by
    simp [A,List.filter_eq_nil_iff]
  obtain ⟨b,hb⟩ := h.hit
  obtain ⟨_,_,ha,_⟩ := h.occurs hb
  obtain ⟨t,ht,lo⟩ := exists_min_image (sale a).toFinset f ⟨_,List.mem_toFinset.mpr ha⟩
  have mt := (test t).mpr ⟨List.mem_toFinset.mp ht,fun b hb => lo b (List.mem_toFinset.mpr hb)⟩
  have ok : winner a f ∈ A := by
    change A.headD (0,0) ∈ A
    cases eq : A with
    | nil => simp [eq] at mt
    | cons => simp
  obtain ⟨win,lowest⟩ := (test _).mp ok
  have range := (List.mem_filter.mp win).1
  rw [h.size] at range
  obtain ⟨lt,hi⟩ := mem_edgePairs_prod.mp range
  let i : Fin n := ⟨_,lt.trans hi⟩
  let j : Fin n := ⟨_,hi⟩
  have edge := ((h.sale_iff i j).mp win).2
  have eq : winner a f = (i.val,j.val) := rfl
  refine ⟨s(i,j),edge,⟨i,j,rfl,eq⟩,repr i j,?_⟩
  intro b hh
  obtain ⟨u,v,he,rfl⟩ := h.occurs hh
  rw [← repr,← repr,← eq,Rat.cast_le]
  exact lowest _ he

local notation "v₀" => ((n,cs,xs),s)

theorem original (h : Context R cs xs s) (a : Arc) (i j : Fin n) :
    (first (v₀,a) (i.val,j.val):ℝ) = c s(i,j) :=
  by rw [← h.metric];rfl

theorem mate_spec (h : Context R cs xs s) (hp : AtStep t p)
    (ha : t.Available R) (hm : LedgerFor (L.quoted (Grid.PriceFamily.paperChords L) R) s M) :
    ∃ b ∈ betweenEdges t.U t.V, Names b (takeMate ((v₀,p.1),M)) ∧
      ∃ D : Edges n, D ≤ {b} ∧ c b + L.markBalance R D = L.adjustedMate R t := by
  obtain ⟨b,hb,_⟩ := find_label ha.adj
  have valid : MarketFor t.U t.V (v₀,p.1) := ⟨rfl,hp.first,hp.second,disjoint_uv ha,b,hb⟩
  have w (i j : Fin n) :
      (mateFee ((v₀,p.1),M) (i.val,j.val):ℝ) = c s(i,j) + L.pairFee R s(i,j) := by
    rw [mateFee,Rat.cast_add,Rat.cast_mul,original h p.1,h.level,hm]
    rfl
  obtain ⟨a,ha',na,ca,la⟩ := valid.cheapest _ (fun e => c e + L.pairFee R e) w
  obtain ⟨b,hb',nb,cb,lb⟩ := valid.cheapest _ c (original h p.1)
  rw [takeMate,adjustedMate,mateTracked,mateCost,mateCost,
    Bands.least_eq (c:=fun e => c e + L.pairFee R e) ha' la,Bands.least_eq hb' lb]
  split
  next hle =>
    rw [← Rat.cast_le (K:=ℝ),Rat.cast_sub,Rat.cast_mul,h.level,ca,cb] at hle
    rw [min_eq_left hle]
    exact ⟨a,ha',na,{a},le_rfl,by simp [markBalance,RecursiveTSP.Pricing.cost,add_sub_assoc]⟩
  next hn =>
    rw [← Rat.cast_le (K:=ℝ),Rat.cast_sub,Rat.cast_mul,h.level,ca,cb] at hn
    rw [min_eq_right (le_of_not_ge hn)]
    exact ⟨b,hb',nb,0,by simp,by simp [markBalance,RecursiveTSP.Pricing.cost]⟩

theorem flatten_eq (K : Cells) : members n K.flatten = (reads n K).biUnion id := by
  ext i
  simp only [mem_members,List.mem_flatten,reads,mem_biUnion,List.mem_toFinset,List.mem_map,id_eq]
  constructor
  · rintro ⟨U,hU,hu⟩
    exact ⟨_,⟨U,hU,rfl⟩,mem_members.mpr hu⟩
  rintro ⟨_,⟨U,hU,rfl⟩,hu⟩
  exact ⟨U,hU,mem_members.mp hu⟩

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.mate_spec
