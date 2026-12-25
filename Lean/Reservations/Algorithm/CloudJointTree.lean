import CloudFlexStaticPast
import CloudJointPrune
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Obtaining the base and both prefix forests from the original tree

A price below the ceiling and a cut of either member imply that
the label belongs to the site's band. A strictly cheaper label cannot
cross a member cell. This allows a scan of the listed sites, without
enumerating the unoccupied integer bands. -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
set_option maxHeartbeats 1450000
set_option maxRecDepth 10800

def blocked (edge : Index) (price limit : ℚ) (line : Line) : Bool :=
  let members := line.1.2.1.1
  let top := line.1.1.2.1
  decide (price < top) && decide (limit ≤ top) &&
    (hit members.1 edge || hit members.2 edge)

abbrev KitData := Vectors × Rows × Rule

def clear (v : Vectors) (lines : List Line) (limit : ℚ) (edge : Index) : Bool :=
  (lines.filter (blocked edge (Receipt.price (Receipt.tariff v) edge) limit)).isEmpty

def root (s : KitData) := s.2.1.filter (clear s.1 s.2.2.2 0)

def retained (v : Vectors) (lines : List Line) (limit : ℚ) (edge : Index) : Bool :=
  decide (Receipt.price (Receipt.tariff v) edge < limit) && clear v lines limit edge

def forest (s : KitData) (limit : ℚ) :=
  mirror (s.2.1.filter (retained s.1 s.2.2.2 limit))

def low (h top : ℚ) := ((1+Column.u)*(1+h)/Column.mu)*top

def strip (h : ℚ) (s : KitData) (a : Sample) : Board.Strip :=
  let top := a.1.2.1
  (a.1.1.2,(Market.vertices s.1.1,forest s top),forest s (low h top))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i : Fin L.m}
  {s : KitData} {l : Line} {k : ℚ} {e : Label (n+1)} {p : Index}

structure TreeAt (W : Realized L T) (code : ℤ ↪ ℕ) (S : Finset (Fin L.m))
    (s : KitData) : Prop where
  count : s.1.1 = n+1
  cost : edgeVec (n+1) s.1.2.1 = c
  mass : edgeVec (n+1) s.1.2.2 = x
  tree : Copies T.val s.2.1
  rows : Book W code S s.2.2

variable (ok : TreeAt W code S s)
include ok

theorem TreeAt.readCost (name : Names e p) :
    (Receipt.price (Receipt.tariff s.1) p:ℝ) = c e := by
  change (Receipt.price (Receipt.tariff (s.1.1,s.1.2.1,s.1.2.2)) p:ℝ) = _
  rw [ok.count,Receipt.quote_value name,Market.vector_cast,ok.cost]

theorem TreeAt.blocked_iff (atRow : At W code i l.1) (name : Names e p) :
    blocked p (Receipt.price (Receipt.tariff s.1) p) k l = true ↔
    i ∈ L.hits e ∧ (k:ℝ) ≤ L.topPrice i := by
  obtain ⟨u,v,rfl,rfl⟩ := name
  have ce := ok.readCost (show Names s(u,v) (u.val,v.val) from ⟨u,v,rfl,rfl⟩)
  simp only [blocked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    hit_spec atRow.left u v, hit_spec atRow.right u v]
  rw [←Rat.cast_lt (K:=ℝ),←Rat.cast_le (K:=ℝ),atRow.price,ce,hits,mem_filter,
    and_iff_right (mem_univ _),d.band_eq]
  constructor
  · rintro ⟨⟨lt,le⟩,touch⟩
    refine ⟨⟨⟨?_,lt⟩,mem_union.mpr touch⟩,le⟩
    by_contra! below
    exact touch.elim ((L.U_cell i).no_cut (d.band_lt.mpr below))
      ((L.V_cell i).no_cut (d.band_lt.mpr below))
  rintro ⟨⟨⟨_,lt⟩,touch⟩,le⟩
  exact ⟨⟨lt,le⟩,mem_union.mp touch⟩

theorem TreeAt.clear_iff (name : Names e p) (k : ℚ) :
    clear s.1 s.2.2.2 k p = true ↔
      L.stage e = 0 ∨ 1.07248769684326*d.band e < (k:ℝ) := by
  obtain ⟨a,eq,data⟩ := ok.rows.listing
  rw [clear,List.isEmpty_iff,eq]
  constructor
  · intro yes
    rcases L.stage_cases e with zero|⟨i,iStage⟩
    · exact .inl zero
    right
    obtain ⟨band,touch⟩ := (L.stage_spec iStage).1
    rw [band,←d.succ]
    by_contra! lo
    have bad : a i ∈ ((List.finRange L.m).map a).filter
        (blocked p (Receipt.price (Receipt.tariff s.1) p) k) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem (by simp),
        (ok.blocked_iff (data i).1 name).mpr ⟨mem_filter.mpr ⟨mem_univ _,band,touch⟩,lo⟩⟩
    simp [yes] at bad
  intro cond
  by_contra ne
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨aMem,blocked⟩ := List.mem_filter.mp hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp aMem
  obtain ⟨hit,lo⟩ := (ok.blocked_iff (data j).1 name).mp blocked
  rcases cond with zero|lt
  · have late := L.stage_hit hit
    omega
  rw [(mem_filter.mp hit).2.1,←d.succ] at lt
  exact lo.not_gt lt

omit ok in
theorem filter_tree {m : ℕ} {G : Multiset (Label m)} {q : Rows}
    (base : Copies G q) {a : Index → Bool} {f : Label m → Prop} [DecidablePred f]
    (same : ∀ e p, Names e p → (a p = true ↔ f e)) :
    Copies (G.filter f) (q.filter a) := by
  induction base with
  | nil => simp;exact .nil
  | cons u v _ ih =>
    have test := same s(u,v) (u.val,v.val) ⟨u,v,rfl,rfl⟩
    by_cases h : f s(u,v)
    · simpa only [Multiset.filter_cons_of_pos _ h,List.filter_cons_of_pos (test.mpr h)]
        using Copies.cons u v ih
    simpa only [Multiset.filter_cons_of_neg _ h,List.filter_cons_of_neg (mt test.mp h)]
      using ih

theorem TreeAt.root_spec : Copies W.baseTree.val (root s) := by
  rw [W.tree_base_eq,filter_val]
  apply filter_tree ok.tree
  intro e p name
  rw [ok.clear_iff name]
  refine ⟨?_,Or.inl⟩
  rintro (h|lt)
  · exact h
  rcases L.stage_cases e with h|⟨i,stage⟩
  · exact h
  rw [(L.stage_spec stage).1.1,←d.succ,Rat.cast_zero] at lt
  exact False.elim ((d.positive _).not_gt lt)

theorem TreeAt.forest_spec (hT : Bands.Greedy L.priorityKey T) (k : ℚ) :
    Records (T ∩ L.lowPrefix (k:ℝ)) (forest s k) := by
  have same : T ∩ L.lowPrefix (k:ℝ) =
      T.filter (fun e => c e < (k:ℝ) ∧
        (L.stage e = 0 ∨ 1.07248769684326*d.band e < (k:ℝ))) := by
    ext e
    simp only [mem_inter,lowPrefix,RecursiveTSP.Price.low,mem_filter]
    apply and_congr_right
    intro he
    exact and_congr (and_iff_right (subset_edgeFinset_of_isSpanningTree hT.tree he)) .rfl
  rw [same]
  apply Copies.treeRecords
  rw [filter_val]
  apply filter_tree ok.tree
  intro e p name
  rw [retained,Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),ok.readCost name,
    ok.clear_iff name]
end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.TreeAt.root_spec
#print axioms Reservations.Paper.Cable.OldRows.TreeAt.forest_spec
