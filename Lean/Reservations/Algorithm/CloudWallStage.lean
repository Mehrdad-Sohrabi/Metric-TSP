import CloudWallPrefixTime
import CloudWallCapBalance
import CloudKeepMeasuresTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Identifying the last scheduled endpoint touched by an edge -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

def later (s : Sample) (e : Index) (b : Sample) :=
  decide (s.1.1.1 < b.1.1.1) && blocks s e b

def chargedHere (A : List Sample) (s : Sample) (price cost : ℚ) (e : Index) :=
  decide (price ≤ cost) && decide (cost < s.1.2.1) &&
    blocks s e s && (A.filter (later s e)).isEmpty

def lineBill (A : List Sample) (s : Sample) (p : ℚ) (tree : Rows) (v : Vectors) (e : Index) :=
  let a := edgeEntry v.1 v.2.1 e.1 e.2
  let y := edgeEntry v.1 v.2.2 e.1 e.2
  if chargedHere A s p a e then Due.bill p a y (tree.contains e) else 0

def surplus (A : List Sample) (s : Sample) (p : ℚ) (tree : Rows) (v : Vectors) :=
  ((edgePairs v.1).map (lineBill A s p tree v)).sum

def quotation (v : Vectors) (s : Sample) (p : ℚ) : Due.Four :=
  let tariff := Receipt.tariff v
  (p,Receipt.price tariff s.2.2.1,Receipt.price tariff s.2.2.2.1,Receipt.price tariff s.2.2.2.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {i j : Fin L.m}
  {A : List Sample} {s b : Sample} {e : Label (n+1)}
  {v : Vectors} {p a : ℚ} {tree : Rows}

theorem billed_iff (valid : e ∈ TSPGap.edgeFinset (n+1)) :
    e ∈ L.allBills i ↔ L.price i ≤ c e ∧ c e < L.topPrice i ∧ e ∈ L.touches i ∧
      ∀ j, i < j → (L.site j).level = (L.site i).level → e ∉ L.touches j := by
  rw [allBills,mem_filter,and_iff_right valid]
  constructor
  · intro stage
    obtain ⟨band,touch⟩ := (L.stage_spec stage).1
    obtain ⟨low,high⟩ := d.band_eq.mp band
    refine ⟨low,high,touch,?_⟩
    intro j lt eq other
    have hj : j ∈ L.hits e := mem_filter.mpr ⟨mem_univ _,by rw [eq];exact band,other⟩
    unfold Bands.Schedules.stage at stage
    rw [dite_eq_left (show (L.hits e).Nonempty from ⟨j,hj⟩)] at stage
    have h : (L.hits e).max' ⟨j,hj⟩ = i := Fin.ext (Nat.succ.inj stage)
    exact lt.not_ge (h ▸ le_max' _ _ hj)
  rintro ⟨low,high,touch,avoid⟩
  have band : d.band e = d.s (L.site i).level := d.band_eq.mpr ⟨low,high⟩
  have hi : i ∈ L.hits e := mem_filter.mpr ⟨mem_univ _,band,touch⟩
  have h : (L.hits e).max' ⟨i,hi⟩ = i := by
    refine le_antisymm (le_of_not_gt ?_) (le_max' _ _ hi)
    intro lt
    obtain ⟨eq,m⟩ := (mem_filter.mp ((L.hits e).max'_mem ⟨i,hi⟩)).2
    exact avoid _ lt (d.strict_price.injective (eq.symm.trans band)) m
  rw [stage,dite_eq_left (show (L.hits e).Nonempty from ⟨i,hi⟩),h]

theorem later_iff (f : At W code i s) (g : At W code j b) (u w : Fin (n+1)) :
    later s (u.val,w.val) b = true ↔ i < j ∧
    (L.site j).level = (L.site i).level ∧ s(u,w) ∈ L.touches j := by
  rw [later,Bool.and_eq_true,decide_eq_true_eq,f.rank,g.rank,blocks_iff f g]
  rfl

theorem Listing.lastAt (ok : Listing W code A) (f : At W code i s) (u w : Fin (n+1)) :
    (A.filter (later s (u.val,w.val))).isEmpty = true ↔
      ∀ j, i < j → (L.site j).level = (L.site i).level → s(u,w) ∉ L.touches j := by
  obtain ⟨m,eq,rows⟩ := ok.listing
  rw [eq,List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · intro h j lt level hit
    exact h (m j) (List.mem_map_of_mem (by simp)) ((later_iff f (rows j) u w).mpr ⟨lt,level,hit⟩)
  intro h b hb t
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨lt,level,hit⟩ := (later_iff f (rows j) u w).mp t
  exact h j lt level hit

theorem Listing.charged_iff (ok : Listing W code A) (f : At W code i s) (u w : Fin (n+1))
    (ne : u ≠ w) (rate : (p:ℝ) = L.price i) (cost : (a:ℝ) = c s(u,w)) :
    chargedHere A s p a (u.val,w.val) = true ↔ s(u,w) ∈ L.allBills i := by
  have valid : s(u,w) ∈ TSPGap.edgeFinset (n+1) := by simp [TSPGap.edgeFinset,ne]
  simp only [chargedHere,Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),
    ← Rat.cast_lt (K:=ℝ),rate,cost,f.price,blocks_iff f f,ok.lastAt f,billed_iff valid,
    true_and,and_assoc]

theorem At.quotation (f : At W code i s) (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c)
    (rate : (p:ℝ) = L.price i) : Due.Quoted W i (OldRows.quotation v s p) := by
  obtain ⟨m,cs,xs⟩ := v
  change m = n+1 at sz
  change edgeVec (n+1) cs = c at cost
  subst m
  refine ⟨rate,?_,?_,?_⟩
  · simp only [OldRows.quotation,Receipt.quote_value f.link,Market.vector_cast,cost]
  · simp only [OldRows.quotation,Receipt.quote_value f.mate,Market.vector_cast,cost]
  · simp only [OldRows.quotation,Receipt.quote_value f.alt,Market.vector_cast,cost]

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Listing.charged_iff
#print axioms Reservations.Paper.Cable.OldRows.At.quotation
