import CloudFlexStaticPreTime
import Reservations.SiteTodayGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering the low prefix at any public threshold in a site's band -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500

def blocks (s : Sample) (e : Index) (b : Sample) :=
  decide (b.1.1.2 = s.1.1.2) &&
    (hit b.2.1.1.1 e || hit b.2.1.1.2 e)

def opens (v : Vectors) (A : List Sample) (s : Sample) (q : ℚ) (e : Index) :=
  !(decide (e.1 = e.2)) &&
    (decide (Receipt.price (Receipt.tariff v) e < q) && (A.filter (blocks s e)).isEmpty)

def lower (v : Vectors) (A : List Sample) (s : Sample) (q : ℚ) : Rows :=
  (Receipt.pairs (List.range v.1) (List.range v.1)).filter (opens v A s q)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i j : Fin L.m}
  {A : List Sample} {s b : Sample} {e : Label (n+1)}
  {v : Vectors} {K : List ℕ}

  {t : ℝ} {q : ℚ}

theorem prefix_iff (band : Assembly.Discount.Cutoff.Band d (L.site i).level t) :
    e ∈ L.lowPrefix t ↔ e ∈ TSPGap.edgeFinset (n+1) ∧ c e < t ∧
      ∀ j, (L.site j).level = (L.site i).level → e ∉ L.touches j := by
  constructor
  · intro h
    exact ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp (mem_filter.mp h).1).2,
      fun _ eq => L.prefix_avoids (band.active eq) h⟩
  rintro ⟨valid,price,avoid⟩
  rcases lt_or_ge (c e) (d.s (L.site i).level) with lt|ge
  · exact L.lower_prefix (band.active (i:=i) rfl) (mem_filter.mpr ⟨valid,lt⟩)
  have level := d.band_eq.mpr ⟨ge,price.trans_le band.2⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨valid,price⟩,.inl ?_⟩
  rcases L.stage_cases e with eq|⟨j,eq⟩
  · exact eq
  obtain ⟨bj,touch⟩ := (L.stage_spec eq).1
  exact (avoid j (d.strict_price.injective (bj.symm.trans level)) touch).elim

theorem blocks_iff (f : At W code i s) (g : At W code j b) (u w : Fin (n+1)) :
    blocks s (u.val,w.val) b = true ↔ (L.site j).level = (L.site i).level ∧ s(u,w) ∈ L.touches j := by
  simp only [blocks,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,g.level,f.level,code.injective.eq_iff,
    hit_spec g.left,hit_spec g.right,touches,mem_union]

theorem Listing.clearance (ok : Listing W code A) (f : At W code i s) (u w : Fin (n+1)) :
    (A.filter (blocks s (u.val,w.val))).isEmpty = true ↔
      ∀ j, (L.site j).level = (L.site i).level → s(u,w) ∉ L.touches j := by
  obtain ⟨a,eq,rows⟩ := ok.listing
  rw [eq,List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · intro h j level hit
    exact h (a j) (List.mem_map_of_mem (by simp)) ((blocks_iff f (rows j) u w).mpr ⟨level,hit⟩)
  intro h b hb t
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨level,hit⟩ := (blocks_iff f (rows j) u w).mp t
  exact h j level hit

theorem Listing.lower (ok : Listing W code A) (f : At W code i s)
    (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c) :
    Assembly.Discount.Cutoff.Band d (L.site i).level t → (q:ℝ) = t → Records (L.lowPrefix t) (OldRows.lower v A s q) := by
  obtain ⟨m,cs,xs⟩ := v
  change m = n+1 at sz
  subst m
  intro band quote u w
  have valid : (u.val,w.val) ∈ Receipt.pairs (List.range (n+1)) (List.range (n+1)) := by
    simp [Receipt.pairs]
    exact ⟨Nat.le_of_lt_succ u.isLt,Nat.le_of_lt_succ w.isLt⟩
  have label : Names s(u,w) (u.val,w.val) := ⟨u,w,rfl,rfl⟩
  rw [OldRows.lower,List.mem_filter,and_iff_right valid,opens,Bool.and_eq_true,
    Bool.and_eq_true,ok.clearance f u w,Receipt.quote_value label,decide_eq_true_eq,
    ← Rat.cast_lt (K:=ℝ),Market.vector_cast,quote,prefix_iff band]
  change edgeVec (n+1) cs = c at cost
  rw [cost]
  simp [TSPGap.edgeFinset,Fin.ext_iff]

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Listing.lower
