import CloudFlexStaticTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Computing the pre-exchange graph

An edge is available precisely below the next price threshold and
away from every not-yet-processed endpoint of this level. All tests
use the public price vector and a complete list of scheduled rows.
-/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500

def hides (s : Sample) (e : Index) (b : Sample) :=
  !(decide (b.1.1.1 < s.1.1.1)) && (decide (b.1.1.2 = s.1.1.2) &&
    (hit b.2.1.1.1 e || hit b.2.1.1.2 e))

def permitted (v : Vectors) (A : List Sample) (s : Sample) (e : Index) :=
  !(decide (e.1 = e.2)) &&
  (decide (Receipt.price (Receipt.tariff v) e < s.1.2.1) &&
    (A.filter (hides s e)).isEmpty)

def prior (v : Vectors) (A : List Sample) (s : Sample) : Rows :=
  (Receipt.pairs (List.range v.1) (List.range v.1)).filter (permitted v A s)

def record (v : Vectors) (A : List Sample) (s : Sample) : Line := (s,prior v A s)

def book (v : Vectors) (K : List ℕ) (A : List Sample) : Rule :=
  (K,A.map (record v A))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i j : Fin L.m}
  {A : List Sample} {s b : Sample} {e : Label (n+1)}
  {v : Vectors} {K : List ℕ}

theorem pre_iff :
    e ∈ L.pre i ↔ e ∈ TSPGap.edgeFinset (n+1) ∧ c e < L.topPrice i ∧
      ∀ j, i ≤ j → (L.site j).level = (L.site i).level → e ∉ L.touches j := by
  constructor
  · intro h
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp (L.pre_upper h)).2,
      fun _ le eq => L.pre_avoids h le eq.symm⟩
  rintro ⟨valid,price,avoid⟩
  refine mem_filter.mpr ⟨valid,?_⟩
  rcases lt_or_ge (c e) (d.s (L.site i).level) with lt|ge
  · exact .inl (d.band_lt.mpr lt)
  have band := d.band_eq.mpr ⟨ge,price⟩
  refine .inr ⟨band,?_⟩
  rcases L.stage_cases e with eq|⟨j,eq⟩
  · rw [eq]; exact Nat.zero_le _
  obtain ⟨bj,touch⟩ := (L.stage_spec eq).1
  have lt : j < i := lt_of_not_ge fun ge =>
    avoid j ge (d.strict_price.injective (bj.symm.trans band)) touch
  rw [eq]
  exact lt

theorem hides_iff (f : At W code i s) (g : At W code j b) (u w : Fin (n+1)) :
    hides s (u.val,w.val) b = true ↔ i ≤ j ∧
      (L.site j).level = (L.site i).level ∧ s(u,w) ∈ L.touches j := by
  simp only [hides,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    decide_eq_true_eq,g.rank,f.rank,g.level,f.level,code.injective.eq_iff,
    not_lt,hit_spec g.left,hit_spec g.right,touches,mem_union]
  rfl

structure Listing (W : Realized L T) (code : ℤ ↪ ℕ) (A : List Sample) : Prop where
  listing : ∃ a : Fin L.m → Sample, A = (List.finRange L.m).map a ∧
    ∀ i, At W code i (a i)

theorem Listing.clear (ok : Listing W code A) (f : At W code i s) (u w : Fin (n+1)) :
    (A.filter (hides s (u.val,w.val))).isEmpty = true ↔
      ∀ j, i ≤ j → (L.site j).level = (L.site i).level → s(u,w) ∉ L.touches j := by
  obtain ⟨a,eq,rows⟩ := ok.listing
  rw [eq,List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · intro h j le level hit
    exact h (a j) (List.mem_map_of_mem (by simp)) ((hides_iff f (rows j) u w).mpr ⟨le,level,hit⟩)
  intro h b hb t
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨le,level,hit⟩ := (hides_iff f (rows j) u w).mp t
  exact h j le level hit

theorem Listing.prior (ok : Listing W code A) (f : At W code i s)
    (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c) :
    Records (L.pre i) (OldRows.prior v A s) := by
  obtain ⟨m,cs,xs⟩ := v
  change m = n+1 at sz
  subst m
  intro u w
  have valid : (u.val,w.val) ∈ Receipt.pairs (List.range (n+1)) (List.range (n+1)) := by
    simp [Receipt.pairs]
    exact ⟨Nat.le_of_lt_succ u.isLt,Nat.le_of_lt_succ w.isLt⟩
  have label : Names s(u,w) (u.val,w.val) := ⟨u,w,rfl,rfl⟩
  rw [OldRows.prior,List.mem_filter,and_iff_right valid,permitted,Bool.and_eq_true,
    Bool.and_eq_true,ok.clear f u w,Receipt.quote_value label,decide_eq_true_eq,
    ← Rat.cast_lt (K:=ℝ),Market.vector_cast,f.price,pre_iff]
  change edgeVec (n+1) cs = c at cost
  rw [cost]
  simp [TSPGap.edgeFinset,Fin.ext_iff]

theorem Listing.book (ok : Listing W code A) (selected : ∀ i : Fin L.m, i.val ∈ K ↔ i ∈ S)
    (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c) :
    Book W code S (OldRows.book v K A) := by
  obtain ⟨a,eq,rows⟩ := ok.listing
  refine ⟨selected,fun i => record v A (a i),?_,fun i => ⟨rows i,ok.prior (rows i) sz cost⟩⟩
  rw [OldRows.book,eq]
  simp only [List.map_map,Function.comp_def]

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Listing.book

