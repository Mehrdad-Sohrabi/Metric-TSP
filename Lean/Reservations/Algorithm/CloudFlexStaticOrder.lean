import CloudFlexStaticRank
import CloudFlexStaticCode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Sorting the events and preparing the marker and bridge data

The incoming list may use any permutation of the labels. Counting
smaller keys assigns its global rank to each site. Counting strictly
cheaper levels assigns the compressed common level identifier.
-/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut
set_option maxHeartbeats 1750000
set_option maxRecDepth 10500

def lowerLevel (s r : Source) := decide (r.1.1.2 < s.1.1.2)
def before (s r : Source) := priorSite r s
def position (a : List Source) (s : Source) := (a.filter (before s)).length
def level (a : List Source) (s : Source) := (a.filter (lowerLevel s)).length
def fill (a : List Source) (s : Source) : Sheet :=
  sheet s.1 (position a s, level a s) s.2
def atRank (k : ℕ) (p : Sheet) := decide (p.1.1.1.1 = k)
def findSheet (p : List Sheet) (k : ℕ) := (p.filter (atRank k)).getD 0 default
def sorted (a : List Source) := (List.range a.length).map (findSheet (a.map (fill a)))
def sequence (a : List Source) := (sorted a).map Prod.fst
def prepare (v : Vectors) (K : List ℕ) (a : List Source) := book v K (sequence a)

noncomputable section
open scoped Classical
variable {m n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {i j : Fin L.m} {g : Evaluation} {r s : Source} {a : List Source}
  {S : Finset (Fin L.m)} {v : Vectors} {K : List ℕ}

def Sheets (W : Realized L T) (i : Fin L.m) (p : Sheet) :=
  At W (code L) i p.1 ∧
    (p.2.map (members (n+1))).toFinset = (L.localPlan (L.site i)).final

structure Table (W : Realized L T) (a : List Source) : Prop where
  order : Ordered L
  rows : ∃ f : Fin a.length ≃ Fin L.m, ∀ k, SourceAt W (f k) (a.get k)

theorem Table.size (t : Table W a) : a.length = L.m := by
  obtain ⟨f,_⟩ := t.rows
  simpa using Fintype.card_congr f

theorem Table.complete (t : Table W a) (i : Fin L.m) : ∃ r ∈ a, SourceAt W i r := by
  obtain ⟨f,ok⟩ := t.rows
  obtain ⟨k,rfl⟩ := f.surjective i
  exact ⟨_,List.get_mem _ k,ok k⟩

theorem Table.sound (t : Table W a) (hr : r ∈ a) : ∃ i, SourceAt W i r := by
  obtain ⟨f,ok⟩ := t.rows
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨_,ok k⟩

theorem Table.count (t : Table W a) (p : Source → Bool) (B : Finset (Fin L.m))
    (spec : ∀ i r, SourceAt W i r → (p r = true ↔ i ∈ B)) :
    (a.filter p).length = B.card := by
  obtain ⟨f,ok⟩ := t.rows
  have eq : (List.finRange a.length).map a.get = a := by
    apply List.ext_getElem
    · simp
    intro j hj hk
    simp
  conv_lhs => rw [← eq]
  rw [List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),← card_map (f:=f.toEmbedding)]
  apply congrArg Finset.card
  ext i
  obtain ⟨k,rfl⟩ := f.surjective i
  rw [mem_map]
  simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,
    Function.comp_apply,Equiv.toEmbedding_apply,f.injective.eq_iff,exists_eq_right]
  exact spec _ _ (ok k)

theorem Table.position (t : Table W a) (h : SourceAt W i s) :
    OldRows.position a s = i.val := by
  rw [OldRows.position,t.count _ (Iio i),Fin.card_Iio]
  intro j r u
  rw [before,order_iff t.order u h,mem_Iio]

theorem Table.level (t : Table W a) (h : SourceAt W i s) :
    OldRows.level a s = code L (L.site i).level := by
  rw [code_eq,OldRows.level,Orient.Timed.bandNum]
  apply t.count
  intro j r u
  rw [lowerLevel,decide_eq_true_eq,←Rat.cast_lt (K:=ℝ),u.data.ctx.level,h.data.ctx.level,
    Bands.Region.price,Bands.Region.price,d.strict_price.lt_iff_lt,mem_filter,and_iff_right (mem_univ _)]

theorem Table.filled (t : Table W a) (h : SourceAt W i s) : Sheets W i (fill a s) :=
  sheet_spec h.data (t.position h) (t.level h) h.first h.second h.alt

theorem Table.identify (t : Table W a) (i : Fin L.m) :
    Sheets W i (findSheet (a.map (fill a)) i.val) := by
  obtain ⟨s,hs,ok⟩ := t.complete i
  have seen : fill a s ∈ (a.map (fill a)).filter (atRank i.val) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem hs,decide_eq_true (t.filled ok).1.rank⟩
  have head := Receipt.head_mem default _ seen
  obtain ⟨member,test⟩ := List.mem_filter.mp head
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp member
  obtain ⟨j,u⟩ := t.sound hr
  rw [←eq,atRank,decide_eq_true_eq,(t.filled u).1.rank] at test
  rw [findSheet,←eq,←Fin.ext test]
  exact t.filled u

theorem Table.sorted (t : Table W a) :
    ∃ p : Fin L.m → Sheet, OldRows.sorted a = (List.finRange L.m).map p ∧
      ∀ i, Sheets W i (p i) := by
  refine ⟨fun i => findSheet (a.map (fill a)) i.val,?_,t.identify⟩
  rw [OldRows.sorted,t.size]
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp

theorem Table.listing (t : Table W a) : Listing W (code L) (sequence a) := by
  obtain ⟨p,list,ok⟩ := t.sorted
  refine ⟨fun i => (p i).1,?_,fun i => (ok i).1⟩
  rw [sequence,list,List.map_map]
  rfl

theorem Table.book (t : Table W a) (selected : ∀ i : Fin L.m, i.val ∈ K ↔ i ∈ S)
    (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c) :
    Book W (code L) S (prepare v K a) :=
  t.listing.book selected sz cost

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Table.book

