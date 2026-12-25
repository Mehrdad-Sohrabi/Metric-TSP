import Reservations.SpokePremiumMargin
import Reservations.LogSpokes

/-! A common finite partition of the premium interval at every change
of a physical edge test, prefix test, or active stage. On the resulting
half-open cells all tests agree with the logarithmic sample point. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}

def priceSlack (W : Realized L T) :=
  lpCost (fun e => d.compress (c e)) x + (∑ i, W.debit i) -
    (∑ e ∈ T, d.compress (c e)) - (∑ i, W.balance i)

theorem joint_le_slack (W : Realized L T) (hc : IsMetric c)
    (hT : Bands.Greedy L.priorityKey T) : L.joint hc ≤ priceSlack W := by
  unfold priceSlack
  linarith only [W.joint_integral hc hT]

namespace Thresholds

def tests (L : d.Schedules hx) : Finset ℝ :=
  (univ.image c ∪ univ.image (fun e => 1.07248769684326 * d.band e)) ∪
    (univ.image L.price ∪ univ.image (fun i => 1.07248769684326 * L.price i))

def events (L : d.Schedules hx) (J : Finset ℤ) : Finset ℝ :=
  J.biUnion (fun j => (tests L).image fun z => z / Windows.floorPrice d j - 1)

def within (d : Bands c x) (j : ℤ) (a : Cell) (t : ℝ) : Prop :=
  ceiling d j a.1 < t ∧ t ≤ ceiling d j a.2

theorem cell_unique {E : Finset ℝ} (P : Spokes.Partition E)
    (ha : a ∈ P.cells) (hb : b ∈ P.cells)
    (pa : a.1 < s ∧ s ≤ a.2) (pb : b.1 < s ∧ s ≤ b.2) : a = b := by
  let f : ℝ → ℝ := fun u => if s ≤ u then 1 else 0
  let g : Cell → ℝ := fun a => f a.2 - f a.1
  have one {z : Cell} (p : z.1 < s ∧ s ≤ z.2) : g z = 1 := by
    simp only [g,f,p.2,p.1.not_ge,↓reduceIte,sub_zero]
  have nn : ∀ z ∈ P.cells, 0 ≤ g z := by
    intro z hz
    unfold g f
    have lt := (P.bounds _ hz).2.1
    split_ifs <;> linarith
  have all : (∑ z ∈ P.cells, g z) ≤ 1 := by
    rw [show (∑ z ∈ P.cells, g z) = f 0.07204 - f 0.046 from P.total f]
    unfold f
    split_ifs <;> norm_num
  by_contra ne
  have sub : ({a,b} : Finset Cell) ⊆ P.cells := insert_subset ha (singleton_subset_iff.mpr hb)
  have gap := (sum_le_sum_of_subset_of_nonneg (f:=g) sub (fun z hz _ => nn z hz)).trans all
  rw [sum_pair ne,one pa,one pb] at gap
  norm_num at gap

theorem scaled_lt :
    s < ceiling d j t ↔ s / Windows.floorPrice d j - 1 < t := by
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (Windows.floor_pos d j),ceiling,add_comm t,mul_comm (1+t)]

theorem scaled_gt :
    ceiling d j t < s ↔ t < s / Windows.floorPrice d j - 1 := by
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (Windows.floor_pos d j),ceiling,add_comm t,mul_comm (1+t)]

theorem scaled_le :
    s ≤ ceiling d j t ↔ s / Windows.floorPrice d j - 1 ≤ t := by
  simpa only [not_lt] using (scaled_gt (d:=d) (j:=j) (t:=t) (s:=s)).not

theorem disjoint {E : Finset ℝ} (P : Spokes.Partition E)
    (ha : a ∈ P.cells) (hb : b ∈ P.cells) (p : within d j a t) (q : within d k b t) :
    j = k ∧ a = b := by
  have ord {j k : ℤ} {a b : Cell} (ha : a ∈ P.cells) (hb : b ∈ P.cells)
      (p : within d j a t) (q : within d k b t) (lt : j < k) : False := by
    have ge : 0 ≤ b.1 := le_trans (by norm_num : (0:ℝ) ≤ 0.046) (P.bounds _ hb).1
    have hi : t < d.s (j+1) := p.2.trans_lt (Windows.inside_band d j (P.bounds _ ha).2.2)
    have lo := (Windows.floor_ge d k).trans (floor_ceiling d k ge)
    exact q.1.not_ge (hi.le.trans ((d.monotone (by omega)).trans lo))
  have eq := le_antisymm (le_of_not_gt (ord hb ha q p)) (le_of_not_gt (ord ha hb p q))
  subst k
  exact ⟨rfl,cell_unique P ha hb ⟨scaled_gt.mp p.1,scaled_le.mp p.2⟩
    ⟨scaled_gt.mp q.1,scaled_le.mp q.2⟩⟩

variable (P : Spokes.Partition (events L J)) (hj : j ∈ J) (ha : a ∈ P.cells)
  (hit : within d j a t)
include hj ha hit

theorem identical (hs : s ∈ tests L) :
    s < t ↔ s < ceiling d j (cutoff a) := by
  have m : s / Windows.floorPrice d j - 1 ∈ events L J :=
    mem_biUnion.mpr ⟨j,hj,mem_image_of_mem (fun z => z / Windows.floorPrice d j - 1) hs⟩
  have clear := P.clear a ha _ m
  have p := P.inside (by norm_num) ha
  rw [scaled_lt]
  constructor
  · intro h
    have le : s / Windows.floorPrice d j - 1 ≤ a.1 :=
      le_of_not_gt (fun gt => clear ⟨gt,scaled_lt.mp (h.trans_le hit.2)⟩)
    exact le.trans_lt p.1
  intro h
  have le : s / Windows.floorPrice d j - 1 ≤ a.1 :=
    le_of_not_gt (fun gt => clear ⟨gt,h.trans p.2⟩)
  exact (scaled_le.mpr le).trans_lt hit.1

theorem lower (e : Label n) : c e < t ↔ c e < ceiling d j (cutoff a) :=
  identical P hj ha hit (mem_union_left _ (mem_union_left _ (mem_image_of_mem c (mem_univ e))))

theorem same_prefix : L.lowPrefix t = L.lowPrefix (ceiling d j (cutoff a)) := by
  ext e
  have same := identical P hj ha hit (mem_union_left _ (mem_union_right _
    (mem_image_of_mem (fun e => 1.07248769684326 * d.band e) (mem_univ e))))
  simp only [lowPrefix,low,mem_filter,lower P hj ha hit e,same]

theorem same_active : L.active t = L.active (ceiling d j (cutoff a)) := by
  ext i
  have l := identical P hj ha hit (mem_union_right _ (mem_union_left _
    (mem_image_of_mem L.price (mem_univ i))))
  have r := identical P hj ha hit (mem_union_right _ (mem_union_right _
    (mem_image_of_mem (fun i => 1.07248769684326 * L.price i) (mem_univ i))))
  simp only [active,mem_filter,l,←not_lt,r]

theorem transfer {K : Finset (Piece n)} {O : Piece n → Labels n}
    (data : L.PrefixPieces T (ceiling d j (cutoff a)) K O) :
    L.PrefixPieces T t K O ∧
      prefixRent c x t K O = prefixRent c x (ceiling d j (cutoff a)) K O := by
  have eq (U : Labels n) : (U.filter fun e => c e < t) =
      U.filter fun e => c e < ceiling d j (cutoff a) :=
    filter_congr fun e _ => lower P hj ha hit e
  refine ⟨⟨data.disj,?_,?_,data.inside,?_⟩,?_⟩
  · rw [same_prefix P hj ha hit]
    exact data.closed
  · rw [same_active P hj ha hit]
    exact data.away
  · intro V hV
    rw [eq,same_prefix P hj ha hit]
    exact data.before V hV
  simp only [prefixRent,insideLow,eq]

end Thresholds
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Thresholds.transfer
#print axioms Reservations.Assembly.Discount.Cutoff.Thresholds.disjoint
