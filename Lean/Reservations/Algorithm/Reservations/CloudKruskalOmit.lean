import Reservations.CloudJointDrops

/-! Perform the cable exchange independently at each level, keeping
the witnesses for earlier tests. Changing choices in a different
level has no effect on the omitted labels here. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}
open Spokes
variable {h : ℝ} {prior : ℤ → Fin L.m → Labels n}

namespace CableOrder
def subsetAt (L : d.Schedules hx) (A : Finset (Fin L.m)) (j : ℤ) :=
  A.filter fun i => (L.site i).level = j

def localDrop (L : d.Schedules hx) (T : Labels n) (I : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (h : ℝ) (p : Fin L.m → Labels n) (j : ℤ) : Labels n :=
  dropped I ext p (T ∩ L.lowPrefix (ceiling d j h)) (T ∩ L.lowPrefix (d.s (j+1)))

theorem local_order (hT : Bands.Greedy L.priorityKey T) (hh : h ∈ Set.Ioc 0 0.07204)
    (valid : L.CablesValid A ext) (order : CableOrder L T A ext h prior) (j : ℤ) :
    Local (subsetAt L A j) ext (prior j) (T ∩ L.lowPrefix (ceiling d j h))
      (T ∩ L.lowPrefix (d.s (j+1))) where
  small := by
    intro e he
    obtain ⟨tree,low⟩ := mem_inter.mp he
    obtain ⟨price,a⟩ := mem_filter.mp low
    have lim : ceiling d j h < d.s (j+1) := Windows.inside_band _ _ hh.2
    exact mem_inter.mpr ⟨tree,mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_filter.mp price).1,(mem_filter.mp price).2.trans lim⟩,
      a.imp_right fun h => h.trans lim⟩⟩
  forest := isAcyclic_of_subset inter_subset_left (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
  labels := union_subset (inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.tree))
    (valid.subset _)
  prior := fun i _ => ⟨order.lo j i,order.hi j i⟩
  mono := order.mono j
  cut := by
    intro i hi
    obtain ⟨act,lev⟩ := mem_filter.mp hi
    obtain ⟨f,⟨u,v,eq,x,y⟩,same,others⟩ := order.cut _ act
    rw [lev] at same others
    refine ⟨u,v,eq,fun path => y ?_⟩
    apply Bands.propagate_reachable path f x
    intro a b p adj
    rcases mem_union.mp (edgeGraph_adj.mp adj).1 with he|he
    · exact (same a b he).mp p
    obtain ⟨k,hk,r⟩ := mem_image.mp he
    obtain ⟨live,lt⟩ := mem_filter.mp hk
    exact (others _ (mem_filter.mp live).1 lt (mem_filter.mp live).2 a b r).mp p

theorem expensive {j : ℤ} (hh : h ∈ Set.Ioc 0 0.07204)
    (hit : e ∈ (T ∩ L.lowPrefix (d.s (j+1))) \ (T ∩ L.lowPrefix (ceiling d j h))) :
    e ∈ T ∧ L.stage e = 0 ∧ d.band e = d.s j ∧ ceiling d j h ≤ Windows.clipped d e := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp hit
  obtain ⟨tree,low⟩ := mem_inter.mp yes
  obtain ⟨price,age⟩ := mem_filter.mp low
  obtain ⟨edge,top⟩ := mem_filter.mp price
  have early : d.s j ≤ ceiling d j h :=
    (Windows.floor_ge _ _).trans (floor_ceiling _ _ hh.1.le)
  have high : d.s j ≤ c e := by
    by_contra! lt
    apply no
    have thin := d.band_lt.mpr lt
    have low' : 1.07248769684326*d.band e ≤ d.s j := by
      by_cases pos : 0 < c e
      · rw [Bands.band.eq_def d e,ite_eq_left pos] at thin ⊢
        rw [←d.succ]
        exact d.monotone (Int.add_one_le_of_lt (d.strict_price.lt_iff_lt.mp thin))
      rw [Bands.band.eq_def d e,ite_eq_right pos,mul_zero]
      exact (d.positive _).le
    refine mem_inter.mpr ⟨tree,mem_filter.mpr ⟨mem_filter.mpr ⟨edge,lt.trans_le early⟩,
      .inr (low'.trans_lt ?_)⟩⟩
    exact (Windows.floor_ge _ _).trans_lt
      (lt_mul_of_one_lt_right (Windows.floor_pos _ _) (by linarith only [hh.1]))
  have band := d.band_eq.mpr ⟨high,top⟩
  have zero : L.stage e = 0 := age.resolve_right (by rw [band,←d.succ];exact lt_irrefl _)
  exact ⟨tree,zero,band,le_trans (not_lt.mp fun p =>
    no (mem_inter.mpr ⟨tree,mem_filter.mpr ⟨mem_filter.mpr ⟨edge,p⟩,.inl zero⟩⟩)) (d.adjusted_ge _)⟩

end CableOrder
open CableOrder

variable (W : Realized L T)

def «omit» (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (h : ℝ) (prior : ℤ → Fin L.m → Labels n) :=
  W.baseTree.filter fun e => ∃ j, d.band e = d.s j ∧
    e ∈ localDrop L T (subsetAt L A j) ext h (prior j) j

theorem omit_sub (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (h : ℝ) (prior : ℤ → Fin L.m → Labels n) :
    W.omit A ext h prior ⊆ W.baseTree := filter_subset _ _

theorem omit_stable (ext : Fin L.m → Label n) (h : ℝ) (prior : ℤ → Fin L.m → Labels n)
    (high : d.s (L.site i).level < d.band e) (agree : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) :
    e ∈ W.omit A ext h prior ↔ e ∈ W.omit B ext h prior := by
  rw [«omit»,«omit»,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  apply exists_congr
  intro j
  apply and_congr_right
  intro age
  have eq : subsetAt L A j = subsetAt L B j := by
    ext k
    simp only [subsetAt,mem_filter]
    apply and_congr_left
    intro lev
    apply agree
    by_contra! back
    have lt := d.strict_price.lt_iff_lt.mp (high.trans_eq age)
    rw [←lev] at lt
    rcases back.eq_or_lt with rfl|le
    · exact lt_irrefl _ lt
    rcases L.rank le with earlier|⟨eq,_⟩
    · exact lt.not_ge earlier.le
    exact lt.ne eq.symm
  rw [eq]

variable (hT : Bands.Greedy L.priorityKey T) (hh : h ∈ Set.Ioc 0 0.07204)
    (valid : L.CablesValid A ext) (order : CableOrder L T A ext h prior)
include hT hh valid order
local notation "𝓠" => W.omit A ext h prior

theorem omit_at (j : ℤ) :
    (𝓠).filter (fun e => d.band e = d.s j) =
      dropped (subsetAt L A j) ext (prior j) (T ∩ L.lowPrefix (ceiling d j h))
        (T ∩ L.lowPrefix (d.s (j+1))) := by
  ext e
  constructor
  · intro he
    obtain ⟨he,age⟩ := mem_filter.mp he
    obtain ⟨_,k,lev,mem⟩ := mem_filter.mp he
    have eq := d.strict_price.injective (lev.symm.trans age)
    subst k
    exact mem
  intro he
  have spec := (local_order hT hh valid order j).scan_exchange.1 he
  obtain ⟨tree,zero,age,_⟩ := CableOrder.expensive hh spec
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,j,age,he⟩,age⟩
  rw [W.tree_base_eq]
  exact mem_filter.mpr ⟨tree,zero⟩

theorem omit_sim (hi : i ∈ A)
    (edge : s(u,v) ∈ prior (L.site i).level i) :
    (edgeGraph (((T ∩ L.lowPrefix (d.s ((L.site i).level+1))) \
      ((𝓠).filter fun e => d.band e = d.s (L.site i).level)) ∪
      L.cables (A.filter fun k => k < i) ext (L.site i).level)).Reachable u v := by
  rw [W.omit_at hT hh valid order]
  have eq : L.cables (A.filter fun k => k < i) ext (L.site i).level =
      earlier (subsetAt L A (L.site i).level) ext i := by
    rw [cables,CableOrder.earlier,subsetAt,filter_filter,filter_filter]
    simp only [and_comm]
  rw [eq]
  exact (local_order hT hh valid order _).scan_exchange.2.2.2 i
    (mem_filter.mpr ⟨hi,rfl⟩) u v edge

theorem omit_all (j : ℤ)
    (edge : s(u,v) ∈ T ∩ L.lowPrefix (d.s (j+1))) :
    (edgeGraph (((T ∩ L.lowPrefix (d.s (j+1))) \ ((𝓠).filter fun e => d.band e = d.s j)) ∪
      L.cables A ext j)).Reachable u v := by
  rw [W.omit_at hT hh valid order j]
  exact (local_order hT hh valid order j).scan_exchange.2.2.1 u v edge

theorem omit_payment (hc : IsMetric c) :
    (∑ i ∈ A, L.adjustedUnit i * (1 + h)) ≤
      (∑ e ∈ 𝓠, Windows.clipped d e) +
        ∑ i, 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ) := by
  refine W.band_payment hT hc valid hh ?_ ?_
  · intro e he j lev
    have hit : e ∈ (𝓠).filter (fun f => d.band f = d.s j) := mem_filter.mpr ⟨he,lev⟩
    rw [W.omit_at hT hh valid order j] at hit
    exact (CableOrder.expensive hh ((local_order hT hh valid order j).scan_exchange.1 hit)).2.2.2
  intro j
  rw [W.omit_at hT hh valid order j]
  exact (local_order hT hh valid order j).scan_exchange.2.1.le

end Reservations.Bands.Schedules.Realized
#print axioms Reservations.Bands.Schedules.Realized.omit_sim
#print axioms Reservations.Bands.Schedules.Realized.omit_all
#print axioms Reservations.Bands.Schedules.Realized.omit_payment
