import Reservations.SpokeAdvanceCapCharge

/-!
# Contact clusters below the spoke window

A cluster is formed once every cheap positive contact of a pair is in
the same prefix component, and a cheap contact already reaches this
component in the ordinary graph. Until the top of the band it can only
grow. Its cut excess is disjoint from the credit for untouched cuts.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

def Both (L : d.Schedules hx) (i : Fin L.m) := L.U i ∪ L.V i

def base (L : d.Schedules hx) (i : Fin L.m) := ceiling d (L.site i).level 0.025

def Near (L : d.Schedules hx) (i : Fin L.m) (A : Piece n) : Prop :=
  ∃ u ∈ A, ∃ v ∈ Both L i, u ≠ v ∧ c s(u,v) ≤ base L i

def neighbors (L : d.Schedules hx) (i : Fin L.m) :=
  (L.localPlan (L.site i)).final.filter (Near L i)

def mass (L : d.Schedules hx) (i : Fin L.m) :=
  ∑ V ∈ neighbors L i, (L.site i).load (L.step i) V

def Together (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ A ∈ (L.localPlan (L.site i)).final, ∃ u ∈ A, ∃ v ∈ Both L i,
    u ≠ v ∧ c s(u,v) ≤ base L i ∧
    ∀ B ∈ neighbors L i,
      0 < (L.site i).load (L.step i) B → B ⊆ spanAt (L.lowPrefix (base L i)) u

def during (d : Bands c x) (j : ℤ) (t : ℝ) :=
  ceiling d j 0.025 < t ∧ t ≤ ceiling d j 0.046

theorem during.band (h : during d j t) : Band d j t :=
  ⟨((Windows.floor_ge d j).trans
    (floor_ceiling d j (by norm_num : (0:ℝ) ≤ 0.025))).trans_lt h.1,
    h.2.trans (Windows.inside_band d j (by norm_num : (0.046:ℝ) ≤ 0.07204)).le⟩

theorem prefix_mono (L : d.Schedules hx) (h : s ≤ t) : L.lowPrefix s ⊆ L.lowPrefix t := by
  intro e he
  obtain ⟨hc,hp⟩ := mem_filter.mp he
  obtain ⟨he,hs⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hs.trans_le h⟩,hp.imp_right (fun hh => hh.trans_le h)⟩

def Charged (L : d.Schedules hx) (j : ℤ) (t : ℝ) (i : Fin L.m) (K : Piece n) : Prop :=
  Located L j t K ∧
  (∀ B ∈ neighbors L i,
    0 < (L.site i).load (L.step i) B → B ⊆ K) ∧
  ∀ C ∈ L.clear t, Disjoint (compVerts C) K

theorem cluster (h : during d j t) (hi : (L.site i).level = j) (hg : Together L i) :
    ∃ K, Charged L j t i K := by
  obtain ⟨A,hA,u,hu,v,hv,hne,price,neighbors⟩ := hg
  have hb : base L i < t := by rw [base,hi]; exact h.1
  let K := spanAt (L.lowPrefix t) u
  have cell : d.Cell j A := by
    rw [← hi]
    exact ((L.site i).mem_children.mp ((L.localPlan _).final_sub hA)).1
  refine ⟨K,⟨i,A,hi,hA,part_eq h.band hi cell hu⟩,?_,?_⟩
  · intro B hB p b hmem
    exact spanAt_mem.mpr ((spanAt_mem.mp (neighbors B hB p hmem)).mono
      (edgeGraph_mono (prefix_mono L hb.le)))
  intro C hC
  have link : (edgeGraph (RecursiveTSP.Price.low c t)).Adj u v :=
    edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp hne⟩,price.trans_lt hb⟩,hne⟩
  refine disjoint_left.mpr fun y hy hy' => ?_
  have path := (spanAt_mem.mp hy').symm.mono (edgeGraph_mono
    (show L.lowPrefix t ⊆ RecursiveTSP.Price.low c t from filter_subset _ _))
  have touch := (path.trans link.reachable).symm
  have hc : v ∈ compVerts C :=
    mem_compVerts.mpr ((SimpleGraph.ConnectedComponent.sound touch).trans (mem_compVerts.mp hy))
  rcases mem_union.mp hv with hv|hv
  · exact disjoint_left.mp (L.clear_side hC (h.band.active hi) (mem_insert_self ..)) hc hv
  exact disjoint_left.mp
    (L.clear_side hC (h.band.active hi) (mem_insert_of_mem (mem_singleton_self _))) hc hv

theorem pairwise (hi : (L.site i).level = j)
    (hr : (L.site r).level = j) (hne : i ≠ r) :
    Disjoint (Both L i) (Both L r) := by
  have sub (k : Fin L.m) : Both L k ⊆ L.live k := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact mem_biUnion.mpr ⟨_,(L.avail k).left,hv⟩
    exact mem_biUnion.mpr ⟨_,(L.avail k).right,hv⟩
  have aux {i r : Fin L.m} (lt : i < r) (eq : (L.site i).level = (L.site r).level) :
      Disjoint (Both L i) (Both L r) :=
    (disjoint_union_right.mpr
      ⟨L.later_disjoint lt eq (mem_insert_self ..),
        L.later_disjoint lt eq (mem_insert_of_mem (mem_singleton_self _))⟩).mono_left (sub i)
  rcases lt_or_gt_of_ne hne with lt|lt
  · exact aux lt (hi.trans hr.symm)
  exact (aux lt (hr.trans hi.symm)).symm

end Reservations.Assembly.Discount.Cutoff.Early
