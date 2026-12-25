/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
The usable-step construction adapts Ordinary. The lower bound on each
heavy mass and the increment use the three-level threshold of Section 6.
-/
import Reservations.PathBlocks

noncomputable section
set_option maxHeartbeats 1300000

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure Residual
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}

def neighbors (U : Piece n) := q.final.filter (R.graph.Adj U)

theorem neighbors_mem (h : V ∈ q.neighbors U) : V ∈ q.final ∧ R.graph.Adj U V :=
  mem_filter.mp h

theorem usable_step (hj : J ⊆ q.final) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J) (hv : V ∈ usable R.graph J U) :
    ∃ C, (Step.mk q.final U V C).Available R ∧ (q.neighbors U).erase V ⊆ C := by
  obtain ⟨hvJ,hadj,hc⟩ := mem_usable.mp hv
  obtain ⟨W,hw⟩ := hb.third hu hvJ hadj.ne
  let L := (q.final.erase U).erase V
  let C := component R.graph (q.final.erase U) V W
  have hs : J ⊆ q.final := hj
  have hl : (J.erase U).erase V ⊆ L := by
    intro A ha
    obtain ⟨hv,ha⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨hv,mem_erase.mpr ⟨(mem_erase.mp ha).1,hs (mem_erase.mp ha).2⟩⟩
  have hC : (J.erase U).erase V ⊆ C := fun A ha =>
    mem_component.mpr ⟨hl ha,(hc W hw A ha).mono (remaining_mono _ hl)⟩
  obtain ⟨B,hB,heB,-⟩ := hb.touch hu hvJ hadj.ne hw
  rw [erase_right_comm] at hw
  obtain ⟨A,hA,heA,-⟩ := hb.touch hvJ hu hadj.ne.symm hw
  rw [erase_right_comm] at hA
  refine ⟨C,⟨q.final_sub,hs hu,hs hvJ,hadj,⟨W,hl (by rwa [erase_right_comm]),rfl⟩,
    ⟨B,hC hB,heB⟩,⟨A,hC hA,heA⟩⟩,?_⟩
  intro D hD
  obtain ⟨hd,hD'⟩ := mem_erase.mp hD
  exact hC (mem_erase.mpr ⟨hd,mem_erase.mpr ⟨(q.neighbors_mem hD').2.ne.symm,hn hD'⟩⟩)


def surcharge (x : Vec n) (V : Piece n) :=
  Incidence.paperPolicy.threshold (cutSum x V - 2) - Incidence.paperPolicy.f

def floor (x : Vec n) (V : Piece n) :=
  1 - Incidence.paperPolicy.θ - Incidence.paperPolicy.threshold (cutSum x V - 2)

theorem surcharge_nn (V : Piece n) : 0 ≤ surcharge x V :=
  sub_nonneg.mpr (Incidence.paperPolicy.threshold_min _)

theorem floor_bound (V : Piece n) : (Column.h:ℝ) ≤ floor x V := by
  let k := Incidence.paperPolicy
  have h : k.threshold (cutSum x V - 2) ≤ k.fH := by
    unfold Incidence.Policy.threshold
    split
    · exact k.ordered.trans k.ordered'
    split
    · exact k.ordered'
    · exact le_rfl
  have h' : (Column.h:ℝ) = 1 - k.fH - k.θ := by
    unfold k Incidence.paperPolicy Column.h
    push_cast
    rfl
  rw [h']
  change 1 - k.fH - k.θ ≤ 1 - k.θ - k.threshold (cutSum x V - 2)
  linarith

theorem small_threshold {e a : ℝ} (he : e ≤ Incidence.paperPolicy.y) :
    Incidence.paperPolicy.threshold (max e a) = Incidence.paperPolicy.threshold a := by
  have h := he.trans Incidence.paperPolicy.small
  unfold Incidence.Policy.threshold
  by_cases ha : a ≤ Incidence.paperPolicy.aH
  · rw [ite_eq_left (max_le h ha),ite_eq_left ha]
  · rw [max_eq_right (h.trans (le_of_not_ge ha))]

theorem heavy (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ⊆ q.final) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J)
    (he : cutSum x U - 2 ≤ Incidence.paperPolicy.y)
    (hl : q.loss U ≤ Incidence.paperPolicy.θ) (hv : V ∈ usable R.graph J U) :
    1-Incidence.paperPolicy.f-q.loss U-surcharge x V < pairSum x U V ∧
    floor x V ≤ 1-Incidence.paperPolicy.f-q.loss U-surcharge x V := by
  obtain ⟨C,hg,hC⟩ := q.usable_step hj hb hu hn hv
  have hs := (q.alternative_cost hx (hj hu) hg
    (fun B hB hne hadj => hC (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hB,hadj⟩⟩))).1
  rw [q.time_final] at hs
  have hfail := hq.2 _ rfl hg
  have hbad : (Incidence.attempt x U V (C.biUnion id)).z <
      Incidence.paperPolicy.threshold (cutSum x V-2) := by
    by_contra! h
    apply hfail
    refine ⟨.inl he,hs.trans hl,?_⟩
    change Incidence.paperPolicy.threshold (max (cutSum x U-2) (cutSum x V-2)) ≤ _
    rw [small_threshold he]
    exact h
  unfold Incidence.Trial.z at hbad
  unfold surcharge floor
  change 1 - pairSum x U V - (Incidence.attempt x U V (C.biUnion id)).b < _ at hbad
  constructor <;> linarith only [hl,hs,hbad]

theorem heavy_in_block (hx : x ∈ subtourLP n) (hq : q.Full)
    (D : Decomposition R.graph q.final) (hj : J ∈ D.blocks) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : connectedOn R.graph ((cluster R.graph q.final U).erase U))
    (he : cutSum x U - 2 ≤ Incidence.paperPolicy.y)
    (hl : q.loss U ≤ Incidence.paperPolicy.θ) (hv : V ∈ usable R.graph J U) :
    floor x V < pairSum x U V := by
  have hs : q.neighbors U ⊆ J := fun _ h =>
    D.absorb J hj U hu hn _ (q.neighbors_mem h).1 (q.neighbors_mem h).2
  obtain ⟨h1,h2⟩ := q.heavy hx hq (D.sub J hj) hb hu hs he hl hv
  exact h2.trans_lt h1

theorem link_budget (hx : x ∈ subtourLP n) (hv : V ∈ q.final) :
    (∑ U ∈ q.neighbors V, pairSum x V U) ≤ cutSum x V := by
  have h0 : 0 ≤ q.loss V := by
    rw [q.loss_eq V hv]
    exact add_nonneg (add_nonneg (R.outer_nn hx V) (q.bounds_unpriced hx hv).1)
      (sum_nonneg fun _ _ => R.load_nn hx _ _)
  exact sub_nonneg.mp h0

end Reservations.Bands.Region.Schedule
