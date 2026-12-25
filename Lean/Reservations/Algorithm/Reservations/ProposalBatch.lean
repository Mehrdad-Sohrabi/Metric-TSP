import Reservations.ProposalColor
/-!
# Pricing all positive proposals of one sample
The only two forbidden colors are the named ancestor and the
reservation using a pole's unique exterior crossing. The selected
copies are removed from the actual sample as a multiset.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 5600
variable {n : ℕ} {ι : Type*} {c x : Vec n} {r : Fin n} {D : Finset ι}
  {P I C U : ι → Shore n} {G : Edges n} {p : ι → Label n}

def reward (x : Vec n) (P U I C : Shore n) :=
  max 0 (1 - (pairSum x U Pᶜ - pairSum x U (I ∩ C)))

structure Batch (x : Vec n) (r : Fin n) (G : Edges n) (D : Finset ι)
    (P U I C : ι → Shore n) (p : ι → Label n) : Prop where
  connected : (RecursiveTSP.Pricing.support G).Connected
  loopless : ∀ e ∈ G, ¬ e.IsDiag
  hierarchy : Hierarchy D P U
  witness : Witnesses x r D P I
  free : ∀ i ∈ D, r ∉ P i
  spans : ∀ i ∈ D, Spans G (P i)
  joined : ∀ i ∈ D, Spans G (P i ∪ I i)
  edge : ∀ i ∈ D, p i ∈ G
  link : ∀ i ∈ D, p i ∈ inner (P i) (U i)
  one : ∀ i ∈ D, count G (inner (P i) (U i)) = 1
  exit : ∀ i ∈ D, count G (outer (P i) (U i)) = 1
  unique : ∀ i ∈ D, ∀ e ∈ G, e ∈ inner (P i ∪ I i) (U i) → e = p i
  fund : ∀ i ∈ D, ∃ K, Splits G r (p i) K
  above : ∀ i ∈ D, ∀ j ∈ D, P i ⊂ P j → ¬ Disjoint (I i) (P j) → P j ≠ C i →
    (P i ∪ (I i ∩ C i)) ⊆ P j ∧
    ((P i ∪ (I i ∩ C i)) ⊆ U j ∨ Disjoint (P i ∪ (I i ∩ C i)) (U j))

namespace Batch
variable (h : Batch x r G D P U I C p)
include h

theorem outer_parent {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (he : p j ∈ outer (P i) (U i)) : P i ⊂ P j := by
  rw [outer_eq (h.hierarchy.child i hi)] at he
  have hp := (mem_inter.mp (h.link j hj)).2
  obtain ⟨hc,hn⟩ := mem_sdiff.mp he
  have hne : i ≠ j := by
    intro hh
    subst j
    exact hn hp
  rcases h.hierarchy.apart i hi j hj hne with hd|⟨hlt,_⟩|⟨hlt,_⟩
  · exact (side_no_cross (.inr (hd.symm.mono_right (h.hierarchy.child i hi))) hp hc).elim
  · exact (hn (internalEdges_mono hlt.1 hp)).elim
  exact hlt

theorem delete {E : Finset ι} (sub : E ⊆ D) (ok : ∀ i ∈ E, ∀ j ∈ E, ¬Clash P U C p i j) :
    ∃ F, F + copies E p = G ∧ Joint x r F E P U I C p := by
  have hn : (copies E p).Nodup :=
    Multiset.Nodup.map_on (fun i hi j hj he => marked_injective h.hierarchy h.link
      (sub (mem_val.mp hi)) (sub (mem_val.mp hj)) he) E.nodup
  have hb : copies E p ≤ G := by
    apply (Multiset.le_iff_subset hn).mpr
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_copies.mp he
    exact h.edge i (sub hi)
  let F := G - copies E p
  have eq : F + copies E p = G := Multiset.sub_add_cancel hb
  have hF : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    exact h.loopless e (by rw [←eq]; exact Multiset.mem_add.mpr (.inl he))
  have ht : Hierarchy E P U :=
    ⟨fun i hi => h.hierarchy.child i (sub hi),
      fun i hi j hj => h.hierarchy.apart i (sub hi) j (sub hj)⟩
  have hw : Witnesses x r E P I :=
    ⟨fun i hi => h.witness.region i (sub hi),
      fun i hi j hj => h.witness.nested i (sub hi) j (sub hj),
      fun i hi => h.witness.side i (sub hi),
      fun i hi j hj => h.witness.decideCell i (sub hi) j (sub hj)⟩
  have clear (i : ι) (hi : i ∈ E) : ∀ e ∈ F, e ∉ inner (P i) (U i) := by
    have hc := h.one i (sub hi)
    rw [←eq,count_add] at hc
    have h1 : 0 < count (copies E p) (inner (P i) (U i)) := by
      rw [count,Multiset.card_pos]
      intro hz
      have hex : p i ∈ (copies E p).filter (fun e => e ∈ inner (P i) (U i)) :=
        Multiset.mem_filter.mpr ⟨mem_copies.mpr ⟨i,hi,rfl⟩,h.link i (sub hi)⟩
      rw [hz] at hex
      exact Multiset.notMem_zero _ hex
    have h0 : count F (inner (P i) (U i)) = 0 := by omega
    exact Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp h0)
  have exits (i : ι) (hi : i ∈ E) : Odd (count F (outer (P i) (U i))) := by
    have h0 : count (copies E p) (outer (P i) (U i)) = 0 := by
      refine count_zero fun e he hex => ?_
      obtain ⟨j,hj,rfl⟩ := mem_copies.mp he
      exact ok i hi j hj ⟨h.outer_parent (sub hi) (sub hj) hex,.inr hex⟩
    have hv := h.exit i (sub hi)
    rw [←eq,count_add,h0,add_zero] at hv
    rw [hv]
    exact odd_one
  have ready : Ready F E P U p :=
    ⟨ht,hF,by rw [eq];exact h.connected,fun i hi => by rw [eq]; exact h.spans _ (sub hi),
      fun i hi => h.link i (sub hi),clear,exits⟩
  refine ⟨F,eq,ready,hw,fun i hi => h.free i (sub hi),?_,?_,?_,?_⟩
  · rw [eq]; exact fun i hi => h.joined i (sub hi)
  · rw [eq]; exact fun i hi => h.unique i (sub hi)
  · rw [eq]; exact fun i hi => h.fund i (sub hi)
  intro i hi j hj hlt meet
  exact h.above i (sub hi) j (sub hj) hlt meet (fun he => ok i hi j hj ⟨hlt,.inl he⟩)

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (s : ι → ℝ) (hs : ∀ i ∈ D, 0 ≤ s i ∧ s i ≤ c (p i)) :
    TourAt c (cost c G + lpCost c x/2 -
      (∑ i ∈ D, s i * reward x (P i) (U i) (I i) (C i))/3) := by
  obtain ⟨col,hcol⟩ := proposal_coloring h.hierarchy h.witness.region h.link h.edge h.exit C
  let w := fun i => s i * reward x (P i) (U i) (I i) (C i)
  obtain ⟨E,sub,pos,eq,le⟩ := one_third D w col
  obtain ⟨F,he,hj⟩ := h.delete sub (fun i hi j hj h' =>
    hcol i (sub hi) j (sub hj) h' (eq i hi j hj))
  have ht := hj.tour hn hc hx
  rw [he] at ht
  refine ht.mono (sub_le_sub le_rfl ?_)
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (le.trans ?_)
  rw [mul_comm _ (3:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
  obtain ⟨hnn,hp⟩ := hs i (sub hi)
  let z := 1 - (pairSum x (U i) (P i)ᶜ - pairSum x (U i) (I i ∩ C i))
  have hz : 0 < z := by
    by_contra! h0
    have h' := pos i hi
    change 0 < s i * max 0 z at h'
    rw [max_eq_left h0,mul_zero] at h'
    exact lt_irrefl _ h'
  change s i * max 0 z ≤ c (p i)*z
  rw [max_eq_right hz.le]
  exact mul_le_mul_of_nonneg_right hp hz.le

end Batch
end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.Batch.tour
