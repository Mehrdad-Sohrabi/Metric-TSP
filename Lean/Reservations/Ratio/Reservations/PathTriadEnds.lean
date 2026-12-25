import Reservations.PathTriadPair
import Reservations.PathBridgeFunding

/-!
# Excess of a neighbouring end at a double failure
If a capped mass would exceed one, the excess of its far endpoint
bounds the loss of replacing that mass by one. The isolate makes the
two-child union a proper cut.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}

theorem end_allocation {r c e : ℝ} (hc : 0 ≤ c) (_he : 0 ≤ e)
    (hf : r + c + ((Column.R:ℝ)-1) ≤ (1+Paths.Global.T)*Column.f)
    (hs : r + c + ((Column.R:ℝ)-1) ≤ (1+Paths.Global.T)*(c+e/2)) :
    r ≤ min (Paths.Price.eps:ℝ) (((Paths.Price.eps:ℝ)/Column.f)*e/2) := by
  have hp : (1+Paths.Global.T)*(Column.f:ℝ) = (Column.R:ℝ)-1+Paths.Price.eps ∧
      0 ≤ (Paths.Price.eps:ℝ)/Column.f ∧ (Paths.Price.eps:ℝ)/Column.f ≤ 1 ∧
      (Paths.Price.eps:ℝ)/Column.f ≤ 1 + Paths.Global.T ∧
      (Paths.Price.eps:ℝ)/Column.f * Column.f = Paths.Price.eps := by
    norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.eps,Column.R,Column.B,Column.f,
      Column.v,Column.zeta,Column.mu,Column.rho]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hp
  refine le_min (by linarith only [hf,h₀,hc]) ?_
  rcases le_total (c+e/2) (Column.f:ℝ) with h|h
  · linarith only [hs,h₀,h₄,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right h₂ hc]
  linarith only [hf,h₀,h₄,mul_le_mul_of_nonneg_left h h₁,mul_le_mul_of_nonneg_right h₂ hc]

namespace SingleLink
variable (L : q.SingleLink H T J U W)
include L

theorem pair_cut (hx : x ∈ subtourLP n) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ usable R.graph J U) :
    pairSum x U V - 1 ≤ ((cutSum x U-2)+(cutSum x V-2))/2 := by
  have hf := q.blocks.sub _ (mem_filter.mp L.triad.rel.1).1
  have hU := q.final_sub (hf L.hu)
  have hV := q.final_sub (hf (mem_usable.mp hv).1)
  have hW := q.final_sub (hf (mem_sdiff.mp (mem_filter.mp L.iso).1).1)
  have hd := R.children_disjoint hU hV (mem_usable.mp hv).2.1.ne
  have hwu : W ≠ U := fun h =>
    (mem_sdiff.mp (mem_filter.mp L.iso).1).2 (h.symm ▸ (mem_inter.mp hu).2)
  have hwv : W ≠ V := by
    intro h
    subst V
    exact disjoint_left.mp (mem_filter.mp L.iso).2 (usable_symm L.hu hv) (mem_inter.mp hu).2
  have hne := ((R.mem_children.mp hU).1.nonempty).mono (subset_union_left (s₂:=V))
  have hneq : U ∪ V ≠ univ := by
    intro eq
    obtain ⟨i,hi⟩ := (R.mem_children.mp hW).1.nonempty
    rcases mem_union.mp (show i ∈ U ∪ V by rw [eq];exact mem_univ _) with h|h
    · exact disjoint_left.mp (R.children_disjoint hW hU hwu) hi h
    exact disjoint_left.mp (R.children_disjoint hW hV hwv) hi h
  linarith only [cutSum_add_cutSum_of_disjoint x hd,hx.2.2 _ hne hneq]

theorem signed_faces (hx : x ∈ subtourLP n) (hd : 2 ≤ (H \ q.trialEdges T J).card)
    (hB : H = B.heavy J) (hc : B.completionCap J < 1) :
    ∃ V ∈ J, (∑ e ∈ H \ q.trialEdges T J, (1-q.cap e)) ≤
      q.loss U + q.extra U + (B.completionCap J + (cutSum x V-2)/2) := by
  obtain ⟨hu,he⟩ := L.double hd
  have hc' : (H \ q.trialEdges T J).card = 2 :=
    le_antisymm (he.symm ▸ q.ordinary_small L.triad.rel.1 L.base L.hu (mem_inter.mp hu).2) hd
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp hc'
  have ha : a ∈ q.linksAt H U := he ▸ eq.symm ▸ mem_insert_self _ _
  have hb : b ∈ q.linksAt H U := he ▸ eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨V,hv,ha',hv'⟩ := q.linksAt_other (L.base.sub.trans inter_subset_right) ha
  obtain ⟨Z,hz,hb',hz'⟩ := q.linksAt_other (L.base.sub.trans inter_subset_right) hb
  have hn : V ≠ Z := by
    intro h
    apply ne
    apply Sym2.map.injective q.U_inj
    rw [hv',hz',h]
  have hV := q.basis_core L.triad.rel.1 L.base ha'
  have hZ := q.basis_core L.triad.rel.1 L.base hb'
  have hvz : usable R.graph J U = {V,Z} := by
    refine (eq_of_subset_of_card_le (insert_subset hV (singleton_subset_iff.mpr hZ)) ?_).symm
    rw [q.ordinary_degree (mem_filter.mp L.triad.rel.1).1 L.hu (mem_inter.mp hu).2,card_pair hn]
  rw [eq,sum_pair ne,cap,cap,q.oriented_mass hv',q.oriented_mass hz']
  have hs := L.pair_confined hd
  rw [hvz] at hs
  have hw : W ∉ ({V,Z} : Finset _) := by
    rw [← hvz]
    exact fun h => disjoint_left.mp (mem_filter.mp L.iso).2 (usable_symm L.hu h) (mem_inter.mp hu).2
  have hcap : pairSum x U W ≤ B.completionCap J :=
    (min_le_iff.mp (L.link_cap hB)).resolve_left (not_le.mpr hc)
  have hh := sum_le_sum_of_subset_of_nonneg hs (f:=pairSum x U) (fun _ _ _ => pairSum_nonneg hx.1 _ _)
  rw [sum_insert hw,sum_pair hn] at hh
  have hl : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
  have hn' := R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))
  have hp : 0 ≤ B.completionCap J := sum_nonneg fun e _ => q.cap_nn hx _
  have ht := R.child_excess hx
    (q.final_sub (q.blocks.sub _ (mem_filter.mp L.triad.rel.1).1 hv))
  by_cases hv₁ : 1 ≤ pairSum x U V
  · refine ⟨V,hv,?_⟩
    rw [min_eq_left hv₁]
    by_cases hz₁ : 1 ≤ pairSum x U Z
    · rw [min_eq_left hz₁]
      linarith only [hp,ht,q.extra_nn U,q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)]
    rw [min_eq_right (le_of_not_ge hz₁)]
    linarith only [hh,hl,hn',hcap,q.extra_nn U,L.pair_cut hx hu hV]
  rw [min_eq_right (le_of_not_ge hv₁)]
  by_cases hz₁ : 1 ≤ pairSum x U Z
  · refine ⟨Z,hz,?_⟩
    rw [min_eq_left hz₁]
    linarith only [hh,hl,hn',hcap,q.extra_nn U,L.pair_cut hx hu hZ]
  refine ⟨V,hv,?_⟩
  rw [min_eq_right (le_of_not_ge hz₁)]
  linarith only [hh,hl,hn',hcap,q.extra_nn U,ht]

end SingleLink
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SingleLink.signed_faces
