import RecursiveTSP.GridTotals
import RecursiveTSP.Budget

/-!
# Transferring parent charges to the next merger

A proper parent survives as a cell until the interval of its cheapest
outgoing label. At that next merger its price has increased. Distinct
parents are distinct children there, so the charges can be summed with
multiplicity one.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid
open TSPGap Finset

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}

namespace Region

theorem next (R : Region d) (h : R.P ≠ univ) :
    ∃ S : Region d, R.P ∈ S.children ∧ R.level < S.level := by
  have hcut : (cutEdges R.P).Nonempty := by
    obtain ⟨a,ha⟩ := R.upper.nonempty
    obtain ⟨b,hb⟩ : ∃ b, b ∉ R.P := by
      by_contra! hm
      exact h (eq_univ_of_forall hm)
    exact ⟨_,mem_cutEdges_iff''.mpr ⟨a,ha,b,mem_compl.mpr hb,rfl⟩⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image _ c hcut
  have hlo : d.s (R.level+1) ≤ c f :=
    R.upper.price disjoint_compl_right (B := R.Pᶜ)
      (mem_filter.mpr ⟨mem_univ _,mem_cutEdges_iff''.mp hf⟩)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hf
  let i := d.index s(u,v)
  obtain ⟨hl,hh⟩ := d.index_spec _ ((d.positive _).trans_le hlo)
  have hlev : R.level < i := by
    by_contra! h
    exact not_lt.mpr ((d.monotone (show i+1 ≤ R.level+1 by omega)).trans hlo) hh
  let A := compVerts ((edgeGraph (d.F i)).connectedComponentMk u)
  let P := compVerts ((edgeGraph (d.F (i+1))).connectedComponentMk u)
  have ha : d.Cell i A := ⟨_,rfl⟩
  have hp : d.Cell (i+1) P := ⟨_,rfl⟩
  have hua : u ∈ A := mem_compVerts.mpr rfl
  have hup : u ∈ P := mem_compVerts.mpr rfl
  have heq : R.P = A := by
    refine Subset.antisymm (R.upper.mono ha (by omega) hu hua) ?_
    intro w hw
    by_contra hn
    obtain ⟨p⟩ := ha.reach hua hw
    obtain ⟨a,-,h1,h2⟩ := p.exists_boundary_dart {z | z ∈ R.P} hu hn
    have hc := hmin _ (mem_cutEdges_iff''.mpr ⟨_,h1,_,mem_compl.mpr h2,rfl⟩)
    exact not_lt.mpr (hl.trans hc) (mem_filter.mp (edgeGraph_adj.mp a.adj).1).2
  have huv : u ≠ v := fun he => mem_compl.mp hv (he ▸ hu)
  have hadj : (edgeGraph (d.F (i+1))).Adj u v := by
    exact edgeGraph_adj.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp huv⟩,hh⟩,huv⟩
  have hsub : R.P ⊂ P :=
    ⟨R.upper.mono hp (by omega) hu hup,
      fun hs => mem_compl.mp hv (hs (hp.absorb hup hadj.reachable))⟩
  have hA : d.Cell i R.P := heq.symm ▸ ha
  let S : Region d := ⟨i,P,hp,R.P,hA,hsub⟩
  exact ⟨S,S.mem_children.mpr ⟨hA,hsub.1⟩,hlev⟩

theorem child_proper (R : Region d) {U : Shore n} (h : U ∈ R.children) : U ≠ univ := by
  intro he
  exact (R.child_of_mem h).lt.2 (he.symm ▸ subset_univ _)

end Region

private theorem phi_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ phi z := by
  unfold phi
  split
  · exact div_nonneg hz (by norm_num)
  · exact add_nonneg hz (le_min hz (by norm_num))

theorem charge_transfer (hx : x ∈ subtourLP n) :
    (∑ R : d.Region, R.price * phi (cutSum x R.P - 2)) ≤
      ∑ R : d.Region, R.price * ∑ U ∈ R.children, phi (cutSum x U - 2) := by
  classical
  let f := fun U => phi (cutSum x U - 2)
  have hnn (S : d.Region) (U : Shore n) (hu : U ∈ S.children) : 0 ≤ f U :=
    phi_nonneg (sub_nonneg.mpr (hx.2.2 _ (S.mem_children.mp hu).1.nonempty (S.child_proper hu)))
  let pay := fun R S : d.Region => if R.P ∈ S.children then S.price * f R.P else 0
  have hp (R S : d.Region) : 0 ≤ pay R S := by
    unfold pay
    split
    · exact mul_nonneg (d.positive _).le (hnn _ _ ‹_›)
    · exact le_rfl
  calc
    _ ≤ ∑ R : d.Region, ∑ S : d.Region, pay R S := by
      refine sum_le_sum fun R _ => ?_
      by_cases h : R.P = univ
      · have hz : cutSum x R.P = 0 := by simp [h,cutSum_eq_pairSum,pairSum]
        rw [hz,phi_small (by norm_num)]
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (d.positive _).le (by norm_num))
          (sum_nonneg fun S _ => hp R S)
      obtain ⟨S,hs,hl⟩ := R.next h
      refine le_trans ?_ (single_le_sum (f := pay R) (fun i _ => hp R i) (mem_univ S))
      rw [show pay R S = S.price * f R.P from ite_eq_left hs]
      exact mul_le_mul_of_nonneg_right (d.monotone hl.le) (hnn _ _ hs)
    _ = ∑ S : d.Region, ∑ R : d.Region, pay R S := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun S _ => ?_
      change (∑ R : d.Region, if R.P ∈ S.children then S.price * f R.P else 0) ≤
        S.price * ∑ U ∈ S.children, f U
      rw [← sum_filter, ← mul_sum, ← sum_image (f := f) Region.P_injective.injOn]
      apply mul_le_mul_of_nonneg_left _ (d.positive _).le
      apply sum_le_sum_of_subset_of_nonneg _ (fun U hu _ => hnn S U hu)
      intro U hu
      obtain ⟨R,hR,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hR).2

end RecursiveTSP.Price.Grid
