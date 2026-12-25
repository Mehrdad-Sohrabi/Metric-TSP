import RecursiveTSP.LeafPayments

/-! Paying for nonarticulation terminals using incidence, excess, exposure
and the part of the capped charge above the ordinary cutoff. -/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) {U : Shore n} {J : Finset (Shore n)}

def vertexPay (U : Shore n) :=
  q.loss U + 5 * excessCharge x U + (if U ∈ q.exposed then 1 else 0) +
    (if U ∈ q.Y ∧ ¬ q.loss U ≤ 0.013 then (1000/13) * min (q.loss U) 0.013 else 0)

theorem loss_le_vertex (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    q.loss U ≤ q.vertexPay U := by
  have he := q.excess_charge_nn hx hu
  have hl : 0 ≤ min (q.loss U) 0.013 := le_min (q.loss_nn hx hu) (by norm_num)
  unfold vertexPay
  split_ifs <;> linarith only [he,hl]

theorem vertex_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    0 ≤ q.vertexPay U :=
  (q.loss_nn hx hu).trans (q.loss_le_vertex hx hu)

theorem vertex_total (_hx : x ∈ subtourLP n) :
    (∑ U ∈ q.survive, q.vertexPay U) ≤
      2 + q.D + 5*q.E₁ + q.exposed.card + (1000/13)*q.QX q.Y := by
  have hs : q.exposed ⊆ q.survive :=
    fun _ hu => (q.mem_good (q.mem_exposed hu).1).1
  have hy : q.Y ⊆ q.survive :=
    fun _ hu => (q.unexposed_safe hu).1
  have he : q.survive.filter (fun U => U ∈ q.Y ∧ ¬ q.loss U ≤ 0.013) =
      q.Y.filter (fun U => ¬ q.loss U ≤ 0.013) := by
    rw [← filter_filter,filter_mem_eq_inter,inter_eq_right.mpr hy]
  unfold vertexPay QX
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,q.charge_total,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one,← sum_filter,he,
    ← mul_sum]
  unfold D
  linarith only [le_max_left ((∑ U ∈ q.survive, q.loss U) - 2) 0]

theorem vertex_charge (D : Decomposition R.graph q.survive)
    (hx : x ∈ subtourLP n) (hJ : J ∈ D.blocks) (hb : Biconnected R.graph J)
    (hu : U ∈ D.single J) (ho : U ∉ q.ordinary) : 0.8 ≤ q.vertexPay U := by
  have hs := D.single_sub hJ hu
  have hl := q.loss_nn hx hs
  by_cases hm : q.loss U ≤ 0.8
  · by_cases he : cutSum x U - 2 ≤ 0.2
    · have hn : (q.neighbors U).Nonempty := by
        obtain ⟨V,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
          (hb.two (mem_filter.mp hu).1))
        exact ⟨V,mem_filter.mpr ⟨D.sub _ hJ (mem_usable.mp hv).1,(mem_usable.mp hv).2.1⟩⟩
      have hg : U ∈ q.good := mem_filter.mpr ⟨hs,hn,D.single_nonart hJ hb hu,he,hm⟩
      by_cases hx' : U ∈ q.exposed
      · have hy : U ∉ q.Y := fun hh => (mem_sdiff.mp hh).2 hx'
        simp only [vertexPay,excessCharge,he,hx',hy,false_and,ite_true,ite_false]
        linarith only [hl]
      have hy : U ∈ q.Y := mem_sdiff.mpr ⟨hg,hx'⟩
      have ht : ¬ q.loss U ≤ 0.013 := fun h => ho (mem_filter.mpr ⟨hy,h⟩)
      rw [vertexPay,ite_eq_left (show U ∈ q.Y ∧ ¬ q.loss U ≤ 0.013 from ⟨hy,ht⟩),
        min_eq_right (not_le.mp ht).le,excessCharge,ite_eq_left he,ite_eq_right hx']
      linarith only [hl]
    · have ht : 0 ≤ min (q.loss U) 0.013 := le_min hl (by norm_num)
      rw [vertexPay,excessCharge,ite_eq_right he]
      split_ifs <;> linarith only [hl,ht,not_le.mp he]
  exact (not_le.mp hm).le.trans (q.loss_le_vertex hx hs)

end RecursiveTSP.Price.Grid.Region.Schedule
