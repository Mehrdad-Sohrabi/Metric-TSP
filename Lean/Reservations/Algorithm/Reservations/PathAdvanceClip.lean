import Reservations.PathSearchCost

/-!
# §6.4. Truncating the price integral at an intermediate height

Keep the original tree and the original connection prices. Clipping the
tree costs at any smaller stop still gives the search inequality with the
smaller coefficient on the component deficit. In particular, the intervals
above the largest tree cost are paid back in full.
-/
noncomputable section
namespace Reservations.Paths.Search.Prices
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
set_option maxHeartbeats 2400000
variable {m n : ℕ} {F B T : Labels m} {p : Vec m} {x : Vec n}
  {stop u : ℝ} (g : Prices F p stop)

theorem clip_weights (hu : 0 ≤ u) (hs : u < stop) :
    ∃ z : ℝ → ℝ, (∀ t ∈ g.S, 0 ≤ z t ∧ z t ≤ g.w t) ∧
      ∑ t ∈ g.S, z t = u ∧
      ∀ s ∈ g.S, (∑ t ∈ g.S, if t ≤ s then z t else 0) = min (s:ℝ) u := by
  let a := ∑ t ∈ g.S, if t ≤ u then g.w t else 0
  have ha : a ≤ u := by
    let V := g.S.filter (· ≤ u)
    by_cases hv : V.Nonempty
    · let r := V.max' hv
      obtain ⟨hr,hru⟩ := mem_filter.mp (show r ∈ V from max'_mem _ _)
      refine le_trans (le_of_eq (Eq.trans ?_ (g.layers r hr))) hru
      refine sum_congr rfl fun t ht => ?_
      simp only [show t ≤ u ↔ t ≤ r from ⟨fun h => le_max' _ t (mem_filter.mpr ⟨ht,h⟩),
        fun h => h.trans hru⟩]
    · rw [show a = 0 from sum_eq_zero fun t ht => ite_eq_right fun h =>
        hv ⟨t,mem_filter.mpr ⟨ht,h⟩⟩]
      exact hu
  let W := g.S.filter (u < ·)
  have hw : W.Nonempty := by
    by_contra no
    have he : a = stop := (sum_congr rfl fun t ht => ite_eq_left (le_of_not_gt
      fun h => no ⟨t,mem_filter.mpr ⟨ht,h⟩⟩)).trans g.total
    exact hs.not_ge (he ▸ ha)
  let b := W.min' hw
  obtain ⟨hb,hub⟩ := mem_filter.mp (show b ∈ W from min'_mem _ _)
  have hab : a + g.w b = b := by
    refine Eq.trans ?_ (g.layers b hb)
    rw [show g.w b = ∑ t ∈ g.S, if t = b then g.w t else 0 by
      rw [sum_ite_eq',ite_eq_left hb]]
    unfold a
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    by_cases eq : t = b
    · subst t
      simp [hub.not_ge]
    rcases le_or_gt t u with le|gt
    · simp [le,eq,le.trans hub.le]
    have lt := lt_of_le_of_ne (show b ≤ t from min'_le W t (mem_filter.mpr ⟨ht,gt⟩)) (Ne.symm eq)
    simp [gt.not_ge,eq,lt.not_ge]
  let z (t : ℝ) := (if t ≤ u then g.w t else 0) + (if t = b then u-a else 0)
  have total : ∑ t ∈ g.S, z t = u := by
    unfold z
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hb]
    exact add_sub_cancel _ _
  refine ⟨z,?_,total,fun s hs' => ?_⟩
  · intro t ht
    by_cases eq : t = b
    · subst t
      simp only [z,ite_eq_right hub.not_ge,ite_true,zero_add]
      exact ⟨sub_nonneg.mpr ha,by linarith only [hab,hub]⟩
    simp only [z,ite_eq_right eq,add_zero]
    split <;> simp [g.nonneg _ ht]
  rcases le_or_gt s u with h|h
  · rw [min_eq_left h]
    refine Eq.trans (sum_congr rfl fun t ht => ?_) (g.layers s hs')
    split
    next h' => simp [z,h'.trans h,ne_of_lt ((h'.trans h).trans_lt hub)]
    rfl
  rw [min_eq_right h.le]
  have hbs : b ≤ s := min'_le W s (mem_filter.mpr ⟨hs',h⟩)
  refine Eq.trans (sum_congr rfl fun t ht => ?_) total
  split
  · rfl
  next hh => simp [z,ne_of_gt (hbs.trans_lt (lt_of_not_ge hh)),
    (h.trans (lt_of_not_ge hh)).not_ge]

include g in
theorem clipped_cost (hu : 0 ≤ u) (hs : u < stop)
    (hx : x ∈ subtourLP n) (hm : 0 < m)
    (U : Fin m → Piece n) (hne : ∀ i, (U i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hb : B ⊆ F) (h0 : ∀ e ∈ B, p e = 0)
    (hbr : ∀ e ∈ B, (edgeGraph F).IsBridge e) (ht : SearchTree F p T) :
    (∑ e ∈ T, min (p e) u)+u*((numComp F:ℝ)-1) ≤
      u*(max ((∑ i, Incidence.missing x U F i)-2) 0 / 2 - (∑ e ∈ B, (1-Incidence.mass x U e))) +
      ∑ e ∈ F, Incidence.mass x U e * g.connection e := by
  obtain ⟨z,hz,tot,clip⟩ := g.clip_weights hu hs
  have hp : (∑ e ∈ T, min (p e) u) =
      ∑ t ∈ g.S, z t*((T.filter fun e => t ≤ p e).card:ℝ) := by
    refine Eq.trans (sum_congr rfl fun e he => (clip (p e) (g.all _ (ht.sub he))).symm) ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have total (r : ℝ) : u*r = ∑ t ∈ g.S, z t*r := by rw [← sum_mul,tot]
  rw [hp,← g.bill,total,total,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun t h => ?_)
  have hi : 0 ≤ ∑ e ∈ F \ induced F (below F p t), Incidence.mass x U e := by
    refine sum_nonneg fun e _ => ?_
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hz _ h).2 hi))
  rw [← mul_add,← mul_add]
  rcases le_or_gt t 0 with h'|h'
  · have he := le_antisymm ((hz _ h).2.trans_eq (g.small _ h h')) (hz _ h).1
    simp [he]
  apply mul_le_mul_of_nonneg_left _ (hz _ h).1
  rw [← add_sub_assoc,ht.high g.graph]
  exact search_rank hx hm U hne hd g.graph (filter_subset _ _)
    (fun e he => mem_filter.mpr ⟨hb he,(h0 _ he).trans_lt h'⟩) hbr

end Reservations.Paths.Search.Prices
#print axioms Reservations.Paths.Search.Prices.clipped_cost
