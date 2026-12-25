import Reservations.RoutePackage

/-! # Pricing all the tests with one parity correction -/

noncomputable section
namespace Reservations.Route
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x w : Vec n} {G F : Edges n} {A U V : Piece n}

variable {K : Kit n}

theorem restored (hn : 1 ≤ n) (u : Unifies K) (J : Labels n) :
    (support (K.1 + J.val + copies (missed K.2.toFinset Rule.menu J) Rule.backup)).Connected := by
  let D := K.2.toFinset
  let M := K.1 + J.val + copies (missed D Rule.menu J) Rule.backup
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨?_⟩
  intro i j
  let A := univ.filter (fun v => (support M).Reachable i v)
  have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _,.refl _⟩
  have h (e) (he : e ∈ M) : e ∉ cutEdges A := by
    intro ha
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_cutEdges_iff''.mp ha
    have ne : v ≠ w := by rintro rfl; exact mem_compl.mp hw hv
    have ha : (support M).Adj v w := ⟨he,ne⟩
    exact mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans ha.reachable⟩)
  have hp : Passed A K := by
    refine ⟨fun _ he => h _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he)))),?_⟩
    intro r hr
    by_cases hd : Disjoint J r.menu
    · have hm : r ∈ missed D Rule.menu J := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr,hd⟩
      exact .inl (h _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨r,hm,rfl⟩))))
    obtain ⟨e,he,hj⟩ := not_disjoint_iff.mp hd
    exact .inr ⟨e,hj,h _ (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_val.mpr he)))))⟩
  exact (mem_filter.mp ((u A hp i (mem_univ _) j (mem_univ _)).mp hi)).2

theorem fee_bound (hc : IsMetric c) (hx : x ∈ subtourLP n) (S : Multiset (Rule n)) :
    (∑ r ∈ S.toFinset, Rule.fee c x r) ≤ (S.map (Rule.fee c x)).sum := by
  rw [Finset.sum_eq_multiset_sum,Multiset.toFinset_val]
  obtain ⟨T,ht⟩ := Multiset.le_iff_exists_add.mp S.dedup_le
  conv_rhs => rw [ht,Multiset.map_add,Multiset.sum_add]
  refine le_add_of_nonneg_right (Multiset.sum_nonneg ?_)
  intro y hy
  obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hy
  exact Rule.fee_nn hc hx r

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (clean : Clean K) (odd : OddAfter 0 K) (one : Unifies K) :
    TourAt c (Charge c c x K + lpCost c x/2) := by
  have hn' : 1 ≤ n := by omega
  have ho : ∀ r ∈ K.2.toFinset, Odd (crossings r.shore K.1) := by
    intro r hr
    simpa only [zero_add] using odd r (Multiset.mem_toFinset.mp hr)
  refine (reservation hn hc hx K.1 K.2.toFinset Rule.backup Rule.backup Rule.shore Rule.menu
    (fun r => c r.backup) clean.1 (fun _ hr => clean.2 _ (Multiset.mem_toFinset.mp hr))
    (fun _ _ => le_rfl) ho (fun J _ _ => restored hn' one J)).mono ?_
  rw [cost_add,cost_copies,sum_sub_distrib,charge_eq]
  have le := fee_bound hc hx K.2
  unfold Rule.fee at le ⊢
  linarith only [le]

end Reservations.Route
