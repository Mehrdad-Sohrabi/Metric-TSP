import RecursiveTSP.PartnerRouting
import RecursiveTSP.CleanWeight
import RecursiveTSP.CleanTail

/-!
# The deferred payment

On a clean outcome the designated extremal bundle pays nothing. On
the other whole bundle, oddness forces the same internal tail as the
strict-inclusion case of the two-terminal estimate. The small remaining
mass is paid at the unconditional acceptance rate.
-/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {B : Bundles c x}
  {μ : TreeDist n (r.restrict x)} {G : Labels n} {S A U V : Shore n}

private theorem orientation (l : Link x r G) (hs : Small x r S)
    (hor : (A = l.A ∧ U = l.U ∧ V = l.V) ∨ (A = l.B ∧ U = l.V ∧ V = l.U))
    (hsub : S ⊂ U) (ha : A ⊆ S) (hc : cutSum x U ≤ 2.00025)
    (hm : 0.9915 ≤ pairSum x S V) : l.Oriented S U := by
  have he : Exclusion x A U V S :=
    ⟨hs.nonempty,hsub,.inr ⟨hs.mass,by linarith only [hm]⟩⟩
  have hbound : cutSum x S ≤ 2.003 := by linarith only [hs.mass]
  rcases hor with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · refine ⟨.inl rfl,hsub.1,hbound,fun _ => hc,?_,?_⟩
    · intro e hg
      obtain ⟨a,ha',b,hb,rfl⟩ := (mem_filter.mp (l.label ▸ hg : e ∈ betweenEdges l.A l.B)).2
      exact mem_cutEdges_pair.mpr (.inl
        ⟨ha ha',fun h => disjoint_left.mp l.left.outside (hsub.1 h) hb⟩)
    · exact fun _ _ h => mem_union.mpr (.inl (mem_banned.mpr ⟨S,he,h⟩))
  · refine ⟨.inr rfl,hsub.1,hbound,fun _ => hc,?_,?_⟩
    · intro e hg
      obtain ⟨a,ha',b,hb,rfl⟩ := (mem_filter.mp (l.label ▸ hg : e ∈ betweenEdges l.A l.B)).2
      exact mem_cutEdges_pair.mpr (.inr
        ⟨ha hb,fun h => disjoint_left.mp l.right.outside (hsub.1 h) ha'⟩)
    · intro _ e h
      rw [union_comm] at h
      exact mem_union.mpr (.inr (mem_banned.mpr ⟨S,he,h⟩))

private theorem clean_odd_bound (l : Link x r G) (K : BoundaryLaw μ l.data)
    (hx : x ∈ subtourLP n) (hs : Small x r S) (hu : l.Oriented S U) (hsub : S ⊂ U) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then l.cleanChance K hx T else 0) ≤
      0.115 * 0.008875 := by
  have ht := l.even_tail K hx hu Subset.rfl hsub hs.nonempty
  have hh := (Finset.ssubset_iff_subset_ne.mp hsub).2
  rw [ite_eq_right hh] at ht
  have hm := l.split_budget hx hu.side hu.sub
  rw [inter_eq_left.mpr hu.crosses] at hm
  have hext : 0 ≤ ∑ e ∈ betweenEdges S (l.U ∪ l.V)ᶜ, x e :=
    sum_nonneg fun _ _ => hx.1 _
  have hg : 0.9915 ≤ ∑ e ∈ G, x e := by
    rw [l.label,sum_betweenEdges x l.marked.sep]
    exact l.marked.mass hx
  refine le_trans ?_ (ht.trans (by linarith only [hs.mass,hu.small hh,hm,hext,hg]))
  refine avg_mono μ fun T hT => ?_
  split
  · rename_i ho
    by_cases hc : l.cleanChance K hx T = 0
    · simp only [hc,ite_self,le_refl]
    have hc' := l.success_one (l.clean_success K hx hT hc)
    have heq : (T ∩ cutEdges S).card = (T ∩ (cutEdges S \ G)).card + (G ∩ T).card := by
      rw [inter_comm G T,← card_union_of_disjoint
        (disjoint_left.mpr (fun _ ha hb =>
          (mem_sdiff.mp (mem_inter.mp ha).2).2 (mem_inter.mp hb).2)),
        ← inter_union_distrib_left,sdiff_union_of_subset hu.crosses]
    rw [heq,hc',Nat.odd_add_one,Nat.not_odd_iff_even] at ho
    rw [ite_eq_left ho]
  · exact ite_nonneg (l.cleanChance_bounds K hx T).1 le_rfl

variable (links : ∀ h : ↥B.family, Link x r h.val)
  (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
  {I J : Labels n}

private theorem zero_extremal (k : ↥B.family) (he : S = (links k).U ∨ S = (links k).V)
    (hj : J ⊆ k.val) {T : Labels n} (ht : μ.prob T ≠ 0) :
    charge links laws hx S J T = 0 := by
  rw [charge_bundle links laws hx k hj]
  split
  · rename_i ho
    refine mul_eq_zero_of_right _ (by_contra fun hn => ?_)
    obtain ⟨hc,ha⟩ := (links k).cleanChance_ne (laws k) hx hn
    have h := ((laws k).plan hx).clean_even hx ht ha (links k).sep rfl sdiff_subset sdiff_subset hc
    have hh : (cutEdges S ∩ T).card = 2 :=
      he.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
    rw [inter_comm,hh,Nat.odd_iff] at ho
    omega
  · rfl

private theorem union_charge (S : Shore n) (I J : Labels n) (T : Labels n) :
    charge links laws hx S (I ∪ J) T ≤
      charge links laws hx S I T + charge links laws hx S J T := by
  unfold charge
  split
  · exact (le_add_of_nonneg_right (sum_nonneg (s := I ∩ J)
      (fun e _ => (nonnegative links laws hx T e).2))).trans_eq sum_union_inter
  · simp

theorem deferred_of_parts (hs : Small x r S) (k : ↥B.family)
    (he : S = (links k).U ∨ S = (links k).V) (hj : J ⊆ k.val)
    (hr : (∑ e ∈ cutEdges S \ (I ∪ J), x e) ≤ 0.017+1.5*0.00025)
    (hi : Disjoint I B.marked ∨ ∃ h : ↥B.family, I = h.val ∧ ∃ A U V,
        ((A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
          (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)) ∧
        S ⊂ U ∧ A ⊆ S ∧ cutSum x U ≤ 2.00025 ∧ 0.9915 ≤ pairSum x S V) :
    Deferred links laws hx S := by
  refine ⟨k,he,?_⟩
  let D := cutEdges S \ (I ∪ J)
  have h : μ.expect (charge links laws hx S (cutEdges S)) ≤
      μ.expect (charge links laws hx S I) + μ.expect (charge links laws hx S D) := by
    rw [← μ.expect_add]
    refine avg_mono μ fun T ht => ?_
    have h' := (union_charge links laws hx S (I ∪ J) D T).trans
      (add_le_add_left (union_charge links laws hx S I J T) _)
    rw [zero_extremal links laws hx k he hj ht,add_zero] at h'
    refine le_trans ?_ h'
    unfold charge
    split
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => (nonnegative links laws hx T e).2)
      intro e he
      by_cases hh : e ∈ I ∪ J
      · exact mem_union.mpr (.inl hh)
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨he,hh⟩))
    · exact le_rfl
  have hβ := beta_pos.le
  have hd : μ.expect (charge links laws hx S D) ≤ beta * 0.115 * (0.017+1.5*0.00025) :=
    (exceptional_mean links laws hx S D).trans
      (mul_le_mul_of_nonneg_left hr (mul_nonneg hβ (by norm_num)))
  rcases hi with hd' | ⟨j,rfl,A,U,V,hor,hsub,ha,hc,hm⟩
  · have hzero : charge links laws hx S I = fun _ => 0 := by
      funext T
      unfold charge
      split
      · refine sum_eq_zero fun e he => ?_
        have hn := disjoint_left.mp hd' he
        simp [cleanDiscount,failedDiscount,Acceptance.discount,hn]
      · rfl
    rw [hzero,μ.expect_const] at h
    linarith only [h,hd,hβ]
  have hu := orientation (links j) hs hor hsub ha hc hm
  have hy := clean_odd_bound (links j) (laws j) hx hs hu hsub
  have hm' : (∑ e ∈ j.val, x e) ≤ 1.003 := by
    refine (sum_le_sum_of_subset_of_nonneg (links j).extremal_bundle
      (fun e _ _ => hx.1 e)).trans ?_
    rw [sum_betweenEdges x (links j).sep]
    exact extremal_mass_upper hx (links j).marked (links j).left (links j).right
  rw [mean_bundle links laws hx j Subset.rfl] at h
  have hi := mul_le_mul_of_nonneg_left hy
    (mul_nonneg hβ (show 0 ≤ ∑ e ∈ j.val,x e from sum_nonneg fun _ _ => hx.1 _))
  linarith only [h,hd,hi,mul_le_mul_of_nonneg_left hm' hβ,hβ]

end RecursiveTSP.Classification
