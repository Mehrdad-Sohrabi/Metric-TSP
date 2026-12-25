import Reservations.WallPeel

/-! §8. Anchor all purchases at a single flexible direction.
When its opposite endpoint is outside the inner, buy a head in the
inner. Otherwise buy a tail outside it. Both kinds of purchases
together fit the full flexible mass, for every wall of cut at most
four. In particular this argument includes the range 1 < e ≤ 2. -/
noncomputable section
namespace Reservations.WallCharge
open Finset TSPGap Admissible
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D : Finset (Fin n)} {r : Fin n}
  {ι : Type} [Fintype ι] (p : ι → Fin n)
  (F : Finset (Finset (Fin n)))

/-- A head is a purchase pointing away from the anchor. A tail
is a purchase pointing toward it. Neither can use the anchor as
its other endpoint. -/
theorem anchored (hx : x ∈ subtourLP n) (hr : r ∉ D) (lo : D.Nonempty)
    (hi : cutSum x D ≤ 4) (sides : ∀ I ∈ F, Side x D r I)
    (m : ι → ℝ) (nn : 0 ≤ m) (a : ι)
    (safe : ∀ I ∈ F, missing x D I ≤ weight p m I ∧
      ((cutSum x D - 2) - (cutSum x I - 2)) / 2 ≤ weight p m (D ∪ I)ᶜ) :
    ∃ h t : ι → ℝ, 0 ≤ h ∧ 0 ≤ t ∧ h + t ≤ m ∧ h a = 0 ∧ t a = 0 ∧
      (∑ j, h j) + (∑ j, t j) ≤ (cutSum x D - 2) / 2 ∧
      (∀ I ∈ F, p a ∉ I → missing x D I ≤ weight p h I) ∧
      (∀ I ∈ F, p a ∈ I → missing x D I ≤ weight p t (D ∪ I)ᶜ) := by
  let H := F.filter fun I => p a ∉ I
  let T := F.filter fun I => p a ∈ I
  let Y := fun I : Finset (Fin n) => (D ∪ I)ᶜ
  have dis (I : Finset (Fin n)) : Disjoint I (Y I) :=
    disjoint_left.mpr fun _ hi hy => (mem_compl.mp hy) (mem_union_right _ hi)
  have parts (I) (hi : I ∈ F) : Dᶜ = I ∪ Y I := by
    simpa only [Y,union_comm D I] using compl_side (sides I hi).off.symm
  obtain ⟨h,hn,hm,heads,ht⟩ := shrink p H id (missing x D) m nn
    (fun I hi => (safe I (mem_filter.mp hi).1).1)
  have outside : weight p h Dᶜ = ∑ j, h j := by
    apply weight_total
    intro j hj
    obtain ⟨I,hI,hit,_⟩ := ht j hj
    exact mem_compl.mpr (disjoint_left.mp (sides I (mem_filter.mp hI).1).off hit)
  have ha : h a = 0 := by
    by_contra ne
    obtain ⟨I,hI,hit,_⟩ := ht a ne
    exact (mem_filter.mp hI).2 hit
  have away (I) (hiH : I ∈ H) (B) (hb : B ∈ T) : I ⊆ B ∨ I ⊆ Y B := by
    obtain ⟨fi,ai⟩ := mem_filter.mp hiH
    obtain ⟨fb,ab⟩ := mem_filter.mp hb
    rcases laminar hx hr hi (sides I fi) (sides B fb) with sub|sub|sep
    · exact .inl sub
    · exact (ai (sub ab)).elim
    exact .inr fun _ h => mem_compl.mpr fun bad => (mem_union.mp bad).elim
      (disjoint_left.mp (sides I fi).off h) (disjoint_left.mp sep h)
  have cap := tight_cap p h H hx hr lo hi (fun I hI => sides I (mem_filter.mp hI).1)
  have first (B) (hb : B ∈ T) : weight p h B ≤ (cutSum x B - 2) / 2 := by
    obtain ⟨fb,ab⟩ := mem_filter.mp hb
    refine cap B (fun _ h => mem_compl.mpr (disjoint_left.mp (sides B fb).off h))
      ⟨p a,ab,fun I hI _ => (mem_filter.mp hI).2⟩ ?_
    intro j pos hit
    obtain ⟨I,hI,ji,eq⟩ := ht j pos
    exact ⟨I,hI,ji,eq,(away I hI B hb).resolve_right fun sub =>
      disjoint_left.mp (dis B) hit (sub ji)⟩
  have last (B) (hb : B ∈ T) : weight p h (Y B) ≤ (cutSum x (Y B) - 2) / 2 := by
    have rb := (sides B (mem_filter.mp hb).1).root
    refine cap (Y B) (fun _ h => mem_compl.mpr fun hd => mem_compl.mp h (mem_union_left _ hd))
      ⟨r,mem_compl.mpr fun e => (mem_union.mp e).elim hr rb,
        fun I hI _ => (sides I (mem_filter.mp hI).1).root⟩ ?_
    intro j pos hit
    obtain ⟨I,hI,ji,eq⟩ := ht j pos
    exact ⟨I,hI,ji,eq,(away I hI B hb).resolve_left fun sub =>
      disjoint_left.mp (dis B) (sub ji) hit⟩
  have free : ∀ B ∈ T, missing x D B ≤ weight p (m - h) (Y B) := by
    intro B hb
    have fb := (mem_filter.mp hb).1
    have e := missing_eq (x:=x) (sides B fb).off
    have sy := (safe B fb).2
    have cy := last B hb
    rw [weight_sub]
    unfold Y at cy ⊢
    linarith only [cy,e,sy]
  obtain ⟨t,tn,tm,tails,tt⟩ := shrink p T Y (missing x D) (m - h) (sub_nonneg.mpr hm) free
  have ta : t a = 0 := by
    by_contra ne
    obtain ⟨B,hB,hit,_⟩ := tt a ne
    exact disjoint_left.mp (dis B) (mem_filter.mp hB).2 hit
  refine ⟨h,t,hn,tn,?_,ha,ta,?_,fun I hi he => heads I (mem_filter.mpr ⟨hi,he⟩),
    fun I hi he => tails I (mem_filter.mpr ⟨hi,he⟩)⟩
  · intro j
    exact (add_comm (h j) (t j)).trans_le (le_sub_iff_add_le.mp (tm j))
  let G := T.filter fun B => missing x D B = weight p t (Y B)
  by_cases has : G.Nonempty
  · obtain ⟨B,hB,minB⟩ := G.exists_min_image Finset.card has
    obtain ⟨tb,eq⟩ := mem_filter.mp hB
    obtain ⟨fb,ab⟩ := mem_filter.mp tb
    have total : weight p t (Y B) = ∑ j, t j := by
      apply weight_total
      intro j hj
      obtain ⟨J,hJ,hit,eqJ⟩ := tt j hj
      obtain ⟨fj,aj⟩ := mem_filter.mp hJ
      have sub : B ⊆ J := by
        rcases laminar hx hr hi (sides B fb) (sides J fj) with s|s|s
        · exact s
        · exact (eq_of_subset_of_card_le s (minB J (mem_filter.mpr ⟨hJ,eqJ⟩))).symm.subset
        exact (disjoint_left.mp s ab aj).elim
      exact mem_compl.mpr fun bad => mem_compl.mp hit (union_subset_union Subset.rfl sub bad)
    have combine := weight_add p h (dis B)
    rw [← parts B fb,outside] at combine
    have e := missing_eq (x:=x) (sides B fb).off
    have cy := last B tb
    have cb := first B tb
    unfold Y at total eq combine cy
    linarith only [total,eq,combine,e,cy,cb]
  have tz : ∑ j, t j = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_contra pos
    obtain ⟨B,hB,_,eq⟩ := tt j pos
    exact has ⟨B,mem_filter.mpr ⟨hB,eq⟩⟩
  have full : weight p h Dᶜ ≤ (cutSum x Dᶜ - 2) / 2 := by
    refine cap Dᶜ Subset.rfl ⟨r,mem_compl.mpr hr,
      fun I hI _ => (sides I (mem_filter.mp hI).1).root⟩ ?_
    intro j pos _
    obtain ⟨I,hI,hit,eq⟩ := ht j pos
    exact ⟨I,hI,hit,eq,fun _ u =>
      mem_compl.mpr (disjoint_left.mp (sides I (mem_filter.mp hI).1).off u)⟩
  have flip : cutSum x Dᶜ = cutSum x D := by
    rw [cutSum_eq_pairSum,compl_compl,pairSum_comm,← cutSum_eq_pairSum]
  rw [outside,flip] at full
  rwa [tz,add_zero]

end Reservations.WallCharge
#print axioms Reservations.WallCharge.anchored
