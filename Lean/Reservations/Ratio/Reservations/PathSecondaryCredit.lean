import Reservations.PathSiteWitness

/-!
# Section 6.1, secondary component credit

The supplement of a chosen witness is exactly the positive part of one
minus the interval mass sent to it at that step. The estimate pays both the
credit in the incidence lemma and the extra contacts used in Section 6.4.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.SiteWitnesses
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {s : Step n} {U V : Piece n}
  (W : SiteWitnesses q)

def supplement (R : Region d) (s : Step n) (U : Piece n) : ℝ :=
  max 0 (1 - R.load s U)

/-- The paper's credit ĉ. It is zero at a primary site. -/
def credit (s : Step n) : ℝ :=
  if s.increase R = 0 then 0 else
    if (W.freeSides s).Nonempty then 1 else min 1 (q.outsidePrincipal s)

theorem credit_range (hx : x ∈ subtourLP n) (s) : 0 ≤ W.credit s ∧ W.credit s ≤ 1 := by
  rw [credit]
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_min zero_le_one (q.outsidePrincipal_nn hx _),min_le_left _ _⟩

theorem credit_strong (hs : s ∈ q.steps) (h : (W.freeSides s).Nonempty) : W.credit s = 1 := by
  have h₁ := card_pos.mpr h
  have h₂ := W.occupied_free_count hs
  rw [credit,ite_eq_right (by omega : s.increase R ≠ 0),ite_eq_left h]

theorem credit_weak (hs : s ∈ q.steps) (h : s.increase R ≠ 0) (hw : W.credit s < 1) :
    W.freeSides s = ∅ ∧ W.credit s = q.outsidePrincipal s ∧ q.outsidePrincipal s < 1 := by
  have hn : ¬(W.freeSides s).Nonempty := fun hp => hw.ne (W.credit_strong hs hp)
  have eq : W.credit s = min 1 (q.outsidePrincipal s) := by
    rw [credit,ite_eq_right h,ite_eq_right hn]
  have hl : q.outsidePrincipal s < 1 := by
    by_contra! hh
    exact hw.ne (eq.trans (min_eq_left hh))
  exact ⟨not_nonempty_iff_eq_empty.mp hn,eq.trans (min_eq_right hl.le),hl⟩

theorem credit_of_contact (hs : s ∈ q.steps) (hr : U ∈ s.rest) (hu : U ∉ s.C)
    (hv : V ∈ s.ends) (he : R.graph.Adj V U) (h : U ∉ q.final ∨ ∃ a, q.Safe U a) :
    W.credit s = 1 := by
  have hm := cluster_self R.graph hr
  have hd : cluster R.graph s.rest U ∈ s.sides R := Step.side_iff.mpr
    ⟨fun eq => hu (eq ▸ hm),mem_image_of_mem _ hr,V,hv,U,hm,he⟩
  exact W.credit_strong hs ⟨_,W.excluded hs hd hm hv he h⟩

theorem supplement_le (hx : x ∈ subtourLP n) (s U) : supplement R s U ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (R.load_nn hx _ _))

theorem supplement_exact (s : Step n) (A : Finset (Piece n)) :
    (∑ U ∈ A, supplement R s U) + (∑ U ∈ A, min 1 (R.load s U)) = (A.card:ℝ) := by
  rw [← sum_add_distrib,← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun U _ => ?_
  rw [supplement]
  rcases le_total 1 (R.load s U) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),zero_add]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),sub_add_cancel]

theorem clipped_lower (hx : x ∈ subtourLP n) (s : Step n) (A : Finset (Piece n)) :
    min 1 (∑ U ∈ A, R.load s U) ≤ ∑ U ∈ A, min 1 (R.load s U) := by
  by_cases ha : ∀ U ∈ A, R.load s U ≤ 1
  · refine (min_le_right _ _).trans_eq (sum_congr rfl fun U hu => ?_)
    exact (min_eq_right (ha U hu)).symm
  push Not at ha
  obtain ⟨U,hu,hl⟩ := ha
  refine (min_le_left _ _).trans ?_
  have h := single_le_sum (f := fun V => min 1 (R.load s V)) (s := A)
    (fun V _ => le_min zero_le_one (R.load_nn hx _ _)) hu
  rwa [min_eq_left hl.le] at h

/-- The side components with a witness cost one minus their clipped mass.
When all sides have a witness, the clipped amounts cover the secondary credit. -/
theorem secondary_charge (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    (∑ U ∈ W.chosen s \ s.C, supplement R s U) + max (W.credit s)
      ((W.freeSides s).card:ℝ) ≤ s.increase R := by
  have hb : ((W.chosen s \ s.C).card:ℝ) + (W.freeSides s).card ≤ s.increase R :=
    by exact_mod_cast W.occupied_free_count hs
  rcases (W.freeSides s).eq_empty_or_nonempty with hh|hh
  · have hc : W.credit s ≤ min 1 (q.outsidePrincipal s) := by
      rw [credit,ite_eq_right (not_nonempty_iff_eq_empty.mpr hh)]
      split
      · exact le_min zero_le_one (q.outsidePrincipal_nn hx s)
      exact le_rfl
    rw [W.supported_sum hs hh] at hc
    rw [hh,card_empty,Nat.cast_zero,max_eq_left (W.credit_range hx _).1]
    rw [hh,card_empty,Nat.cast_zero,add_zero] at hb
    exact (add_le_add le_rfl (hc.trans (clipped_lower hx s _))).trans
      ((supplement_exact s _).trans_le hb)
  have hh' : (1:ℝ) ≤ (W.freeSides s).card := by exact_mod_cast card_pos.mpr hh
  rw [max_eq_right ((W.credit_range hx _).2.trans hh')]
  refine (add_le_add_left ?_ _).trans hb
  rw [← mul_one ((W.chosen s \ s.C).card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => supplement_le hx _ _

/-- Any collection of distinct secondary attachments to ordinary vertices
is eligible, including the entire set of ordinary-contact components. -/
theorem secondary_extra (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    {u : ℕ} (hu : u ≤ (ordinarySides q s).card) :
    (∑ U ∈ W.chosen s \ s.C, supplement R s U) + W.credit s +
      max ((u:ℝ)-1) 0 ≤ s.increase R := by
  have h : (u:ℝ) ≤ (W.freeSides s).card := Nat.cast_le.mpr (hu.trans (card_le_card (W.ordinary_free hs)))
  rw [add_assoc]
  refine le_trans (add_le_add le_rfl ?_) (W.secondary_charge hx hs)
  rw [add_max]
  refine max_le ?_ (by rw [add_zero]; exact le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  linarith only [h,(W.credit_range hx s).2]

end Reservations.Bands.Region.Schedule.SiteWitnesses
