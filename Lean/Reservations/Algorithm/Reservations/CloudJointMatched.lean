import Reservations.CloudJointMatching
import Reservations.CloudJointWaiver
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reserve one increase at each nonempty region. Every positive
charge still needing money has its own eligible costly label. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Bands.Residual Assembly Discount.Cutoff Route
set_option maxHeartbeats 1250000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {i : Fin L.m}
  {S : Finset (Fin L.m)} {R : d.Region}

theorem two_final {U V : Piece (n+1)}
    (hU : U ∈ (L.localPlan (L.site i)).final) (hV : V ∈ (L.localPlan (L.site i)).final)
    (apart : part L (Route.top L i) U ≠ part L (Route.top L i) V) :
    2 ≤ (L.localPlan (L.site i)).pieces.card := by
  let key := finalKey L (L.site i)
  have ne : key U ≠ key V := by
    intro eq
    obtain ⟨u,hu⟩ := (final_cell hU).1.nonempty
    obtain ⟨v,hv⟩ := (final_cell hV).1.nonempty
    apply apart
    rw [part_eq (top_band L i) (i:=i) rfl (final_cell hU).1 hu,
        part_eq (top_band L i) (i:=i) rfl (final_cell hV).1 hv]
    exact span_eq_iff.mpr (final_prefix rfl hU hV hu hv eq)
  have sub : {key U,key V} ⊆ (L.localPlan (L.site i)).pieces :=
    insert_subset (mem_image_of_mem _ hU) (singleton_subset_iff.mpr (mem_image_of_mem _ hV))
  exact (card_pair ne).symm.le.trans (card_le_card sub)

def refund (R : d.Region) (S : Finset (Fin L.m)) :=
  if S.Nonempty then 0.062563 * R.price else 0

def HasLabels (W : Realized L T) (S : Finset (Fin L.m)) :=
  ∃ e : Fin L.m → Label (n+1), Set.InjOn e S ∧ ∀ i ∈ S, e i ∈ candidates W i

theorem select_labels (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (reg : ∀ i ∈ S, L.site i = R)
    (far : ∀ i ∈ S, farClass L i)
    (third : ∀ i ∈ S, Exceptional L i (part L (splitAt L i 0.025)))
    (apart : S.Nonempty → 2 ≤ (L.localPlan R).pieces.card)
    (pay : Fin L.m → ℝ) (maxpay : ∀ i ∈ S, pay i ≤ 0.062563 * R.price) :
    ∃ A ⊆ S, HasLabels W A ∧
      (∑ i ∈ S, pay i) + refund (L:=L) R S ≤ (∑ i ∈ A, pay i) +
        ∑ s ∈ (L.localPlan R).steps, 0.062563 * R.price * (s.increase R:ℝ) := by
  have nn : 0 ≤ 0.062563 * R.price := mul_nonneg (by norm_num) (d.positive _).le
  obtain ⟨A,sub,e,inj,ok,h⟩ := fees_paid pay nn maxpay
    (distinct_offers W hT full reg far third)
  refine ⟨A,sub,⟨e,inj,ok⟩,?_⟩
  by_cases ne : S.Nonempty
  · rw [refund,ite_eq_left ne,←mul_sum]
    rw [Nat.cast_sub (apart ne),Nat.cast_ofNat] at h
    rw [(L.localPlan R).piece_count] at h
    linarith only [h]
  have emp := not_nonempty_iff_eq_empty.mp ne
  have ea : A = ∅ := Subset.antisymm (emp ▸ sub) (empty_subset _)
  rw [refund,ite_eq_right ne,emp,ea,sum_empty,add_zero,zero_add]
  exact sum_nonneg fun _ _ => mul_nonneg nn (Nat.cast_nonneg _)

end Reservations.Manuscript.Sparse.Triangle
