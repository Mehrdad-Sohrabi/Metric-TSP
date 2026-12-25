import CloudAwardEmptyCore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Budget of the common and opposite exclusions -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b e : Bool}
    {a : A} {d : Option A} {m : ℕ}

def ResidualPrice (C : Source D) (μ : Mean J A) : Prop :=
  ∀ {d : Option A} {j : J} {m : ℕ} {a : A}, Narrow D d → D.Top m (D.mark j) →
    Short D 32 a → D.Below (m+1) a → a ≠ 0 → D.Nonslot a →
    (¬D.Represented a ∨ a ∈ C.δ.H) →
    cost μ d (fun z => dry D j z ∧ C.inSpan z a) ≤ 1/32

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
    (strong : ResidualPrice C μ)
include H g hb

theorem bare_none (hm : D.Top m (D.mark j)) (hu : ¬D.Represented (D.mark j))
    (ho : D.owner m = none) (d : Option A) : cost μ d (bareLoss C j) = 0 := by
  apply cost_zero H
  intro z hit
  obtain ⟨i,e,top,_⟩ := bare_has hu hm z hit.2
  have h := (D.owner_eq m i).mpr (D.unique_top top hm)
  rw [ho] at h
  contradiction

theorem opp_total (hd : Narrow D d) (hm : D.Top m (D.mark j)) (hu : ¬D.Represented (D.mark j))
    (U : Finset A) (hU : U ⊆ C.δ.red j b) :
    ∑ c ∈ U, cost μ d (oppLoss C j c) ≤ U.card / 16 := by
  have h := Finset.sum_le_sum (s:=U) fun a ha => empty_opp H g hb hd hm hu (hU ha)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

include strong
theorem bare_price (hd : Narrow D d) (hm : D.Top m (D.mark j)) (hu : ¬D.Represented (D.mark j)) :
    cost μ d (bareLoss C j) ≤ 3/32 := by
  cases ho : D.owner m with
  | none =>
    rw [bare_none H g hb hm hu ho]
    norm_num
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    obtain ⟨e,keep⟩ := C.δ.empty j hu i hm
    have ht := D.lower_top hm (D.mark_lower j)
    let F : Bool → Event J A := fun b z => dry D j z ∧ C.inSpan z (D.mark j + D.value i b)
    have left : cost μ d (F e) ≤ 1/32 :=
      strong hd hm (empty_short _ _ _ _) (empty_below hm le_rfl e)
        (D.translate_ne (C.hh.sep j) i e) (empty_nonslot C.hh hu ht e) (or_iff_not_imp_left.mpr
          (fun h => keep (not_not.mp h)))
    have right : cost μ d (F (!e)) ≤ 1/16 :=
      empty_fresh H g hb hd hm (empty_short _ _ _ _) (empty_below hm le_rfl (!e))
        (D.translate_ne (C.hh.sep j) i _) (empty_nonslot C.hh hu ht _)
    refine (mono H d (G:=fun z => F e z ∨ F (!e) z) ?_).trans
      ((union_le H d _ _).trans (by linarith only [left,right]))
    intro z hit
    obtain ⟨k,b,top,pin⟩ := bare_has hu hm z hit.2
    obtain rfl := D.inj (D.unique_top top hm)
    by_cases eq : b = e
    · exact .inl ⟨hit.1,eq ▸ pin⟩
    have other : b = !e := by cases b <;> cases e <;> simp_all
    exact .inr ⟨hit.1,other ▸ pin⟩

theorem empty_limit (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j))
    (U : Finset A) (hU : U ⊆ C.δ.red j b) {E : Event J A}
    (cut : ∀ z, E z → bareLoss C j z ∨ ∃ a ∈ U, oppLoss C j a z) :
    cost μ d E ≤ 3/32 + U.card / 16 := by
  obtain ⟨m,hm⟩ := g.complete _ (C.hh.nz j)
  exact (loss_split H d U cut).trans (add_le_add (bare_price H g hb strong hd hm hu)
    (opp_total H g hb hd hm hu U hU))

theorem limited_subset (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j))
    (U : Finset A) (hU : U ⊆ C.δ.red j b) :
    cost μ d (fun z => dry D j z ∧ (C.inSpan z (D.mark j) ∨
      (∃ S ∈ D.commonTests j, ∀ v ∈ S, C.inSpan z v) ∨ ∃ c ∈ U, C.inSpan z (D.mark j + c))) ≤
    3/32 + U.card / 16 := by
  apply empty_limit H g hb strong hd j b hu U hU
  rintro z ⟨hz,mark|test|⟨c,hc,hit⟩⟩
  · exact .inl ⟨hz,.inl mark⟩
  · exact .inl ⟨hz,.inr test⟩
  by_cases h : C.inSpan z (D.mark j)
  · exact .inl ⟨hz,.inl h⟩
  exact .inr ⟨c,hc,hz,hit,h⟩

theorem limited_partial (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j))
    (U : Finset A) (hU : U ⊆ C.δ.red j b) :
    cost μ d (fun z => lost C j b z ∧ ∀ c ∈ U, ¬ opp C j c z) ≤ 7/32 - U.card/16 := by
  have small : (((C.δ.red j b \ U).card : ℕ) : ℝ) + U.card ≤ 2 := by
    have eq := card_sdiff_add_card_eq_card hU
    have h : (C.δ.red j b \ U).card + U.card ≤ 2 := eq.trans_le (C.δ.red_two j b)
    exact_mod_cast h
  refine le_trans (empty_limit H g hb strong hd j b hu (C.δ.red j b \ U) sdiff_subset ?_)
    (by linarith only [small])
  intro z hit
  rcases loss_parts hu z hit.1 with h|⟨c,hc,h⟩
  · exact .inl h
  exact .inr ⟨c,mem_sdiff.mpr ⟨hc,fun hm => hit.2 c hm h.2⟩,h⟩

theorem limited_loss (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) :
    cost μ d (lost C j b) ≤ 7/32 := by
  simpa using limited_partial H g hb strong hd j b hu ∅ (empty_subset _)

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.limited_subset
#print axioms Reservations.Paper.Fair.Search.Select.Award.limited_loss
