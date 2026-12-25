import CloudSecondAwardGate
import CloudSecondNonslot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exclusions when the current mark has no slot representation -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b e : Bool}
    {a : A} {d : Option A} {m : ℕ}

def bare (C : Source D) (j : J) (z : Outcome J A) :=
  C.inSpan z (D.mark j) ∨ ∃ S ∈ D.commonTests j, ∀ v ∈ S, C.inSpan z v

def bareLoss (C : Source D) (j : J) (z : Outcome J A) := dry D j z ∧ bare C j z

def oppLoss (C : Source D) (j : J) (a : A) (z : Outcome J A) := dry D j z ∧ opp C j a z

theorem bare_has (hu : ¬D.Represented (D.mark j)) (hm : D.Top m (D.mark j))
    (z : Outcome J A) (hit : bare C j z) :
    ∃ t e, D.Top (D.ht t) (D.mark j) ∧ C.inSpan z (D.mark j + D.value t e) := by
  rcases hit with hit|⟨S,hS,h⟩
  · cases ho : D.owner m with
    | none => exact (D.outsideR _ _ _ hm ho hit).elim
    | some t =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have pin := ((D.entryR _ _ _ t hm).mp hit).2
      exact ⟨t,z.s t,hm,D.LR_mono _ _ _ (D.bound t).le pin⟩
  rcases D.mem_common.mp hS with ⟨t,top,rfl⟩ | ⟨_,t,e,top,rfl⟩ | ⟨q,_⟩
  · exact ⟨t,true,top,h _ (by simp)⟩
  · exact ⟨t,e,top,h _ (by simp)⟩
  exact (hu ⟨q.k,q.i,q.c,q.b,q.earlier,q.pair.trans (add_comm _ _)⟩).elim

theorem loss_parts (hu : ¬D.Represented (D.mark j))
    (z : Outcome J A) (hit : lost C j b z) :
    bareLoss C j z ∨ ∃ a ∈ C.δ.red j b, oppLoss C j a z := by
  obtain ⟨hz,h⟩ := hit
  by_cases mark : C.inSpan z (D.mark j)
  · exact .inl ⟨hz,.inl mark⟩
  have nd : ¬D.Double j := fun ⟨i,k,l,u,v,w,lt,_,eq,_⟩ => hu ⟨i,k,u,v,lt,eq⟩
  rcases h with pin | h
  · exact (mark (D.LR_mono _ _ _ (D.bound j).le pin)).elim
  simp only [Source.rule,paperRule,not_and_or,not_forall,not_not] at h
  rcases h with ⟨S,hS,sub⟩|⟨v,hv,_⟩|⟨a,ha,pin⟩
  · exact .inl ⟨hz,.inr ⟨S,hS,fun v hv =>
      D.LR_mono _ _ _ (D.bound j).le (sub (Finset.mem_coe.mpr hv))⟩⟩
  · simp [Descending.tests,nd] at hv
  exact .inr ⟨a,ha,hz,D.LR_mono _ _ _ (D.bound j).le pin,mark⟩

theorem empty_nonslot (hh : D.Distinct) (hu : ¬D.Represented (D.mark j))
    (htj : D.ht t < D.ht j) (e : Bool) : D.Nonslot (D.mark j + D.value t e) := by
  intro k c h
  have hmk : D.mark j = D.value t e + D.value k c := by
    rw [← h,add_left_comm,double_zero,add_zero]
  rcases lt_trichotomy (D.ht k) (D.ht t) with hkt|hkt|hkt
  · exact hu ⟨t,k,e,c,hkt,hmk⟩
  · obtain rfl := D.inj hkt
    by_cases hec : e = c
    · subst hec
      rw [double_zero] at hmk
      exact hh.nz j hmk
    have hc : c = !e := by cases e <;> cases c <;> simp_all
    rw [hc,D.partner] at hmk
    exact htj.ne (congrArg D.ht (hh.inj hmk).symm)
  exact hu ⟨k,t,c,e,hkt,hmk.trans (add_comm _ _)⟩

theorem empty_short (D : System I J A) (j t : J) (e : Bool) :
    Short D 32 (D.mark j + D.value t e) :=
  ((Short.mark _ _).add (Short.value _ _ _)).mono (by decide)

theorem empty_below (hm : D.Top m (D.mark j)) (ht : D.ht t ≤ m) (e : Bool) :
    D.Below (m+1) (D.mark j + D.value t e) :=
  D.below_add hm.1 (fun l hl => (D.top t e).1 l (by omega))

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
include H g hb

theorem empty_fresh (hd : Narrow D d) (hm : D.Top m (D.mark j))
    (hs : Short D 32 a) (ha : D.Below (m+1) a) (h₀ : a ≠ 0) (hn : D.Nonslot a) :
    cost μ d (fun z => dry D j z ∧ C.inSpan z a) ≤ 1/16 := by
  have h : ∀ d', Good D d' → cost μ d' (fun z => C.inSpan z a) ≤ 1/8 := by
    intro d' good
    cases d' with
    | none => rw [cost_none]; exact H.nonslot g hb hs h₀ hn
    | some u =>
      rw [cost_some H]
      linarith only [H.nonslot_cond g hb hs h₀ hn (good u rfl)]
  exact (fresh_row H hd hm hs ha h).trans (by norm_num)

theorem empty_opp (hd : Narrow D d) (hm : D.Top m (D.mark j))
    (hu : ¬D.Represented (D.mark j)) (ha : a ∈ C.δ.red j b) :
    cost μ d (oppLoss C j a) ≤ 1/16 := by
  obtain ⟨t,e,htj,rfl⟩ := C.δ.slots _ _ _ ha
  rcases lt_or_ge m (D.ht t) with lt|le
  · exact (opp_high H g hb hd.good hm lt htj e).trans (by norm_num)
  exact (mono H d (fun _ h => ⟨h.1,h.2.1⟩)).trans
    (empty_fresh H g hb hd hm (empty_short _ _ _ _) (empty_below hm le e)
      (D.translate_ne (C.hh.sep j) t e) (empty_nonslot C.hh hu htj e))

omit g hb in
theorem loss_split {E : Event J A} (d : Option A) (U : Finset A)
    (cut : ∀ z, E z → bareLoss C j z ∨ ∃ a ∈ U, oppLoss C j a z) :
    cost μ d E ≤ cost μ d (bareLoss C j) + ∑ a ∈ U, cost μ d (oppLoss C j a) := by
  refine sum_bound H U (oppLoss C j) (bareLoss C j) ?_ d
  intro z
  have nn := Finset.sum_nonneg (s:=U) fun a _ => ind_nonneg (oppLoss C j a z)
  by_cases hit : E z
  · rcases cut z hit with h|⟨a,ha,h⟩
    · exact le_add_of_le_of_nonneg (ind_imp (fun _ => h)) nn
    have sub := Finset.single_le_sum (f:=fun a => ind (oppLoss C j a z))
      (fun _ _ => ind_nonneg _) ha
    exact le_add_of_nonneg_of_le (ind_nonneg _) ((ind_imp (fun _ => h)).trans sub)
  rw [ind_zeroP hit]
  exact add_nonneg (ind_nonneg _) nn

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.empty_opp
