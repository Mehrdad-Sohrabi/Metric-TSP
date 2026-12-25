import CloudSecondAwardPoint
import CloudSecondUnrep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The partner test at the top of a singly represented mark. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j m q t : J} {a : A}

theorem special_partner (C : Source D) {v e : Bool} (hqm : D.ht q < D.ht m)
    (hsp : D.value t e = D.mark m + D.mark q)
    (hadj : D.Represented (D.mark m + D.value q v) → D.mark m + D.value q v ∈ C.δ.H)
    (z : Outcome J A) (hz : C.inSpan z (D.mark m + D.value q v)) :
    dry D q z := by
  have htq : t ≠ q := by
    intro ht
    subst t
    apply C.hh.sep m q (!e)
    calc D.mark m = D.mark m + D.mark q + D.mark q := by rw [add_assoc,double_zero,add_zero]
      _ = D.value q e + (D.value q e + D.value q (!e)) := by rw [← hsp,D.partner q e]
      _ = D.value q (!e) := by rw [← add_assoc,double_zero,zero_add]
  have hqt : D.ht q ≠ D.ht t := fun h => htq (D.inj h.symm)
  have hw : D.mark m + D.value q v = D.value q (!v) + D.value t e := by
    rw [hsp,← D.partner q v]
    calc D.mark m + D.value q v
        = D.mark m + D.value q v + (D.value q (!v) + D.value q (!v)) := by
          rw [double_zero,add_zero]
      _ = D.value q (!v) + (D.mark m + (D.value q v + D.value q (!v))) := by abel
  have hH : D.mark m + D.value q v ∈ C.δ.H := by
    apply hadj
    rcases lt_or_gt_of_ne hqt with hlt|hlt
    · exact ⟨t,q,e,!v,hlt,by rw [hw,add_comm]⟩
    exact ⟨q,t,!v,e,hlt,hw⟩
  let P := C.δ.pass C.hh z.ω
  have hF : C.inSpan z (D.value q (!v)) := by
    rw [hw] at hH hz
    rcases lt_or_gt_of_ne hqt with hlt|hlt
    · rw [add_comm] at hH hz
      exact ((D.productM z.x z.s P.toDescentM (C.δ.tests C.hh z.ω) P.hopp e (!v) hlt hH).mp hz).2
    exact ((D.productM z.x z.s P.toDescentM (C.δ.tests C.hh z.ω) P.hopp (!v) e hlt hH).mp hz).1
  exact entered_dry (D.top _ _) z hF

include H g hb
theorem unrep_fresh (hd : Narrow D d) {r : ℕ} (hm : D.Top r (D.mark j))
    (hs : Short D 32 a) (ha : D.Below (r+1) a) (h₀ : a ≠ 0) (hn : D.Nonslot a)
    (hu : ¬D.Represented a ∨ a ∈ C.δ.H) :
    cost μ d (fun z => dry D j z ∧ C.inSpan z a) ≤ 1/32 := by
  refine (fresh_row H hd hm hs ha (c:=1/16) ?_).trans (by norm_num)
  rintro (_|r) hr
  · rw [cost_none]
    exact H.unrep g hb hs h₀ hn hu
  rw [cost_some H]
  linarith only [H.unrep_cond g hb hs h₀ hn hu (hr r rfl)]

omit g hb in
theorem outside_dry (E : Event J A) (i : J) :
    cost μ none (fun z => E z ∧ ¬ dry D i z) = cost μ (some (D.mark i)) E / 2 := by
  rw [cost_none,cost_some H]
  have eq (z : Outcome J A) :
      ind (E z ∧ ¬dry D i z) = (1 - miss (D.mark i) z.x) * ind (E z) := by
    by_cases h : z.x (D.mark i) = 0 <;> simp [dry,miss,ind,h]
  rw [funext eq]
  ring

theorem partner_tariff {u v : Bool} (hqm : D.ht q < D.ht m)
    (hrep : D.mark j = D.value m u + D.value q v) (hsingle : ¬D.Double j)
    (hadj : D.Represented (D.mark m + D.value q v) → D.mark m + D.value q v ∈ C.δ.H) :
    Tariff C μ j m q u v (D.value m (!u)) := by
  let w := D.mark m + D.value q v
  let E (z : Outcome J A) := dry D j z ∧ C.inSpan z w
  have ht := D.repr_top u v hqm hrep
  have hw : D.mark j + D.value m (!u) = w := by
    rw [hrep,add_right_comm,D.partner]
  have low : D.Below (D.ht m) w := hw ▸ D.translate m ht (!u)
  have hs : Short D 32 w := ((Short.mark D m).add (Short.value D q v)).mono (by decide)
  have hn : w ≠ 0 := hw ▸ D.translate_ne (C.hh.sep j) m (!u)
  have hprice : ∀ d, Narrow D d → cost μ d E ≤ 1/32 :=
    fun d hd => unrep_fresh H g hb hd ht hs (fun i hi => low i (by omega)) hn
      (D.single_nonslot hqm hrep hsingle) (or_iff_not_imp_left.mpr (fun h => hadj (not_not.mp h)))
  have force (V : Event J A) (z : Outcome J A) (h : fee C j (D.value m (!u)) V z) :
      E z := ⟨h.1,hw ▸ h.2.1.1⟩
  have shr := outside_dry H E m
  have hs₀ := hprice none (narrow_none _)
  have hs₁ := hprice _ (narrow_mark _ m)
  constructor
  · intro d hd
    exact (mono H d (force _)).trans (hprice d hd)
  · intro _
    have hc : Knows C (D.ht m) 2 E := (knows_dry C _ j).pair (knows_span C hs (by decide) low) And
    have he : ∀ z, E {z with s := Selection.flip m z.s} ↔ E z := by
      intro z
      exact and_congr Iff.rfl (Pulse.before D (.coin m) true z (k:=D.ht m) le_rfl low (D.bound m).le C)
    have hforbid : cost μ none (fun z => E z ∧ wants D m u z) =
        cost μ none (fun z => E z ∧ dry D m z) / 2 := by
      have h := coin H (narrow_none D).good (hc.pair (knows_dry C _ m) And)
        (by decide) (fun z => and_congr (he z) Iff.rfl) u
      simpa only [and_assoc,wants] using h
    refine (mono H none (G:=fun z => E z ∧ ¬wants D m u z)
      (fun z h => ⟨force _ z h,fun f => h.2.2 (Or.inl f)⟩)).trans ?_
    rw [avoid H,hforbid]
    rw [avoid H] at shr
    linarith only [shr,hs₀,hs₁]
  rintro ⟨t,e,hsp⟩
  refine (mono H none (G:=fun z => E z ∧ ¬dry D m z) ?_).trans ?_
  · intro z h
    exact ⟨force _ z h,D.specW_q (special_partner C hqm hsp hadj z (force _ z h).2) h.2.2⟩
  linarith only [shr,hs₁]

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.partner_tariff
