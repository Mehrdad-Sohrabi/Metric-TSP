import Reservations.SiteOtherTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The second lower branch near fH

When both members touch the other component, a competing trial
rules out both a small first member and any small neighbour of
that first member in the other component. A positive charge there
therefore gives a small assignment. The actual count row then has
at least 0.170 spare against the zero-assignment entry.
-/
namespace Reservations.Sites.High
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

theorem near_second_count {z : ℚ} (hz : z ≤ 0.260) {k : ℕ} (hk : k ≠ 0) :
    0.170 + zero true true z ≤ actual k true true z := by
  have ha : 0.170 ≤ r*U-2*c*U+Gstar+Astar := by decide +kernel
  have hb : 0.170 + zero true true 0.260 ≤ three true true 0.260 := by decide +kernel
  have hc : 0 ≤ cQ-r/3 := by decide +kernel
  rw [actual,ite_eq_right hk]
  split
  · simp only [zero,zeroExtra,oneTwo,middle,assignedExtra,ite_true]
    linarith only [ha]
  simp only [zero,zeroExtra,three,assignedExtra,capacity,ite_true] at hb ⊢
  linarith only [hb,mul_nonneg hc (sub_nonneg.mpr hz)]

end Reservations.Sites.High

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3000000
set_option maxRecDepth 6900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem second_small_assigned {i : Fin L.m} (full : (L.localPlan (L.site i)).Full)
    (hi : highSingle L i) (hz : (L.trial i).z ≤ 0.260)
    (hc : bothTouched L i) : highCount L i ≠ 0 := by
  let s := L.step i
  let R := L.site i
  let Q := L.localPlan R
  have hs := L.in_plan i
  have h := L.avail i
  have hmax := (L.step_chosen full).maximal_of_not_preferred (fun h => hi.2.not_ge h.1)
  have hh := hc.2.2
  unfold MissesSide at hh
  push Not at hh
  obtain ⟨A,ha,he,hna⟩ := hh s.U (mem_insert_self _ _)
  obtain ⟨F,hf,hek,hnf⟩ := hh s.V (mem_insert_of_mem (mem_singleton_self _))
  have ht := h.off_lower hx hmax (L.selected i).eligible.2.1 hz hc.2.1 ha hna he hf hnf hek
  have hu : largerEnd L i = s.U := by
    rw [largerEnd]
    split
    next hh =>
      have hs := (L.selected i).eligible.1
      have hsmall : (L.trial i).left ≤ (y:ℝ) :=
        hs.elim id (fun hv => hh.trans hv)
      exact (ht.1.not_ge hsmall).elim
    rfl
  have hn : ¬ Q.highPositive s ⊆ s.C := of_decide_eq_true hc.1
  obtain ⟨v,hv,hnv⟩ := not_subset.mp hn
  obtain ⟨hcon,hpos⟩ := mem_filter.mp hv
  have hf' := (mem_filter.mp hcon).1
  have hy : cutSum x v-2 ≤ Incidence.paperPolicy.y := (mem_filter.mp hcon).2.2.2.2.1
  have hn' : ¬R.graph.Adj s.U v := fun hadj =>
    (h.off_lower hx hmax (L.selected i).eligible.2.1 hz hc.2.1
      (Q.after _ hs hf') hnv hadj hf hnf hek).2.not_ge hy
  have he' := Q.high_large hx hs (high_pair L i hi) hcon
  rw [hu,R.link_zero hn',mul_zero] at he'
  have hsmall : 0 < Q.smallRise s (largerEnd L i) v := by
    rw [hu,smallRise]
    exact sub_pos.mpr (he'.trans_lt hpos)
  exact Nat.ne_of_gt (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hsmall⟩⟩)

theorem second_missed_count {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) {i : Fin L.m}
    (hc : (L.step i).increase (L.site i) = 1)
    (hs : highSecond L i = true) (hl : highLower L rx i = true)
    (hm : MissesSide (L.site i) (L.step i)) :
    contactGap L rx i (w i) + 0.170 ≤ 0 := by
  have ha := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) hs
  have he := (L.localPlan _).missing_funds hx (L.in_plan i) ha hm
  change (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) +
    (Column.d:ℝ)*Column.theta ≤ siteY L L.sideCredit i at he
  have hd := Grid.sc_le (by decide +kernel : 170/1000 ≤ Column.d*Column.theta)
  push_cast at hd
  rw [contactGap,highSurplus,componentFees,hc,Nat.cast_one]
  rw [hc,Nat.cast_one] at he
  linarith only [he,hd,lower_second_contact L rx i hs hl,
    mul_nonneg gamma_nn (witness_nn L hw i),Paths.Global.improvement_nn L i]

end Reservations.Assembly
