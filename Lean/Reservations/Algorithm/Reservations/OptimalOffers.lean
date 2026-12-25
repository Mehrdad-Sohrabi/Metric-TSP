import Reservations.Handoff

/-!
# The three additional comparisons at an optimal tour

`Grid.Modified` asks for a tour only when an offer beats the current best
score. With at least three cities an optimal tour exists, so the offers whose
proposals all equal `3/2 + D₀ - tourOpt c` satisfy `Modified` without any
connector or switch family. Every additional vector satisfying `Modified` is at
most this one in each coordinate, because a better offer would give a tour
cheaper than the optimum. Since `allowanceTotal` is monotone, the payment
inequality of `Directed.assemble_local` is weakest at these offers, whatever
`TreeOffers` is used, and a local witness needs no `TreeOffers` at all.

The tour constructions of `TreeOffers` remain a possible way to *prove* the
scalar inequality, but they are not needed to state or use it.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 1000000

section
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T : Finset (Label n)} (W : Realized L T)

/-- The largest additional savings compatible with an optimal tour: every proposal
of `Modified` equals `3/2 + D₀ - tourOpt c`. -/
def optimalOffers (hc : IsMetric c) (H D₀ : ℝ) : Additional :=
  ⟨3/2 + D₀ - tourOpt c - ((baseline W H).full + floorPrice L hc) - windowBalance L hc,
   3/2 + D₀ - tourOpt c - ((baseline W H).full + floorPrice L hc),
   3/2 + D₀ - tourOpt c - ((baseline W H).full + floorPrice L hc)⟩

/-- Only finitely many tour costs occur (as in `RecursiveTSP.tourValues_finite`, whose
module is not part of this build). -/
theorem tour_values_finite (c : Vec n) : (tourValues c).Finite := by
  let obj := fun e : Fin n → Sym2 (Fin n) => ((List.ofFn e).map c).sum
  refine (Set.finite_range obj).subset ?_
  rintro _ ⟨v,w,hw,rfl⟩
  have ht : w.edges.length = n := by simp [hw.length_eq]
  have hex (l : List (Sym2 (Fin n))) (h : l.length = n) :
      ∃ e : Fin n → Sym2 (Fin n), List.ofFn e = l := by
    exact Eq.mp (congrArg (fun m => ∃ e : Fin m → Sym2 (Fin n), List.ofFn e = l) h)
      ⟨l.get,List.ofFn_get l⟩
  obtain ⟨e,he⟩ := hex w.edges ht
  exact ⟨e,by rw [tourCost]; unfold obj; rw [he]⟩

/-- An optimal tour exists with at least three cities (as in
`RecursiveTSP.tourOpt_attained`). -/
theorem optimal_tour (hn : 3 ≤ n) : TourAt c (tourOpt c) := by
  have hc : IsMetric (fun _ : Sym2 (Fin n) => (0:ℝ)) := ⟨fun _ => le_rfl,fun _ _ _ => by norm_num⟩
  obtain ⟨_,x,hx,_⟩ := lp_nonempty hn c
  obtain ⟨v,w,hw,_⟩ := finite_bound hn hc hx
  have hne : (tourValues c).Nonempty := ⟨_,v,w,hw,rfl⟩
  obtain ⟨z,hz⟩ := (tour_values_finite c).isCompact.exists_isLeast hne
  have mem : tourOpt c ∈ tourValues c := by
    rw [tourOpt,hz.csInf_eq]
    exact hz.1
  obtain ⟨v',w',hw',he⟩ := mem
  exact ⟨v',w',hw',he.le⟩

/-- The optimal offers satisfy `Modified`, with the optimal tour as the witness. -/
theorem optimalOffers_modified (hn : 3 ≤ n) (hc : IsMetric c) (H D₀ : ℝ) :
    Modified W hc H D₀ (optimalOffers W hc H D₀) := by
  have t : TourAt c (tourOpt c) := optimal_tour hn
  dsimp only [Modified,improvement,optimalOffers]
  exact ⟨fun _ => t.mono (le_of_eq (by ring)),fun _ => t.mono (le_of_eq (by ring)),
    fun _ => t.mono (le_of_eq (by ring))⟩

/-- Every additional vector satisfying `Modified` lies below the optimal offers,
given the tour of the current best score. -/
theorem le_optimalOffers (hc : IsMetric c) {H D₀ : ℝ} {a : Additional}
    (m : Modified W hc H D₀ a) (best : TourAt c (3/2 + D₀ - totalScore W hc H)) :
    a.split ≤ (optimalOffers W hc H D₀).split ∧ a.later ≤ (optimalOffers W hc H D₀).later ∧
      a.spokes ≤ (optimalOffers W hc H D₀).spokes := by
  have hb : tourOpt c ≤ 3/2 + D₀ - totalScore W hc H := tourOpt_le hc best
  obtain ⟨m₁,m₂,m₃⟩ := m
  dsimp only [improvement] at m₁ m₂ m₃
  dsimp only [optimalOffers]
  refine ⟨?_,?_,?_⟩
  · by_contra h
    have h' := not_le.mp h
    have t := tourOpt_le hc (m₁ (by linarith))
    linarith
  · by_contra h
    have h' := not_le.mp h
    have t := tourOpt_le hc (m₂ (by linarith))
    linarith
  · by_contra h
    have h' := not_le.mp h
    have t := tourOpt_le hc (m₃ (by linarith))
    linarith

/-- The allowance of any additional vector satisfying `Modified` is at most the
allowance of the optimal offers. -/
theorem allowance_le_optimal (hc : IsMetric c) {H D₀ : ℝ} {a : Additional}
    (m : Modified W hc H D₀ a) (best : TourAt c (3/2 + D₀ - totalScore W hc H)) :
    allowanceTotal W a ≤ allowanceTotal W (optimalOffers W hc H D₀) := by
  obtain ⟨h₁,h₂,h₃⟩ := le_optimalOffers W hc m best
  unfold allowanceTotal
  linarith only [h₁,h₂,h₃]

/-- The allowance of the optimal offers, written out: `17.25 = 13.51 + 1.04 + 2.70`
times the optimal proposal gap, less the window balance on the split tree. -/
theorem optimal_allowance (hc : IsMetric c) (H D₀ : ℝ) :
    allowanceTotal W (optimalOffers W hc H D₀) =
      atSites L (retained W) + 7.30*freed W +
      17.25*(3/2 + D₀ - tourOpt c - ((baseline W H).full + floorPrice L hc)) -
      13.51*windowBalance L hc := by
  unfold allowanceTotal optimalOffers
  ring

end

end Reservations.Grid

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- The assembly helper without `TreeOffers`: the three additional comparisons are
taken at the optimal offers, so only the purchases and one scalar inequality
remain. -/
theorem assemble_local_optimal (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z)
    (paid : let m := metricData hn hc hx unit ht
      attachmentBill hc (adj.links L hc ht) W credit tab ≤
        allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (Local hc ht W (m.H D.u) (m.D D.u)) := by
  intro m
  let a : Payments := ⟨0,headBill hc L tab,pathRoom hc (adj.links L hc ht) W credit,
    optimalOffers W hc (m.H D.u) (m.D D.u)⟩
  exact ⟨⟨tab,adj,a,credit,buy,optimalOffers_modified W hn hc _ _,
    exact_rows hc (adj.links L hc ht) W credit tab paid⟩⟩

/-- The payment inequality at the optimal offers is weaker than the payment inequality
of `assemble_local` for every family of tree offers. -/
theorem paid_optimal_of_paid (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (plans : TreeOffers x d') (hd : ∀ e, c e ≤ d' e)
    (paid : let m := metricData hn hc hx unit ht
      attachmentBill hc (adj.links L hc ht) W credit tab ≤
        allowanceTotal W (plans.offers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    attachmentBill hc (adj.links L hc ht) W credit tab ≤
      allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u)) := by
  intro m
  exact paid.trans (allowance_le_optimal W hc (plans.modified W hn hc unit ht hT hd)
    (by_score W hn hc unit ht))

/-- Every local witness has its additional vector below the optimal offers, so its pair
saving is at most the allowance of the optimal offers. Hence the optimal offers give
the weakest payment inequality over all local witnesses with the same rows. -/
theorem local_allowance_le (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) :
    let m := metricData hn hc hx unit ht
    ∀ w : Local hc ht W (m.H D.u) (m.D D.u),
      allowanceTotal W w.a.add ≤ allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u)) := by
  intro m w
  exact allowance_le_optimal W hc w.modify (by_score W hn hc unit ht)


/-! ## The payment inequality as an upper bound on `tourOpt` -/

section Core
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}
    (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (tab : Retention.Table)

/-- `headBill` without its term in `tourOpt`. -/
def headCore (L : D.Schedules hx) (tab : Retention.Table) :=
    (gamma:ℝ)*(tab.average) + L.directDebit -
    ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*precision +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

/-- `pathRoom` without its term in `tourOpt`. -/
def pathCore :=
    overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts (Fin.last n) credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c (Fin.last n))
    + atSites L (pathCharge W) + bill hc D.u L.removals (fun U => Child.path (Grid.excess x U))
    - links.path

/-- The attachment bill without its two terms in `tourOpt`. -/
def billCore :=
  (cQ:ℝ)*L.tauBill + headCore hc L tab - atSites L (allowance L) -
   supply L (Fin.last n) credit - pathCore hc links W credit - childRoom hc L

/-- `tourOpt` enters the attachment bill only through `3/2 - tourOpt c`, with coefficient
`-(poleCost + 1/v)`. -/
theorem bill_split :
    attachmentBill hc links W credit tab =
      billCore hc links W credit tab - ((poleCost:ℝ) + Collection.invV)*(3/2 - tourOpt c) := by
  unfold attachmentBill billCore headBill headCore pathRoom pathCore
  ring

/-- The optimal offers exceed the guaranteed offers (the best existing tour, no new tours)
by the same amount `3/2 + D₀ - tourOpt c - totalScore` in each coordinate. -/
theorem optimal_eq_guaranteed (H D₀ : ℝ) :
    allowanceTotal W (optimalOffers W hc H D₀) =
      allowanceTotal W (guaranteed W hc) + 17.25*(3/2 + D₀ - tourOpt c - totalScore W hc H) := by
  unfold allowanceTotal optimalOffers guaranteed totalScore LinkReduction.score baseline
    Bands.Schedules.joint floorPrice windowBalance freed
  ring

theorem tour_rate_pos : (0:ℝ) < 17.25 + (poleCost:ℝ) + Collection.invV := by
  have h₁ : (0:ℚ) < poleCost := by
    norm_num [poleCost,Column.K,mu,rho,gamma,J,Column.t,Column.p]
  have h₂ : (0:ℚ) < Collection.invV := by
    norm_num [Collection.invV,Column.v,zeta,mu,rho]
  have h₁' : (0:ℝ) < (poleCost:ℝ) := by exact_mod_cast h₁
  have h₂' : (0:ℝ) < (Collection.invV:ℝ) := by exact_mod_cast h₂
  linarith

/-- **The tour bound that `paid` needs.** At the optimal offers the payment inequality is
equivalent to an upper bound on the optimal tour:
`tourOpt c ≤ 3/2 - N/K` with `K = 17.25 + poleCost + 1/v` and
`N = billCore - allowanceTotal (guaranteed) + 17.25 (totalScore - D₀)`. -/
theorem paid_optimal_iff (H D₀ : ℝ) :
    attachmentBill hc links W credit tab ≤ allowanceTotal W (optimalOffers W hc H D₀) ↔
      tourOpt c ≤ 3/2 - (billCore hc links W credit tab - allowanceTotal W (guaranteed W hc) +
        17.25*(totalScore W hc H - D₀)) / (17.25 + (poleCost:ℝ) + Collection.invV) := by
  have hK := tour_rate_pos
  rw [bill_split,optimal_eq_guaranteed,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ hK]
  constructor <;> intro h <;> linarith only [h]

/-- **Guaranteed offers.** Without any new tour the payment inequality is
`billCore - allowanceTotal (guaranteed) ≤ (poleCost + 1/v)·(3/2 - tourOpt c)`;
the optimal offers add exactly `17.25·(3/2 + D₀ - tourOpt c - totalScore)` to the right side,
which is the extra saving of a tour beyond the best existing one. -/
theorem paid_guaranteed_iff :
    attachmentBill hc links W credit tab ≤ allowanceTotal W (guaranteed W hc) ↔
      billCore hc links W credit tab - allowanceTotal W (guaranteed W hc) ≤
        ((poleCost:ℝ) + Collection.invV)*(3/2 - tourOpt c) := by
  rw [bill_split]
  constructor <;> intro h <;> linarith only [h]


/-! ## Tour bounds from the existing tours -/

/-- The existing tours already give more than the guaranteed offers: the positive-list tour
(`by_score`) gives the guaranteed offers, and the full-list tour with its bonus
(`Realized.joint_tour`) adds `bonus - freed` in each coordinate. -/
theorem optimal_ge_existing (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) :
    let m := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) + 17.25*max 0 (W.bonus - freed W) ≤
      allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u)) := by
  intro m
  rw [optimal_eq_guaranteed]
  have h₁ : tourOpt c ≤ 3/2 + m.D D.u - totalScore W hc (m.H D.u) :=
    tourOpt_le hc (by_score W hn hc unit ht)
  have h₂ := tourOpt_le hc (W.joint_tour hn hc unit ht hT)
  have e : totalScore W hc (m.H D.u) - freed W =
      (u:ℝ)*m.H D.u + (∑ i, W.gain i) + L.joint hc := by
    unfold totalScore LinkReduction.score freed
    ring
  have h₃ : max 0 (W.bonus - freed W) ≤ 3/2 + m.D D.u - tourOpt c - totalScore W hc (m.H D.u) :=
    max_le (by linarith only [h₁]) (by linarith only [h₂,e])
  linarith only [h₃]

/-- A sufficient condition for the payment inequality using only the existing tours. -/
theorem paid_of_existing (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (links : CommonLinks L K₀) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (tab : Retention.Table)
    (h : attachmentBill hc links W credit tab ≤
      allowanceTotal W (guaranteed W hc) + 17.25*max 0 (W.bonus - freed W)) :
    let m := metricData hn hc hx unit ht
    attachmentBill hc links W credit tab ≤
      allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u)) :=
  h.trans (optimal_ge_existing hn hc unit ht W hT)


/-- Any other realized list `W'` (for instance the replay of the positive list) gives the
surplus tour, which adds `17.25·surplusAgainst W W'` to the guaranteed allowance. -/
theorem optimal_ge_surplus (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) {L' : D.Schedules hx}
    {T' : Finset (Label (n+1))} (W' : Realized L' T') (hw : Bands.Greedy L'.priorityKey T') :
    let m := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) + 17.25*surplusAgainst W W' hc ≤
      allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u)) := by
  intro m
  rw [optimal_eq_guaranteed]
  have h := tourOpt_le hc (surplus_tour W W' hn hc unit ht hw)
  linarith only [h]

/-- With the replayed positive list, the existing tours add at least `17.25` times the
bonus of the replay. -/
theorem optimal_ge_replay (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) :
    let m := metricData hn hc hx unit ht
    ∃ L' : D.Schedules hx, ∃ T', ∃ W' : Realized L' T', Bands.Greedy L'.priorityKey T' ∧
      0 ≤ W'.bonus ∧
      allowanceTotal W (guaranteed W hc) + 17.25*W'.bonus ≤
        allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u)) := by
  intro m
  obtain ⟨L',T',W',hw,nn,le⟩ := replay_surplus W hn hc
  refine ⟨L',T',W',hw,nn,?_⟩
  have h := optimal_ge_surplus hn hc unit ht W W' hw
  linarith only [h,le]


/-- **Adapter for new tour constructions.** Any tour of cost at most `B` adds
`17.25·max 0 (3/2 + D₀ - B - totalScore)` to the guaranteed allowance. A new tour
construction (connector or spoke trees, or any other) enters the payment inequality
only through this bound. -/
theorem optimal_ge_tour (hc : IsMetric c) (W : Realized L T) (H D₀ : ℝ) {B : ℝ}
    (t : TourAt c B) (best : TourAt c (3/2 + D₀ - totalScore W hc H)) :
    allowanceTotal W (guaranteed W hc) + 17.25*max 0 (3/2 + D₀ - B - totalScore W hc H) ≤
      allowanceTotal W (optimalOffers W hc H D₀) := by
  rw [optimal_eq_guaranteed]
  have h₁ := tourOpt_le hc t
  have h₂ := tourOpt_le hc best
  have h₃ : max 0 (3/2 + D₀ - B - totalScore W hc H) ≤
      3/2 + D₀ - tourOpt c - totalScore W hc H :=
    max_le (by linarith only [h₂]) (by linarith only [h₁])
  linarith only [h₃]

end Core

end Reservations.Directed

/-! ## The exterior debit of the direct route

`Directed.Local.comp` is a `Direct.Rows`, so the payment inequality of `Directed` is
necessarily on the direct exterior route: its head row carries `directDebit`, not the
mixed ledger of `EffectiveTariff`. The debit is the candidate fee less the exterior score. -/

namespace Reservations.Bands.Schedules
open Finset TSPGap
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

theorem directDebit_eq :
    H.directDebit = (Column.cQ:ℝ)*H.candidateFee - (Column.extCost:ℝ)*H.directScore := by
  unfold directDebit localDebit candidateFee directScore
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun R _ => by ring

/-- The direct exterior debit is at most `c_Q` times the candidate fee, which the failed
test in `Directed.Request` bounds by `c_Q (0.00254 + 3·regionCost)`. -/
theorem directDebit_le : H.directDebit ≤ (Column.cQ:ℝ)*H.candidateFee := by
  rw [directDebit_eq]
  have h₁ := H.score_nonnegative
  have h₂ : (0:ℚ) ≤ Column.extCost := by
    norm_num [Column.extCost,Column.cStar,Column.C,Column.cQ,Column.mu,Column.gamma,Column.J,
      Column.t,Column.p,Column.rho]
  have h₂' : (0:ℝ) ≤ (Column.extCost:ℝ) := by exact_mod_cast h₂
  linarith only [mul_nonneg h₂' h₁]

end Reservations.Bands.Schedules
