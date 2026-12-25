import Reservations.SwitchesInterleaved
import Reservations.SpokeMerged

/-!
# A spoke certificate, and the comparison chain for interleaved switches

The comparison (S5), the experiments and the finite comparison (S7) use a spoke plan
only through its template, its switch prices, the excess rises of its altered
pieces and its tour. `Grid.SpokeCert` records exactly these, so the chain is stated
once for every kind of switch data:

* `SpokePlanM.cert`: switches over `Attachments` (`SwitchesMerged`);
* `SpokePlanI`, `SpokePlanI.cert`: switches over `Plan.Interleaved` (`SwitchesI`), the
  form the scheduled pieces need when a contact child contains lower-level removals.

`Network.gainC`/`s5C`, `ExperimentC`, `spoke_comparison_cert`,
`SiteContacts.experimentC` and `Directed.spoke_credit_cert` are the statements of
`SpokeMerged.lean` for certificates.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan
set_option maxHeartbeats 2600000
variable {n : ℕ} {x d' : Vec n} {m k : ℕ}

/-- The cost of the reservation tour of a spoke plan before the half LP term. -/
def spokeNet (x d' : Vec n) (M : Plan n m) (unit h s rise : Fin k → ℝ) :=
  cost d' M.full - (∑ i, both (M.rate x i) (d' (M.alt i)) (d' (M.a i)) (d' (M.b i))) -
    ∑ i, unit i*(h i/2*rise i + (2-0.734)*(h i-s i)/0.734)

/-- What the spoke comparison uses of a spoke plan. -/
structure SpokeCert (x d' : Vec n) (m k : ℕ) where
  template : Plan n m
  unit : Fin k → ℝ
  h : Fin k → ℝ
  s : Fin k → ℝ
  rise : Fin k → ℝ
  tour : ∀ {c : Vec n}, 3 ≤ n → IsMetric c → x ∈ subtourLP n → lpCost c x = 1 →
    (∀ e, c e ≤ d' e) → TourAt c (spokeNet x d' template unit h s rise + 1/2)

def SpokeCert.net (S : SpokeCert x d' m k) := spokeNet x d' S.template S.unit S.h S.s S.rise

/-- A spoke plan with merged switches over attachments as a certificate. -/
def SpokePlanM.cert (S : SpokePlanM x d' m k) : SpokeCert x d' m k where
  template := S.template
  unit := S.unit
  h := S.h
  s := S.s
  rise := fun i => S.replace.excessRise i x
  tour := fun hn hc hx unit hd => S.tour hn hc hx unit hd

theorem SpokePlanM.cert_net (S : SpokePlanM x d' m k) : S.cert.net = S.net := rfl

/-- A spoke plan whose switches are restored interleaved with the ordinary removals. -/
structure SpokePlanI (x d' : Vec n) (m k : ℕ) where
  template : Plan n m
  extra : Interleaved template k
  replace : Interleaved.SwitchesI extra
  unit : Fin k → ℝ
  h : Fin k → ℝ
  s : Fin k → ℝ
  valid : ∀ i, replace.Scheduled i x d' (unit i) (h i) (s i)

def SpokePlanI.net (S : SpokePlanI x d' m k) :=
  spokeNet x d' S.template S.unit S.h S.s (fun i => S.replace.excessRise i x)

theorem SpokePlanI.tour (S : SpokePlanI x d' m k) {c : Vec n}
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) :
    TourAt c (S.net + 1/2) := by
  have h := S.replace.scheduled_tour hn hc hx d' hd S.unit S.h S.s S.valid
  rw [unit] at h
  apply h.mono
  dsimp only [net,spokeNet]
  exact le_of_eq (by ring)

def SpokePlanI.cert (S : SpokePlanI x d' m k) : SpokeCert x d' m k where
  template := S.template
  unit := S.unit
  h := S.h
  s := S.s
  rise := fun i => S.replace.excessRise i x
  tour := fun hn hc hx unit hd => S.tour hn hc hx unit hd

theorem SpokePlanI.cert_net (S : SpokePlanI x d' m k) : S.cert.net = S.net := rfl

/-- A spoke plan with merged switches gives one with interleaved switches, all placed
first. -/
def SpokePlanM.toI (S : SpokePlanM x d' m k) : SpokePlanI x d' m k where
  template := S.template
  extra := S.extra.toInterleaved
  replace := S.replace.toI
  unit := S.unit
  h := S.h
  s := S.s
  valid := fun i => by
    have g := S.valid i
    exact ⟨g.test,g.split,g.separate,g.allowed,g.bad,g.excess,g.width,g.lower,g.upper,
      g.price,g.low,g.repair,g.old_price,g.near_price,g.far_price⟩

end Reservations.Grid

namespace Reservations.Spokes.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence
set_option maxHeartbeats 1600000
variable {ι κ : Type*} {n m k : ℕ} {h u : ℝ} {c x d : Vec n}
variable (N : Network ι κ k h) (S : Grid.SpokeCert x d m k)

/-- `remainingM` for a certificate. -/
def remainingC (u : ℝ) :=
  let M := S.template
  cost d M.full - (∑ i, both (M.rate x i) (d (M.alt i)) (d (M.a i)) (d (M.b i))) -
    u*(∑ e ∈ N.forest, (1+N.premium e)) -
    u*(∑ j, h/2*S.rise j)

def referenceC (u : ℝ) (removed represented : ℕ) (charges : ℝ) :=
  N.remainingC S u + u*(removed*(1+h) + represented - charges)

theorem gainC (hu : 0 ≤ u) (time : S.s = N.time)
    (hs : N.Timely) (hc : N.Bounded) (price : ∀ j, S.unit j = u)
    (level : ∀ j, S.h j = h)
    {removed represented selected : ℕ} (count : removed + represented = N.forest.card)
    (smaller : represented ≤ selected) (charges : ℝ) :
    S.net + u*N.contribution selected charges ≤ N.referenceC S u removed represented charges := by
  have nd := N.schedule_bound hs hc
  have cnt : (removed:ℝ) + represented = N.forest.card := by exact_mod_cast count
  have sn : (represented:ℝ) ≤ selected := by exact_mod_cast smaller
  have small := mul_le_mul_of_nonneg_right sn N.width
  have widths : (∑ e ∈ N.forest, (1+N.premium e)) + N.room =
      (N.forest.card:ℝ)*(1+h) := by
    rw [room,← sum_add_distrib]
    rw [show (∑ e ∈ N.forest, (1+N.premium e+(h-N.premium e))) =
        ∑ _ ∈ N.forest, (1+h) by exact sum_congr rfl fun _ _ => by ring]
    rw [sum_const,nsmul_eq_mul]
  have calc₀ : (∑ e ∈ N.forest, (1+N.premium e)) + (N.needed - selected*h - charges)
      ≤ (removed*(1+h) + represented - charges) + N.bonus := by
    rw [← cnt] at widths
    linarith only [widths,nd,small]
  have eq : (∑ j, S.unit j * (S.h j / 2 * S.rise j +
        (2-0.734)*(S.h j-S.s j)/0.734)) =
      u*((∑ j, h/2*S.rise j) + N.bonus) := by
    simp only [price,level,time,← mul_sum,sum_add_distrib,bonus]
  dsimp only [Grid.SpokeCert.net,Grid.spokeNet,contribution,referenceC,remainingC]
  rw [eq]
  linear_combination mul_le_mul_of_nonneg_left calc₀ hu

theorem s5C (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d e)
    (hu : 0 ≤ u) (time : S.s = N.time)
    (hs : N.Timely) (cap : N.Bounded) (price : ∀ j, S.unit j = u)
    (level : ∀ j, S.h j = h)
    {removed represented selected : ℕ} (count : removed + represented = N.forest.card)
    (smaller : represented ≤ selected) (charges : ℝ) :
    TourAt c (N.referenceC S u removed represented charges + 1/2 -
      u*N.contribution selected charges) :=
  (S.tour hn hc hx unit hd).mono (by
    have g := N.gainC S hu time hs cap price level count smaller charges
    dsimp only [Grid.SpokeCert.net] at g
    linarith only [g])

end Reservations.Spokes.Network

namespace Reservations.Spokes
open TSPGap Finset Classical PriceIntervals RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules
set_option maxHeartbeats 2600000
variable {n : ℕ} {c x w : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T : Finset (Label n)}

/-- An experiment with any spoke certificate. -/
structure ExperimentC (L : d.Schedules hx) (w : Vec n) (s h : ℝ) where
  k : ℕ
  m : ℕ
  N : Network (Fin L.m × Piece n) (Piece n) k h
  R : Rows L N (scale s)
  S : Grid.SpokeCert x w m k
  removed : ℕ
  represented : ℕ
  count : removed + represented = N.forest.card
  smaller : represented ≤ R.sites.card
  time : S.s = N.time
  timely : N.Timely
  bounded : N.Bounded
  price : ∀ j, S.unit j = scale s
  level : ∀ j, S.h j = h

namespace ExperimentC
variable {s h : ℝ} (E : ExperimentC L w s h)

def gain := scale s * E.N.contribution E.R.sites.card E.R.charges

def before := E.N.referenceC E.S (scale s) E.removed E.represented E.R.charges

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ w e) (hs : 0 ≤ s) :
    TourAt c (E.before + 1/2 - E.gain) :=
  E.N.s5C E.S hn hc hx unit hd
    (show 0 ≤ scale s by unfold scale; exact mul_nonneg (by norm_num [Column.u]) hs)
    E.time E.timely E.bounded E.price E.level E.count E.smaller E.R.charges

end ExperimentC

/-- Every experiment with merged switches is an experiment with a certificate. -/
def ExperimentM.toC {s h : ℝ} (E : ExperimentM L w s h) : ExperimentC L w s h where
  k := E.k
  m := E.m
  N := E.N
  R := E.R
  S := E.S.cert
  removed := E.removed
  represented := E.represented
  count := E.count
  smaller := E.smaller
  time := E.time
  timely := E.timely
  bounded := E.bounded
  price := E.price
  level := E.level

variable {events : Finset ℝ} (P : Partition events)

theorem spoke_comparison_cert (Q : Realized L T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hT : Greedy L.priorityKey T) (hd : ∀ e, c e ≤ w e)
    {s v b : ℝ} (D : Cell → ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hd' : ∀ a ∈ P.cells, 0 ≤ D a)
    (cover : (∑ a ∈ P.cells, width a*D a)/2 ≤ b)
    (sites : Finset (Fin L.m)) (I : Fin L.m → ℝ)
    (E : ∀ a ∈ P.cells, ExperimentC L w s (cutoff a))
    (same : ∀ a ha, (E a ha).R.sites = sites)
    (weights : ∀ a ha, ∀ i ∈ (E a ha).R.sites, (E a ha).R.weight i = I i)
    (loss : ∀ a ha, (E a ha).N.lost ≤ 1.10*D a + 0.55*v)
    (base : ℝ) (old : ∀ a ha, (E a ha).before ≤ base) :
    ∃ p, TourAt c (base + 1/2 - p) ∧
      (∑ i ∈ sites, s7 L s I i) ≤ 2.70*p + (∑ i ∈ sites, Grid.spendable Q i) + budget s v b := by
  let G (a : Cell) := if ha : a ∈ P.cells then (E a ha).gain else 0
  have hh (a) (ha : a ∈ P.cells) :
      (∑ i ∈ sites, rate L s I i)*cutoff a + (∑ i ∈ sites, fixed L s i) ≤
      2.70*G a + (∑ i ∈ sites, Grid.spendable Q i) + penalty s v D a := by
    have t := cell_bound P ha
    have r := (E a ha).R.funded Q hc hT t.1 t.2
    rw [row_affine _ I (weights a ha),Rows.funds,same a ha] at r
    have nn : 0 ≤ 2.70*scale s*cutoff a/0.734 := by
      have h1 := (show (0:ℝ) ≤ 0.046 by norm_num).trans t.1
      have h2 : 0 ≤ scale s := mul_nonneg (by norm_num [Column.u]) hs
      positivity
    simp only [G,dite_eq_left ha,ExperimentC.gain,same a ha,penalty,
      show (1+(Column.u:ℝ))*s = scale s from rfl]
    linear_combination r + mul_le_mul_of_nonneg_left (loss a ha) nn
  obtain ⟨a,ha,claim⟩ := choose_cell P D G hs hv hd' cover _ _ _ hh
  refine ⟨G a,?_,?_⟩
  · simp only [G,dite_eq_left ha]
    exact ((E a ha).tour hn hc unit hd hs).mono
      (sub_le_sub (add_le_add (old a ha) le_rfl) le_rfl)
  rw [s7_total]
  exact claim

end Reservations.Spokes

namespace Reservations.Spokes
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules
variable {n : ℕ} {c x w : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx}

/-- One experiment with a certificate at cutoff `h` and price class `scale s`, from site
data, as `SiteContacts.experimentM`. -/
def SiteContacts.experimentC {s h : ℝ} (P : SiteContacts L (scale s)) (hh : 0 ≤ h)
    (pieces : Finset (Piece n)) (part : Piece n → Piece n) (loss : Piece n → ℝ)
    (parent : ∀ a ∈ P.contacts, part a.2 ∈ pieces) (loss_nn : ∀ K ∈ pieces, 0 ≤ loss K)
    {m : ℕ}
    (S : Grid.SpokeCert x w m (P.data h hh pieces part loss parent loss_nn).base.called.card)
    (time : S.s = (P.data h hh pieces part loss parent loss_nn).network.time)
    (price : ∀ j, S.unit j = scale s) (level : ∀ j, S.h j = h)
    (removed represented : ℕ)
    (count : removed + represented = (P.data h hh pieces part loss parent loss_nn).forest.card)
    (smaller : represented ≤ P.sites.card)
    (bounded : (P.data h hh pieces part loss parent loss_nn).network.Bounded) :
    ExperimentC L w s h where
  k := (P.data h hh pieces part loss parent loss_nn).base.called.card
  m := m
  N := (P.data h hh pieces part loss parent loss_nn).network
  R := P.rows
  S := S
  removed := removed
  represented := represented
  count := count
  smaller := smaller
  time := time
  timely := (P.data h hh pieces part loss parent loss_nn).timely
  bounded := bounded
  price := price
  level := level

section SameC
variable {s h : ℝ} (P : SiteContacts L (scale s)) {hh : 0 ≤ h}
  {pieces : Finset (Piece n)} {part : Piece n → Piece n} {loss : Piece n → ℝ}
  {parent : ∀ a ∈ P.contacts, part a.2 ∈ pieces} {loss_nn : ∀ K ∈ pieces, 0 ≤ loss K} {m : ℕ}
  {S : Grid.SpokeCert x w m (P.data h hh pieces part loss parent loss_nn).base.called.card}
  {time : S.s = (P.data h hh pieces part loss parent loss_nn).network.time}
  {price : ∀ j, S.unit j = scale s} {level : ∀ j, S.h j = h} {removed represented : ℕ}
  {count : removed + represented = (P.data h hh pieces part loss parent loss_nn).forest.card}
  {smaller : represented ≤ P.sites.card}
  {bounded : (P.data h hh pieces part loss parent loss_nn).network.Bounded}

theorem experimentC_sites : (P.experimentC hh pieces part loss parent loss_nn S time price level
    removed represented count smaller bounded).R.sites = P.sites := rfl

theorem experimentC_weight (i : Fin L.m) : (P.experimentC hh pieces part loss parent loss_nn S
    time price level removed represented count smaller bounded).R.weight i =
    ∑ V ∈ P.children i, P.wt i V := rfl

theorem experimentC_lost : (P.experimentC hh pieces part loss parent loss_nn S time price level
    removed represented count smaller bounded).N.lost = ∑ K ∈ pieces, loss K := rfl

end SameC
end Reservations.Spokes

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- A spoke certificate raises the optimal offers by
`17.25·max 0 (1 + D₀ - net - totalScore)`, as `spoke_credit_merged`. -/
theorem spoke_credit_cert (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) {d' : Vec (n+1)} (hd : ∀ e, c e ≤ d' e)
    {m k : ℕ} (S : SpokeCert x d' m k) :
    let g := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) +
        17.25*max 0 (1 + g.D D.u - S.net - totalScore W hc (g.H D.u)) ≤
      allowanceTotal W (optimalOffers W hc (g.H D.u) (g.D D.u)) := by
  intro g
  have h := optimal_ge_tour hc W (g.H D.u) (g.D D.u) (S.tour hn hc hx unit hd)
    (by_score W hn hc unit ht)
  have e : 3/2 + g.D D.u - (spokeNet x d' S.template S.unit S.h S.s S.rise + 1/2) -
      totalScore W hc (g.H D.u) =
      1 + g.D D.u - S.net - totalScore W hc (g.H D.u) := by
    unfold SpokeCert.net
    ring
  rw [e] at h
  exact h

end Reservations.Directed
