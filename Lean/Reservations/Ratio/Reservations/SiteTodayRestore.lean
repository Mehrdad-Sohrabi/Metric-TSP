import Reservations.SiteTodaySwitch
/-!
# Descendant restoration at all test levels (§11)

The projection retains every unswitched core label and every label
strictly below the current band. Thus even the higher-priced links
inside a replacement piece can be retained. Membership in the frame
is required only for fixed links of lower levels.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Placement
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
open SpokeSchedule MultilevelSchedule
set_option maxHeartbeats 2500000
set_option maxRecDepth 9400
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {Q : Plan n m}
  {J : Finset ℤ} {A : ∀ j, Board L j}
  {hh : h ∈ Set.Ioc 0 0.07204} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {σ : Fin k ≃ (family J A hh hc hT).Index} {E : Interleaved Q k}
  (B : Placement J A hh hc hT σ E)
local notation "ℛ" => row J A hh hc hT
local notation "ℬ" => networks J A hh hc hT

def visible (j : ℤ) (a : Label n) :=
  d.band a < d.s j ∨ ∀ i, a ∉ (B.schedule.row i).spokes

theorem hidden {i : Fin k} {j : ℤ} (hi : j ≤ (σ i).1.val)
    {a : Label n} (ha : a ∈ (B.schedule.row i).spokes) : ¬B.visible j a := by
  rintro (le|miss)
  · rw [interval J A hh hc hT (σ i) ha] at le
    exact le.not_ge (d.monotone hi)
  exact miss i ha

theorem filter_visible {i : Fin k} {j : ℤ} (hi : (σ i).1.val < j)
    {a : Label n} (ha : B.schedule.π i a ≤ B.schedule.price i) : B.visible j a := by
  change filterPrice A (σ i).1 a ≤ (ℬ).atTime (σ i) at ha
  rw [on_time, filterPrice] at ha
  split at ha
  · rename_i good
    exact .inl (good.1.trans_lt (d.strict_price hi))
  have lt := (Board.trigger (called J A hh hc hT (σ i))).2.1
  linarith only [ha,lt,hh.2]

def lowerLinks (E : Interleaved Q k) (d : Bands c x) (j : ℤ) (X : Edges n) :=
  ∀ a ∈ fixedLinks E, d.band a < d.s j → a ∈ X

theorem ready {j : ℤ} {X : Edges n} {U : Piece n}
    (links : lowerLinks E d j X)
    (joined : Joined (project (B.visible j) E.core + X) U) :
    B.schedule.Ready X U := by
  refine ⟨B.visible j, joined, fun i => ?_⟩
  rcases lt_or_ge (σ i).1.val j with hi|hi
  · refine .inr ⟨fun _ => B.filter_visible hi, ?_⟩
    intro a ha
    change a ∈ slab A h (σ i).1 (E.core + fixedLinks E) at ha
    obtain ⟨mem,upper,_⟩ := Multiset.mem_filter.mp ha
    have low : d.band a < d.s j :=
      (d.band_lt.mpr upper).trans_le (d.monotone (Int.add_one_le_of_lt hi))
    rcases Multiset.mem_add.mp mem with hm|hx
    · exact .inr ⟨hm,.inl low⟩
    exact .inl (links _ hx low)
  exact .inl (fun _ => B.hidden hi)

theorem restore
    (levels : Fin m → ℤ) (parts : Fin k → ℤ)
    (pl : ∀ i, lowerLinks E d (parts i) (pieceFrame E i))
    (ol : ∀ i, lowerLinks E d (levels i) (ordinaryFrame E i))
    (pp : ∀ i, let M := project (B.visible (parts i)) E.core + pieceFrame E i
      Joined M (E.A i) ∧ Joined M (E.B i))
    (op : ∀ i, let M := project (B.visible (levels i)) E.core + ordinaryFrame E i
      Joined M (Q.U i) ∧ Joined M (Q.W i) ∧ Joined M (Q.C i)) :
    B.schedule.Restoration where
  piece i := ⟨B.ready (pl i) (pp i).1,B.ready (pl i) (pp i).2⟩
  ordinary i := ⟨B.ready (ol i) (op i).1, B.ready (ol i) (op i).2.1,
    B.ready (ol i) (op i).2.2⟩

end Reservations.Assembly.Discount.Cutoff.Placement
#print axioms Reservations.Assembly.Discount.Cutoff.Placement.restore
