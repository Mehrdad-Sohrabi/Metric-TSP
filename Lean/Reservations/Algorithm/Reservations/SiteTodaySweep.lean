import Reservations.SiteTodayStatic
/-!
# Using same-level spoke paths in merged classes (§11)

An ordinary test sees the current level as well as all descendants.
Its auxiliary paths can use every reserved piece link at this level,
but they cannot use a same-level ordinary attachment, because those
have positive removal stage. This is why a path outside the current
class can certify connectivity without changing the endpoints.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open SpokeSchedule MultilevelSchedule
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {Q : Plan n m} {E : Interleaved Q k}
  {q : Fin m → ℤ} {u : Fin k → ℤ}

theorem Chronology.restored (R : Chronology E d q u)
    (first : ∀ i, 0 < L.stage (Q.a i)) (second : ∀ i, 0 < L.stage (Q.b i))
    {j : Fin m} {a : Label n} (fixed : a ∈ fixedLinks E) (le : d.band a < d.s (q j + 1))
    (present : d.band a < d.s (q j) ∨ L.stage a = 0) :
    a ∈ ordinaryFrame E j := by
  rcases present with below|zero
  · exact R.ordinary_links j _ fixed below
  simp only [fixedLinks,ordinaryFrame,Multiset.mem_add,mem_copies,mem_univ,mem_Iio,
    mem_filter,true_and] at fixed ⊢
  rcases fixed with ((⟨l,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
  · rw [R.price,d.strict_price.lt_iff_lt] at le
    exact .inl (.inl ⟨l,by rw [R.pos,after_clock q R.ordinary];omega,rfl⟩)
  · exact ((first i).ne' zero).elim
  exact ((second i).ne' zero).elim

variable [NeZero n] {T : Labels n} {h : ℝ}
  {J : Finset ℤ} {A : ∀ j, Board L j}
  {hh : h ∈ Set.Ioc 0 0.07204} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {σ : Fin k ≃ (family J A hh hc hT).Index} {f : Fin m → Fin L.m}
  (R : Physical J A hh hc hT σ f E)

theorem Physical.ordinary_ready
    (first : ∀ i, 0 < L.stage (Q.a i)) (second : ∀ i, 0 < L.stage (Q.b i))
    {j : Fin m} {U : Piece n}
    (joined : Joined (project (R.place.visible (siteLevel L f j + 1)) E.core +
      ordinaryFrame E j) U) : R.place.schedule.Ready (ordinaryFrame E j) U := by
  let b := siteLevel L f j
  refine ⟨R.place.visible (b+1),joined,fun i => ?_⟩
  rcases lt_or_ge (σ i).1.val (b+1) with hi|hi
  · refine .inr ⟨fun _ => R.place.filter_visible hi,?_⟩
    intro a ha
    change a ∈ slab A h (σ i).1 (E.core + fixedLinks E) at ha
    obtain ⟨mem,upper,stage,_⟩ := Multiset.mem_filter.mp ha
    have ub : d.band a < d.s (b+1) :=
      (d.band_lt.mpr upper).trans_le (d.monotone (Int.add_one_le_of_lt hi))
    rcases Multiset.mem_add.mp mem with hm|hx
    · exact .inr ⟨hm,.inl ub⟩
    have st : d.band a < d.s b ∨ L.stage a = 0 :=
      stage.imp_left (fun h => h.trans_le (d.monotone (by omega)))
    exact .inl (R.timing.restored first second (j:=j) hx ub st)
  exact .inl (fun _ => R.place.hidden hi)

theorem Physical.sweep
    (first : ∀ i, 0 < L.stage (Q.a i)) (second : ∀ i, 0 < L.stage (Q.b i))
    (pp : ∀ i, let M := project (R.place.visible (pieceLevel J A hh hc hT σ i)) E.core +
        pieceFrame E i
      Joined M (E.A i) ∧ Joined M (E.B i))
    (op : ∀ i, let M := project (R.place.visible (siteLevel L f i + 1)) E.core + ordinaryFrame E i
      Joined M (Q.U i) ∧ Joined M (Q.W i) ∧ Joined M (Q.C i)) :
    R.place.schedule.Restoration where
  piece i := ⟨R.place.ready (R.timing.piece_links i) (pp i).1,
    R.place.ready (R.timing.piece_links i) (pp i).2⟩
  ordinary i := ⟨R.ordinary_ready first second (j:=i) (op i).1,
    R.ordinary_ready first second (j:=i) (op i).2.1,
    R.ordinary_ready first second (j:=i) (op i).2.2⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Physical.sweep
