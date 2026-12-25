import Reservations.RouteTags

/-! # The largest eligible level below an endpoint -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

variable {v : Fin n} {i j : ℤ}

def watches (R : d.Region) (v : Fin n) := ∃ U ∈ (L.localPlan R).ordinary, v ∈ U

def levelsAt (j : ℤ) (v : Fin n) :=
  (univ : Finset d.Region).filter (fun R => R.level ≤ j ∧ L.watches R v)

def amounts (j : ℤ) (v : Fin n) :=
  insert (0:ℝ) ((L.levelsAt j v).image (fun R => toll*R.price))

def markAt (j : ℤ) : Mark n :=
  fun v => (L.amounts j v).max' (insert_nonempty _ _)

def pathTariff (R : d.Region) := Mark.adjust c (L.markAt (R.level-1))
def pairTariff (R : d.Region) := Mark.adjust c (L.markAt R.level)

theorem mark_nn (j : ℤ) (v : Fin n) : 0 ≤ L.markAt j v :=
  le_max' _ _ (mem_insert_self _ _)

theorem mark_spec (j : ℤ) (v : Fin n) :
    L.markAt j v = 0 ∨ ∃ R : d.Region, R.level ≤ j ∧ L.watches R v ∧
      L.markAt j v = toll*R.price := by
  have hp : L.markAt j v ∈ L.amounts j v := max'_mem _ _
  rcases mem_insert.mp hp with h|h
  · exact .inl h
  obtain ⟨R,hr,he⟩ := mem_image.mp h
  exact .inr ⟨R,(mem_filter.mp hr).2.1,(mem_filter.mp hr).2.2,he.symm⟩

theorem mark_lower (hle : R.level ≤ j) (hu : U ∈ (L.localPlan R).ordinary)
    (hv : v ∈ U) : toll*R.price ≤ L.markAt j v := by
  apply le_max'
  exact mem_insert_of_mem <| mem_image.mpr ⟨R,mem_filter.mpr ⟨mem_univ _,hle,U,hu,hv⟩,rfl⟩

theorem mark_cap (j : ℤ) (v : Fin n) : L.markAt j v ≤ toll*d.s j := by
  rcases L.mark_spec j v with h|⟨R,hr,_,hh⟩
  · exact h.le.trans (mul_nonneg toll_pos.le (d.positive j).le)
  exact hh.le.trans (mul_le_mul_of_nonneg_left (d.monotone hr) toll_pos.le)

theorem mark_mono (h : i ≤ j) (v : Fin n) : L.markAt i v ≤ L.markAt j v := by
  rcases L.mark_spec i v with h|⟨R,hr,⟨U,hu,hv⟩,hh⟩
  · exact h.le.trans (L.mark_nn _ _)
  exact hh.le.trans (L.mark_lower (hr.trans h) hu hv)

theorem pair_tag (R : d.Region) : Tariff R (L.pairTariff R) :=
  Mark.tariff (L.mark_nn _) (L.mark_cap _)

theorem path_tag (R : d.Region) : Tariff R (L.pathTariff R) :=
  Mark.tariff (L.mark_nn _) (fun v =>
    (L.mark_mono (sub_le_self _ (by norm_num)) v).trans (L.mark_cap _ _))

end Schedules

end Reservations.Bands
