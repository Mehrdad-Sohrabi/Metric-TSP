import Reservations.PathTotals

/-!
# Site charges and ordinary contacts
The jump in A is used only at a site which actually reaches an
ordinary final child. Extra contacts are separately rebated at R.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  (L : D.Schedules hx) {tree : Labels n}

def tracked (i : Fin L.m) := min 1 ((L.trial i).x/(h:ℝ))
def floorShare (i : Fin L.m) := min 1 (max 0 (1-(L.trial i).z-theta)/(h:ℝ))
def improvement (i : Fin L.m) := (B:ℝ)/(v:ℝ) * (tracked L i-floorShare L i)
def jumpRate : ℝ := ((B:ℝ)-(chi:ℝ)*B)/(v:ℝ)
def jump (i : Fin L.m) := if 1-(theta:ℝ) ≤ (L.trial i).z then jumpRate else 0

def Reaches (i : Fin L.m) :=
  ∃ V ∈ (L.localPlan (L.site i)).ordinary, ∃ A ∈ (L.step i).ends, (L.site i).graph.Adj V A

structure Contacts (L : D.Schedules hx) where
  count : Fin L.m → ℕ
  reaches : ∀ i, 0 < count i → Reaches L i

theorem v_pos : 0 < (v:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) < v)
theorem r_pos : 0 < (R:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) < R)
theorem b_pos : 0 < (B:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) < B)

theorem jump_range : 0 ≤ jumpRate ∧ jumpRate ≤ (R:ℝ) := by
  rw [jumpRate,le_div_iff₀ v_pos,div_le_iff₀ v_pos,zero_mul]
  exact_mod_cast (by decide +kernel : 0 ≤ B-chi*B ∧ B-chi*B ≤ R*v)

theorem tracked_ge (i) : floorShare L i ≤ tracked L i := by
  obtain ⟨hn,_,hb,_⟩ := L.valid i
  unfold tracked floorShare
  refine min_le_min le_rfl (div_le_div_of_nonneg_right (max_le hn ?_) Search.threshold_pos.le)
  unfold Incidence.Trial.z
  linarith only [hb]

theorem improvement_nn (i) : 0 ≤ improvement L i :=
  mul_nonneg (div_nonneg b_pos.le v_pos.le) (sub_nonneg.mpr (tracked_ge L i))

theorem jump_of_contact (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hc : Reaches L i) : jump L i = jumpRate := by
  obtain ⟨V,hv,A,ha,hadj⟩ := hc
  obtain ⟨hs,hl,_⟩ := mem_filter.mp hv
  obtain ⟨_,_,_,⟨a,h⟩,he,_⟩ := mem_filter.mp hs
  exact ite_eq_left (h.ordinary_contact hx (full _) he (L.in_plan i) hl ha hadj)

variable {L} (C : Contacts L)
def Contacts.total := Grid.atSites L (fun i => C.count i)
def Contacts.extra := Grid.atSites L (fun i => max ((C.count i:ℝ)-1) 0)

theorem Contacts.charge (full : ∀ R, (L.localPlan R).Full) :
    jumpRate*C.total ≤ Grid.atSites L (jump L)+(R:ℝ)*C.extra := by
  unfold total extra Grid.atSites
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp : 0 ≤ L.price i := (D.positive _).le
  dsimp only
  rcases Nat.eq_zero_or_pos (C.count i) with h|h
  · rw [h,Nat.cast_zero,mul_zero,mul_zero]
    refine add_nonneg (mul_nonneg hp ?_)
      (mul_nonneg r_pos.le (mul_nonneg hp (le_max_right _ _)))
    unfold jump
    split
    · exact jump_range.1
    exact le_rfl
  have hh : (1:ℝ) ≤ C.count i := by exact_mod_cast h
  rw [jump_of_contact L full i (C.reaches i h),max_eq_left (sub_nonneg.mpr hh)]
  have he := mul_le_mul_of_nonneg_right jump_range.2
    (mul_nonneg hp (sub_nonneg.mpr hh))
  linarith only [he]

variable (W : Realized L tree)
def rawSite (i : Fin L.m) :=
  ((rho:ℝ)+B-(L.trial i).z-W.fixedLabel i-(B:ℝ)*tracked L i)/(v:ℝ)

theorem site_cost (i : Fin L.m) : 2+rawSite W i+jump L i =
    Grid.pathCharge W i-improvement L i := by
  unfold rawSite jump jumpRate Grid.pathCharge Grid.pathPrice improvement floorShare
  split <;> ring

theorem total_cost : 2*Grid.Nsites L + Grid.atSites L (rawSite W) + Grid.atSites L (jump L) =
    Grid.atSites L (Grid.pathCharge W)-Grid.atSites L (improvement L) := by
  unfold Grid.Nsites Grid.atSites
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination L.price i * site_cost W i

end Reservations.Paths.Global
