import Reservations.CertCoordinates

/-!
# Selection of a valid floor for the coefficients

The selected table belongs to the endpoint data. Its floor is low
enough for a target mean up to one hundredth below the mesh mean.
No sorting hypothesis on the list of tables is required.
-/
namespace Reservations.Exterior.CertKernel
set_option maxHeartbeats 400000

theorem pick_bound (fl : ℕ) (T : TB) (r : List TB) (hT : T.low ≤ fl) :
    pick fl T r ∈ T :: r ∧ (pick fl T r).low ≤ fl := by
  induction r generalizing T with
  | nil => exact ⟨List.mem_cons_self, hT⟩
  | cons a rest ih =>
    by_cases h : a.low ≤ fl
    · have ha := ih a h
      rw [pick, Nat.ble_eq.mpr h]
      exact ⟨List.mem_cons_of_mem _ ha.1, ha.2⟩
    · have hx : Nat.ble a.low fl = false := Bool.eq_false_iff.mpr (fun q => h (Nat.ble_eq.mp q))
      rw [pick,hx]
      exact ⟨List.mem_cons_self,hT⟩

theorem charged_floor {E : Endpoint} (h₀ : E.tab0.low = 0)
    {V l h j t : ℕ} {w d M : ℝ} (cov : Contains V (100*w) (100*d) l h j t)
    (hm : 0 ≤ M) (hclose : 1-d+w+(V:ℝ)/100 - 0.01 ≤ M) :
    chargedTable E V l t ∈ E.tab0 :: E.tabs ∧ ((chargedTable E V l t).low:ℝ)/100 ≤ M := by
  obtain ⟨hT,hle⟩ := pick_bound (100+(V+l)-(t+1)) E.tab0 E.tabs (by rw [h₀]; exact Nat.zero_le _)
  refine ⟨hT,?_⟩
  have hle' : ((chargedTable E V l t).low:ℝ) ≤ ((100+(V+l)-(t+1):ℕ):ℝ) :=
    by exact_mod_cast hle
  rcases le_total (t+1) (100+(V+l)) with hh|hh
  · rw [Nat.cast_sub hh] at hle'
    push_cast at hle'
    linarith only [hle',cov.wlo,cov.dhi,hclose]
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero] at hle'
    linarith only [hle',hm]

end Reservations.Exterior.CertKernel
