import Reservations.CertGeometry
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
set_option maxHeartbeats 1800000
structure Coupled (V : ℕ) (u w x y : ℝ) : Prop where
  low : 0 ≤ y
  high : x ≤ 200
  mix : affL u x y = w
  wcell : OneCell y x
  pcell : OneCell ((V:ℝ)+x) ((V:ℝ)+1+y)
  bound : (V:ℝ)+1+y ≤ 140

theorem coupled_exists {V : ℕ} {u w : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hw : 0 ≤ w) (hw' : w ≤ 200) (hv : (V:ℝ)+u+w ≤ 140) :
    ∃ x y : ℝ, Coupled V u w x y := by
  obtain ⟨a,ha,hal,hah⟩ := floor200 hw hw'
  have ha' : (a:ℝ) + 1 ≤ 200 := by exact_mod_cast (by omega : a+1 ≤ 200)
  have ha₀ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  by_cases h : u+w ≤ (a:ℝ)+1
  · let v := (w-a)/(1-u)
    have hp : 0 < 1-u := sub_pos.mpr hu'
    have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hal) hp.le
    have hv₁ : v ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hV : V+a < 140 := by
      have : ((V+a:ℕ):ℝ) < 140 := by push_cast; linarith
      exact_mod_cast this
    have hV' : (V:ℝ)+a+1 ≤ 140 := by exact_mod_cast (by omega : V+a+1 ≤ 140)
    refine ⟨a+v,a,ha₀,by linarith,?_,⟨a,le_rfl,by linarith,by linarith⟩,
      ⟨V+a,by push_cast;linarith,by linarith,by push_cast;linarith⟩,by linarith⟩
    unfold affL v
    field_simp
    ring
  · let v := (u+w-a-1)/u
    have hv₀ : 0 ≤ v := div_nonneg (by linarith) hu.le
    have hv₁ : v ≤ 1 := (div_le_one hu).mpr (by linarith)
    have hV : V+a+1 < 140 := by
      have : ((V+a+1:ℕ):ℝ) < 140 := by push_cast; linarith
      exact_mod_cast this
    have hV' : (V:ℝ)+a+2 ≤ 140 := by exact_mod_cast (by omega : V+a+2 ≤ 140)
    refine ⟨a+1,a+v,by linarith,ha',?_,⟨a,by linarith,by linarith,le_rfl⟩,
      ⟨V+a+1,by push_cast;linarith,by linarith,by push_cast;linarith⟩,by linarith⟩
    unfold affL v
    field_simp
    ring

end Reservations.Exterior.CertKernel.Mixed
