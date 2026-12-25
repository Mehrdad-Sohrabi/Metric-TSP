import Reservations.CountPanels
import Reservations.CountNatural
import Reservations.CountReduction
import Reservations.CertGridAssembly

/-!
# The reduced finite test for the exterior estimate

The checker below has one integer mean coordinate and no trial-count
or shift coordinate. The old floor tables and Bernstein controls are
reused exactly, with five integer probability enclosures per ray.
-/
namespace Reservations.Exterior.CertKernel.Count
open Finset PanelChart
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500

def Row.bands (r : Row) : P5 :=
  P5.tabulate (fun j => 100000000*r.amt j / r.total)
    (fun j => (100000000*r.amt j + (r.total-1)) / r.total)

def check (E : Endpoint) (s : ℕ) (r : Row) :=
  Nat.blt 0 r.total && pieces E 0 s r.bands.h0 r.bands (bpts E s)

def run (E : Endpoint) (s : ℕ) := (rows s).all (check E s)

def All : Prop := ∀ a ∈ frozen, ∀ s : Fin 301, run a.2 s = true

noncomputable section

def Row.prob (r : Row) (i : ℕ) := (r.amt i:ℝ) / r.total

theorem Row.bounds (r : Row) (h : 0 < r.total) : r.bands.Bounds r.prob := by
  refine P5.tabulate_bounds fun j => ?_
  have H := nat_round h (100000000*r.amt j)
  rw [Nat.cast_mul,mul_div_assoc] at H
  norm_num at H
  exact H

theorem Row.cap (r : Row) (h : 0 < r.total) : r.bands.h0 ≤ 100000000 := by
  have ha : r.amt 0 ≤ r.total := by simp [Row.amt,Row.total];omega
  exact ceil_le_cap h (Nat.mul_le_mul_left _ ha)

theorem Row.mass (r : Row) (h : 0 < r.total) (j : ℕ) :
    (∑ i ∈ range (5-j), r.prob i) ≤ 1 := by
  have hp : (0:ℝ) < r.total := by exact_mod_cast h
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le 5 j)) (f:=r.prob) (by intros;unfold Row.prob;positivity)) ?_
  unfold Row.prob
  rw [← sum_div,div_le_one hp,← Nat.cast_sum]
  norm_cast
  norm_num [sum_range_succ,Row.amt,Row.total]

def Row.asBands (r : Row) (h : 0 < r.total) : Generic.Bands :=
  ⟨r.prob,r.bands,r.cap h,r.bounds h,(by intro j;unfold Row.prob;positivity),r.mass h⟩

theorem Row.norm (r : Row) (h : 0 < r.total) (i : Fin 6) :
    (r.total:ℝ) * capped 0 r.prob i = r.real.val i := by
  have hp : (0:ℝ) < r.total := by exact_mod_cast h
  have hx : (r.total:ℝ) = r.a+r.b+r.c+r.d+r.e+r.f := by unfold Row.total;push_cast;rfl
  fin_cases i <;> norm_num [capped,Row.real,Vector.val,Row.amt,Row.prob,sum_range_succ,
    BinomialLaw.cap,Fin.ext_iff] <;> field_simp; linarith only [hx]

theorem Row.sum_prob (r : Row) (h : 0 < r.total) : ∑ i, capped 0 r.prob i = 1 := by
  have hp : (0:ℝ) < r.total := by exact_mod_cast h
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sum]
  simp_rw [r.norm h]
  rw [← Vector.total_eq,mul_one]
  simp [Vector.total,Row.real,Row.total]

theorem check_implies {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    {s : ℕ} {M d q₂ q₃ : ℝ} (adm : Sample 0 s M d q₂ q₃)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    {r : Row} (ch : check E s r = true) :
    0 ≤ r.real.dot (payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
  have h := Bool.and_eq_true_iff.mp ch
  have hp : 0 < r.total := Nat.blt_eq.mp h.1
  have hh : Generic.lawOK E (r.asBands hp) s 0 = true := by
    unfold Generic.lawOK
    simpa [Row.asBands] using h.2
  have h₁ := Generic.physical_node ok hh adm.dense adm.close adm.hd adm.h₃ adm.h₃₂ adm.h₂
    adm.pressure z hz hz1
  rw [Vector.dot_eq]
  simp_rw [← r.norm hp,mul_assoc]
  rw [← mul_sum,sum_eq _ _ _ _ _ _ _ _ hz1 _ (r.sum_prob hp)]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h₁)

theorem sampled {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    (h : ∀ s : Fin 301, run E s = true) : Sampled v := by
  intro s M d q₂ q₃ adm z hz hz1 w hw
  obtain ⟨r,hr,q,hq,he⟩ := row_of_ray (s:=s) hw
  have ch := List.all_eq_true.mp (h ⟨s,Nat.lt_succ_of_le adm.le⟩) r hr
  have h₁ := check_implies ok adm z hz hz1 ch
  rw [he] at h₁
  apply nonneg_of_mul_nonneg_right _ hq
  simp only [Vector.scale,Vector.dot] at h₁ ⊢
  linarith only [h₁]

theorem endpoints (floors : FrozenFloors) (h : All) : Endpoints := by
  apply endpoints_of_samples
  intro t ht
  rw [← frozen_order] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hdr,low,hb,ha⟩ := frozen_metadata p hp
  exact sampled ⟨hdr,low,hb,ha,floors p hp⟩ (h p hp)

end
end Reservations.Exterior.CertKernel.Count
