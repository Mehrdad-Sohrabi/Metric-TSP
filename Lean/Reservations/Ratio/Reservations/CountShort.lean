import Reservations.CountTailPrice
import Reservations.CountChecker

/-!
# Removing all three single-count tests analytically

Only vectors carrying mass on one of 0, 1 or 2 need arithmetic
evaluation. The other three tests hold at every admissible sample.
-/
namespace Reservations.Exterior.CertKernel.Count
open PanelChart Finset MatrixLaw
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

def keep (r : Row) : Bool := Nat.blt 0 (r.a+r.b+r.c)

def short (E : Endpoint) (s : ℕ) := ((rows s).filter keep).all (check E s)

def Reduced : Prop := ∀ a ∈ frozen, ∀ s : Fin 301, short a.2 s = true

theorem short_count :
    (List.range 301).foldl (fun t s => t + ((rows s).filter keep).length) 0 = 1603 := by
  decide +kernel

noncomputable section

theorem tail_payoff {v : Knot} (hv : Mean.Safe v) (hs : SafePrice v)
    {s : ℕ} {M d q₂ q₃ : ℝ} (h : Sample 0 s M d q₂ q₃)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    (j : Fin 6) (hj : 3 ≤ j.val) :
    0 ≤ payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z j := by
  let P := meshExit 0 s q₂ q₃
  let m := meshMean 0 s d q₂ q₃
  let F := fun o => bilinear z (physical v M o)
  let B := v.b * rate M + v.r^3/3
  have H : 2 ≤ P ∧ P ≤ 4 := ⟨le_max_left _ _,max_le (by norm_num) h.pressure⟩
  have Hm : m ≤ M+0.01 := by unfold m;linarith only [(abs_le.mp h.close).2]
  have H₀ : 0 ≤ m := by unfold m;linarith only [(abs_le.mp h.close).1,h.dense]
  have H₁ : m ≤ P := by
    unfold m P meshMean meshExit
    exact le_max_of_le_right (by linarith [h.hd.1])
  have W (b : Recip.Side) : 0 ≤ Recip.wt d q₂ q₃ b := by
    unfold Recip.wt
    exact mul_nonneg (mul_nonneg (by split <;> linarith [h.hd.1,h.hd.2])
      (by split <;> linarith [h.h₃,h.h₃₂,h.h₂])) (by split <;> linarith [h.h₃,h.h₃₂,h.h₂])
  have HF (b : Recip.Side) : F (Recip.outcomes (j,b)) ≤ B := by
    apply high_form hv hs.1 M z hz hz1
    change 3 ≤ MatrixCorner.ind b.1 + MatrixCorner.ind b.2.1 + MatrixCorner.ind b.2.2 + j.val
    omega
  have hi : Recip.inner d q₂ q₃ F j ≤ B := by
    refine le_trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (HF b) (W b)) ?_
    rw [← sum_mul,Recip.wt_sum,one_mul]
  have hne : j ≠ 0 := by intro h';subst j;exact (by decide : ¬ 3 ≤ (0:Fin 6).val) hj
  have hu := tail_price hv hs H ⟨H₀,H₁⟩ Hm
  change 0 ≤ P-m*priceAt v P-0.002-Recip.cost P m d q₂ q₃ F j
  rw [Recip.cost,ite_eq_right hne,zero_add]
  unfold B at hi
  linarith only [hu,mul_le_mul_of_nonneg_left hi
    (mul_nonneg (by linarith only [H.1] : 0 ≤ P) H₀)]

theorem removed {g : Fin 6 → ℝ} (hg : ∀ j : Fin 6, 3 ≤ j.val → 0 ≤ g j)
    {r : Row} (hr : keep r ≠ true) : 0 ≤ r.real.dot g := by
  simp only [keep,ne_eq,Nat.blt_eq] at hr
  have h₁ : r.a = 0 := by omega
  have h₂ : r.b = 0 := by omega
  have h₃ : r.c = 0 := by omega
  simp only [Row.real,Vector.dot,h₁,h₂,h₃,Nat.cast_zero,zero_mul,zero_add]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (hg 3 (by decide)))
    (mul_nonneg (by positivity) (hg 4 (by decide)))) (mul_nonneg (by positivity) (hg 5 (by decide)))

theorem sampled_short {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    (hv : Mean.Safe v) (hs : SafePrice v) (h : ∀ s : Fin 301, short E s = true) : Sampled v := by
  intro s M d q₂ q₃ adm z hz hz1 w hw
  obtain ⟨r,hr,q,hq,he⟩ := row_of_ray (s:=s) hw
  have h₁ : 0 ≤ r.real.dot (payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
    by_cases hk : keep r = true
    · have ch := List.all_eq_true.mp (h ⟨s,Nat.lt_succ_of_le adm.le⟩) r
        (List.mem_filter.mpr ⟨hr,hk⟩)
      exact check_implies ok adm z hz hz1 ch
    · exact removed (tail_payoff hv hs adm z hz hz1) hk
  rw [he] at h₁
  apply nonneg_of_mul_nonneg_right _ hq
  simp only [Vector.scale,Vector.dot] at h₁ ⊢
  linarith only [h₁]

theorem endpoints_short (floors : FrozenFloors) (h : Reduced) : Endpoints := by
  apply endpoints_of_samples
  intro t ht
  have hv := Mean.safe_spec ht
  have hs := prices ht
  rw [← frozen_order] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hdr,low,hb,ha⟩ := frozen_metadata p hp
  exact sampled_short ⟨hdr,low,hb,ha,floors p hp⟩ hv hs (h p hp)

theorem short_of_all (h : All) : Reduced := by
  intro a ha s
  exact List.all_eq_true.mpr fun r hr =>
    List.all_eq_true.mp (h a ha s) r (List.mem_filter.mp hr).1

end
end Reservations.Exterior.CertKernel.Count
#print axioms Reservations.Exterior.CertKernel.Count.endpoints_short
