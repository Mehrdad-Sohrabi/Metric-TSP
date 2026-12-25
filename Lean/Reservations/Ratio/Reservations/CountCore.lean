import Reservations.CountTwoPrice
import Reservations.CountShort

/-!
# Testing only laws supported in part on zero or one

The count-two bound removes every test supported on {2,3,4,5}.
The remaining cases have positive mass at zero or one.
-/
namespace Reservations.Exterior.CertKernel.Count
open PanelChart Finset MatrixLaw
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def active (r : Row) : Bool := Nat.blt 0 (r.a+r.b)
def core (E : Endpoint) (s : ℕ) := ((rows s).filter active).all (check E s)
def Core : Prop := ∀ a ∈ frozen, ∀ s : Fin 301, core a.2 s = true

theorem core_count :
    (List.range 301).foldl (fun t s => t + ((rows s).filter active).length) 0 = 1402 := by
  decide +kernel

noncomputable section

theorem two_payoff {v : Knot} (hv : Mean.Safe v) (hs : SafePrice v) (hlo : Low v)
    {s : ℕ} {M d q₂ q₃ : ℝ} (h : Sample 0 s M d q₂ q₃)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) :
    0 ≤ payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z 2 := by
  let P := meshExit 0 s q₂ q₃
  let m := meshMean 0 s d q₂ q₃
  let F := fun o => bilinear z (physical v M o)
  let B := baseCost v M
  let C := twoCost v M
  have H : 2 ≤ P ∧ P ≤ 4 := ⟨le_max_left _ _,max_le (by norm_num) h.pressure⟩
  have Hm : m ≤ M+0.01 := by unfold m;linarith only [(abs_le.mp h.close).2]
  have H₀ : 0 ≤ m := by unfold m;linarith only [(abs_le.mp h.close).1,h.dense]
  have HP : P = max 2 (m+d) := by
    unfold P m meshMean meshExit
    congr 1;ring
  have H₁ : m+d ≤ P := HP.symm ▸ le_max_right _ _
  have W (b : Recip.Side) : 0 ≤ Recip.wt d q₂ q₃ b := by
    unfold Recip.wt
    exact mul_nonneg (mul_nonneg (by split <;> linarith [h.hd.1,h.hd.2])
      (by split <;> linarith [h.h₃,h.h₃₂,h.h₂])) (by split <;> linarith [h.h₃,h.h₃₂,h.h₂])
  let b₀ : Recip.Side := (false,false,false)
  have HF (b : Recip.Side) : F (Recip.outcomes (2,b)) ≤
      B + if b = b₀ then C-B else 0 := by
    by_cases e : b = b₀
    · subst b
      rw [ite_eq_left rfl,add_sub_cancel]
      exact two_form hv hs.1 M z hz hz1
    · rw [ite_eq_right e,add_zero]
      apply high_form hv hs.1 M z hz hz1
      rcases b with ⟨i,j,k⟩
      cases i <;> cases j <;> cases k <;> first | exact False.elim (e rfl) | decide
  have hlo' : B ≤ C := compare_cost hv M
  have hw : Recip.wt d q₂ q₃ b₀ ≤ d := by
    change d*(1-q₂)*(1-q₃) ≤ d
    exact (mul_le_of_le_one_right (mul_nonneg h.hd.1 (sub_nonneg.mpr h.h₂))
      (sub_le_self _ h.h₃)).trans (mul_le_of_le_one_right h.hd.1
        (sub_le_self _ (h.h₃.trans h.h₃₂)))
  have hi : Recip.inner d q₂ q₃ F 2 ≤ B+d*(C-B) := by
    refine le_trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (HF b) (W b)) ?_
    simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,← sum_mul,Recip.wt_sum,one_mul]
    simp only [sum_ite_eq',mem_univ,ite_true]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hlo')) B
  have hu := two_price hv hs hlo H H₀ h.hd H₁ HP.le Hm
  change 0 ≤ P-m*priceAt v P-0.002-Recip.cost P m d q₂ q₃ F 2
  rw [Recip.cost,ite_eq_right (by decide : (2:Fin 6) ≠ 0),zero_add]
  unfold C B at hi
  linarith only [hu,mul_le_mul_of_nonneg_left hi
    (mul_nonneg (by linarith only [H.1] : 0 ≤ P) H₀)]

theorem inactive {g : Fin 6 → ℝ} (hg : ∀ j : Fin 6, 3 ≤ j.val → 0 ≤ g j)
    (h₂ : 0 ≤ g 2) {r : Row} (hr : active r ≠ true) : 0 ≤ r.real.dot g := by
  simp only [active,ne_eq,Nat.blt_eq] at hr
  have h₁ : r.a = 0 := by omega
  have hb : r.b = 0 := by omega
  simp only [Row.real,Vector.dot,h₁,hb,Nat.cast_zero,zero_mul,zero_add]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) h₂)
    (mul_nonneg (by positivity) (hg 3 (by decide)))) (mul_nonneg (by positivity)
      (hg 4 (by decide)))) (mul_nonneg (by positivity) (hg 5 (by decide)))

theorem sampled_core {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    (hv : Mean.Safe v) (hs : SafePrice v) (hl : Low v)
    (h : ∀ s : Fin 301, core E s = true) : Sampled v := by
  intro s M d q₂ q₃ adm z hz hz1 w hw
  obtain ⟨r,hr,q,hq,he⟩ := row_of_ray (s:=s) hw
  have h₁ : 0 ≤ r.real.dot (payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
    by_cases hk : active r = true
    · have ch := List.all_eq_true.mp (h ⟨s,Nat.lt_succ_of_le adm.le⟩) r
        (List.mem_filter.mpr ⟨hr,hk⟩)
      exact check_implies ok adm z hz hz1 ch
    · exact inactive (tail_payoff hv hs adm z hz hz1) (two_payoff hv hs hl adm z hz hz1) hk
  rw [he] at h₁
  apply nonneg_of_mul_nonneg_right _ hq
  simp only [Vector.scale,Vector.dot] at h₁ ⊢
  linarith only [h₁]

theorem endpoints_core (floors : FrozenFloors) (h : Core) : Endpoints := by
  apply endpoints_of_samples
  intro t ht
  have hv := Mean.safe_spec ht
  have hs := prices ht
  have hl := all_low ht
  rw [← frozen_order] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hdr,low,hb,ha⟩ := frozen_metadata p hp
  exact sampled_core ⟨hdr,low,hb,ha,floors p hp⟩ hv hs hl (h p hp)

theorem core_of_short {E : Endpoint} {s : ℕ} (h : short E s = true) : core E s = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hr
  simp only [active,Nat.blt_eq] at h₂
  exact List.all_eq_true.mp h r (List.mem_filter.mpr ⟨h₁,by simp only [keep,Nat.blt_eq];omega⟩)

end
end Reservations.Exterior.CertKernel.Count
#print axioms Reservations.Exterior.CertKernel.Count.endpoints_core
