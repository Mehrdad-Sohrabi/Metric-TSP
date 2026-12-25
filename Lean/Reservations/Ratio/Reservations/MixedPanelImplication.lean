import Reservations.MixedMesh
import Reservations.MixedPanels

noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open PanelChart Finset Ultra
set_option maxHeartbeats 620000
set_option maxRecDepth 8500
set_option exponentiation.threshold 20000

attribute [local irreducible] Ultra.em0 Ultra.choose Ultra.trial emK pick Ultra.charge Ultra.bnd Ultra.top Ultra.tab

theorem weighted_sound (sound : RawSound) {T : Packed} {E : Endpoint} {v : Knot} {n : Generic.Bands} {s k : ℕ}
    (tables : Linked E T k n.p)
    (hdr : Header E v) (pass : Ultra.lawOK E T n s k = true) {d q₂ q₃ : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 2.4) :
    ∃ l h j t : ℕ, Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        let B := Generic.meshBox E n s k l h j t
        (B.margin : ℝ) / 10^8 * (∑ i, z i)^2 ≤
          tableForm (chargedTable E (100*k+s) l t) v n s k d q₂ q₃
            (extra E (100*k+s) l / 10^8) z := by
  obtain ⟨l,h,j,t,u,cov,hu,hw,lower⟩ := mesh_sound sound (n:=n) (k:=k) tables hdr.pmin hdr.pmax pass hd h₃ h₃₂ h₂ hmaxM
  refine ⟨l,h,j,t,cov,?_⟩
  intro z hz B
  have h₂₀ := h₃.trans h₃₂
  have h₃₁ := h₃₂.trans h₂
  have hP : 0 ≤ meshExit k s q₂ q₃ := le_max_of_le_left (by norm_num)
  have hM : 0 ≤ meshMean k s d q₂ q₃ := by
    unfold meshMean
    have := sub_nonneg.mpr hd.2
    positivity
  have hk : k ≤ 3 := by
    have hv : ((100*k+s:ℕ):ℝ) ≤ 140 := by linarith
    have hv' : 100*k+s ≤ 140 := by exact_mod_cast hv
    omega
  have hH := mesh_price (n:=n) hdr cov hu hw
  have hA := Generic.shiftedZero_bound n s k
  refine (lower z hz).trans ?_
  exact sum_entry_anti hP hM hd ⟨h₂₀,h₂⟩ ⟨h₃,h₃₁⟩ hH hA
    (table_bound E (100*k+s) (Generic.shiftedZero k n s) l h j t (n.bound) hk) z hz

theorem dense_margin (sound : RawSound) {T : Packed} {E : Endpoint} {v : Knot} {n : Generic.Bands} {s k : ℕ}
    (tables : Linked E T k n.p)
    (hdr : Header E v) (h₀ : E.tab0.low = 0) (pass : Ultra.lawOK E T n s k = true)
    {M d q₂ q₃ : ℝ} (hm : 0.8 ≤ M) (hclose : |meshMean k s d q₂ q₃ - M| ≤ 0.01)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 2.4) :
    ∃ T ∈ E.tab0 :: E.tabs, (T.low:ℝ) / 100 ≤ M ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        (0.001:ℝ) * (∑ i, z i)^2 ≤ tableForm T v n s k d q₂ q₃ 0 z := by
  obtain ⟨l,h,j,t,cov,lower⟩ := weighted_sound sound (n:=n) (k:=k) tables hdr pass hd h₃ h₃₂ h₂ hmaxM
  have hp := abs_le.mp hclose
  have hm' : 0.79 ≤ meshMean k s d q₂ q₃ := by linarith only [hm, hp.1]
  have hc : 1-d+(q₂+q₃)+((100*k+s:ℕ):ℝ)/100 - 0.01 ≤ M := by
    unfold meshMean at hp
    linarith only [hp.2]
  obtain ⟨ht,hfl⟩ := charged_floor h₀ cov (by linarith only [hm]) hc
  refine ⟨_,ht,hfl,?_⟩
  intro z hz
  rw [price_increment (x:=extra E (100*k+s) l / 10^8)]
  have h := mul_le_mul_of_nonneg_right (margin_bound (k:=k) (n:=n) (s:=s)
    (l:=l) (h:=h) (j:=j) (t:=t) hdr hm') (sq_nonneg (∑ i,z i))
  rw [add_mul] at h
  exact h.trans (add_le_add_left (lower z hz) _)

theorem physical_node (sound : RawSound) {T : Packed} {E : Endpoint} {v : Knot} {n : Generic.Bands} {s k : ℕ}
    (tables : Linked E T k n.p)
    (ok : ValidInput E v) (pass : Ultra.lawOK E T n s k = true)
    {M d q₂ q₃ : ℝ} (hm : 0.8 ≤ M) (hclose : |meshMean k s d q₂ q₃ - M| ≤ 0.01)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 2.4)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) :
    0.001 ≤ physicalTest v M (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃)
      d q₂ q₃ ((capped k n.f)) z := by
  obtain ⟨T,ht,hfl,hform⟩ := dense_margin sound (n:=n) (k:=k) tables ok.hdr ok.first pass hm hclose hd h₃ h₃₂ h₂ hmaxM
  have h := hform z hz
  have rep := capped_rep k n.nonneg (n.mass _)
  rw [hz1, one_pow,mul_one,tableForm_eq T v k n s d q₂ q₃ z rep] at h
  have hle : bilinear z (average v M d q₂ q₃ ((capped k n.f))) ≤
      bilinear z (tableMean T d q₂ q₃ ((capped k n.f))) :=
    sum_le_sum (fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (average_upper (ok.floor T ht) ok.mass ok.cap hfl hd ⟨h₃.trans h₃₂,h₂⟩ ⟨h₃,h₃₂.trans h₂⟩
        rep.nonneg a b) (mul_nonneg (hz a) (hz b)))
  have hp : 0 ≤ meshExit k s q₂ q₃ := le_max_of_le_left (by norm_num)
  have hₘ : 0 ≤ meshMean k s d q₂ q₃ := by linarith only [hm,(abs_le.mp hclose).1]
  exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hle (mul_nonneg hp hₘ)))


theorem check_implies (sound : RawSound) {T : Packed} {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    {s : ℕ} {M d q₂ q₃ : ℝ} (adm : Sample 0 s M d q₂ q₃)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    {r : Count.Row}
    (tables : ∀ fl, Represents (Ultra.em0 (Ultra.choose fl T.first T.rest) r.bands)
      (emK 0 (pick fl E.tab0 E.tabs) r.bands))
    (ch : Ultra.check E T s r = true) :
    0 ≤ r.real.dot (payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
  have h := Bool.and_eq_true_iff.mp ch
  have hp : 0 < r.total := Nat.blt_eq.mp h.1
  have hh : Ultra.lawOK E T (r.asBands hp) s 0 = true := by
    simp only [Ultra.lawOK,Count.Row.asBands,Nat.mul_zero,Nat.zero_add]
    exact h.2
  have h₁ := physical_node sound (n:=r.asBands hp) (k:=0) tables ok hh adm.dense adm.close adm.hd adm.h₃ adm.h₃₂ adm.h₂
    adm.pressure z hz hz1
  rw [Count.Vector.dot_eq]
  simp_rw [← r.norm hp,mul_assoc]
  rw [← mul_sum,sum_eq _ _ _ _ _ _ _ _ hz1 _ (r.sum_prob hp)]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h₁)

end Reservations.Exterior.CertKernel.Mixed
#print axioms Reservations.Exterior.CertKernel.Mixed.check_implies
