import Reservations.CertMesh
import Reservations.CertEntries
import Reservations.CertComparison
import Reservations.CertPrice

/-!
# The real weighted test at every accepted node

With valid price metadata, the lower bound holds for the real price,
the exact law and every real point of all accepted boxes. A separate
comparison is required between each floor table and the physical charges.
-/

noncomputable section
namespace Reservations.Exterior.CertKernel
open PanelChart Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem mesh_price {E : Endpoint} {v : Knot} (hdr : Header E v)
    {k n s l h j t : ℕ} {q₂ q₃ d u : ℝ}
    (cov : Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t)
    (hu : 0 ≤ u ∧ u ≤ 1) (hw : affL u l h = 100*(q₂+q₃)) :
    priceAt v (meshExit k s q₂ q₃) + extra E (100*k+s) l / 10^8 ≤
      meshPay (meshBox E n s k l h j t) u := by
  let B := meshBox E n s k l h j t
  have hp : affL u B.reals.p0 B.reals.p1 / 100 = meshExit k s q₂ q₃ := by
    let V := 100*k+s
    change affL u (Nat.max E.pmin (100+(V+l))) (Nat.max E.pmin (100+(V+h))) / 100 = _
    unfold meshExit
    rw [hdr.pmin, scaled_p cov.piece hw cov.wlo cov.whi,
      ← max_div_div_right (by norm_num : (0:ℝ) ≤ 100)]
    congr 1 <;> ring
  rw [← hp]
  exact box_price hdr k (100*k+s) (shiftedZero k n s) (probs n s) l h j t cov.piece u hu

def tableForm (T : TB) (v : Knot) (n s k : ℕ) (d q₂ q₃ x : ℝ) (z : Fin 8 → ℝ) :=
  let P := meshExit k s q₂ q₃
  let M := meshMean k s d q₂ q₃
  let A := if k = 0 then meshPoint n s 0 else 0
  ∑ a, ∑ b, z a * z b * boxEntry P M d q₂ q₃ (priceAt v P + x) A
    (T.weighted (meshPoint n s) k a b)

theorem weighted_sound {E : Endpoint} {v : Knot} {n s k : ℕ}
    (hdr : Header E v) (pass : lawOK E n s = true) {d q₂ q₃ : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4) :
    ∃ l h j t : ℕ, Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        let B := meshBox E n s k l h j t
        (B.margin : ℝ) / 10^8 * (∑ i, z i)^2 ≤
          tableForm (chargedTable E (100*k+s) l t) v n s k d q₂ q₃
            (extra E (100*k+s) l / 10^8) z := by
  obtain ⟨l,h,j,t,u,cov,hu,hw,lower⟩ := mesh_sound (k:=k) hdr.pmin hdr.pmax pass hd h₃ h₃₂ h₂ hmaxM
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
    have hv : ((100*k+s:ℕ):ℝ) ≤ 300 := by linarith
    have hv' : 100*k+s ≤ 300 := by exact_mod_cast hv
    omega
  have hH := mesh_price (n:=n) hdr cov hu hw
  have hA := shiftedZero_bound pass k
  refine (lower z hz).trans ?_
  exact sum_entry_anti hP hM hd ⟨h₂₀,h₂⟩ ⟨h₃,h₃₁⟩ hH hA
    (table_bound E (100*k+s) (shiftedZero k n s) l h j t (law_probs pass) hk) z hz

end Reservations.Exterior.CertKernel
