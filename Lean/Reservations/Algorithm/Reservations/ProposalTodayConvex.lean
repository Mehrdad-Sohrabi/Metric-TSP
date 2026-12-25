import Reservations.ProposalTodayScalar

/-!
# Interpolation of the surviving §8 head prices

We fix the smaller singleton argument m. On side I the two margins meet
at a width that is affine in m. Keeping the numerator factor (u-e) as
one of the affine coordinates avoids any subdivision of T/(u-e).
-/
noncomputable section

namespace Reservations.Exterior.Proposals.Small.Survivor
open Vertex
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

structure Good (k p w b m M : ℝ) : Prop where
  p0 : 0 < p
  w0 : 0 < w
  b0 : 0 < b
  m1 : m ≤ 1
  M1 : M ≤ 1
  bound : k ≤ p * w * b * (h m + h M)

variable {p w b m M k : ℝ}

theorem weights {x l r : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*l + t*r := by
  rcases (hl.trans hr).eq_or_lt with he|he
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  refine ⟨(x-l)/(r-l), div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he.le),
    (div_le_one (sub_pos.mpr he)).mpr (by linarith), ?_⟩
  have ne := (sub_pos.mpr he).ne'
  field_simp
  ring

theorem Good.mix {q y c n N t : ℝ} (u : Good k p w b m M) (v : Good k q y c n N)
    (hk : 0 < k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Good k ((1-t)*p+t*q) ((1-t)*w+t*y) ((1-t)*b+t*c)
      ((1-t)*m+t*n) ((1-t)*M+t*N) := by
  have hu : Pass k ![p,w,b,m,M] := ⟨u.p0,u.w0,u.b0,u.m1,u.M1,u.bound⟩
  have hv : Pass k ![q,y,c,n,N] := ⟨v.p0,v.w0,v.b0,v.m1,v.M1,v.bound⟩
  have H : Pass k ((1-t) • ![p,w,b,m,M] + t • ![q,y,c,n,N]) :=
    convex_pass hk (show ![p,w,b,m,M] ∈ {z | Pass k z} from hu)
      (show ![q,y,c,n,N] ∈ {z | Pass k z} from hv)
      (sub_nonneg.mpr ht') ht (by ring)
  exact ⟨H.pos₀,H.pos₁,H.pos₂,H.cap₃,H.cap₄,H.test⟩

theorem Good.increase {W : ℝ} (u : Good k p w b m M)
    (hk : 0 < k) (hw : w ≤ W) : Good k p W b m M := by
  have hh : 0 < h m + h M := by
    by_contra! contra
    exact (hk.trans_le u.bound).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (mul_pos u.p0 u.w0) u.b0).le contra)
  exact ⟨u.p0,u.w0.trans_le hw,u.b0,u.m1,u.M1,u.bound.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw u.p0.le) u.b0.le) hh.le)⟩

theorem from_record {p w b m M : ℚ}
    (hc : Record.check 1 ⟨p,w,b,m,M⟩ = true) : Good 1 p w b m M := by
  have hp := (Record.sound _ _ hc).pass
  rw [Rat.cast_one] at hp
  exact ⟨hp.pos₀,hp.pos₁,hp.pos₂,hp.cap₃,hp.cap₄,hp.test⟩

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Good.mix
