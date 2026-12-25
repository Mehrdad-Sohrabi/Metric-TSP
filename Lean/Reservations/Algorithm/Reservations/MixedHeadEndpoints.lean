import Reservations.MixedHeadCover

/-!
# Scalar endpoint obligation for the mixed row of §5.4
The required inequalities are on the ordered shifted-binomial domain
up to reduced exit mean 2.4. The two zero endpoints are proved
separately. There are 22 distinct positive knots.
-/
noncomputable section
namespace Reservations.Exterior.MixedChart
open Finset Compose
open PanelChart (Knot price LawData)
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200

def condition (q : LawData) (v : Knot) : Prop :=
  let H := price 0.516 v.b v.r v.w v.bonus
  if v.ramp then
    CertAt q.reduced H q.d q.q₂ q.q₃ q.k q.m q.y v.b v.r 0.275 (1/20) q.M v.a
  else
    CertAtExact q.reduced H q.d q.q₂ q.q₃ q.k q.m q.y v.b v.r 0.275 (1/20) q.M v.a

theorem zero_ramp (q : LawData) : condition q zeroRamp := by
  intro z _ _
  exact testW_b_zero_bin (by norm_num [zeroRamp,price]) q.hd q.q₂_bounds q.q₃_bounds q.hy q.heq z

theorem zero_flat (q : LawData) : condition q zeroFlat := by
  change CertAtExact (p0 q.M (1-q.d)) (price 0.516 0 0 0 0.015)
    q.d q.q₂ q.q₃ q.k q.m q.y 0 0 0.275 (1/20) q.M 1
  intro z _ _
  rw [← BInterp.testW_zero]
  exact testW_b_zero_bin (by norm_num [price]) q.hd q.q₂_bounds q.q₃_bounds q.hy q.heq z

def Endpoints : Prop :=
  ∀ v ∈ table.drop 2, ∀ q : LawData, q.reduced ≤ 2.4 → condition q v

theorem count : (table.drop 2).length = 22 := by decide

theorem at_knot (h : Endpoints) (q : LawData) (hq : q.reduced ≤ 2.4)
    (v : Knot) (hv : v ∈ table) : condition q v := by
  have ht : table = zeroFlat :: zeroRamp :: table.drop 2 := rfl
  rw [ht,List.mem_cons,List.mem_cons] at hv
  rcases hv with rfl|rfl|hp
  · exact zero_flat q
  · exact zero_ramp q
  exact h v hp q hq

theorem at_mass (h : Endpoints) (q : LawData) {p b r : ℝ}
    (hp : 2 ≤ p) (hu : p ≤ 2.4) (hq : 1 + q.M - p ≤ 1 - q.d) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : r = 0 ∨ r = T b) (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1) :
    0 ≤ BinomialLaw.test p (target 0.516 b r) q.d q.q₂ q.q₃
      (BinomialLaw.binLaw q.k q.m q.y) b r 0.275 (1/20) q.M (cap b r) z := by
  obtain ⟨w,g,seg,pay⟩ := table_cover hb hb' hr
  obtain ⟨flag,l,b₀,b₁,r₀,r₁,w₀,w₁,v₀,v₁,hl,hl',hb₀,hb₁,hr₀,hr₁,hbMix,hrMix,fixed,priceMix⟩ :=
    seg
  have hr1 : r ≤ 1 := by
    rcases hr with hr|hr
    · rw [hr]; norm_num
    · rw [hr]; exact (T_bounds hb).2.trans (by norm_num)
  have hH := (pay 0.516).le.trans (priceMix 0.516 (by norm_num))
  have hH0 := target_nonneg (by norm_num : (0.516:ℝ) ≤ 0.69) hb hb' hr1
  have hred : q.reduced ≤ 2.4 := (p0_le hp hq).trans hu
  have c₀ := at_knot h q hred _ v₀
  have c₁ := at_knot h q hred _ v₁
  cases flag with
  | false =>
      obtain ⟨rfl,rfl⟩ := fixed rfl
      exact htest_of_cert_flat q.hd q.q₂_bounds q.q₃_bounds q.hy hl hl' hbMix hH hH0
        hp hq q.heq c₀ c₁ z hz hz1
  | true =>
      have fact := htest_of_cert q.hd q.q₂_bounds q.q₃_bounds q.hy hl hl' hr₀ hr₁ hb₀ hb₁
        hbMix hH hH0 hp hq q.heq c₀ c₁ z hz hz1
      rw [← hrMix] at fact
      exact fact

end Reservations.Exterior.MixedChart
