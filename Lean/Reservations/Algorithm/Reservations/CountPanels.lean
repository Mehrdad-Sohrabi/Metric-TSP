import Reservations.CertReduction

/-!
# Box checks for a general five-point enclosure

The chamber tests here use the same Bernstein controls and floor
tables as the original proof. The probability enclosure is an input,
so the same reasoning also applies to rational laws of finite support.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Generic
open PanelChart Finset
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

structure Bands where
  f : ℕ → ℝ
  p : P5
  top : p.h0 ≤ 100000000
  bound : p.Bounds f
  nonneg : ∀ i, 0 ≤ f i
  mass : ∀ j : ℕ, (∑ i ∈ range (5-j), f i) ≤ 1

def lawOK (E : Endpoint) (n : Bands) (s k : ℕ) :=
  pieces E k (100*k+s) (cond (Nat.beq k 0) n.p.h0 0) n.p (bpts E (100*k+s))

theorem law_leaf {E : Endpoint} {n : Bands} {s k : ℕ} (hmin : E.pmin = 200) (hmax : E.pmax = 400)
    (pass : lawOK E n s k = true) (hk : 100*k+s ≤ 300) {w d : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 200) (h2 : w + ((100*k+s : ℕ):ℝ) ≤ 300)
    (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains (100*k+s) w d l h j t ∧
      testLeaf E k (100*k+s) (cond (Nat.beq k 0) (n.p).h0 0) (n.p) l h j t = true := by
  unfold lawOK at pass
  have hp := pass
  obtain ⟨b,r,hb,hc⟩ := nonmixed_cuts_valid hmin hmax hk
  rw [hb] at hp
  have hle : w ≤ ((min 200 (300-(100*k+s)) : ℕ):ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub hk]
    push_cast at h2 ⊢
    exact le_min h1 (by linarith)
  exact pieces_at hp hc (by exact_mod_cast h0) hle hd ht

def shiftedZero (k : ℕ) (n : Bands) (_s : ℕ) := cond (Nat.beq k 0) (n.p).h0 0

theorem shiftedZero_le (k : ℕ) (n : Bands) {s : ℕ} :
    shiftedZero k n s ≤ 100000000 := by
  unfold shiftedZero
  cases Nat.beq k 0
  · exact Nat.zero_le _
  · exact n.top

theorem shiftedZero_bound (n : Bands) (s k : ℕ) :
    (if k = 0 then n.f 0 else 0) ≤ (shiftedZero k n s : ℝ)/10^8 := by
  cases k with
  | zero =>
    have h := (n.bound 0 (by decide)).2
    change n.f 0 ≤ ((n.p).h0:ℝ)/10^8
    change (100000000:ℝ)*n.f 0 ≤ ((n.p).h0:ℝ) at h
    linarith
  | succ k =>
    change (0:ℝ) ≤ ((0:ℕ):ℝ)/10^8
    norm_num

def meshBox (E : Endpoint) (n : Bands) (s k l h j t : ℕ) :=
  leafBox E k (100*k+s) (shiftedZero k n s) (n.p) l h j t

theorem mesh_sound {E : Endpoint} {n : Bands} {s k : ℕ}
    (hmin : E.pmin = 200) (hmax : E.pmax = 400)
    (pass : lawOK E n s k = true) {d q₂ q₃ : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4) :
    ∃ (l h j t : ℕ) (u : ℝ), Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t ∧
      (0 ≤ u ∧ u ≤ 1) ∧ affL u l h = 100*(q₂+q₃) ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        let B := meshBox E n s k l h j t
        (B.margin : ℝ) / 10^8 * (∑ i, z i)^2 ≤
          meshForm B u (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃) d q₂ q₃ z := by
  have hv : 100*k+s ≤ 300 := by
    have : ((100*k+s:ℕ):ℝ) ≤ 300 := by linarith
    exact_mod_cast this
  obtain ⟨l,h,j,t,cov,accepted⟩ := law_leaf (k:=k) (w:=100*(q₂+q₃)) (d:=100*d)
    hmin hmax pass hv (by linarith) (by linarith) (by linarith)
    (by linarith [hd.1]) (by linarith [hd.2])
  obtain ⟨δ,u,α,hδ,hu,hα,hwu,hD,hM,hP,hY,hZ⟩ :=
    coordinates (p:=n.p) (A:=shiftedZero k n s) (k:=k) hmin h₃ h₃₂ h₂ cov
  refine ⟨l,h,j,t,u,cov,hu,hwu,?_⟩
  intro z hz B
  have hle : j ≤ t := by exact_mod_cast cov.dlo.trans cov.dhi
  have hA := shiftedZero_le (s:=s) k n
  have ok : B.Valid :=
    IntBox.valid_inputs hA (cov.piece.1.trans cov.piece.2.1) cov.piece.2.1
      (hle.trans cov.upper) cov.upper
  have hp : IntBox.allPass B.array = true := IntBox.pass_of_trial accepted
  have lb := B.realForm_ge ok hp z hz hδ hu hα
  change (B.margin:ℝ) / 10^8 * (∑ i,z i)^2 ≤ B.realForm z δ u α at lb
  change affL δ B.reals.dl B.reals.dh / 100 = d at hD
  change (affL u B.reals.m0 B.reals.m1 - affL δ B.reals.dl B.reals.dh)/100 =
    meshMean k s d q₂ q₃ at hM
  change affL u B.reals.p0 B.reals.p1 / 100 = meshExit k s q₂ q₃ at hP
  change YL B.reals α u / 200 = q₂ at hY
  change ZL B.reals α u / 200 = q₃ at hZ
  simp only [IntBox.realForm,hP,hM,hD,hY,hZ] at lb
  exact lb

theorem mesh_price {E : Endpoint} {v : Knot} (hdr : Header E v)
    {k s l h j t : ℕ} {n : Bands} {q₂ q₃ d u : ℝ}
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
  exact box_price hdr k (100*k+s) (shiftedZero k n s) (n.p) l h j t cov.piece u hu

def tableForm (T : TB) (v : Knot) (n : Bands) (s k : ℕ) (d q₂ q₃ x : ℝ) (z : Fin 8 → ℝ) :=
  let P := meshExit k s q₂ q₃
  let M := meshMean k s d q₂ q₃
  let A := if k = 0 then n.f 0 else 0
  ∑ a, ∑ b, z a * z b * boxEntry P M d q₂ q₃ (priceAt v P + x) A
    (T.weighted (n.f) k a b)

theorem weighted_sound {E : Endpoint} {v : Knot} {n : Bands} {s k : ℕ}
    (hdr : Header E v) (pass : lawOK E n s k = true) {d q₂ q₃ : ℝ}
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
  have hA := shiftedZero_bound n s k
  refine (lower z hz).trans ?_
  exact sum_entry_anti hP hM hd ⟨h₂₀,h₂⟩ ⟨h₃,h₃₁⟩ hH hA
    (table_bound E (100*k+s) (shiftedZero k n s) l h j t (n.bound) hk) z hz

theorem price_increment {v : Knot} {T : TB} {n : Bands} {s k : ℕ} {d q₂ q₃ x : ℝ}
    (z : Fin 8 → ℝ) :
    tableForm T v n s k d q₂ q₃ 0 z = tableForm T v n s k d q₂ q₃ x z +
      meshMean k s d q₂ q₃ * x * (∑ i, z i)^2 := by
  have hp (P M A H : ℝ) (F : Bool → Bool → Bool → ℝ) :
      boxEntry P M d q₂ q₃ (H+0) A F =
        boxEntry P M d q₂ q₃ (H+x) A F + M*x := by
    unfold boxEntry
    ring
  unfold tableForm
  simp only [hp,mul_add,sum_add_distrib]
  congr 1
  simp only [← sum_mul, ← mul_sum, sq]
  ring

theorem margin_bound {E : Endpoint} {v : Knot} (hdr : Header E v)
    {k s l h j t : ℕ} {n : Bands} {M : ℝ} (hm : 0.79 ≤ M) :
    let B := meshBox E n s k l h j t
    (0.002 : ℝ) ≤ (B.margin : ℝ)/10^8 + M * (extra E (100*k+s) l / 10^8) := by
  change (0.002 : ℝ) ≤
    ((cond (Nat.blt (100*k+s+l) E.lowT) 0 E.e2:ℕ):ℝ)/10^8 + M * (extra E (100*k+s) l / 10^8)
  rw [extra, hdr.e₁,hdr.e₂]
  cases Nat.blt (100*k+s+l) E.lowT <;> norm_num
  linarith

theorem dense_margin {E : Endpoint} {v : Knot} {n : Bands} {s k : ℕ}
    (hdr : Header E v) (h₀ : E.tab0.low = 0) (pass : lawOK E n s k = true)
    {M d q₂ q₃ : ℝ} (hm : 0.8 ≤ M) (hclose : |meshMean k s d q₂ q₃ - M| ≤ 0.01)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4) :
    ∃ T ∈ E.tab0 :: E.tabs, (T.low:ℝ) / 100 ≤ M ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        (0.002:ℝ) * (∑ i, z i)^2 ≤ tableForm T v n s k d q₂ q₃ 0 z := by
  obtain ⟨l,h,j,t,cov,lower⟩ := weighted_sound (k:=k) hdr pass hd h₃ h₃₂ h₂ hmaxM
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

theorem tableForm_eq (T : TB) (v : Knot) (k : ℕ) (n : Bands) (s : ℕ)
    (d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) {py : Fin 6 → ℝ}
    (rep : LawRep k (n.f) py) :
    let P := meshExit k s q₂ q₃
    let m := meshMean k s d q₂ q₃
    tableForm T v n s k d q₂ q₃ 0 z =
      (P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P) * (∑ i,z i)^2 -
        P*m*bilinear z (tableMean T d q₂ q₃ py) := by
  intro P m
  let C := P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P
  have he (a b : Fin 8) :
      z a * z b * boxEntry P m d q₂ q₃ (priceAt v P + 0)
        (if k = 0 then n.f 0 else 0) (T.weighted (n.f) k a b) =
        z a * z b * C - P*m*(z a * z b * tableMean T d q₂ q₃ py a b) := by
    have heq : boxEntry P m d q₂ q₃ (priceAt v P + 0)
        (if k = 0 then n.f 0 else 0) (T.weighted (n.f) k a b) =
        C - P*m*tableMean T d q₂ q₃ py a b := by
      rw [tableMean_eq rep, ← rep.at_zero,add_zero]
      rfl
    rw [heq]
    ring
  change (∑ a, ∑ b, z a * z b * boxEntry P m d q₂ q₃ (priceAt v P + 0)
    (if k = 0 then n.f 0 else 0) (T.weighted (n.f) k a b)) = _
  simp only [he,sum_sub_distrib]
  unfold bilinear
  congr 1
  · change (∑ a, ∑ b, z a * z b * C) = C * (∑ i,z i)^2
    simp only [← sum_mul, ← mul_sum, sq]
    ring
  · simp only [mul_sum]

theorem physical_node {E : Endpoint} {v : Knot} {n : Bands} {s k : ℕ}
    (ok : ValidInput E v) (pass : lawOK E n s k = true)
    {M d q₂ q₃ : ℝ} (hm : 0.8 ≤ M) (hclose : |meshMean k s d q₂ q₃ - M| ≤ 0.01)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) :
    0.002 ≤ physicalTest v M (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃)
      d q₂ q₃ ((capped k n.f)) z := by
  obtain ⟨T,ht,hfl,hform⟩ := dense_margin ok.hdr ok.first pass hm hclose hd h₃ h₃₂ h₂ hmaxM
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


end Reservations.Exterior.CertKernel.Generic
