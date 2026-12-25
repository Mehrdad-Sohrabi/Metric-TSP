import Reservations.CrossingLaw

/-!
# High exterior mass, including an empty interval

At mass above 0.934 the alternate lottery never needs capping. On the
event of a sole original crossing, its normalized premium therefore
dominates the actual comparison on the common part of the two laws.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {s : ℝ} (d : Candidate c x)

def labelPremium (c : Vec (n+1)) (s : ℝ) (e : Edge n) :=
  crossingPremium s (c (liftLabel n e))

theorem approved_mass (hx : x ∈ subtourLP (n+1))
    (hb : 0.934 < d.b) (hu : excess x d.U ≤ (Column.y:ℝ)) :
    Λ*intervalMass x (d.P.image Fin.castSucc) (d.U.image Fin.castSucc) (intervalLabels c d.s ρ) ≤ 1 := by
  let P := d.P.image Fin.castSucc
  let U := d.U.image Fin.castSucc
  let B := intervalLabels c d.s ρ
  have he : intervalMass x P U B + missingX d.P d.U x c d.s = cutSum x U-d.b :=
    Lottery.mass_identity _ (image_subset_image d.sub)
  have h0 : 0 ≤ missingX d.P d.U x c d.s := Lottery.missing_nn B hx
  have h1 : cutSum x U-2 ≤ 0.283 :=
    hu.trans (by norm_num [Column.y])
  have h2 : intervalMass x P U B ≤ 1.35 := by linarith only [h0,he,h1,hb]
  exact le_trans (mul_le_mul_of_nonneg_left h2 lam_nn)
    (by linarith only [parameter_bounds.2.1])

theorem alternate_exact {n : ℕ} {x : Vec n} {Q U : Shore n} {B : Finset (Edge n)}
    (hx : x ∈ subtourLP n) (hm : Λ*intervalMass x Q U B ≤ 1) {e : Edge n}
    (he : e ∈ inner Q U) :
    alternateWeight x Λ Q U B e = if e ∈ B then Λ*x e else 0 := by
  dsimp only [alternateWeight]
  rw [min_eq_right hm]
  split
  · rename_i hb
    by_cases hz : intervalMass x Q U B = 0
    · have h : (if e ∈ B then x e else 0) ≤ intervalMass x Q U B :=
        single_le_sum (f := fun f => if f ∈ B then x f else 0)
          (fun i _ => ite_nonneg (hx.1 i) le_rfl) he
      rw [ite_eq_left hb,hz] at h
      rw [le_antisymm h (hx.1 e),mul_zero,zero_div,mul_zero]
    · rw [mul_right_comm, mul_div_cancel_right₀ _ hz]
  · rfl

theorem approved_bonus (hx : x ∈ subtourLP (n+1)) (hs : 0 < d.s)
    (ν : TreeDist n (internal x)) (hb : 0.934 < d.b) (hu : excess x d.U ≤ (Column.y:ℝ))
    (v : ℝ) :
    (physicalDraw c hx hs (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)).bonus v =
    ∑ e ∈ approved d.P d.U c d.s, (Λ*edgeMean ν e)*max 0 (v-labelPremium c d.s e) := by
  let P := d.P.image Fin.castSucc
  let U := d.U.image Fin.castSucc
  let B := intervalLabels c d.s ρ
  let f := fun e => alternateWeight x Λ P U B e * max 0 (v-crossingPremium d.s (c e))
  change (∑ i : ↥(inner P U), f i.val) = _
  rw [sum_coe_sort _ f]
  change (∑ e ∈ inner (d.P.image Fin.castSucc) (d.U.image Fin.castSucc), f e) = _
  rw [inner_map,sum_map,approved,sum_filter]
  refine sum_congr rfl fun e he => ?_
  have he' : liftLabel n e ∈ inner P U := by
    unfold P U
    rw [inner_map]
    exact mem_map.mpr ⟨e,he,rfl⟩
  unfold f
  rw [alternate_exact hx (approved_mass d hx hb hu) he',fee_original d.P d.U ν e he,ite_mul,zero_mul]
  rfl

theorem premium_at_unique {T : Sample n} {e : Edge n}
    (he : e ∈ approved d.P d.U c d.s)
    (ht : e ∈ T.val) (hI : times (inner d.P d.U) T = 1) :
    selectedPremium c d.s (sampledCross d.P d.U T) = labelPremium c d.s e := by
  have eq : sampledCross d.P d.U T = {liftLabel n e} := by
    have h1 : (sampledCross d.P d.U T).card = 1 := (cross_count _ _ _).trans hI
    obtain ⟨f,hf⟩ := card_eq_one.mp h1
    have hf' : liftLabel n e ∈ sampledCross d.P d.U T := by
      rw [cross_map]
      exact mem_map.mpr ⟨e,mem_inter.mpr ⟨(mem_filter.mp he).1,ht⟩,rfl⟩
    rw [hf,mem_singleton] at hf'
    rw [hf,hf']
  have h1 := (mem_filter.mp (mem_filter.mp he).2).2.2
  rw [selectedPremium,eq,card_singleton,ite_eq_left rfl,increaseCap,sum_singleton,
    min_eq_left (by linarith only [h1])]
  rfl

theorem earned_nonnegative {E : Type} [Fintype E] (g : Score.Draw E ρ)
    {w a H J : ℝ} {I k : ℕ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hH : 0 ≤ H) (hJ : 0 ≤ J) :
    0 ≤ score7 g w a H J I k := by
  have hb : 0 ≤ g.B w a I k := by
    unfold Score.Draw.B
    split
    · positivity
    · exact g.bonus_nn _
  have hg : g.B w a I k ≤ g.A w a I k := by
    by_cases hI : I = 1
    · rw [Score.Draw.B,Score.Draw.A,ite_eq_left hI,ite_eq_left hI]
      exact le_add_of_nonneg_right (g.bonus_nn _)
    exact le_trans (by linarith only [hb] : g.B w a I k ≤ 2*g.B w a I k)
      (g.twoB hI k grid_nn ha)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hg) hH) (mul_nonneg hb hJ)

def achieved (hx : x ∈ subtourLP (n+1)) (hs : 0 < d.s) (H J : ℝ) (T : Sample n) :=
  score7 (physicalDraw c hx hs (d.P.image Fin.castSucc) (d.U.image Fin.castSucc))
    (1-d.b) (selectedPremium c d.s (sampledCross d.P d.U T)) H J
    (times (inner d.P d.U) T) (deficit T.val (d.P \ d.U))

theorem sigma_pos (hs : 0 < d.s) (T : Sample n) :
    0 ≤ selectedPremium c d.s (sampledCross d.P d.U T) ∧
      (times (inner d.P d.U) T = 1 → selectedPremium c d.s (sampledCross d.P d.U T) ≤ ρ) := by
  have h := premium_bounds hs (sampledCross d.P d.U T)
    (c := c) (fun e he => d.floor e (mem_inter.mp he).1)
  exact ⟨h.1,fun h1 => h.2.1 ((cross_count _ _ _).trans h1)⟩

theorem exact_high (hx : x ∈ subtourLP (n+1)) (hs : 0 < d.s)
    (ν : TreeDist n (internal x)) (hb : 0.934 < d.b) (hu : excess x d.U ≤ (Column.y:ℝ))
    {H J : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (T : Sample n) :
    let S := approved d.P d.U c d.s
    let t := labelPremium c d.s
    let w := 1-d.b
    w*unique (inner d.P d.U) T*J + highGain d ν S t w Λ T*H ≤ achieved d hx hs H J T := by
  intro S t w
  let K := inner d.P d.U
  let a := selectedPremium c d.s (sampledCross d.P d.U T)
  let g := physicalDraw c hx hs (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)
  have hw : 0 ≤ w := sub_nonneg.mpr d.exterior
  have ha : 0 ≤ a := (sigma_pos d hs T).1
  by_cases hI : times K T = 1
  · have h1 : unique K T = 1 := ite_eq_left hI
    have h2 : highGain d ν S t w Λ T ≤ g.bonus (w+a) := by
      have h3 : ∑ e ∈ S, present e T ≤ 1 := by
        have sub : S ⊆ K := filter_subset _ _
        have h := sum_le_sum_of_subset_of_nonneg sub (f := fun e => present e T)
          (fun e _ _ => by unfold present; split <;> simp)
        rw [← times_sum K T,hI,Nat.cast_one] at h
        exact h
      refine le_trans ?_ (mul_le_of_le_one_left (g.bonus_nn (w+a)) h3)
      rw [highGain,sum_mul]
      refine sum_le_sum fun e he => ?_
      by_cases ht : e ∈ T.val
      · have h4 : a = t e := premium_at_unique d he ht hI
        change unique K T * present e T * _ ≤ present e T * _
        rw [h1,one_mul,h4,approved_bonus d hx hs ν hb hu]
      · simp [present,ht]
    change w*unique K T*J+_ ≤ score7 g w a H J (times K T) _
    rw [h1,score7,earned,Score.Draw.A,Score.Draw.B,ite_eq_left hI,ite_eq_left hI]
    linarith only [mul_le_mul_of_nonneg_right h2 hH,mul_nonneg (mul_nonneg hw ha) hJ]
  · have h1 : unique K T = 0 := ite_eq_right hI
    have h2 : highGain d ν S t w Λ T = 0 := by
      unfold highGain
      have hr : unique (inner d.P d.U) T = 0 := h1
      simp [hr]
    rw [h1,h2,mul_zero,zero_mul,zero_mul,zero_add]
    exact earned_nonnegative _ hw ha hH hJ

end Reservations.Exterior.Controls.Region
