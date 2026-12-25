import Reservations.PathPendantRule

/-!
# The end deduction at a single string (draft lines 2617–2621, L3(b))

At a marked terminal `w` whose usable neighbour `i` is ordinary (the first ordinary vertex of a
string ending at `w`), the failure of the ordered test (path:def, Lean's `heavy`) at `i` towards
`w` and at `w` towards its other two usable neighbours, together with the mass at `w`, gives

    2ℓ_i + e_w > U - δ'_w,   U = 1 - f - 2f_H        (`string_end_mass`, draft line 2619).

Both `i` (ordinary) and `w` (marked) have excess at most `y ≤ a_H`, so their own surcharges
vanish (`surcharge_small`); the two other surcharges at `w` are at most `f_H - f` each
(`surcharge_le`), which is the draft's `D'_w ≤ 2(f_H - f)`. Since `δ'_w > 0` at a mark and
`D₀ ≤ U`, also `2ℓ_i + e_w ≥ U(1 - δ'_w/D₀)` (`string_end_scaled`).

At a mark that is not an isolate the height is `ū_w = R t'_w/1.25 ≤ ℓ(1 - δ'_w/D₀)`
(`height_le_scaled`), from `R D₀/(2θ) ≤ 1.25ℓ`. With `0.038ℓ ≤ 0.131U/4` and `0.065ℓ ≤ 0.056U`
(`Paths.Price.ends`) the end allowances pay the end deductions (`end_payment`):

    0.038 ū_w ≤ 0.131(2ℓ_i + e_w)/4,    0.065 ū_w ≤ 0.056(2ℓ_i + e_w).

The draft integrates the end deduction over the heights at which the end is counted, so the
allowance at an end is compared with `ω ū_w`, not with `ω ℓ`.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J : Finset (Piece n)} {i w V : Piece n}

/-- The surcharge vanishes at an excess at most `y`. -/
theorem surcharge_small (he : cutSum x V - 2 ≤ Incidence.paperPolicy.y) : surcharge x V = 0 := by
  unfold surcharge Incidence.Policy.threshold
  rw [ite_eq_left (he.trans Incidence.paperPolicy.small)]
  ring

/-- The surcharge is at most `f_H - f`. -/
theorem surcharge_le (V : Piece n) :
    surcharge x V ≤ Incidence.paperPolicy.fH - Incidence.paperPolicy.f := by
  unfold surcharge
  have h : Incidence.paperPolicy.threshold (cutSum x V - 2) ≤ Incidence.paperPolicy.fH := by
    unfold Incidence.Policy.threshold
    split_ifs
    · exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
    · exact Incidence.paperPolicy.ordered'
    · exact le_rfl
  linarith

/-- An ordinary vertex of a cyclic block has all its neighbours in the block. -/
theorem ordinary_neighbors (hj : J ∈ q.cyclic) (hu : i ∈ J) (h : i ∈ q.ordinary) :
    q.neighbors i ⊆ J := by
  have hn := (mem_filter.mp (mem_filter.mp h).1).2.2.1
  exact fun _ hv => q.blocks.absorb J (mem_filter.mp hj).1 _ hu hn _
    (q.neighbors_mem hv).1 (q.neighbors_mem hv).2

/-- The end mass inequality `2ℓ_i + e_w > U - δ'_w` (draft line 2619). -/
theorem string_end_mass (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : w ∈ q.marked J) (hi : i ∈ usable R.graph J w) (ho : i ∈ q.ordinary) :
    1 - (Column.f:ℝ) - 2*(Column.fH:ℝ) - q.delta w (usable R.graph J w) <
      2*q.loss i + (cutSum x w - 2) := by
  set L := usable R.graph J w with hL
  obtain ⟨hwJ,hother,hlw,h3,-⟩ := mem_filter.mp hw
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  have hb : Biconnected R.graph J := (mem_filter.mp hj).2
  have hew : cutSum x w - 2 ≤ Incidence.paperPolicy.y :=
    (mem_filter.mp (mem_sdiff.mp hother).1).2.2.2.2.1
  have hiJ : i ∈ J := (mem_usable.mp hi).1
  have hei : cutSum x i - 2 ≤ Incidence.paperPolicy.y :=
    (mem_filter.mp (mem_filter.mp ho).1).2.2.2.2.1
  have hli : q.loss i ≤ Incidence.paperPolicy.θ := (mem_filter.mp ho).2.1
  -- path:def at `i` towards `w`
  have h1 := (q.heavy hx hq hJf hb hiJ (q.ordinary_neighbors hj hiJ ho) hei hli
    (usable_symm hwJ hi)).1
  rw [surcharge_small hew] at h1
  have hsym : pairSum x i w = pairSum x w i := pairSum_comm x i w
  -- path:def at `w` towards its other two usable neighbours
  have h2 : ∀ V ∈ L.erase i,
      1 - Incidence.paperPolicy.f - q.loss w - surcharge x V < pairSum x w V :=
    fun V hV => (q.heavy hx hq hJf hb hwJ (q.only_neighbors hj hwJ hother) hew hlw
      (mem_erase.mp hV).2).1
  have hcard : (L.erase i).card = 2 := by
    rw [card_erase_of_mem hi]
    change (usable R.graph J w).card - 1 = 2
    rw [h3]
  have hne : (L.erase i).Nonempty := card_pos.mp (by rw [hcard]; norm_num)
  have hS := sum_lt_sum_of_nonempty hne h2
  rw [sum_sub_distrib,sum_const,hcard,nsmul_eq_mul] at hS
  -- the mass at `w`
  have hmass : ∑ V ∈ L, pairSum x w V ≤ cutSum x w - q.loss w := by
    have hle : ∑ V ∈ L, pairSum x w V ≤ ∑ V ∈ q.neighbors w, pairSum x w V :=
      sum_le_sum_of_subset_of_nonneg (q.usable_neighbors hJf w)
        (fun V _ _ => pairSum_nonneg hx.1 _ _)
    have hl : q.loss w = cutSum x w - ∑ V ∈ q.neighbors w, pairSum x w V := rfl
    linarith
  rw [← add_sum_erase L (fun V => pairSum x w V) hi] at hmass
  -- the other two surcharges are at most `f_H - f` each
  have hA : ∑ V ∈ L.erase i, surcharge x V ≤
      2*(Incidence.paperPolicy.fH - Incidence.paperPolicy.f) := by
    have h := sum_le_sum (s := L.erase i) (fun V _ => surcharge_le (x := x) V)
    rw [sum_const,hcard,nsmul_eq_mul] at h
    exact_mod_cast h
  -- the definition of `δ'_w`
  have hδ : q.delta w L = cutSum x w - 2 + 2*q.loss w +
      (surcharge x i + ∑ V ∈ L.erase i, surcharge x V) - (1-3*Incidence.paperPolicy.f) := by
    unfold delta
    rw [add_sum_erase L (fun V => surcharge x V) hi]
  rw [surcharge_small hei] at hδ
  have hf : Incidence.paperPolicy.f = (Column.f:ℝ) := rfl
  have hfH : Incidence.paperPolicy.fH = (Column.fH:ℝ) := rfl
  rw [hf] at h1 hS hδ
  rw [hf,hfH] at hA
  push_cast at hS
  linarith

theorem D₀_le_U : D₀ ≤ 1 - (Column.f:ℝ) - 2*(Column.fH:ℝ) := by
  norm_num [D₀,Incidence.paperPolicy,Column.f,Column.theta,Column.fH]

/-- `2ℓ_i + e_w ≥ U(1 - δ'_w/D₀)`, from `δ'_w > 0` at a mark and `D₀ ≤ U`. -/
theorem string_end_scaled (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : w ∈ q.marked J) (hi : i ∈ usable R.graph J w) (ho : i ∈ q.ordinary) :
    (1 - (Column.f:ℝ) - 2*(Column.fH:ℝ))*(1 - q.delta w (usable R.graph J w)/D₀) ≤
      2*q.loss i + (cutSum x w - 2) := by
  have h := q.string_end_mass hx hq hj hw hi ho
  have hδ := q.mark_delta hx hq hj hw
  have hD := delta_range.1
  have hDU := D₀_le_U
  set δ := q.delta w (usable R.graph J w)
  set U := 1 - (Column.f:ℝ) - 2*(Column.fH:ℝ)
  have key : U*(1 - δ/D₀) ≤ U - δ := by
    have : U*(1 - δ/D₀) = U - δ*(U/D₀) := by field_simp
    rw [this]
    have h1 : 1 ≤ U/D₀ := (one_le_div hD).mpr hDU
    nlinarith
  linarith

/-- At a mark that is not an isolate, `ū_w ≤ ℓ(1 - δ'_w/D₀)` (draft line 2621). -/
theorem height_le_scaled (hw : w ∈ q.marked J) (hni : ¬ q.isolate J w) :
    q.height J w ≤ (Column.ell:ℝ)*(1 - q.delta w (usable R.graph J w)/D₀) := by
  have hm := q.mark_eq w (usable R.graph J w)
  have hb := q.mark_budget w (usable R.graph J w)
  have hpos := (mem_filter.mp hw).2.2.2.2
  have hD := delta_range.1
  have hθ := theta_pos
  have hθ' : Incidence.paperPolicy.θ = (Column.theta:ℝ) := rfl
  rw [hθ'] at hm hθ
  have hlp : (Paths.Price.lp:ℝ) = 1.25*(Column.ell:ℝ) := by
    unfold Paths.Price.lp
    push_cast
    ring
  rw [hlp] at hb
  set M := q.mark w (usable R.graph J w)
  set δ := q.delta w (usable R.graph J w)
  have hR : (0:ℝ) < Column.R := by exact_mod_cast (show (0:ℚ) < Column.R by decide +kernel)
  have hh : q.height J w = (Column.R:ℝ)*M/1.25 := by
    unfold height
    rw [ite_eq_left hw,ite_eq_right (fun h => hni h.2)]
    ring
  rw [hh]
  -- `R D₀/(2θ) ≤ 1.25 ℓ`
  have hRD : (Column.R:ℝ)*D₀ ≤ 2.5*(Column.theta:ℝ)*(Column.ell:ℝ) := by
    have e1 : (Column.R:ℝ)*M + (Column.R:ℝ)/(2*(Column.theta:ℝ))*δ =
        (Column.R:ℝ)*D₀/(2*(Column.theta:ℝ)) := by
      field_simp
      linarith
    rw [e1,div_le_iff₀ (by positivity)] at hb
    linarith
  have hgoal : (1 - δ/D₀) = 2*(Column.theta:ℝ)*M/D₀ := by
    field_simp
    linarith
  rw [hgoal,div_le_iff₀ (by norm_num : (0:ℝ) < 1.25)]
  rw [show (Column.ell:ℝ)*(2*(Column.theta:ℝ)*M/D₀)*1.25 =
    2.5*(Column.theta:ℝ)*(Column.ell:ℝ)*M/D₀ by ring]
  rw [le_div_iff₀ hD]
  nlinarith

/-- The end allowances pay the end deductions (draft line 2621):
`0.038 ū_w ≤ 0.131(2ℓ_i + e_w)/4` and `0.065 ū_w ≤ 0.056(2ℓ_i + e_w)`. -/
theorem end_payment (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : w ∈ q.marked J) (hni : ¬ q.isolate J w)
    (hi : i ∈ usable R.graph J w) (ho : i ∈ q.ordinary) :
    0.038*q.height J w ≤ 0.131*(2*q.loss i + (cutSum x w - 2))/4 ∧
      0.065*q.height J w ≤ 0.056*(2*q.loss i + (cutSum x w - 2)) := by
  have h1 := q.string_end_scaled hx hq hj hw hi ho
  have h2 := q.height_le_scaled hw hni
  have hm := q.mark_eq w (usable R.graph J w)
  have hpos := (mem_filter.mp hw).2.2.2.2
  have hD := delta_range.1
  have hθ := theta_pos
  set δ := q.delta w (usable R.graph J w)
  have hs : 0 ≤ 1 - δ/D₀ := by
    have : δ/D₀ ≤ 1 := by
      rw [div_le_one hD]
      have : 0 < 2*Incidence.paperPolicy.θ*q.mark w (usable R.graph J w) :=
        mul_pos (by linarith) hpos
      linarith
    linarith
  obtain ⟨-,-,-,-,-,-,e1,-,e2,-⟩ := Paths.Price.ends
  have e1R := (Rat.cast_le (K := ℝ)).mpr e1
  have e2R := (Rat.cast_le (K := ℝ)).mpr e2
  have hU : ((Paths.Price.U:ℚ):ℝ) = 1 - (Column.f:ℝ) - 2*(Column.fH:ℝ) := by
    unfold Paths.Price.U
    push_cast
    ring
  push_cast at e1R e2R
  rw [hU] at e1R e2R
  constructor
  · nlinarith
  · nlinarith

/-- Two strings at a marked end (draft line 2621): with distinct ordinary usable neighbours `i₁`,
`i₂`, the path condition at both and the third mass at `w` give
`ℓ_{i₁} + ℓ_{i₂} + e_w > 1 - 2f - f_H`. -/
theorem two_string_end_mass (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    {i₁ i₂ : Piece n} (hw : w ∈ q.marked J) (h1 : i₁ ∈ usable R.graph J w)
    (h2 : i₂ ∈ usable R.graph J w) (hne : i₁ ≠ i₂)
    (ho1 : i₁ ∈ q.ordinary) (ho2 : i₂ ∈ q.ordinary) :
    1 - 2*(Column.f:ℝ) - (Column.fH:ℝ) < q.loss i₁ + q.loss i₂ + (cutSum x w - 2) := by
  set L := usable R.graph J w with hL
  obtain ⟨hwJ,hother,hlw,h3,-⟩ := mem_filter.mp hw
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  have hb : Biconnected R.graph J := (mem_filter.mp hj).2
  have hew : cutSum x w - 2 ≤ Incidence.paperPolicy.y :=
    (mem_filter.mp (mem_sdiff.mp hother).1).2.2.2.2.1
  -- path:def at `i₁` and at `i₂` towards `w`
  have path : ∀ i ∈ L, i ∈ q.ordinary →
      1 - Incidence.paperPolicy.f - q.loss i < pairSum x w i := by
    intro i hi ho
    have hiJ : i ∈ J := (mem_usable.mp hi).1
    have hei : cutSum x i - 2 ≤ Incidence.paperPolicy.y :=
      (mem_filter.mp (mem_filter.mp ho).1).2.2.2.2.1
    have hli : q.loss i ≤ Incidence.paperPolicy.θ := (mem_filter.mp ho).2.1
    have h := (q.heavy hx hq hJf hb hiJ (q.ordinary_neighbors hj hiJ ho) hei hli
      (usable_symm hwJ hi)).1
    rw [surcharge_small hew] at h
    have hsym : pairSum x i w = pairSum x w i := pairSum_comm x i w
    linarith
  have p1 := path i₁ h1 ho1
  have p2 := path i₂ h2 ho2
  have h2' : i₂ ∈ L.erase i₁ := mem_erase.mpr ⟨hne.symm,h2⟩
  have hcard : ((L.erase i₁).erase i₂).card = 1 := by
    rw [card_erase_of_mem h2',card_erase_of_mem h1]
    change (usable R.graph J w).card - 1 - 1 = 1
    rw [h3]
  -- path:def at `w` towards its third usable neighbour
  have hthird : ∀ V ∈ (L.erase i₁).erase i₂,
      1 - Incidence.paperPolicy.f - q.loss w - surcharge x V < pairSum x w V :=
    fun V hV => (q.heavy hx hq hJf hb hwJ (q.only_neighbors hj hwJ hother) hew hlw
      (mem_erase.mp (mem_erase.mp hV).2).2).1
  have hS := sum_lt_sum_of_nonempty (card_pos.mp (by rw [hcard]; norm_num)) hthird
  rw [sum_sub_distrib,sum_const,hcard,one_smul] at hS
  have hA : ∑ V ∈ (L.erase i₁).erase i₂, surcharge x V ≤
      Incidence.paperPolicy.fH - Incidence.paperPolicy.f := by
    have h := sum_le_sum (s := (L.erase i₁).erase i₂) (fun V _ => surcharge_le (x := x) V)
    rw [sum_const,hcard,one_smul] at h
    exact h
  -- the mass at `w`
  have hmass : ∑ V ∈ L, pairSum x w V ≤ cutSum x w - q.loss w := by
    have hle : ∑ V ∈ L, pairSum x w V ≤ ∑ V ∈ q.neighbors w, pairSum x w V :=
      sum_le_sum_of_subset_of_nonneg (q.usable_neighbors hJf w)
        (fun V _ _ => pairSum_nonneg hx.1 _ _)
    have hl : q.loss w = cutSum x w - ∑ V ∈ q.neighbors w, pairSum x w V := rfl
    linarith
  rw [← add_sum_erase L (fun V => pairSum x w V) h1,
    ← add_sum_erase (L.erase i₁) (fun V => pairSum x w V) h2'] at hmass
  have hf : Incidence.paperPolicy.f = (Column.f:ℝ) := rfl
  have hfH : Incidence.paperPolicy.fH = (Column.fH:ℝ) := rfl
  rw [hf] at p1 p2 hS
  rw [hf,hfH] at hA
  linarith

/-- The two-string end allowance (draft line 2621): `0.131/2` times
`ℓ_{i₁} + ℓ_{i₂} + (e_w - 0.20)₊` pays `0.038 ū_w`. -/
theorem two_string_payment (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    {i₁ i₂ : Piece n} (hw : w ∈ q.marked J) (h1 : i₁ ∈ usable R.graph J w)
    (h2 : i₂ ∈ usable R.graph J w) (hne : i₁ ≠ i₂)
    (ho1 : i₁ ∈ q.ordinary) (ho2 : i₂ ∈ q.ordinary) :
    0.038*q.height J w ≤
      0.131*(q.loss i₁ + q.loss i₂ + max (cutSum x w - 2 - 0.20) 0)/2 := by
  have hm := q.two_string_end_mass hx hq hj hw h1 h2 hne ho1 ho2
  have hh := (q.height_range hx hq hj w).2
  obtain ⟨-,-,-,-,-,-,-,-,-,e3,-⟩ := Paths.Price.ends
  have e3R := (Rat.cast_le (K := ℝ)).mpr e3
  push_cast at e3R
  have hmax : cutSum x w - 2 - 0.20 ≤ max (cutSum x w - 2 - 0.20) 0 := le_max_left _ _
  linarith

end Reservations.Bands.Region.Schedule
