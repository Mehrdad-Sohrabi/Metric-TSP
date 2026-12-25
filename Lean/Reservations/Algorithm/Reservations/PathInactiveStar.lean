import Reservations.PathMarkComponents

/-!
# Section 6.5, the cap of the actual star at a mark

At each mark the three usable adjacencies individually have capped
mass at least 0.428. For their sum the incidence estimate retains
the height term and up to 0.03 from the terminal increments.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U V : Piece n}

theorem surcharge_upper (V : Piece n) : surcharge x V ≤ (Column.fH:ℝ)-Column.f := by
  rw [surcharge]
  refine sub_le_sub_right ?_ _
  unfold Incidence.Policy.threshold
  split
  · exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
  split
  · exact Incidence.paperPolicy.ordered'
  exact le_rfl

theorem marked_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    0.428 ≤ min 1 (pairSum x U V) := by
  refine le_min (by norm_num) ?_
  have hb : (0.428:ℝ) ≤ 1-(Column.f:ℝ)-Column.theta-((Column.fH:ℝ)-Column.f)/2 :=
    by norm_num [Column.f,Column.theta,Column.fH]
  have ht := mul_nonneg (show 0 ≤ (Column.theta:ℝ) from Paths.Direct.theta_pos.le)
    (mem_filter.mp hu).2.2.2.2.le
  have he := R.child_excess hx (q.final_sub
    (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hu).1))
  linarith only [hb,ht,he,surcharge_upper (x:=x) V,q.marked_mass hx hq hj hu hv]

theorem direct_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    {H e} (he : e ∈ q.directEdges H J) : 0.428 ≤ q.cap e := by
  obtain ⟨_,_,U,hu,V,hv,_,he⟩ := mem_filter.mp he
  rw [cap,q.oriented_mass he]
  exact q.marked_cap hx hq hj hu hv

def cappedStar (J : Finset (Piece n)) (U) :=
  ∑ V ∈ usable R.graph J U, min 1 (pairSum x U V)

def incrementAt (J : Finset (Piece n)) (U) :=
  ∑ V ∈ usable R.graph J U, surcharge x V

theorem cap_star_large (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) (hz : 1 ≤ pairSum x U V) :
    1.856 ≤ cappedStar (R:=R) J U := by
  let L := usable R.graph J U
  have ha : (L.erase V).card = 2 := by
    rw [card_erase_of_mem hv,(mem_filter.mp hu).2.2.2.1]
  have h := sum_le_sum (s := L.erase V) fun W hw =>
    q.marked_cap hx hq hj hu (mem_erase.mp hw).2
  rw [sum_const,ha,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [cappedStar,← add_sum_erase _ _ hv,min_eq_left hz]
  unfold L at h
  linarith only [h]

theorem mark_ceiling (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) :
    (Column.R:ℝ)*q.mark U (usable R.graph J U) ≤ Paths.Price.lp := by
  have h := mul_nonneg (div_nonneg r_pos.le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Paths.Direct.theta_pos.le))
    (q.mark_delta hx hq hj hu).le
  linarith only [h,q.mark_budget U (usable R.graph J U)]

theorem star_estimate (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) {r : ℝ} (hr : r ≤ 0.03)
    (hi : 2*r ≤ incrementAt (R:=R) J U) :
    2-(Column.theta:ℝ)+(Column.theta:ℝ)*q.mark U (usable R.graph J U) -
      q.delta U (usable R.graph J U) + r ≤ cappedStar (R:=R) J U := by
  by_cases hh : ∃ V ∈ usable R.graph J U, 1 ≤ pairSum x U V
  · obtain ⟨V,hv,hz⟩ := hh
    have h := q.mark_ceiling hx hq hj hu
    have h₁ : (Column.theta:ℝ)*q.mark U (usable R.graph J U) ≤
        (Column.theta:ℝ)*Paths.Price.lp/Column.R := by
      rw [le_div_iff₀ r_pos]
      linarith only [mul_le_mul_of_nonneg_left h Paths.Direct.theta_pos.le]
    have h₂ : (2:ℝ)-Column.theta+(Column.theta:ℝ)*Paths.Price.lp/Column.R+0.03 ≤ 1.856 := by
      norm_num [Column.theta,Paths.Price.lp,Column.R,Column.B,Column.f,Column.zeta,Column.v,
        Column.ell,Column.rho,Column.mu]
    linarith only [q.cap_star_large hx hq hj hu hv hz,h₁,h₂,hr,(q.mark_delta hx hq hj hu).le]
  push Not at hh
  have eq : cappedStar (R:=R) J U = ∑ V ∈ usable R.graph J U, pairSum x U V :=
    sum_congr rfl fun V hv => min_eq_right (hh V hv).le
  rw [eq]
  obtain ⟨hu',h,hl,hd,_⟩ := mem_filter.mp hu
  have he := (mem_filter.mp (mem_sdiff.mp h).1).2.2.2.2.1
  have hs := q.blocks.sub _ (mem_filter.mp hj).1
  have h₁ := (q.other_mass hx hq hs (mem_filter.mp hj).2 hu'
    (q.only_neighbors hj hu' h) he hl Subset.rfl hd).1
  rw [sum_sdiff_eq_sub (q.usable_neighbors hs U)] at h₁
  have h₂ : (∑ V ∈ q.neighbors U, pairSum x U V) = cutSum x U - q.loss U := by
    unfold loss neighbors
    ring
  have h₃ : 2*(Column.theta:ℝ)*q.mark U (usable R.graph J U) =
      2*(Column.theta:ℝ)-(2*q.loss U+(cutSum x U-2)+incrementAt (R:=R) J U) := by
    unfold mark
    change 2*(Column.theta:ℝ)*(1-_/ (2*(Column.theta:ℝ))) = _
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (mul_pos (by norm_num) Paths.Direct.theta_pos).ne']
    rfl
  linarith only [h₁,h₂,h₃,hi,R.child_excess hx (q.final_sub (hs hu'))]

end Reservations.Bands.Region.Schedule
