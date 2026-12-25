import Reservations.SiteHighJoint

/-! # Funding the common credit K of (pair:highmargin)

At a primary site the actual path improvement pays J after the ωb
shortfall. At a secondary site the incidence resources cover J directly.
The second branch forces full secondary credit, retaining both the
component fees and the extra R-δ on each further component.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem primary_covers_b (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hp : s.increase R = 0) :
    (Sites.ω:ℝ)*(s.trial x).b ≤ q.incidencePay hx s := by
  obtain ⟨hR,hd,_,_,_,_,_,hBp⟩ := paper_secondary_rates
  have hw : (Sites.ω:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change (Sites.ω:ℝ) ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    exact_mod_cast (by decide +kernel : Sites.ω ≤ 2*Column.share-Column.rho/Column.v)
  have h1 := mul_le_mul_of_nonneg_right hw ((q.selected s hs).site_terms hx).2.1
  have hm := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  refine le_trans ?_ (q.primary_pay hx hs hp)
  refine le_add_of_le_of_nonneg (h1.trans (le_add_of_nonneg_left hm)) ?_
  split
  · have hd0 : 0 ≤ paperRates.d := by linarith only [hR,hd]
    have hf := q.primary_deficit hx hs hp
    have ha := (q.bounded hx hs).1
    refine add_nonneg (mul_nonneg hd0 (q.mateDifference_nn hs)) (mul_nonneg ?_ ?_)
    · linarith only [paperRates.gap,paperRates.mg_nn]
    · linarith only [hf,ha]
  · exact hBp

theorem secondary_covers_J (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hp : s.increase R ≠ 0) :
    0.073*(s.increase R:ℝ) + (Column.B:ℝ)/Column.v ≤ q.incidencePay hx s := by
  have hw : (Column.B:ℝ)/Column.v ≤ paperRates.R -
      (2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ-0.073 := by
    have h := Grid.sc_le (by decide +kernel : Column.B/Column.v ≤
      Column.R-(2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta-73/1000)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have hw' : (Column.B:ℝ)/Column.v ≤ 0.5 := by
    have h := Grid.sc_le (by decide +kernel : Column.B/Column.v ≤ 1/2)
    push_cast at h
    linarith only [h]
  have hm := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  have hr : 0 ≤ paperRates.R := by linarith only [paper_secondary_rates.1]
  refine le_trans ?_ (q.secondary_pay hx hs hp)
  split
  · linarith only [hm,hw,mul_nonneg hr (q.mateDifference_nn hs)]
  · linarith only [hm,hw']

theorem strong_budget (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hh : q.sideCredit s = 1) :
    (Sites.Bplus:ℝ) + ((s.increase R:ℝ)-1)*paperRates.R +
      paperRates.d*(q.deficit s - q.allocated s) + paperRates.b₁*high R s +
      (2*paperRates.d+paperRates.ω)*(paperRates.θ-(s.trial x).b) ≤ q.incidencePay hx s := by
  have hp : s.increase R ≠ 0 := fun he =>
    zero_ne_one ((q.sideCredit_primary hx hs he).symm.trans hh)
  have hb : (Sites.Bplus:ℝ) = 2*paperRates.R-(2*paperRates.d+paperRates.ω)*paperRates.θ := by
    change ((2*Column.R-(2*Column.d+Column.rho/Column.v)*Column.theta:ℚ):ℝ) =
      2*(Column.R:ℝ)-(2*(Column.d:ℝ)+((Column.rho/Column.v:ℚ):ℝ))*Column.theta
    push_cast
    rfl
  have ha := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
    linarith only [paperRates.gap,paperRates.mg_nn]) (q.bounded hx hs).1
  rw [incidencePay,Site.Y,account,dite_eq_left hs,hb]
  dsimp only
  simp only [ite_eq_right hp,hh]
  linarith only [ha]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highJ (i : Fin L.m) := (Sites.ω:ℝ) * min (Column.h:ℝ)
  (min (theta:ℝ) (min ((L.trial i).z-(fH:ℝ)) (1-(L.trial i).z)))

theorem high_J_bound (i : Fin L.m) :
    highJ L i ≤ Paths.Global.improvement L i + (Sites.ω:ℝ)*(L.trial i).b ∧
    highJ L i ≤ (B:ℝ)/v := by
  have hn : (0:ℝ) ≤ Sites.ω := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.ω)
  have hh : (0:ℝ) < Column.h := by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.h)
  have hf : (Column.h:ℝ) = 1-(fH:ℝ)-(theta:ℝ) := by exact_mod_cast (by decide +kernel :
    Column.h = 1-fH-theta)
  have hw : (Sites.ω:ℝ)*(Column.h:ℝ) = (B:ℝ)/v := by
    exact_mod_cast (by decide +kernel : Sites.ω*Column.h = B/v)
  have min_scale (a : ℝ) : min 1 (a/(Column.h:ℝ)) * (Column.h:ℝ) = min (Column.h:ℝ) a := by
    rcases le_total (Column.h:ℝ) a with ht|ht
    · rw [min_eq_left ht,min_eq_left ((one_le_div hh).mpr ht),one_mul]
    rw [min_eq_right ht,min_eq_right ((div_le_one hh).mpr ht),div_mul_cancel₀ _ hh.ne']
  obtain ⟨hx0,hb,_,_⟩ := L.valid i
  let z := (L.trial i).z
  let m := min (Column.h:ℝ) (min (theta:ℝ) (min (z-(fH:ℝ)) (1-z)))
  have h1 : m ≤ (Column.h:ℝ) := min_le_left _ _
  have h2 : m ≤ (theta:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : m ≤ z-(fH:ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : m ≤ 1-z := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hz : z = 1-(L.trial i).x-(L.trial i).b := rfl
  have hpair : m + max 0 (1-z-(theta:ℝ)) - (L.trial i).b ≤ min (Column.h:ℝ) (L.trial i).x := by
    rcases le_total (1-z-(theta:ℝ)) 0 with h|h
    · rw [max_eq_left h]
      exact le_min (by linarith only [h1,hb]) (by linarith only [h4,hz])
    rw [max_eq_right h]
    exact le_min (by linarith only [h3,hf,hb]) (by linarith only [h2,hz])
  refine ⟨?_,(mul_le_mul_of_nonneg_left h1 hn).trans_eq hw⟩
  have ha : m ≤ (Paths.Global.tracked L i - Paths.Global.floorShare L i)*Column.h +
      (L.trial i).b := by
    rw [Paths.Global.tracked,Paths.Global.floorShare,sub_mul,min_scale,min_scale]
    have hle := min_le_right (Column.h:ℝ) (max 0 (1-z-(theta:ℝ)))
    change m ≤ min (Column.h:ℝ) (L.trial i).x -
      min (Column.h:ℝ) (max 0 (1-z-(theta:ℝ))) + (L.trial i).b
    linarith only [hpair,hle]
  rw [Paths.Global.improvement,← hw]
  change (Sites.ω:ℝ)*m ≤ _
  linarith only [mul_le_mul_of_nonneg_left ha hn]

end Reservations.Assembly
