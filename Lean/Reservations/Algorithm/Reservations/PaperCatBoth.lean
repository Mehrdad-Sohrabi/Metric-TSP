import Reservations.PaperCatAll
import Reservations.PaperCases

/-!
# Completing the low-order counts for both designations in §13

The slot inequality uses the same pointwise bound as `PaperCat0`.
Passing the designation through the averaging argument permits the
manuscript's asymmetric opposite tests.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem cat0_rulePE (ds : Bool) (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba) (hP : D.PSideP T q.k q.c mo qo bu ba)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t) :
    15/128 + D.pickedR (D.paperRule T) q.i q.b / 4 +
      D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b)) /
        (8 * samples J) ≤ D.gainRb (D.paperRule T) j ds := by
  obtain ⟨hwit,hexcl,V,hV,hVf,hB⟩ := hP
  have hS := samples_pos (J := J)
  have htk : D.Top (D.ht mo) (D.mark q.k) := D.repr_top bu ba hqm hrep
  have hmk : D.ht mo < D.ht q.k := D.lower_top htk (D.mark_lower q.k)
  have hmn : D.ht mo < D.n := lt_trans hmk (D.bound q.k)
  have htm : D.ht t ≤ D.ht mo := by
    rcases hte with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact le_rfl
    · exact hqm.le
  have htq : t ≠ q.k := fun h => by rw [h] at htm; omega
  have hl : D.ht q.i ≤ D.ht mo := by omega
  have hsum := D.cat0_sumP T Δ hopp q hqm hrep hwit hexcl V hV hVf hte hkt htq
  have he := D.ev_mono 0 (fun _ => fair) D.n hsum
  change D.E 0 _ ≤ D.E 0 _ at he
  have hEa : D.Earlier (D.ht mo) (fun x => D.massR (D.paperRule T) x (D.value q.i q.b)) :=
    D.earlier_mono (D.earlier_massR _ q.i (D.top q.i q.b)) hl
  have hEt : D.Earlier (D.ht mo) (fun x => miss (D.mark t) x *
      D.massR (D.paperRule T) x (D.value q.i q.b)) := by
    intro l hl' x
    have e1 := D.earlier_miss (D.mark_lower t) l (le_trans htm hl') x
    have e2 := hEa l hl' x
    simp only at e2 ⊢
    rw [e1, e2]
  set Ma := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.i q.b)) with hMa
  set Mp := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c)) with hMp
  set Mh := D.E 0 (fun x => D.massR (D.paperRule T) x (D.mark j)) with hMh
  set Mt := D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b))
    with hMt
  set X := D.E 0 (fun x => miss (D.mark q.k) x * ∑ s : J → Bool, ind (V x s)) with hX
  have eL : D.E 0 (fun x => miss (D.mark q.k) x * (∑ s : J → Bool, D.dexP T V q.k q.c x s) / 2 +
        D.massR (D.paperRule T) x (D.value q.i q.b) -
        3 * (miss (D.mark q.k) x * D.massR (D.paperRule T) x (D.value q.i q.b)) / 2 +
        miss (D.mark q.k) x * (miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b)) / 4) =
      (samples J / 2 - X - D.testCostP T V q.k q.c) / 2 + Ma - 3 * (Ma / 2) / 2 + Mt / 2 / 4 := by
    rw [D.E_add, D.E_sub, D.E_add, D.E_div, D.E_div, D.E_div, D.E_mul,
      D.fair_draw htk hmn hEa, D.fair_draw htk hmn hEt, D.dex_meanP hh complete T V q.k q.c]
  have eR : D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c) +
        D.massR (D.paperRule T) x (D.value q.i q.b) - 3 * D.massR (D.paperRule T) x (D.mark j)) =
      Mp + Ma - 3 * Mh := by
    rw [D.E_sub, D.E_add, D.E_mul]
  rw [eL, eR] at he
  have hg := D.witness_gainRE hh complete T ds q.earlier (q.pair.trans (add_comm _ _)) hu hA
  have htj : D.Top (D.ht q.k) (D.mark j) :=
    D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have hkn : D.ht q.k < D.n := lt_trans q.below (D.bound j)
  unfold collapseR lossR pickedR at hg
  rw [D.fair_draw htj hkn (D.earlier_massR _ q.k htj)] at hg
  unfold pickedR
  have key : 15 * samples J / 128 + Ma / 4 + Mt / 8 ≤ Mp + Ma - 3 * Mh := by
    linarith only [he, hB]
  have k2 := div_le_div_of_nonneg_right key hS.le
  have eq1 : (15 * samples J / 128 + Ma / 4 + Mt / 8) / samples J =
      15/128 + Ma / samples J / 4 + Mt / (8 * samples J) := by
    field_simp
  have eq2 : (Mp + Ma - 3 * Mh) / samples J =
      Mp / samples J + Ma / samples J - 3 * (2 * (Mh / 2 / samples J)) := by
    field_simp
  linarith only [k2, eq1, eq2, hg]

/-- The reduction averaged over the optional coins. -/
theorem cat0_mixPE (ds : Bool) (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba)
    (hP : ∀ ω, D.PSideP (Tf ω) q.k q.c mo qo bu ba)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t) :
    15/128 + (∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 +
      (∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / (8 * samples J) ≤
      ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
  have h := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) =>
    mul_le_mul_of_nonneg_left (D.cat0_rulePE ds hh complete (Tf ω) (Δ ω) (hopp ω) q (hu ω) (hA ω)
      hqm hrep (hP ω) hte hkt) (hw ω)
  have e1 : ∑ ω, w ω * (15/128 + D.pickedR (D.paperRule (Tf ω)) q.i q.b / 4 +
      D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) /
        (8 * samples J)) =
      15/128 * ∑ ω, w ω + (∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 +
      (∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / (8 * samples J) := by
    simp only [mul_add, sum_add_distrib, mul_sum, sum_div]
    congr 1
    · congr 1
      · exact sum_congr rfl fun ω _ => by ring
      · exact sum_congr rfl fun ω _ => by ring
    · exact sum_congr rfl fun ω _ => by ring
  rw [e1, hsum, mul_one] at h
  exact h

theorem cat0_boundPE (ds : Bool) (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba)
    (hP : ∀ ω, D.PSideP (Tf ω) q.k q.c mo qo bu ba)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t)
    (acc : 15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b)
    (hcond : 5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) :
    (155/1024 : ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
  have h := D.cat0_mixPE ds hh complete w Tf hw hsum Δ hopp q hu hA hqm hrep hP hte hkt
  have hS := samples_pos (J := J)
  have h2 : (5 * samples J / 128) / (8 * samples J) ≤ (∑ ω, w ω * D.E 0 (fun x =>
      miss (D.mark t) x * D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / (8 * samples J) :=
    div_le_div_of_nonneg_right hcond (by positivity)
  have h3 : (5 * samples J / 128) / (8 * samples J) = 5/1024 := by
    field_simp
    ring
  linarith only [h, h2, h3, acc]

theorem cat0_ofPE (ds : Bool) (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (acc : D.AcceptBoundP w Tf)
    (hu : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hdbl : D.Cat0DoubleOpenP w Tf) :
    ∀ j (q : D.SinglePair j), D.ht q.i < D.height (D.mark q.k) → D.Represented (D.mark q.k) →
      D.Represented (D.mark q.i) → D.Represented (D.mark q.k + D.value q.i q.b) →
      (155/1024 : ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
  intro j q hlt hI hL hr
  have complete := reg.complete
  have hm : D.Top (D.height (D.mark q.k)) (D.mark q.k) := D.height_top reg (hh.nz q.k)
  obtain ⟨q', hq'⟩ := hsingle q.k q.c (D.cat0_not_doubleP hh q hm hlt hr) hI
  have hrep : D.mark q.k = D.value q'.k q'.c + D.value q'.i q'.b := q'.pair.trans (add_comm _ _)
  have hmt : D.height (D.mark q.k) = D.ht q'.k :=
    D.unique_top hm (D.repr_top q'.c q'.b q'.earlier hrep)
  rw [hmt] at hlt
  have hP : ∀ ω, D.PSideP (Tf ω) q.k q.c q'.k q'.i q'.c q'.b := fun ω =>
    D.pside_ofP hh complete (Tf ω) q.k q.c q'.earlier hrep
      (D.side_ofP hh complete (P ω) q' q.c (hq' ω))
  have hacc := acc q.i q.b hL
  by_cases hexc : ∃ o, D.ht o < D.ht q.i ∧ D.mark q'.k = D.mark q.i + D.mark o
  · -- the exceptional case: `s = w`, fresh bit `k`
    obtain ⟨o, ho, hx⟩ := hexc
    have htop := D.cat0_exc_topP hh q q'.earlier hrep hlt hr ho hx
    have hkt : D.ht q.i < D.ht q'.i := D.lower_top htop (D.mark_lower q'.i)
    exact D.cat0_boundPE ds hh complete w Tf hw hsum (fun ω => (P ω).toDescentM)
      (fun ω => (P ω).hopp) q (hu j q) (hA j q) q'.earlier hrep hP (Or.inr ⟨rfl, rfl⟩) hkt hacc
      (D.cat0_exc_mixP w Tf q.b htop hacc)
  · -- the fair case: `s = y'` at `m`
    push Not at hexc
    have hcond : 5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark q'.k) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) := by
      by_cases hdk : D.Double q.i
      · exact hdbl q.i q'.k q.b hdk hlt hexc
      · obtain ⟨q'', hq''⟩ := hsingle q.i q.b hdk hL
        have hrep'' : D.mark q.i = D.value q''.k q''.c + D.value q''.i q''.b :=
          q''.pair.trans (add_comm _ _)
        have h1 : D.ht q''.k < D.ht q.i := q''.below
        have h2 : D.ht q''.i < D.ht q.i := lt_trans q''.earlier q''.below
        have hne : ∀ {u v : J}, D.ht u < D.ht v → v ≠ u := fun h e => by
          rw [e] at h; exact lt_irrefl _ h
        have fair : ∀ o, D.ht o < D.ht q.i → D.mark o ≠ D.mark q'.k + D.mark q.i := by
          intro o ho e
          apply hexc o ho
          rw [e, add_comm (D.mark q'.k), ← add_assoc, double_zero, zero_add]
        have hS := samples_pos (J := J)
        have hpt : ∀ ω, 6 * samples J / 128 ≤ D.E 0 (fun x => miss (D.mark q'.k) x *
            D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) := fun ω =>
          D.aside_singleP hh complete (Tf ω) (P ω).toDescentM (P ω).hopp q.i q.b q''.earlier
            hrep'' (D.side_ofP hh complete (P ω) q'' q.b (hq'' ω)) (hne hlt)
            (hne (lt_trans h1 hlt)) (hne (lt_trans h2 hlt)) (fair _ h1) (fair _ h2)
        have := mix_lowerP w _ _ hw hsum hpt
        linarith only [this, hS]
    exact D.cat0_boundPE ds hh complete w Tf hw hsum (fun ω => (P ω).toDescentM)
      (fun ω => (P ω).hopp) q (hu j q) (hA j q) q'.earlier hrep hP (Or.inl ⟨rfl, rfl⟩) hlt hacc
      hcond


namespace SelectiveScan
variable {D} {Ω : Type} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem all_low (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {j : J}
    (q : D.SinglePair j) (hl : D.ht q.i ≤ D.height (D.mark q.k)) {e : ℝ}
    (he : D.LowCountP q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  rcases he with h|h|⟨lt,hr,he⟩
  · exact M.low_gain hh g S q hl (Or.inl h) b
  · exact M.low_gain hh g S q hl (Or.inr (Or.inl h)) b
  by_cases hi : D.Represented (D.mark q.k)
  · by_cases hk : D.Represented (D.mark q.i)
    · apply count_shiftP (g₀ := 155/1024) he (by norm_num [Signed.T])
      exact D.cat0_ofPE b hh g M.w M.tests M.nonnegative M.unit M.descent S.singles
        (fun i c _ => M.accepted hh g S i c) S.upper S.lower (M.double_side hh g S) j q lt hi hk hr
    exact M.low_gain hh g S q hl (Or.inr (Or.inr ⟨hk,by linarith only [he]⟩)) b
  exact M.low_gain hh g S q hl (Or.inr (Or.inl ⟨hi,by linarith only [he]⟩)) b

end SelectiveScan
end Reservations.Selection.System
