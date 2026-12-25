import Reservations.HighGainCharge

/-!
# sig:gain, case `k > m`: the bound `X ≥ 9/16 + g/8` for an unrepresented `h_i` (Draft 8556)

"For unrepresented `h_i` we have `X, Y ≥ 9/16 + g/8`." This file proves the bound on
`X = 2 E[I_i Σ_s 1{D}]/S` for the canonical `D` (`hgD`), with the test shapes of `accept_unrepP`
(Draft 8204–8230 for an unrepresented mark: no witnesses, each exclusion set of `R_i` contains
an agreement `h_i + v_m(e)` at the marked top `m`, opposite tests are lower slots, and the
adjoin rule `hdel`). As in `accept_unrepP`, the two agreements cost `1/16 + 1/32` and each
opposite test kept in `D` (below `ht q.i`) costs `1/16`; the `g` postponed tests cost nothing
in `X`. (`hg_union`: the pointwise union bound; `hg_X_unrep`: the bound.)
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- The opposite tests kept in `D` (below `ht k`). -/
def hgLow (T : PaperTests J A) (i k : J) (c : Bool) : Finset A :=
  (T.opp i c).filter (fun c' => D.Below (D.ht k) c')

theorem hgLow_card (T : PaperTests J A) (i k : J) (c : Bool) :
    ((D.hgLow T i k c).card : ℝ) = (T.opp i c).card - D.hgG T i k c := by
  unfold hgLow hgG
  have := card_filter_add_card_filter_not (s := T.opp i c)
    (fun c' => D.Below (D.ht k) c')
  rw [← this]
  push_cast
  ring

/-- **The union bound for `¬D`** at a mark of top `m` whose owner is `mm`. -/
theorem hg_union (T : PaperTests J A) (x : Mask A) (s : J → Bool) {i k mm : J} (c : Bool)
    (hki : D.ht k ≤ D.ht i) (hm : D.Top (D.ht mm) (D.mark i)) (hmk : D.ht mm < D.ht k)
    (hwit : T.wit i c = ∅)
    (hexcl : ∀ S ∈ T.excl i, ∃ mm' e, D.Top (D.ht mm') (D.mark i) ∧ D.mark i + D.value mm' e ∈ S) :
    ind (¬ D.hgD T x s i k c) ≤
      ind (D.mark i + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht i)) +
      ind (D.mark i + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht i)) +
      ∑ c' ∈ D.hgLow T i k c, ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
        D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i)) := by
  have hmark : D.Below (D.ht k) (D.mark i) := fun l hl => hm.1 l (by omega)
  have hst : ∀ v, D.Below (D.ht k) v →
      (v ∈ D.LR (D.paperRule T) x s (D.ht i) ↔ v ∈ D.LR (D.paperRule T) x s (D.ht k)) :=
    fun v hv => D.stableR (D.paperRule T) x s hv hki
  have hmi : D.ht mm < D.ht i := lt_of_lt_of_le hmk hki
  have a1 := ind_nonneg (D.mark i + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht i))
  have a2 := ind_nonneg (D.mark i + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht i))
  have hnn : 0 ≤ ∑ c' ∈ D.hgLow T i k c, ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
      D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i)) := sum_nonneg fun _ _ => ind_nonneg _
  by_cases hD : D.hgD T x s i k c
  · rw [ind_zeroP (fun h => h hD)]
    linarith
  rw [ind_oneP hD]
  by_cases hA : D.mark i + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht i) ∨
      D.mark i + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht i)
  · rcases hA with h | h
    · rw [ind_oneP h]; linarith
    · rw [ind_oneP h]; linarith
  rw [not_or] at hA
  have hAe : ∀ e, D.mark i + D.value mm e ∉ D.LR (D.paperRule T) x s (D.ht i) := by
    intro e; cases e
    · exact hA.2
    · exact hA.1
  -- the mark is not in the span: otherwise an agreement at `mm` holds
  have hmi' : D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i) := by
    intro h
    obtain ⟨-, hmem⟩ := (D.entryR _ x s mm hm).mp (D.LR_mono _ x s (D.bound i).le h)
    exact hAe (s mm) (D.LR_mono _ x s hmi.le hmem)
  -- a kept opposite test agrees
  obtain ⟨c', hc', hO⟩ : ∃ c' ∈ D.hgLow T i k c,
      D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) := by
    unfold hgD at hD
    simp only [not_and_or, not_forall, not_not] at hD
    rcases hD with h | h | h | h
    · exact absurd ((hst _ hmark).mpr h) hmi'
    · obtain ⟨S, hS, hsub⟩ := h
      obtain ⟨mm', e, hmm', hmem⟩ := hexcl S hS
      have hmmeq : mm' = mm := D.inj (D.unique_top hmm' hm)
      rw [hmmeq] at hmem
      have hb : D.Below (D.ht k) (D.mark i + D.value mm e) :=
        fun l hl => D.translate mm hm e l (by omega)
      exact absurd ((hst _ hb).mpr (hsub (mem_coe.mpr hmem))) (hAe e)
    · obtain ⟨w, hw, _⟩ := h
      rw [hwit] at hw
      exact absurd hw (notMem_empty _)
    · obtain ⟨c', hc', hlow, hmem⟩ := h
      exact ⟨c', mem_filter.mpr ⟨hc', hlow⟩, (hst _ (D.below_add hmark hlow)).mpr hmem⟩
  have h2 := single_le_sum (f := fun c' => ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
    D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) (fun _ _ => ind_nonneg _) hc'
  rw [ind_oneP ⟨hO, hmi'⟩] at h2
  linarith

variable [Fintype J]

/-- **`X ≥ 9/16 + g/8` for an unrepresented `h_i`** (Draft 8556), for the canonical `D`. -/
theorem hg_X_unrep (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j : J} (q : D.SinglePair j) {m : ℕ} (hm : D.Top m (D.mark q.k)) (hmk : m < D.ht q.i)
    (hu : ¬D.Represented (D.mark q.k)) (hwit : T.wit q.k q.c = ∅)
    (hexcl : ∀ S ∈ T.excl q.k, ∃ mm e, D.Top (D.ht mm) (D.mark q.k) ∧
      D.mark q.k + D.value mm e ∈ S)
    (hoppl : ∀ c' ∈ T.opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e)
    (hdel : ∀ mm, D.Top (D.ht mm) (D.mark q.k) → ∃ e,
      D.Represented (D.mark q.k + D.value mm e) → D.mark q.k + D.value mm e ∈ Δ.H) :
    9/16 + (D.hgG T q.k q.i q.c : ℝ)/8 ≤
      2 * D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (D.hgD T x s q.k q.i q.c)) /
        samples J := by
  have hS := samples_pos (J := J)
  set i := q.k with hidef
  have hmi : m < D.ht i := D.lower_top hm (D.mark_lower i)
  have hki : D.ht q.i ≤ D.ht i := q.earlier.le
  -- translates of the mark by lower slots are nonslots (as in `accept_unrepP`)
  have hns : ∀ (t : J) (e : Bool), D.ht t < D.ht i → D.Nonslot (D.mark i + D.value t e) := by
    intro t e hti k c h
    have hmk' : D.mark i = D.value t e + D.value k c := by
      calc D.mark i = D.mark i + D.value t e + D.value t e := by
            rw [add_assoc, double_zero, add_zero]
        _ = D.value k c + D.value t e := by rw [h]
        _ = D.value t e + D.value k c := add_comm _ _
    rcases lt_trichotomy (D.ht k) (D.ht t) with hkt | hkt | hkt
    · exact hu ⟨t, k, e, c, hkt, hmk'⟩
    · obtain rfl := D.inj hkt
      by_cases hec : e = c
      · subst hec
        rw [double_zero] at hmk'
        exact hh.nz i hmk'
      · have hc : c = !e := by cases e <;> cases c <;> simp_all
        rw [hc, D.partner] at hmk'
        have := hh.inj hmk'
        subst this
        exact lt_irrefl _ hti
    · exact hu ⟨k, t, c, e, hkt, hmk'.trans (add_comm _ _)⟩
  have hne : ∀ (t : J) (e : Bool), D.mark i + D.value t e ≠ 0 := fun t e =>
    D.translate_ne (hh.sep i) t e
  -- cost of a kept opposite test
  have hoppc : ∀ c' ∈ D.hgLow T i q.i q.c, 16 * D.E 0 (fun x => miss (D.mark i) x *
      ∑ s : J → Bool, ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
        D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) ≤ samples J := by
    intro c' hc'
    obtain ⟨t, e, hti, rfl⟩ := hoppl c' (mem_filter.mp hc').1
    by_cases hmt : m < D.ht t
    · have := D.high_oppR (D.paperRule T) hh complete hm hmt hti e
      linarith
    · have hwb : D.Below (m + 1) (D.mark i + D.value t e) := D.below_add hm.1
        (fun l hl => (D.top t e).1 l (by omega))
      have hfc := D.fresh_costR (D.paperRule T) complete hm (hne t e) hwb
        (B := samples J / 8) (fun o ho => by
          have := D.nonslot_eighthR (D.paperRule T) hh complete o ho (hns t e hti)
          linarith) (by linarith)
      have hmono : D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
          ind (D.mark i + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
            D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) ≤
          D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
            ind (D.mark i + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht i))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ind_imp fun h => h.1)
          (miss_bounds _ x).1
      linarith
  have hsumopp : ∑ c' ∈ D.hgLow T i q.i q.c, D.E 0 (fun x => miss (D.mark i) x *
      ∑ s : J → Bool, ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
        D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) ≤
      ((D.hgLow T i q.i q.c).card : ℝ) * (samples J / 16) := by
    have := sum_le_sum fun c' hc' => (show D.E 0 (fun x => miss (D.mark i) x *
      ∑ s : J → Bool, ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
        D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) ≤ samples J / 16 by
      have := hoppc c' hc'; linarith)
    rwa [sum_const, nsmul_eq_mul] at this
  -- the agreements at the owner of `m`
  have hcost : D.E 0 (fun x => miss (D.mark i) x * ∑ s, ind (¬ D.hgD T x s i q.i q.c)) ≤
      3 * samples J / 32 + ((D.hgLow T i q.i q.c).card : ℝ) * (samples J / 16) := by
    cases ho : D.owner m with
    | none =>
      -- no owner at `m`: the mark never enters, `R_i` never excludes
      have hunion : ∀ x s, ind (¬ D.hgD T x s i q.i q.c) ≤
          ∑ c' ∈ D.hgLow T i q.i q.c, ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
            D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i)) := by
        intro x s
        have hst : ∀ v, D.Below (D.ht q.i) v →
            (v ∈ D.LR (D.paperRule T) x s (D.ht i) ↔
              v ∈ D.LR (D.paperRule T) x s (D.ht q.i)) :=
          fun v hv => D.stableR (D.paperRule T) x s hv hki
        have hmark : D.Below (D.ht q.i) (D.mark i) := fun l hl => hm.1 l (by omega)
        have hmi' : D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i) := fun h =>
          D.outsideR _ x s hm ho (D.LR_mono _ x s (D.bound i).le h)
        by_cases hD : D.hgD T x s i q.i q.c
        · rw [ind_zeroP (fun h => h hD)]
          exact sum_nonneg fun _ _ => ind_nonneg _
        rw [ind_oneP hD]
        obtain ⟨c', hc', hO⟩ : ∃ c' ∈ D.hgLow T i q.i q.c,
            D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) := by
          unfold hgD at hD
          simp only [not_and_or, not_forall, not_not] at hD
          rcases hD with h | h | h | h
          · exact absurd ((hst _ hmark).mpr h) hmi'
          · obtain ⟨S, hS', -⟩ := h
            obtain ⟨mm', e, hmm', -⟩ := hexcl S hS'
            have := D.unique_top hmm' hm
            rw [← this, (D.owner_eq _ _).mpr rfl] at ho
            exact absurd ho (by simp)
          · obtain ⟨w, hw, _⟩ := h
            rw [hwit] at hw
            exact absurd hw (notMem_empty _)
          · obtain ⟨c', hc', hlow, hmem⟩ := h
            exact ⟨c', mem_filter.mpr ⟨hc', hlow⟩, (hst _ (D.below_add hmark hlow)).mpr hmem⟩
        have h2 := single_le_sum (f := fun c' => ind (D.mark i + c' ∈
          D.LR (D.paperRule T) x s (D.ht i) ∧ D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i)))
          (fun _ _ => ind_nonneg _) hc'
        rw [ind_oneP ⟨hO, hmi'⟩] at h2
        exact h2
      have he : D.E 0 (fun x => miss (D.mark i) x * ∑ s, ind (¬ D.hgD T x s i q.i q.c)) ≤
          D.E 0 (fun x => ∑ c' ∈ D.hgLow T i q.i q.c, miss (D.mark i) x * ∑ s : J → Bool,
            ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
              D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        rw [← mul_sum, sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
      rw [D.E_sum 0 (D.hgLow T i q.i q.c)] at he
      linarith
    | some mm =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have he : D.E 0 (fun x => miss (D.mark i) x * ∑ s, ind (¬ D.hgD T x s i q.i q.c)) ≤
          D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
              ind (D.mark i + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht i)) +
            miss (D.mark i) x * ∑ s : J → Bool,
              ind (D.mark i + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht i)) +
            ∑ c' ∈ D.hgLow T i q.i q.c, miss (D.mark i) x * ∑ s : J → Bool,
              ind (D.mark i + c' ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
                D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        rw [← mul_sum, sum_comm, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
          D.hg_union T x s q.c hki hm hmk hwit hexcl) (miss_bounds _ x).1
      rw [D.E_add, D.E_add, D.E_sum 0 (D.hgLow T i q.i q.c)] at he
      have hagr : ∀ e, D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
          ind (D.mark i + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht i))) ≤ samples J / 16 := by
        intro e
        have hfc := D.fresh_costR (D.paperRule T) complete hm (hne mm e)
          (fun l hl => D.translate mm hm e l (by omega)) (B := samples J / 8) (fun o ho => by
            have := D.nonslot_eighthR (D.paperRule T) hh complete o ho (hns mm e hmi)
            linarith) (by linarith)
        linarith
      obtain ⟨ed, hed⟩ := hdel mm hm
      have hagr_del : D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
          ind (D.mark i + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht i))) ≤ samples J / 32 := by
        have hfc := D.fresh_costR (D.paperRule T) complete hm (hne mm ed)
          (fun l hl => D.translate mm hm ed l (by omega)) (B := samples J / 16) (fun o ho => by
            by_cases hrep : D.Represented (D.mark i + D.value mm ed)
            · have hH := hed hrep
              obtain ⟨i', k', b', c', hlt', hw'⟩ := hrep
              rw [hw'] at hH ⊢
              have := D.rep_sixteenthM hh complete Δ T hopp hlt' hH
              linarith
            · have := D.unrep_sixteenthP hh complete T hR o ho (hns mm ed hmi) hrep
              linarith) (by linarith)
        linarith
      have hboth : D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
            ind (D.mark i + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht i))) +
          D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
            ind (D.mark i + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht i))) ≤
          3 * samples J / 32 := by
        cases ed
        · have := hagr true
          linarith
        · have := hagr false
          linarith
      linarith
  -- `E[I_i Σ_s 1{D}] = S/2 − E[I_i Σ_s 1{¬D}]`
  have hsplit : ∀ x, miss (D.mark i) x * ∑ s, ind (D.hgD T x s i q.i q.c) =
      miss (D.mark i) x * samples J - miss (D.mark i) x * ∑ s, ind (¬ D.hgD T x s i q.i q.c) := by
    intro x
    have : ∀ s, ind (D.hgD T x s i q.i q.c) = 1 - ind (¬ D.hgD T x s i q.i q.c) := by
      intro s
      by_cases h : D.hgD T x s i q.i q.c
      · rw [ind_oneP h, ind_zeroP (fun h' => h' h)]; ring
      · rw [ind_zeroP h, ind_oneP h]; ring
    rw [sum_congr rfl fun s _ => this s, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one, samples]
    ring
  have hE : D.E 0 (fun x => miss (D.mark i) x * ∑ s, ind (D.hgD T x s i q.i q.c)) =
      samples J / 2 - D.E 0 (fun x => miss (D.mark i) x * ∑ s, ind (¬ D.hgD T x s i q.i q.c)) := by
    rw [show (fun x => miss (D.mark i) x * ∑ s, ind (D.hgD T x s i q.i q.c)) =
      fun x => miss (D.mark i) x * samples J -
        miss (D.mark i) x * ∑ s, ind (¬ D.hgD T x s i q.i q.c) from funext hsplit,
      D.E_sub, D.E_mul', D.miss_mean, D.fair_mark hh complete i]
    ring
  -- the count of kept tests
  have hcard := D.hgLow_card T i q.i q.c
  have h2 : ((T.opp i q.c).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two i q.c
  rw [hE, le_div_iff₀ hS]
  rw [hcard] at hcost
  nlinarith

end System
end Reservations.Selection
