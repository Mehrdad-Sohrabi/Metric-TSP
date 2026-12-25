import Reservations.PaperHighSides

/-!
# The sharper inhomogeneous estimate at an unrepresented mark

The conditional exclusion estimate in `PaperHomUnrep` already gives
7/16. Keeping that full bound in the last step gives the unnormalized
9/128 needed for the high-witness refinement in §13.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

theorem accept_unrep_hom_sharp (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (h3 : D.Claim3EstOpen T) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, ∃ mm e, D.Top (D.ht mm) (D.mark j) ∧ D.mark j + D.value mm e ∈ S)
    (hoppl : ∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e)
    (hdel : ∀ mm, D.Top (D.ht mm) (D.mark j) → ∃ e,
      D.Represented (D.mark j + D.value mm e) → D.mark j + D.value mm e ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    9 * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  obtain ⟨m,hm⟩ := complete _ (hh.nz j)
  have hmj : m < D.ht j := D.lower_top hm (D.mark_lower j)
  have hns : ∀ (t : J) (e : Bool), D.ht t < D.ht j → D.Nonslot (D.mark j + D.value t e) := by
    intro t e htj k c h
    have hmk : D.mark j = D.value t e + D.value k c := by
      calc D.mark j = D.mark j + D.value t e + D.value t e := by
            rw [add_assoc,double_zero,add_zero]
        _ = D.value k c + D.value t e := by rw [h]
        _ = D.value t e + D.value k c := add_comm _ _
    rcases lt_trichotomy (D.ht k) (D.ht t) with hkt|hkt|hkt
    · exact hu ⟨t,k,e,c,hkt,hmk⟩
    · obtain rfl := D.inj hkt
      by_cases hec : e = c
      · subst hec
        rw [double_zero] at hmk
        exact hh.nz j hmk
      · have hc : c = !e := by cases e <;> cases c <;> simp_all
        rw [hc,D.partner] at hmk
        have := hh.inj hmk
        subst this
        exact lt_irrefl _ htj
    · exact hu ⟨k,t,c,e,hkt,hmk.trans (add_comm _ _)⟩
  have hne : ∀ (t : J) (e : Bool), D.mark j + D.value t e ≠ 0 := fun t e =>
    D.translate_ne (hh.sep j) t e
  -- a translate by a slot at most `m` is a nonslot of top at most `m`
  have hlow : ∀ (t : J) (e : Bool), D.ht t ≤ m → D.Below (m + 1) (D.mark j + D.value t e) :=
    fun t e htm => D.below_add hm.1 (fun l hl => (D.top t e).1 l (by omega))
  have htops : ∀ (t : J) (e : Bool), D.ht t ≤ m → ∀ t', D.Top t' (D.mark j + D.value t e) →
      t' ≤ m := fun t e htm t' ht' => by have := D.lower_top ht' (hlow t e htm); omega
  -- cost of an opposite test: conditional `1/8`
  have hoppc : ∀ c ∈ T.opp j b, 32 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))) ≤ samples J := by
    intro c hc
    obtain ⟨t,e,htj,rfl⟩ := hoppl c hc
    by_cases hmt : m < D.ht t
    · have h1 := D.high_opp_homR (D.paperRule T) hh complete hm hmt htj e hd (fun _ _ => False)
      have h2 := D.wmonoP (j := j) (d := d) (f := fun x => ∑ s : J → Bool,
        ind (D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
        (g := fun x => ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬False))
        (fun x => sum_le_sum fun s _ => ind_imp fun h => ⟨h, not_false⟩)
      linarith only [h1, h2, hS]
    · have htm : D.ht t ≤ m := by omega
      have h1 := D.nonslot_condP (D.paperRule T) hh complete hm (hne t e) (hns t e htj)
        (htops t e htm) hd
      have h2 := D.wmonoP (j := j) (d := d) (f := fun x => ∑ s : J → Bool,
        ind (D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
        (g := fun x => D.massR (D.paperRule T) x (D.mark j + D.value t e))
        (fun x => D.sum_le_massP _ (fun l hl => hlow t e htm l (by omega)) _)
      linarith only [h1, h2]
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))) ≤ samples J / 16 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))) ≤
        ∑ c ∈ T.opp j b, samples J / 32 :=
      Finset.sum_le_sum (fun c hc => by have := hoppc c hc; linarith only [this])
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ samples J / 32)
    linarith only [h1,h4]
  -- the exclusion mass with the extra equation
  have hX : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤ 7/64 * samples J := by
    cases ho : D.owner m with
    | none =>
      have hunion : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
          ∑ c ∈ T.opp j b, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) := by
        intro x s
        have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := fun h =>
          D.outsideR _ x s hm ho (D.LR_mono _ x s (D.bound j).le h)
        by_cases hE : D.ExclAt (D.paperRule T) x s j b
        · obtain ⟨c,hc,hO⟩ : ∃ c ∈ T.opp j b, D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
            rcases hE with h|h
            · exact absurd h hmj'
            · simp only [paperRule,not_and_or,not_forall,not_not] at h
              rcases h with ⟨S,hS',_⟩|⟨w,hw,_⟩|⟨c,hc,hcm⟩
              · obtain ⟨mm',e,hmm',_⟩ := hexcl S hS'
                have := D.unique_top hmm' hm
                rw [← this,(D.owner_eq _ _).mpr rfl] at ho
                exact absurd ho (by simp)
              · rw [hwit] at hw
                exact absurd hw (Finset.notMem_empty _)
              · exact ⟨c,hc,hcm,hmj'⟩
          have h2 := Finset.single_le_sum (f := fun c => ind (D.mark j + c ∈
            D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
            (fun c _ => ind_nonneg _) hc
          have h3 : ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by simp [ind,hO]
          have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
          linarith only [h1,h2,h3]
        · rw [show ind (D.ExclAt (D.paperRule T) x s j b) = 0 by simp [ind,hE]]
          exact sum_nonneg fun c _ => ind_nonneg _
      have he : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤
          D.E 0 (fun x => ∑ c ∈ T.opp j b, (1 - miss d x) * (miss (D.mark j) x *
            ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))) := by
        have h1 := D.wmonoP (j := j) (d := d) (f := fun x => ∑ s : J → Bool,
          ind (D.ExclAt (D.paperRule T) x s j b)) (g := fun x => ∑ c ∈ T.opp j b,
            ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
          (fun x => by rw [sum_comm]; exact sum_le_sum fun s _ => hunion x s)
        refine h1.trans (le_of_eq ?_)
        congr 1
        funext x
        rw [mul_sum, mul_sum]
      rw [D.E_sum] at he
      linarith only [he,hsumopp,hS]
    | some mm =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have hunion : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
          ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) +
          ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) +
          ∑ c ∈ T.opp j b, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) := by
        intro x s
        have hnn : 0 ≤ ∑ c ∈ T.opp j b, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) := sum_nonneg fun c _ => ind_nonneg _
        have a1 := ind_nonneg (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j))
        have a2 := ind_nonneg (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j))
        have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
        by_cases hA : D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j) ∨
            D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)
        · rcases hA with h|h
          · have : ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by
              simp [ind,h]
            linarith only [this,a2,hnn,h1]
          · have : ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by
              simp [ind,h]
            linarith only [this,a1,hnn,h1]
        · rw [not_or] at hA
          have hAe : ∀ e, D.mark j + D.value mm e ∉ D.LR (D.paperRule T) x s (D.ht j) := by
            intro e
            cases e
            · exact hA.2
            · exact hA.1
          have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
            intro h
            obtain ⟨-,hmem⟩ := (D.entryR _ x s mm hm).mp (D.LR_mono _ x s (D.bound j).le h)
            exact hAe (s mm) (D.LR_mono _ x s hmj.le hmem)
          by_cases hE : D.ExclAt (D.paperRule T) x s j b
          · obtain ⟨c,hc,hO⟩ : ∃ c ∈ T.opp j b, D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
              rcases hE with h|h
              · exact absurd h hmj'
              · simp only [paperRule,not_and_or,not_forall,not_not] at h
                rcases h with ⟨S,hS',hsub⟩|⟨w,hw,_⟩|⟨c,hc,hcm⟩
                · obtain ⟨mm',e,hmm',hmem⟩ := hexcl S hS'
                  obtain rfl := D.inj (D.unique_top hmm' hm)
                  exact absurd (hsub (Finset.mem_coe.mpr hmem)) (hAe e)
                · rw [hwit] at hw
                  exact absurd hw (Finset.notMem_empty _)
                · exact ⟨c,hc,hcm,hmj'⟩
            have h2 := Finset.single_le_sum (f := fun c => ind (D.mark j + c ∈
              D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
              (fun c _ => ind_nonneg _) hc
            have h3 : ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by simp [ind,hO]
            linarith only [h1,h2,h3,a1,a2]
          · rw [show ind (D.ExclAt (D.paperRule T) x s j b) = 0 by simp [ind,hE]]
            linarith only [a1,a2,hnn]
      have he : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤
          D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j))) +
            (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j))) +
            ∑ c ∈ T.opp j b, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))) := by
        have h1 := D.wmonoP (j := j) (d := d) (f := fun x => ∑ s : J → Bool,
          ind (D.ExclAt (D.paperRule T) x s j b)) (g := fun x =>
            ∑ s : J → Bool, ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) +
            ∑ s : J → Bool, ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) +
            ∑ c ∈ T.opp j b, ∑ s : J → Bool,
              ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
          (fun x => by
            rw [sum_comm (s := T.opp j b), ← sum_add_distrib, ← sum_add_distrib]
            exact sum_le_sum fun s _ => hunion x s)
        refine h1.trans (le_of_eq ?_)
        congr 1
        funext x
        simp only [mul_add, Finset.mul_sum]
      rw [D.E_add,D.E_add,D.E_sum] at he
      -- agreement costs: conditional `1/8`, and `1/16` for the adjoined (or unrepresented) one
      have hagr : ∀ e, 32 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.mark j + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht j)))) ≤
          samples J := by
        intro e
        have h1 := D.nonslot_condP (D.paperRule T) hh complete hm (hne mm e) (hns mm e hmj)
          (htops mm e le_rfl) hd
        have h2 := D.wmonoP (j := j) (d := d) (f := fun x => ∑ s : J → Bool,
          ind (D.mark j + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht j)))
          (g := fun x => D.massR (D.paperRule T) x (D.mark j + D.value mm e))
          (fun x => D.sum_le_massP' _ (fun l hl => hlow mm e le_rfl l (by omega)))
        linarith only [h1, h2]
      obtain ⟨ed,hed⟩ := hdel mm hm
      have hagr_del : 64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.mark j + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht j)))) ≤
          samples J := by
        have hbm : D.Below (D.ht mm) (D.mark j + D.value mm ed) := D.translate mm hm ed
        have h2 := D.wmonoP (j := j) (d := d) (f := fun x => ∑ s : J → Bool,
          ind (D.mark j + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht j)))
          (g := fun x => D.massR (D.paperRule T) x (D.mark j + D.value mm ed))
          (fun x => D.sum_le_massP' _ (fun l hl => hlow mm ed le_rfl l (by omega)))
        by_cases hrep : D.Represented (D.mark j + D.value mm ed)
        · have hH := hed hrep
          obtain ⟨i',k',b',c',hlt',hw'⟩ := hrep
          have hi'm : D.ht i' < D.ht mm := D.lower_top (D.repr_top b' c' hlt' hw') hbm
          rw [hw'] at hH
          have h1 := D.rep_condP hh complete T Δ hopp hlt' hH hm hi'm.le hd
          rw [← hw'] at h1
          linarith only [h1, h2]
        · have h1 := D.claim3_condP complete T h3 hm (hne mm ed) hbm (hns mm ed hmj) hrep hd
          linarith only [h1, h2]
      have hboth : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)))) +
          D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)))) ≤
          3 * samples J / 64 := by
        cases ed
        · have := hagr true
          linarith only [this,hagr_del]
        · have := hagr false
          linarith only [this,hagr_del]
      linarith only [he,hboth,hsumopp]
  have hid := D.picked_homR (D.paperRule T) hh complete j b hd hd0 hdj
  linarith only [hid, hX, hS]

namespace SelectiveScan
variable {D} {Ω : Type} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem sharpY (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hu : ¬D.Represented (D.mark q.k)) :
    9/16 ≤ D.hgY M.w M.tests q := by
  apply mix_lowerP M.w _ _ M.nonnegative M.unit
  intro ω
  apply le_trans _ (D.hg_Y_ge (M.tests ω) q)
  obtain ⟨hw,hex,hop,hd⟩ := S.unrep q.k q.c hu ω
  let P := M.descent ω
  have h := D.accept_unrep_hom_sharp hh g.complete _ (D.claim3EstOpen_descP hh g.complete P)
    P.toDescentM P.hopp q.k q.c hu hw hex hop hd (D.mark_below q.i) (hh.nz q.i)
    (fun h => q.earlier.ne (congrArg D.ht (hh.inj h)))
  rw [le_div_iff₀ samples_pos]
  linarith only [h]

end SelectiveScan
end Reservations.Selection.System
