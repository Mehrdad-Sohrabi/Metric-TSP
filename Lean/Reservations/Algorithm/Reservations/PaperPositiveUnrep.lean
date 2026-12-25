import Reservations.PaperPositiveLow

/-!
# Conditioning an unrepresented owner's slot on a zero bit in §13

For high opposite tests, a single test costs at most 1/32 of the
unconditioned mass. The other test and both agreements fit in the
remaining 5/32. The low-test branch uses the separate marked-top bound.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2200000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem accept_unrep_zero (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, ∃ mm e, D.Top (D.ht mm) (D.mark j) ∧ D.mark j + D.value mm e ∈ S)
    (hoppl : ∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e)
    (hdel : ∀ mm, D.Top (D.ht mm) (D.mark j) → ∃ e,
      D.Represented (D.mark j + D.value mm e) → D.mark j + D.value mm e ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (regular : ∀ mm, D.Top (D.ht mm) (D.mark j) →
      d ≠ D.mark mm ∧ D.mark mm ≠ d + D.mark j) :
    samples J / 32 ≤ D.E 0 (fun x => miss d x * D.massR (D.paperRule T) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  obtain ⟨m,hm⟩ := complete _ (hh.nz j)
  have hmj : m < D.ht j := D.lower_top hm (D.mark_lower j)
  -- translates of the mark by lower slots are nonslots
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
  -- cost of an opposite test
  have hoppc : ∀ c ∈ T.opp j b, 16 * D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J := by
    intro c hc
    obtain ⟨t,e,htj,rfl⟩ := hoppl c hc
    by_cases hmt : m < D.ht t
    · have := D.high_oppR (D.paperRule T) hh complete hm hmt htj e
      linarith only [this,hS]
    · have hwb : D.Below (m + 1) (D.mark j + D.value t e) := D.below_add hm.1
        (fun l hl => (D.top t e).1 l (by omega))
      have hfc := D.fresh_costR (D.paperRule T) complete hm (hne t e) hwb
        (B := samples J / 8) (fun o ho => by
          have := D.nonslot_eighthR (D.paperRule T) hh complete o ho (hns t e htj)
          linarith only [this]) (by linarith only [hS])
      have hmono : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind (D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤
          D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ind_imp fun h => h.1)
          (miss_bounds _ x).1
      linarith only [hfc,hmono]
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J / 8 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤
        ∑ c ∈ T.opp j b, samples J / 16 :=
      Finset.sum_le_sum (fun c hc => by have := hoppc c hc; linarith only [this])
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ samples J / 16)
    linarith only [h1,h4]
  have high (mm : J) (hm' : m = D.ht mm) :
      (∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))) ≤ 3 * samples J / 32 ∨
      samples J / 32 ≤ D.E 0 (fun x => miss d x * D.massR (D.paperRule T) x (D.value j b)) := by
    subst m
    by_cases ht : ∃ c ∈ T.opp j b, ∃ t e, D.ht mm < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e
    · left
      obtain ⟨c,hc,t,e,lt,lt',rfl⟩ := ht
      let F := fun u => D.E 0 (fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.mark j + u ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
      let A := (T.opp j b).erase (D.value t e)
      have n : A.card ≤ 1 := by
        have hcard := T.opp_two j b
        unfold A
        rw [card_erase_of_mem hc]
        omega
      have rest : ∑ u ∈ A, F u ≤ ∑ _ ∈ A, samples J / 16 := by
        apply sum_le_sum
        intro u hu
        have h : 16 * F u ≤ samples J := hoppc u (mem_erase.mp hu).2
        linarith only [h]
      have cap : ∑ _ ∈ A, samples J / 16 ≤ samples J / 16 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast n)
      have cost : 32 * F (D.value t e) ≤ samples J := D.high_oppR _ hh complete hm lt lt' e
      have eq : ∑ u ∈ A, F u + F (D.value t e) = ∑ u ∈ T.opp j b, F u := sum_erase_add _ _ hc
      change ∑ u ∈ T.opp j b, F u ≤ _
      linarith only [eq,cost,rest,cap]
    right
    apply D.positive_no_high hh complete T hR Δ hopp j b hu hwit hexcl hdel hd hd0 hdj hm
      (regular _ hm).1 (regular _ hm).2
    intro c hc
    obtain ⟨t,e,lt,eq⟩ := hoppl c hc
    exact ⟨t,e,le_of_not_gt (fun h => ht ⟨c,hc,t,e,h,lt,eq⟩),eq⟩
  by_contra bad
  -- the exclusion mass
  have hX : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤ 3/16 * samples J := by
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
      have he : D.E 0 (fun x => miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
          D.E 0 (fun x => ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        rw [← mul_sum,sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
      rw [D.E_sum] at he
      linarith only [he,hsumopp,hS]
    | some mm =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have cheap := (high mm rfl).resolve_right bad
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
      have he : D.E 0 (fun x => miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
          D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) +
            miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) +
            ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        rw [← mul_sum,sum_comm,← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
      rw [D.E_add,D.E_add,D.E_sum] at he
      -- agreement costs
      have hagr : ∀ e, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind (D.mark j + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J / 16 := by
        intro e
        have hfc := D.fresh_costR (D.paperRule T) complete hm (hne mm e)
          (fun l hl => D.translate mm hm e l (by omega)) (B := samples J / 8) (fun o ho => by
            have := D.nonslot_eighthR (D.paperRule T) hh complete o ho (hns mm e hmj)
            linarith only [this]) (by linarith only [hS])
        linarith only [hfc]
      obtain ⟨ed,hed⟩ := hdel mm hm
      have hagr_del : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind (D.mark j + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J / 32 := by
        have hfc := D.fresh_costR (D.paperRule T) complete hm (hne mm ed)
          (fun l hl => D.translate mm hm ed l (by omega)) (B := samples J / 16) (fun o ho => by
            by_cases hrep : D.Represented (D.mark j + D.value mm ed)
            · have hH := hed hrep
              obtain ⟨i',k',b',c',hlt',hw'⟩ := hrep
              rw [hw'] at hH ⊢
              have := D.rep_sixteenthM hh complete Δ T hopp hlt' hH
              linarith only [this]
            · have := D.unrep_sixteenthP hh complete T hR o ho (hns mm ed hmj) hrep
              linarith only [this]) (by linarith only [hS])
        linarith only [hfc]
      have hboth : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j))) +
          D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j))) ≤
          3 * samples J / 32 := by
        cases ed
        · have := hagr true
          linarith only [this,hagr_del]
        · have := hagr false
          linarith only [this,hagr_del]
      linarith only [he,hboth,cheap]

  have hcond := D.positive_charge d (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))
    (fun _ => mul_nonneg (miss_bounds _ _).1 (sum_nonneg fun _ _ => ind_nonneg _))
  have eq := D.picked_positiveR (D.paperRule T) hh complete j b hd hd0 hdj
  apply bad
  linarith only [eq,hcond,hX]

end Reservations.Selection.System
