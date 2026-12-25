import Reservations.PaperPositive

/-!
# The unrepresented case of the positive homogeneous estimate in §13

An opposite test above the top costs at most half the ordinary allowance.
If both tests are at or below a marked top, an exclusion requires the top
mask bit or one of the two agreements. The agreements are bounded using
the opposite equation at that top.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2200000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem positive_no_high (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, ∃ mm e, D.Top (D.ht mm) (D.mark j) ∧ D.mark j + D.value mm e ∈ S)
    (hdel : ∀ mm, D.Top (D.ht mm) (D.mark j) → ∃ e,
      D.Represented (D.mark j + D.value mm e) → D.mark j + D.value mm e ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    {mm : J} (hm : D.Top (D.ht mm) (D.mark j))
    (hneM : d ≠ D.mark mm) (hneS : D.mark mm ≠ d + D.mark j)
    (hlowOpp : ∀ c ∈ T.opp j b, ∃ t e, D.ht t ≤ D.ht mm ∧ c = D.value t e) :
    samples J / 32 ≤ D.E 0 (fun x => miss d x * D.massR (D.paperRule T) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  have hmj := D.lower_top hm (D.mark_lower j)
  have jm : j ≠ mm := fun e => hmj.ne (congrArg D.ht e.symm)
  let ok := D.paperRule T
  let A₀ := fun (e : Bool) x s => D.mark j + D.value mm e ∈ D.LR ok x s (D.ht j)
  have event (x : Mask A) (s : J → Bool) (off : x (D.mark mm) ≠ 0) :
      D.ExclAt ok x s j b → A₀ true x s ∨ A₀ false x s := by
    have impossible {z : A} (hz : D.Top (D.ht mm) z) (h : z ∈ D.LR ok x s (D.ht j)) : False :=
      off ((D.entryR ok x s mm hz).mp (D.LR_mono _ x s (D.bound j).le h)).1.1
    have done (e : Bool) (h : A₀ e x s) : A₀ true x s ∨ A₀ false x s := by
      cases e
      · exact Or.inr h
      exact Or.inl h
    rintro (h|h)
    · exact (impossible hm h).elim
    simp only [ok,paperRule,not_and_or,not_forall,not_not] at h
    rcases h with ⟨S,hS',hsub⟩|⟨w,hw,_⟩|⟨c,hc,hcm⟩
    · obtain ⟨mm',e,hmm',hmem⟩ := hexcl S hS'
      obtain rfl := D.inj (D.unique_top hmm' hm)
      exact done e (hsub (Finset.mem_coe.mpr hmem))
    · rw [hwit] at hw
      exact absurd hw (notMem_empty _)
    obtain ⟨t,e,ht,rfl⟩ := hlowOpp c hc
    rcases ht.eq_or_lt with eq|lt
    · obtain rfl := D.inj eq
      exact done e hcm
    · have ht' : D.Below (D.ht mm) (D.value t e) := fun l hl => (D.top t e).1 l (lt.trans_le hl)
      exact (impossible (D.top_add_belowP hm ht') hcm).elim
  have point (x : Mask A) (s : J → Bool) :
      miss d x * ind (D.ExclAt ok x s j b) ≤ miss d x * miss (D.mark mm) x +
        (1 - miss (D.mark mm) x) * (ind (A₀ true x s) + ind (A₀ false x s)) := by
    have h1 := mul_le_of_le_one_right (miss_bounds d x).1 (ind_le_one (D.ExclAt ok x s j b))
    by_cases ht : x (D.mark mm) = 0
    · rw [show miss (D.mark mm) x = 1 by simp [miss,ind,ht]]
      linarith only [h1]
    rw [show miss (D.mark mm) x = 0 by simp [miss,ind,ht]]
    by_cases he : D.ExclAt ok x s j b
    · rcases event x s ht he with h|h
      · linarith only [h1,(miss_bounds d x).2,ind_oneP h,ind_nonneg (A₀ false x s)]
      · linarith only [h1,(miss_bounds d x).2,ind_oneP h,ind_nonneg (A₀ true x s)]
    rw [ind_zeroP he]
    linarith only [ind_nonneg (A₀ true x s),ind_nonneg (A₀ false x s)]
  have cost : D.E 0 (fun x => miss d x * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt ok x s j b))) ≤
      D.E 0 (fun x => samples J * (miss d x * miss (D.mark j) x * miss (D.mark mm) x) +
        ((1 - miss (D.mark mm) x) * (miss (D.mark j) x * ∑ s, ind (A₀ true x s)) +
         (1 - miss (D.mark mm) x) * (miss (D.mark j) x * ∑ s, ind (A₀ false x s)))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => point x s
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,sum_add_distrib] at h
    unfold samples
    linarith only [mul_le_mul_of_nonneg_left h (miss_bounds (D.mark j) x).1]
  rw [D.E_add,D.E_add,D.E_mul,D.fair_three_row hh complete hd hd0 hdj hneM jm hneS] at cost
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
  have hlow : ∀ (t : J) (e : Bool), D.ht t ≤ D.ht mm → D.Below (D.ht mm + 1) (D.mark j + D.value t e) :=
    fun t e htm => D.below_add hm.1 (fun l hl => (D.top t e).1 l (by omega))
  have htops : ∀ (t : J) (e : Bool), D.ht t ≤ D.ht mm → ∀ t', D.Top t' (D.mark j + D.value t e) →
      t' ≤ D.ht mm := fun t e htm t' ht' => by have := D.lower_top ht' (hlow t e htm); omega
  have h3 := D.claim3EstOpen_ofP hh complete T hR
  have md := D.mark_below mm
  have hagr : ∀ e, 32 * D.E 0 (fun x => (1 - miss (D.mark mm) x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht j)))) ≤
      samples J := by
    intro e
    have h1 := D.nonslot_condP (D.paperRule T) hh complete hm (hne mm e) (hns mm e hmj)
      (htops mm e le_rfl) md
    have h2 := D.wmonoP (j := j) (d := D.mark mm) (f := fun x => ∑ s : J → Bool,
      ind (D.mark j + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht j)))
      (g := fun x => D.massR (D.paperRule T) x (D.mark j + D.value mm e))
      (fun x => D.sum_le_massP' _ (fun l hl => hlow mm e le_rfl l (by omega)))
    linarith only [h1, h2]
  obtain ⟨ed,hed⟩ := hdel mm hm
  have hagr_del : 64 * D.E 0 (fun x => (1 - miss (D.mark mm) x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht j)))) ≤
      samples J := by
    have hbm : D.Below (D.ht mm) (D.mark j + D.value mm ed) := D.translate mm hm ed
    have h2 := D.wmonoP (j := j) (d := D.mark mm) (f := fun x => ∑ s : J → Bool,
      ind (D.mark j + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht j)))
      (g := fun x => D.massR (D.paperRule T) x (D.mark j + D.value mm ed))
      (fun x => D.sum_le_massP' _ (fun l hl => hlow mm ed le_rfl l (by omega)))
    by_cases hrep : D.Represented (D.mark j + D.value mm ed)
    · have hH := hed hrep
      obtain ⟨i',k',b',c',hlt',hw'⟩ := hrep
      have hi'm : D.ht i' < D.ht mm := D.lower_top (D.repr_top b' c' hlt' hw') hbm
      rw [hw'] at hH
      have h1 := D.rep_condP hh complete T Δ hopp hlt' hH hm hi'm.le md
      rw [← hw'] at h1
      linarith only [h1, h2]
    · have h1 := D.claim3_condP complete T h3 hm (hne mm ed) hbm (hns mm ed hmj) hrep md
      linarith only [h1, h2]
  have hboth : D.E 0 (fun x => (1 - miss (D.mark mm) x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)))) +
      D.E 0 (fun x => (1 - miss (D.mark mm) x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)))) ≤
      3 * samples J / 64 := by
    cases ed
    · have := hagr true
      linarith only [this,hagr_del]
    · have := hagr false
      linarith only [this,hagr_del]
  have eq := D.picked_positiveR ok hh complete j b hd hd0 hdj
  unfold A₀ ok at cost
  unfold ok at eq
  linarith only [eq,cost,hboth,hS]

end Reservations.Selection.System
