import Reservations.PaperRule
import Reservations.Uniform

/-!
# Layer 1 of the paper's selection rule: `H⁺`, opposite lists, the product rule, and collapse ≤ 1/4

The descending pass (Draft 8084–8194) runs on the graph. It yields the list `H⁺`, which
contains the original rows, and, for each designation, the opposite list
`N_v = {b lower slot : v + b ∈ H⁺}` (`opposite`). Reduction by bridges keeps at most two tests:
any agreement `h_i + d ∈ L` with `d ∈ N_v` already gives `h_i ∈ L` or an agreement at a
kept test. `Descent` records exactly these outputs. Building them from the graph is the
obligation of Draft 8121–8164 and is **not** done here.

Proved here, for the pass `runR` of `PaperRule.lean`:

* the pass-independent pairing facts (`flip_runR`, `pair_capR`, `slot_pairedR`, `mass_capR`);
* the first claim of Lemma sig:collapse: `E F(r) ≤ 1/4` for every row of marked top, and
  `F(r) = 0` at an unmarked top (`collapse_quarterR`, `outsideR`);
* the product rule (sig:product) **for rows of `H⁺` only** (`productR`, `mass_productR`),
  and the fact that a double row of `H⁺` never collapses (`double_survivesR`).

The paper's tests depend on the designation, so `slot_pairedR` replaces `slot_paired` with the
acceptance `AllowedAt` of the designation `b` (no `flip_allowed`).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop) (x : A →ₗ[F] F) (s : J → Bool)

theorem runR_slots (k : ℕ) :
    ∀ i ∈ D.runR ok x s k, ∃ k' c, D.ht k' < k ∧ i = D.slot k' c := by
  induction k with
  | zero => simp [runR]
  | succ k ih =>
    intro i hi
    cases hk : D.owner k with
    | none =>
      rw [D.runR_empty ok x s hk] at hi
      obtain ⟨k',c,h,rfl⟩ := ih i hi
      exact ⟨k',c,by omega,rfl⟩
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      rw [D.runR_step] at hi
      split at hi
      · rcases mem_insert.mp hi with rfl|hi
        · exact ⟨j,s j,by omega,rfl⟩
        · obtain ⟨k',c,h,rfl⟩ := ih i hi
          exact ⟨k',c,by omega,rfl⟩
      · obtain ⟨k',c,h,rfl⟩ := ih i hi
        exact ⟨k',c,by omega,rfl⟩

theorem flip_runR (j : J) :
    D.runR ok x (flip j s) (D.ht j) = D.runR ok x s (D.ht j) := by
  apply D.agreeR
  · exact fun _ _ => rfl
  · intro k hk
    have ne : k ≠ j := fun h => (lt_irrefl _ (h ▸ hk))
    simp [flip,ne]

theorem flip_lowerR (j : J) {a : A} (ha : D.Below (D.ht j) a) :
    D.FallsR ok x (flip j s) a ↔ D.FallsR ok x s a := by
  unfold FallsR
  rw [D.stableR ok x s ha (D.bound j).le,D.stableR ok x (flip j s) ha (D.bound j).le]
  simp only [LR,D.flip_runR]

theorem outsideR {a : A} {k : ℕ} (ht : D.Top k a) (hu : D.owner k = none) :
    ¬D.FallsR ok x s a := by
  intro h
  have hk : k < D.n := by
    by_contra hn
    have := D.lowerR ok x s h k (by omega)
    exact one_ne_zero (ht.2.symm.trans this)
  unfold FallsR at h
  rw [D.stableR ok x s ht.1 hk,LR,D.runR_empty ok x s hu] at h
  exact one_ne_zero (ht.2.symm.trans (D.lowerR ok x s h k le_rfl))

/-- Acceptance at `j` if `b` were the designation (the run before `j` does not see `s j`). -/
def AllowedAt (j : J) (b : Bool) := x (D.mark j) = 0 ∧
  D.mark j ∉ pins D.raw (D.runR ok x s (D.ht j)) ∧ ok j b (D.runR ok x s (D.ht j))

theorem slot_pairedR (j : J) (b : Bool) :
    ind (D.FallsR ok x s (D.value j b)) + ind (D.FallsR ok x (flip j s) (D.value j b)) =
      ind (D.AllowedAt ok x s j b) := by
  rw [D.slotR_iff,D.slotR_iff]
  have hf : (flip j s) j = !(s j) := by simp [flip]
  simp only [AllowedR,AllowedAt,D.flip_runR,hf]
  cases b <;> cases hs : s j <;> simp [ind]

/-- At most one designation makes a row of top `ht j` collapse (Draft 8270–8271). -/
theorem pair_capR (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    ind (D.FallsR ok x s a) + ind (D.FallsR ok x (flip j s) a) ≤ ind (x (D.mark j) = 0) := by
  rw [D.entryR ok x s j ha,D.entryR ok x (flip j s) j ha]
  have hf : (flip j s) j = !(s j) := by simp [flip]
  by_cases h1 : D.AllowedR ok x s j ∧ a + D.value j (s j) ∈ D.LR ok x s (D.ht j)
  · have hno : ¬(D.AllowedR ok x (flip j s) j ∧
        a + D.value j ((flip j s) j) ∈ D.LR ok x (flip j s) (D.ht j)) := by
      rintro ⟨_,h2⟩
      rw [hf] at h2
      simp only [LR,D.flip_runR] at h2
      have hb := (D.LR ok x s (D.ht j)).add_mem h1.2 h2
      rw [add_add_add_comm,double_zero,zero_add,D.partner] at hb
      exact h1.1.2.1 hb
    simp [ind,h1,hno,h1.1.1]
  · have h2 : ind (D.AllowedR ok x (flip j s) j ∧
        a + D.value j ((flip j s) j) ∈ D.LR ok x (flip j s) (D.ht j)) ≤
          ind (x (D.mark j) = 0) := ind_imp fun h => h.1.1
    simpa [ind,h1] using h2

/-- (sig:two) at fixed mask, paired over the designation at `j`: collapse of `a` needs the
selected translate to have collapsed already (Draft 8272–8279). -/
theorem pair_twoR (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    ind (D.FallsR ok x s a) + ind (D.FallsR ok x (flip j s) a) ≤
      miss (D.mark j) x * (ind (D.FallsR ok x s (a + D.value j true)) +
        ind (D.FallsR ok x s (a + D.value j false))) := by
  have hst (b : Bool) : D.FallsR ok x s (a + D.value j b) ↔
      a + D.value j b ∈ D.LR ok x s (D.ht j) :=
    D.stableR ok x s (D.translate j ha b) (D.bound j).le
  have hf : (flip j s) j = !(s j) := by simp [flip]
  have hL : D.LR ok x (flip j s) (D.ht j) = D.LR ok x s (D.ht j) := by
    simp only [LR,D.flip_runR]
  have e1 : ind (D.FallsR ok x s a) ≤
      miss (D.mark j) x * ind (a + D.value j (s j) ∈ D.LR ok x s (D.ht j)) := by
    rw [D.entryR ok x s j ha,miss,← ind_and]
    exact ind_imp fun h => ⟨h.1.1,h.2⟩
  have e2 : ind (D.FallsR ok x (flip j s) a) ≤
      miss (D.mark j) x * ind (a + D.value j (!(s j)) ∈ D.LR ok x s (D.ht j)) := by
    rw [D.entryR ok x (flip j s) j ha,hf,hL,miss,← ind_and]
    exact ind_imp fun h => ⟨h.1.1,h.2⟩
  rw [hst true,hst false,mul_add]
  cases hs : s j
  · rw [hs] at e1 e2
    simp only [Bool.not_false] at e2
    linarith only [e1,e2]
  · rw [hs] at e1 e2
    simp only [Bool.not_true] at e2
    linarith only [e1,e2]

variable [Fintype J]

def massR (a : A) := ∑ s : J → Bool, ind (D.FallsR ok x s a)

theorem mass_pairR (a : A) (j : J) :
    2*D.massR ok x a = ∑ s : J → Bool,
      (ind (D.FallsR ok x s a) + ind (D.FallsR ok x (flip j s) a)) := by
  have h := (flipEquiv j).sum_comp (fun s => ind (D.FallsR ok x s a))
  change (∑ s, ind (D.FallsR ok x (flip j s) a)) = _ at h
  rw [sum_add_distrib,h,two_mul]
  rfl

theorem mass_capR (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    2*D.massR ok x a ≤ miss (D.mark j) x * samples J := by
  rw [D.mass_pairR ok x a j]
  calc ∑ s : J → Bool, (ind (D.FallsR ok x s a) + ind (D.FallsR ok x (flip j s) a))
      ≤ ∑ _s : J → Bool, ind (x (D.mark j) = 0) :=
        sum_le_sum fun s _ => D.pair_capR ok x s j ha
    _ = miss (D.mark j) x * samples J := by
        rw [sum_const,card_univ,nsmul_eq_mul,miss,samples,mul_comm]

/-- Lemma sig:collapse, first claim: a row of marked top collapses with probability at most
`1/4` under the uniform mask, whatever the exception rule. -/
theorem collapse_quarterR (hh : D.Distinct) (complete : D.Coordinates) (j : J) {a : A}
    (ha : D.Top (D.ht j) a) : 4*D.E 0 (fun x => D.massR ok x a) ≤ samples J := by
  have hm : D.E 0 (fun x => 2*D.massR ok x a) ≤
      D.E 0 (fun x => miss (D.mark j) x * samples J) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    exact D.mass_capR ok x j ha
  rw [D.E_mul,D.E_mul',D.miss_mean,D.fair_mark hh complete j] at hm
  linarith only [hm]

theorem recurrenceR (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    2*D.massR ok x a ≤ miss (D.mark j) x *
      (D.massR ok x (a + D.value j true) + D.massR ok x (a + D.value j false)) := by
  rw [D.mass_pairR ok x a j,massR,massR,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun s _ => D.pair_twoR ok x s j ha

/-- A nonzero row below `j`, weighted by the mark bit of `j`, collapses with mean at most
`1/8`: its own top contributes an independent fair mark bit. -/
theorem child_eighthR (hh : D.Distinct) (complete : D.Coordinates) (j : J) {c : A}
    (hc : c ≠ 0) (hb : D.Below (D.ht j) c) :
    8*D.E 0 (fun x => miss (D.mark j) x * D.massR ok x c) ≤ samples J := by
  obtain ⟨m,hm⟩ := complete _ hc
  cases ho : D.owner m with
  | none =>
    have h0 : ∀ x, D.massR ok x c = 0 := fun x =>
      sum_eq_zero fun s _ => by simp [ind,D.outsideR ok x s hm ho]
    simp only [h0,mul_zero,D.E_const]
    linarith only [samples_pos (J := J)]
  | some k =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hk : D.ht k < D.ht j := D.lower_top hm hb
    have he : D.E 0 (fun x => 2*(miss (D.mark j) x * D.massR ok x c)) ≤
        D.E 0 (fun x => miss (D.mark j) x * miss (D.mark k) x * samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have h2 := mul_le_mul_of_nonneg_left (D.mass_capR ok x k hm) (miss_bounds (D.mark j) x).1
      linarith only [h2]
    rw [D.E_mul,D.E_mul',D.fair_two hh complete (fun e => hk.ne (congrArg D.ht e.symm))] at he
    linarith only [he]

/-- Lemma sig:collapse, second claim: a nonslot of marked top collapses with mean at most
`1/8`, whatever the exception rule. -/
theorem nonslot_eighthR (hh : D.Distinct) (complete : D.Coordinates) (j : J) {a : A}
    (ha : D.Top (D.ht j) a) (hs : D.Nonslot a) :
    8*D.E 0 (fun x => D.massR ok x a) ≤ samples J := by
  have hc (b : Bool) := D.child_eighthR ok hh complete j (D.translate_ne hs j b) (D.translate j ha b)
  have he : D.E 0 (fun x => 2*D.massR ok x a) ≤ D.E 0 (fun x =>
      miss (D.mark j) x * D.massR ok x (a+D.value j true) +
      miss (D.mark j) x * D.massR ok x (a+D.value j false)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_add]
    exact D.recurrenceR ok x j ha
  rw [D.E_mul,D.E_add] at he
  linarith only [he,hc true,hc false]

/-- `N_v` for designation `b` at `j`, whose opposite slot is `value j (!b)`: the lower slots `d`
with `value j (!b) + d ∈ H⁺` (Draft 8108–8115). -/
def opposite (H : Set A) (j : J) (b : Bool) : Set A :=
  {d | (∃ k c, D.ht k < D.ht j ∧ d = D.value k c) ∧ D.value j (!b) + d ∈ H}

/-- What the selection pass uses from the descending pass (Draft 8084–8164): `H⁺` contains the
original rows, and at most two kept tests per designation (the first bridges) detect every
agreement with `N_v` modulo any span of lower slots. -/
structure Descent where
  H : Set A
  rows : ∀ i, D.raw i ∈ H
  red : J → Bool → Finset A
  red_two : ∀ j b, (red j b).card ≤ 2
  red_opp : ∀ j b, ∀ c ∈ red j b, c ∈ D.opposite H j b
  reduce : ∀ (j : J) (b : Bool) (P : Finset I),
    (∀ i ∈ P, ∃ k c, D.ht k < D.ht j ∧ i = D.slot k c) →
    ∀ d ∈ D.opposite H j b, D.mark j + d ∈ pins D.raw P →
      D.mark j ∈ pins D.raw P ∨ ∃ c ∈ red j b, D.mark j + c ∈ pins D.raw P

omit [Fintype J] in
/-- (sig:product) for a row `p + a` of `H⁺` with `a` a lower slot: it collapses exactly when
`p` is selected after `a` collapsed (Draft 8234–8243). -/
theorem productR (Δ : D.Descent) (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j k : J} (b c : Bool) (hlt : D.ht k < D.ht j) (hr : D.value j b + D.value k c ∈ Δ.H) :
    D.FallsR (D.paperRule T) x s (D.value j b + D.value k c) ↔
      D.FallsR (D.paperRule T) x s (D.value j b) ∧ D.FallsR (D.paperRule T) x s (D.value k c) := by
  have hbk : D.Below (D.ht j) (D.value k c) := fun t ht => (D.top k c).1 t (by omega)
  have ht : D.Top (D.ht j) (D.value j b + D.value k c) := by
    constructor
    · intro t htt
      rw [map_add,(D.top j b).1 t htt,hbk t (by omega),zero_add]
    · rw [map_add,(D.top j b).2,hbk _ le_rfl,add_zero]
  have hk : D.FallsR (D.paperRule T) x s (D.value k c) ↔
      D.value k c ∈ D.LR (D.paperRule T) x s (D.ht j) :=
    D.stableR _ x s hbk (D.bound j).le
  rw [D.entryR _ x s j ht,D.slotR_iff,hk]
  by_cases hs : s j = b
  · rw [hs,show D.value j b + D.value k c + D.value j b = D.value k c by
      rw [add_right_comm,double_zero,zero_add]]
    tauto
  · have e : s j = !b := by cases h : s j <;> cases b <;> simp_all
    constructor
    · rintro ⟨hal,hm⟩
      exfalso
      rw [e,add_right_comm,D.partner] at hm
      have hd : D.value k c ∈ D.opposite Δ.H j (!b) := ⟨⟨k,c,hlt,rfl⟩,by simpa using hr⟩
      rcases Δ.reduce j (!b) _ (D.runR_slots _ x s (D.ht j)) _ hd hm with h0|⟨c',hc',h1⟩
      · exact hal.2.1 h0
      · have hop := hal.2.2.2.2
        rw [e] at hop
        exact hop c' (hopp j (!b) hc') h1
    · rintro ⟨⟨_,h⟩,_⟩
      exact absurd h hs

omit [Fintype J] in
/-- A double row of `H⁺` never collapses: (sig:product) for both representations would put both
partners in `L` (Draft 8244–8246). -/
theorem double_survivesR (Δ : D.Descent) (T : PaperTests J A)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j k l : J} (b c d : Bool)
    (hk : D.ht k < D.ht j) (hl : D.ht l < D.ht j) (hr : D.value j b + D.value k c ∈ Δ.H)
    (e : D.value j b + D.value k c = D.value j (!b) + D.value l d) :
    ¬D.FallsR (D.paperRule T) x s (D.value j b + D.value k c) := by
  intro h
  have h1 := ((D.productR x s Δ T hopp b c hk hr).mp h).1
  rw [e] at h hr
  have h2 := ((D.productR x s Δ T hopp (!b) d hl hr).mp h).1
  rw [D.slotR_iff] at h1 h2
  rw [h1.2] at h2
  cases b <;> simp at h2

/-- The pairing bound behind `mass_product`, for rows of `H⁺` only. -/
theorem mass_productR (Δ : D.Descent) (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j k : J} (b c : Bool) (hlt : D.ht k < D.ht j) (hr : D.value j b + D.value k c ∈ Δ.H) :
    2*D.massR (D.paperRule T) x (D.value j b + D.value k c) ≤
      miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k c) := by
  have hbk : D.Below (D.ht j) (D.value k c) := fun t ht => (D.top k c).1 t (by omega)
  rw [D.mass_pairR _ x _ j,massR,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [D.productR x s Δ T hopp b c hlt hr,D.productR x (flip j s) Δ T hopp b c hlt hr,
    D.flip_lowerR _ x s j hbk,ind_and,ind_and,← add_mul]
  exact mul_le_mul_of_nonneg_right (D.pair_capR _ x s j (D.top j b)) (ind_nonneg _)

omit [Fintype J] in
/-- The paper's tests meet the requirement of `(sig:quotient)` (Draft 8039–8040, 8231) when each
one certifies an agreement of the mark with an ordinary row: an exclusion set contains some
`h_j + r`, a witness `w` has `h_j + w` a row, and an opposite test is a row. -/
theorem soundRule_paper (T : PaperTests J A)
    (hexcl : ∀ j, ∀ S ∈ T.excl j, ∃ i, D.mark j + D.raw i ∈ S)
    (hwit : ∀ j b, ∀ w ∈ T.wit j b, ∃ i, D.mark j + w = D.raw i)
    (hopp : ∀ j b, ∀ c ∈ T.opp j b, ∃ i, c = D.raw i) :
    D.SoundRule (D.paperRule T) := by
  intro j b P _ h
  simp only [paperRule,not_and_or,not_forall,not_not] at h
  rcases h with ⟨S,hS,hsub⟩|⟨w,hw,hwm⟩|⟨c,hc,hcm⟩
  · obtain ⟨i,hi⟩ := hexcl j S hS
    exact ⟨i,hsub (Finset.mem_coe.mpr hi)⟩
  · obtain ⟨i,hi⟩ := hwit j b w hw
    refine ⟨i,?_⟩
    rw [← hi,← add_assoc,double_zero,zero_add]
    exact hwm
  · obtain ⟨i,rfl⟩ := hopp j b c hc
    exact ⟨i,hcm⟩

end System
end Reservations.Selection
