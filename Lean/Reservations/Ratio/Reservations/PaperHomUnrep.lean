import Reservations.PaperClaim3

/-!
# (sig:hom) for unrepresented marks

Draft 8365–8370 with the extra equation `[d]_x = 1`: for an unrepresented mark the exclusions
cost at most `7/16` "with or without the extra equation". With the extra equation every piece is
a homogeneous estimate, so `hom_est_condP` applies:

* `cond_pairP`: `16 E[(1 - I_d) I_j I_o I_o'] ≤ 1` for distinct owners `o, o'` up to `top(h_j)`.
* `nonslot_condP`: a nonslot `c` of top at most `top(h_j)` (any rule):
  `32 E[(1 - I_d) I_j F(c)] ≤ samples` (conditional `1/8`), from (sig:two) and the basic estimates.
* `rep_condP`: a represented row of `H⁺` below `top(h_j)`: `64 E[(1 - I_d) I_j F] ≤ samples`
  (conditional `1/16`, (sig:product)).
* `accept_unrep_homP`: `3 S ≤ 64 E[(1 - I_d) massR(p)]`, i.e. `E(F(p) | [d]_x = 1) ≥ 3/32`, for
  every slot of an unrepresented mark, given claim 3 in estimate form (`Claim3EstOpen`). Costs:
  the agreement adjoined to `H⁺` (or unrepresented) `1/16`, the other agreement `1/8`, each
  opposite test `1/8`: `7/16 ≤ 10/16`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

/-- Two distinct mark bits up to `top(h_j)`, with the extra equation and `I_j`: mean `1/16`. -/
theorem cond_pairP (hh : D.Distinct) (complete : D.Coordinates) {o o' : J} (hoo : o ≠ o')
    {j : J} {m : ℕ} (hm : D.Top m (D.mark j)) (ho : D.ht o ≤ m) (ho' : D.ht o' ≤ m)
    {d : A} (hd : D.Below D.n d) :
    16 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      (miss (D.mark o) x * miss (D.mark o') x))) ≤ 1 := by
  have hne : D.mark o ≠ D.mark o' := fun e => hoo (hh.inj e)
  let G : D.HomEstP m :=
    { supp := {{D.mark o, D.mark o'}}
      coef := fun _ => 1
      nonneg := fun _ _ => zero_le_one
      below := fun S hS v hv => by
        rw [Finset.mem_singleton] at hS
        subst hS
        rcases Finset.mem_insert.mp hv with rfl|hv'
        · exact fun l hl => D.mark_lower o l (by omega)
        · rw [Finset.mem_singleton.mp hv']
          exact fun l hl => D.mark_lower o' l (by omega) }
  have hv : ∀ x, G.val x = miss (D.mark o) x * miss (D.mark o') x := by
    intro x
    simp only [HomEstP.val, G, Finset.sum_singleton, one_mul, Finset.prod_pair hne]
  have hc := D.hom_est_condP complete G hm le_rfl hd
  have hE : D.E 0 G.val = 1/4 := by
    rw [show G.val = fun x => miss (D.mark o) x * miss (D.mark o') x from funext hv]
    exact D.fair_two hh complete hoo
  rw [hE] at hc
  simp only [hv] at hc
  linarith only [hc]

variable [Fintype J]

/-- A nonslot of top at most `top(h_j)`, with the extra equation and `I_j`: conditional mean
`1/8` (any rule). -/
theorem nonslot_condP (hh : D.Distinct) (complete : D.Coordinates) {j : J} {m : ℕ}
    (hm : D.Top m (D.mark j)) {c : A} (hc0 : c ≠ 0) (hs : D.Nonslot c)
    (hle : ∀ t, D.Top t c → t ≤ m) {d : A} (hd : D.Below D.n d) :
    32 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * D.massR ok x c)) ≤
      samples J := by
  have hS := samples_pos (J := J)
  have hw : ∀ x, 0 ≤ (1 - miss d x) * miss (D.mark j) x := fun x =>
    mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
  obtain ⟨t,ht⟩ := complete c hc0
  have htm := hle t ht
  cases ho : D.owner t with
  | none =>
    have h0 : ∀ x, (1 - miss d x) * (miss (D.mark j) x * D.massR ok x c) = 0 :=
      fun x => by rw [D.massR_zero_of_unowned _ ht ho x, mul_zero, mul_zero]
    simp only [h0, D.E_const]
    linarith only [hS]
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    -- each translate, weighted by `I_o`
    have hchild : ∀ f : Bool, 32 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        (miss (D.mark o) x * D.massR ok x (c + D.value o f)))) ≤ samples J := by
      intro f
      obtain ⟨t',ht'⟩ := complete _ (D.translate_ne hs o f)
      have ht'o : t' < D.ht o := D.lower_top ht' (D.translate o ht f)
      cases ho' : D.owner t' with
      | none =>
        have h0 : ∀ x, (1 - miss d x) * (miss (D.mark j) x *
            (miss (D.mark o) x * D.massR ok x (c + D.value o f))) = 0 :=
          fun x => by rw [D.massR_zero_of_unowned _ ht' ho' x, mul_zero, mul_zero, mul_zero]
        simp only [h0, D.E_const]
        linarith only [hS]
      | some o' =>
        obtain rfl := (D.owner_eq _ _).mp ho'
        have hoo : o ≠ o' := fun e => by rw [e] at ht'o; exact lt_irrefl _ ht'o
        have hp := D.cond_pairP hh complete hoo hm htm (by omega) hd
        have hmono : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
            (miss (D.mark o) x * D.massR ok x (c + D.value o f)))) ≤
            D.E 0 (fun x => samples J / 2 * ((1 - miss d x) * (miss (D.mark j) x *
              (miss (D.mark o) x * miss (D.mark o') x)))) := by
          apply D.ev_mono 0 (fun _ => fair)
          intro x
          have h1 := D.mass_capR ok x o' ht'
          have h2 : 0 ≤ (1 - miss d x) * miss (D.mark j) x * miss (D.mark o) x :=
            mul_nonneg (hw x) (miss_bounds _ x).1
          have h3 := mul_le_mul_of_nonneg_left h1 h2
          calc (1 - miss d x) * (miss (D.mark j) x * (miss (D.mark o) x *
                D.massR ok x (c + D.value o f)))
              = (1 - miss d x) * miss (D.mark j) x * miss (D.mark o) x *
                  D.massR ok x (c + D.value o f) := by ring
            _ ≤ (1 - miss d x) * miss (D.mark j) x * miss (D.mark o) x *
                  (miss (D.mark o') x * samples J / 2) := by linarith only [h3]
            _ = _ := by ring
        rw [D.E_mul] at hmono
        nlinarith [hmono, hp, hS]
    have hrec : D.E 0 (fun x => 2 * ((1 - miss d x) * (miss (D.mark j) x * D.massR ok x c))) ≤
        D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
          (miss (D.mark o) x * D.massR ok x (c + D.value o true))) +
          (1 - miss d x) * (miss (D.mark j) x *
          (miss (D.mark o) x * D.massR ok x (c + D.value o false)))) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have h1 := D.recurrenceR ok x o ht
      have h2 := mul_le_mul_of_nonneg_left h1 (hw x)
      calc 2 * ((1 - miss d x) * (miss (D.mark j) x * D.massR ok x c))
          = (1 - miss d x) * miss (D.mark j) x * (2 * D.massR ok x c) := by ring
        _ ≤ (1 - miss d x) * miss (D.mark j) x * (miss (D.mark o) x *
            (D.massR ok x (c + D.value o true) + D.massR ok x (c + D.value o false))) := h2
        _ = _ := by ring
    rw [D.E_mul, D.E_add] at hrec
    linarith only [hrec, hchild true, hchild false]

/-- A represented row of `H⁺` with upper owner up to `top(h_j)`, with the extra equation and
`I_j`: conditional mean `1/16` (sig:product). -/
theorem rep_condP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {i k : J} {b c : Bool}
    (hlt : D.ht k < D.ht i) (hr : D.value i b + D.value k c ∈ Δ.H) {j : J} {m : ℕ}
    (hm : D.Top m (D.mark j)) (him : D.ht i ≤ m) {d : A} (hd : D.Below D.n d) :
    64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      D.massR (D.paperRule T) x (D.value i b + D.value k c))) ≤ samples J := by
  have hS := samples_pos (J := J)
  have hik : i ≠ k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hp := D.cond_pairP hh complete hik hm him (by omega) hd
  have hmono : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      D.massR (D.paperRule T) x (D.value i b + D.value k c))) ≤
      D.E 0 (fun x => samples J / 4 * ((1 - miss d x) * (miss (D.mark j) x *
        (miss (D.mark i) x * miss (D.mark k) x)))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := D.mass_productM x Δ T hopp b c hlt hr
    have h2 := mul_le_mul_of_nonneg_left (D.mass_capR (D.paperRule T) x k (D.top k c))
      (miss_bounds (D.mark i) x).1
    have h4 : 4 * D.massR (D.paperRule T) x (D.value i b + D.value k c) ≤
        miss (D.mark i) x * miss (D.mark k) x * samples J := by linarith only [h1, h2]
    have hw : 0 ≤ (1 - miss d x) * miss (D.mark j) x :=
      mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
    have h5 := mul_le_mul_of_nonneg_left h4 hw
    calc (1 - miss d x) * (miss (D.mark j) x *
          D.massR (D.paperRule T) x (D.value i b + D.value k c))
        = (1 - miss d x) * miss (D.mark j) x *
            (4 * D.massR (D.paperRule T) x (D.value i b + D.value k c)) / 4 := by ring
      _ ≤ (1 - miss d x) * miss (D.mark j) x *
            (miss (D.mark i) x * miss (D.mark k) x * samples J) / 4 := by linarith only [h5]
      _ = _ := by ring
  rw [D.E_mul] at hmono
  nlinarith [hmono, hp, hS]

theorem sum_le_massP {x : Mask A} {j : J} {w : A} (hb : D.Below (D.ht j) w) (P : (J → Bool) → Prop) :
    ∑ s : J → Bool, ind (w ∈ D.LR ok x s (D.ht j) ∧ P s) ≤ D.massR ok x w := by
  unfold massR
  exact sum_le_sum fun s _ => ind_imp fun h => (D.stableR ok x s hb (D.bound j).le).mpr h.1

theorem sum_le_massP' {x : Mask A} {j : J} {w : A} (hb : D.Below (D.ht j) w) :
    ∑ s : J → Bool, ind (w ∈ D.LR ok x s (D.ht j)) ≤ D.massR ok x w := by
  unfold massR
  exact sum_le_sum fun s _ => ind_imp fun h => (D.stableR ok x s hb (D.bound j).le).mpr h

omit [Fintype J] in
theorem wmonoP {j : J} {d : A} {f g : Mask A → ℝ} (h : ∀ x, f x ≤ g x) :
    D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * f x)) ≤
      D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * g x)) := by
  apply D.ev_mono 0 (fun _ => fair)
  intro x
  have hw : 0 ≤ (1 - miss d x) * miss (D.mark j) x :=
    mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
  have := mul_le_mul_of_nonneg_left (h x) hw
  calc (1 - miss d x) * (miss (D.mark j) x * f x) = (1 - miss d x) * miss (D.mark j) x * f x := by
        ring
    _ ≤ (1 - miss d x) * miss (D.mark j) x * g x := this
    _ = _ := by ring

/-- **(sig:hom) for unrepresented marks** (Draft 8350, 8365–8370 with the extra equation):
`E(F(p) | [d]_x = 1) ≥ 3/32`, in the form `3 S ≤ 64 E[(1 - miss_d) massR(p)]`, for every slot of
an unrepresented mark, under the test shapes of `accept_unrepP` and claim 3 in estimate form. -/
theorem accept_unrep_homP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (h3 : D.Claim3EstOpen T) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, ∃ mm e, D.Top (D.ht mm) (D.mark j) ∧ D.mark j + D.value mm e ∈ S)
    (hoppl : ∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e)
    (hdel : ∀ mm, D.Top (D.ht mm) (D.mark j) → ∃ e,
      D.Represented (D.mark j + D.value mm e) → D.mark j + D.value mm e ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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

end System
end Reservations.Selection
