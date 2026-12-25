import Reservations.PaperEst

/-!
# Claim 3 of Lemma sig:collapse in estimate form (`Claim3EstOpen` proved)

Draft 8254–8262, 8281–8326. For an unrepresented nonslot `r` of marked top `ht i`, with
`m = top(h_i)` and translates `a_b = r + v_i(b)`, the collapse of `r` is bounded **at each mask**
(averaged over the coins) by `samples · G` for a homogeneous estimate `G` below `ht i` of mean at
most `1/16`:

* basic estimate (`basic_estP`): `2 F(b) ≤ I_o` for the owner `o` of the top of `b`;
* nonslot estimate (`nonslot_estP`): `4 F(a) ≤ I_o (I_{o₁} + I_{o₂})` by (sig:two);
  both are stated with a weight `W` and a bound on `E[W · products]`;
* **case A** (both translates of top at most `m`): `G = (1/8) I_i (N(a_T) + N(a_F))`, each
  product `I_i I_o I_{o'}` of mean `1/8` (fresh bit `m`);
* **case B** (common top `kk > m`), `z = h_i + h_kk`:
  - an exceptional slot point `P_{bc} = v_l(d)` with `h_l = z`: `4 F(r) ≤ I_i I_kk`
    pointwise (`exc_high_ptP`, `exc_eq_ptP` with the test `{h_m, h_i + e_m}`, `exc_low_ptP`;
    the pointwise parts of `exc_highR`, `exc_eqP`, `exc_lowR`), so `G = I_i I_kk / 4`;
  - otherwise each point `P` costs `4 F(P) ≤ N'(P)` with `E[I_i I_kk N'(P)] ≤ 1/4`
    (`point_estP`: basic estimate if `h_o ≠ z`, nonslot estimate if `h_o = z`), and
    `G = (1/16) I_i I_kk Σ_P N'(P)`.

`claim3_estP` gives the family estimate; `claim3EstOpen_ofP` proves `Claim3EstOpen T` from the
`R_i` tests (`hR`).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

variable [Fintype J]

omit [Fintype J] in
theorem E_etaP {K : ℕ} (G : D.HomEstF K) : D.E 0 G.val = D.E 0 (fun x => G.val x) := rfl

/-- Basic estimate with a weight: `2 F(b) ≤ samples · N` with `N = I_o` (or `0`). -/
theorem basic_estP (complete : D.Coordinates) {b : A} (hb0 : b ≠ 0) {K : ℕ}
    (hbK : D.Below K b) (W : Mask A → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ o, D.Top (D.ht o) b → D.E 0 (fun x => W x * miss (D.mark o) x) ≤ c) :
    ∃ N : D.HomEstF K, (∀ x, 2 * D.massR ok x b ≤ samples J * N.val x) ∧
      D.E 0 (fun x => W x * N.val x) ≤ c := by
  obtain ⟨t,ht⟩ := complete b hb0
  have htK : t < K := D.lower_top ht hbK
  cases ho : D.owner t with
  | none =>
    refine ⟨HomEstF.zero D K, fun x => ?_, ?_⟩
    · rw [D.massR_zero_of_unowned ok ht ho x, HomEstF.val_zero]
      norm_num
    · simp only [HomEstF.val_zero, mul_zero, D.E_const]
      exact hc0
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hoK : D.Below K (D.mark o) := fun l hl => D.mark_lower o l (by omega)
    refine ⟨HomEstF.term 1 zero_le_one [D.mark o] (fun v hv => by
      rw [List.mem_singleton] at hv
      rw [hv]
      exact hoK), fun x => ?_, ?_⟩
    · rw [HomEstF.val_term, mprodP_cons, mprodP_nil, one_mul, mul_one]
      have := D.mass_capR ok x o ht
      linarith only [this, mul_comm (miss (D.mark o) x) (samples J)]
    · simp only [HomEstF.val_term, mprodP_cons, mprodP_nil, one_mul, mul_one]
      exact hc o ht

/-- Nonslot estimate with a weight (sig:two): `4 F(a) ≤ samples · N`,
`N = I_o (N₁ + N₂)` with basic estimates `N_f` of the translates. -/
theorem nonslot_estP (complete : D.Coordinates) {a : A} (ha0 : a ≠ 0) (hs : D.Nonslot a)
    {K : ℕ} (haK : D.Below K a) (W : Mask A → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ o o', D.Top (D.ht o) a → D.ht o' < D.ht o →
      D.E 0 (fun x => W x * miss (D.mark o) x * miss (D.mark o') x) ≤ c) :
    ∃ N : D.HomEstF K, (∀ x, 4 * D.massR ok x a ≤ samples J * N.val x) ∧
      D.E 0 (fun x => W x * N.val x) ≤ 2 * c := by
  obtain ⟨t,ht⟩ := complete a ha0
  have htK : t < K := D.lower_top ht haK
  cases ho : D.owner t with
  | none =>
    refine ⟨HomEstF.zero D K, fun x => ?_, ?_⟩
    · rw [D.massR_zero_of_unowned ok ht ho x, HomEstF.val_zero]
      norm_num
    · simp only [HomEstF.val_zero, mul_zero, D.E_const]
      linarith only [hc0]
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hoK : D.Below K (D.mark o) := fun l hl => D.mark_lower o l (by omega)
    have hsub : ∀ f : Bool, ∃ N : D.HomEstF K,
        (∀ x, 2 * D.massR ok x (a + D.value o f) ≤ samples J * N.val x) ∧
        D.E 0 (fun x => W x * miss (D.mark o) x * N.val x) ≤ c := fun f =>
      D.basic_estP ok complete (D.translate_ne hs o f)
        (fun l hl => D.translate o ht f l (by omega)) (fun x => W x * miss (D.mark o) x) hc0
        (fun o' ho' => hc o o' ht (D.lower_top ho' (D.translate o ht f)))
    obtain ⟨N₁,h₁,e₁⟩ := hsub true
    obtain ⟨N₂,h₂,e₂⟩ := hsub false
    refine ⟨(N₁.add N₂).mulMiss (D.mark o) hoK, fun x => ?_, ?_⟩
    · rw [HomEstF.val_mulMiss, HomEstF.val_add]
      have hr := D.recurrenceR ok x o ht
      have hm := (miss_bounds (D.mark o) x).1
      have k1 := h₁ x
      have k2 := h₂ x
      have h3 : miss (D.mark o) x * (2 * D.massR ok x (a + D.value o true) +
          2 * D.massR ok x (a + D.value o false)) ≤
          miss (D.mark o) x * (samples J * N₁.val x + samples J * N₂.val x) :=
        mul_le_mul_of_nonneg_left (by linarith only [k1, k2]) hm
      nlinarith [hr, h3]
    · simp only [HomEstF.val_mulMiss, HomEstF.val_add]
      have e : (fun x => W x * (miss (D.mark o) x * (N₁.val x + N₂.val x))) =
          fun x => W x * miss (D.mark o) x * N₁.val x + W x * miss (D.mark o) x * N₂.val x := by
        funext x
        ring
      rw [e, D.E_add]
      linarith only [e₁, e₂]

/-- Four coin vectors bounded pointwise give the mass bound. -/
theorem four_massP {i kk : J} {r : A} (x : Mask A) {M : ℝ}
    (h : ∀ s, ind (D.FallsR ok x s r) + ind (D.FallsR ok x (flip i s) r) +
      ind (D.FallsR ok x (flip kk s) r) + ind (D.FallsR ok x (flip i (flip kk s)) r) ≤ M) :
    4 * D.massR ok x r ≤ M * samples J := by
  rw [D.mass_four_eq ok i kk x]
  calc _ ≤ ∑ _s : J → Bool, M := sum_le_sum fun s _ => h s
    _ = M * samples J := by rw [sum_const, card_univ, nsmul_eq_mul, samples, mul_comm]

/-- Exceptional slot point, `l > m`, pointwise (the pointwise part of `exc_highR`). -/
theorem exc_high_ptP {i kk ll : J} (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) {b₀ c₀ d₀ : Bool}
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk) {m : ℕ} (hm : D.Top m (D.mark i))
    (hml : m < D.ht ll) (x : Mask A) :
    4 * D.massR ok x r ≤ miss (D.mark i) x * miss (D.mark kk) x * samples J := by
  have hlk := D.hlk_of i kk ll (hrk b₀) hP
  have hbi : D.Below (D.ht ll) (D.mark i) := fun t ht => hm.1 t (by omega)
  have hQ : D.Top (D.ht ll) (D.value ll d₀ + D.mark i) := by
    constructor
    · intro t ht
      rw [map_add,(D.top ll d₀).1 t ht,hbi t (by omega),add_zero]
    · rw [map_add,(D.top ll d₀).2,hbi _ le_rfl,add_zero]
  refine D.four_massP ok (i := i) (kk := kk) x (fun s => ?_)
  refine (D.expose_fourR ok hik hr hrk x s).trans (D.T_le x _ r i kk (fun hi hk => ?_))
  by_cases hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)
  · have h2 := D.cnt_exc ok x s hlk hP hz hzL
    have hQo := D.out_of_skippedR ok x s ll hlk hzL hQ
    rw [show ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) = 0 by simp [ind,hQo]] at h2
    linarith only [h2]
  · exact D.cnt_le_one _ r i kk hi hk (hz ▸ hzL)

/-- Exceptional slot point, `l = m`, pointwise, with the test `{h_m, h_i + e_m}` (the pointwise
part of `exc_eqP`). -/
theorem exc_eq_ptP (T : PaperTests J A) {i kk ll : J} (hik : D.ht kk < D.ht i) {r : A}
    (hr : D.Top (D.ht i) r) (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) {b₀ c₀ d₀ : Bool}
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk)
    (hR : ({D.mark ll, D.mark i + D.value ll true} : Finset A) ∈ T.excl i) (x : Mask A) :
    4 * D.massR (D.paperRule T) x r ≤ miss (D.mark i) x * miss (D.mark kk) x * samples J := by
  have hlk := D.hlk_of i kk ll (hrk b₀) hP
  refine D.four_massP _ (i := i) (kk := kk) x (fun s => ?_)
  set L := D.LR (D.paperRule T) x s (D.ht kk)
  by_cases hbad : D.mark ll ∈ L ∧ D.value ll d₀ + D.mark i ∈ L
  · have hmi : D.mark i + D.value ll true ∈ L := by
      cases d₀
      · have := L.add_mem hbad.2 hbad.1
        rwa [show D.value ll false + D.mark i + D.mark ll = D.mark i + D.value ll true by
          rw [← D.partner ll false]
          calc D.value ll false + D.mark i + (D.value ll false + D.value ll (!false))
              = D.mark i + D.value ll (!false) + (D.value ll false + D.value ll false) := by abel
            _ = D.mark i + D.value ll true := by rw [double_zero,add_zero]; rfl] at this
      · rw [add_comm]
        exact hbad.2
    have blocked : ∀ s', D.LR (D.paperRule T) x s' (D.ht kk) = L →
        ¬D.FallsR (D.paperRule T) x s' r := by
      intro s' hs' hF
      obtain ⟨⟨-,-,hrule⟩,-⟩ := (D.entryR _ x s' i hr).mp hF
      apply hrule.1 _ hR
      intro v hv
      simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl|rfl
      · exact D.LR_mono _ x s' hik.le (hs' ▸ hbad.1)
      · exact D.LR_mono _ x s' hik.le (hs' ▸ hmi)
    have L1 := D.LR_flip_le (D.paperRule T) x s i hik.le
    have L2 := D.LR_flip_le (D.paperRule T) x s kk le_rfl
    have L3 : D.LR (D.paperRule T) x (flip i (flip kk s)) (D.ht kk) = L := by
      rw [D.LR_flip_le _ x _ i hik.le,L2]
    rw [show ind (D.FallsR (D.paperRule T) x s r) = 0 by simp [ind,blocked s rfl],
      show ind (D.FallsR (D.paperRule T) x (flip i s) r) = 0 by simp [ind,blocked _ L1],
      show ind (D.FallsR (D.paperRule T) x (flip kk s) r) = 0 by simp [ind,blocked _ L2],
      show ind (D.FallsR (D.paperRule T) x (flip i (flip kk s)) r) = 0 by
        simp [ind,blocked _ L3]]
    norm_num
    exact mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
  · refine (D.expose_fourR _ hik hr hrk x s).trans (D.T_le x _ r i kk (fun hi hk => ?_))
    by_cases hzL : D.mark ll ∈ L
    · have h2 := D.cnt_exc _ x s hlk hP hz hzL
      have hQo : D.value ll d₀ + D.mark i ∉ D.LR (D.paperRule T) x s (D.ht kk) :=
        fun h => hbad ⟨hzL,h⟩
      rw [show ind (D.value ll d₀ + D.mark i ∈ D.LR (D.paperRule T) x s (D.ht kk)) = 0 by
        simp [ind,hQo]] at h2
      linarith only [h2]
    · exact D.cnt_le_one _ r i kk hi hk (hz ▸ hzL)

/-- Exceptional slot point, `l < m`, pointwise (the pointwise part of `exc_lowR`: the coin sum
of `gexc` is at most `samples` at every mask). -/
theorem exc_low_ptP {i kk ll : J} (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) {b₀ c₀ d₀ : Bool}
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk) {m : ℕ} (hm : D.Top m (D.mark i))
    (hlm : D.ht ll < m) (x : Mask A) :
    4 * D.massR ok x r ≤ miss (D.mark i) x * miss (D.mark kk) x * samples J := by
  have hlk := D.hlk_of i kk ll (hrk b₀) hP
  have hbl : D.Below m (D.mark ll) := fun t ht => D.mark_lower ll t (by omega)
  have ekk : D.mark kk = D.mark i + D.mark ll := by
    rw [hz]
    calc D.mark kk = D.mark kk + (D.mark i + D.mark i) := by rw [double_zero,add_zero]
      _ = D.mark i + (D.mark i + D.mark kk) := by abel
  have hkk : D.Top m (D.mark kk) := by
    rw [ekk]
    constructor
    · intro t ht
      rw [map_add,hm.1 t ht,hbl t (by omega),add_zero]
    · rw [map_add,hm.2,hbl m le_rfl,add_zero]
  have hbv : D.Below m (D.value ll d₀) := fun t ht => (D.top ll d₀).1 t (by omega)
  have hQ : D.Top m (D.value ll d₀ + D.mark i) := by
    constructor
    · intro t ht
      rw [map_add,hbv t (by omega),hm.1 t ht,add_zero]
    · rw [map_add,hbv m le_rfl,hm.2,zero_add]
  have hmk : m < D.ht kk := D.lower_top hkk (D.mark_lower kk)
  have hmn : m < D.n := lt_trans hmk (D.bound kk)
  have hm0 : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x :=
    mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
  cases ho : D.owner m with
  | none =>
    refine D.four_massP ok (i := i) (kk := kk) x (fun s => ?_)
    refine (D.expose_fourR ok hik hr hrk x s).trans (D.T_le x _ r i kk (fun hi hk => ?_))
    by_cases hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)
    · have h2 := D.cnt_exc ok x s hlk hP hz hzL
      have hQo : D.value ll d₀ + D.mark i ∉ D.LR ok x s (D.ht kk) := fun h =>
        D.outsideR ok x s hQ ho ((D.stableR ok x s hQ.1 (by omega)).mpr
          ((D.stableR ok x s hQ.1 (by omega)).mp h))
      rw [show ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) = 0 by
        simp [ind,hQo]] at h2
      linarith only [h2]
    · exact D.cnt_le_one _ r i kk hi hk (hz ▸ hzL)
  | some mm =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hpt : ∀ s, ind (D.FallsR ok x s r) + ind (D.FallsR ok x (flip i s) r) +
        ind (D.FallsR ok x (flip kk s) r) + ind (D.FallsR ok x (flip i (flip kk s)) r) ≤
        miss (D.mark i) x * miss (D.mark kk) x *
          D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) := by
      intro s
      refine (D.expose_fourR ok hik hr hrk x s).trans ?_
      have hz1 : (D.mark ll ∈ D.LR ok x s (D.ht kk)) ↔ (D.mark ll ∈ D.LR ok x s (D.ht ll)) :=
        D.stableR ok x s (D.mark_lower ll) hlk.le
      have hQ1 : (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) ↔
          (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) :=
        D.stableR ok x s hQ.1 (by omega)
      by_cases hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)
      · have h2 := D.cnt_exc ok x s hlk hP hz hzL
        have hzl := hz1.mp hzL
        have hg : D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) =
            2 * ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) := by
          unfold gexc
          rw [show ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) = 0 by simp [ind,hzl],
            show ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) = 1 by simp [ind,hzl],← propext hQ1]
          ring
        rw [hg]
        exact (D.T_le_cnt x _ r i kk).trans (mul_le_mul_of_nonneg_left h2 hm0)
      · have hzl : D.mark ll ∉ D.LR ok x s (D.ht ll) := fun h => hzL (hz1.mpr h)
        have hg : D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) = 1 := by
          unfold gexc
          simp [ind,hzl]
        rw [hg,mul_one]
        exact D.T_le x _ r i kk (fun hi hk => D.cnt_le_one _ r i kk hi hk (hz ▸ hzL))
    have hG : ∑ s : J → Bool, D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1)
        ≤ samples J := by
      have hA : ∀ s, ind (D.mark ll ∈ D.LR ok x (flip mm s) (D.ht ll)) =
          ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) := fun s => by
        rw [D.LR_flip_le ok x s mm (by omega)]
      have hB : ∀ s, ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) +
          ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1)) ≤ 1 := fun s => by
        have e1 : (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) ↔
            D.FallsR ok x s (D.value ll d₀ + D.mark i) :=
          (D.stableR ok x s hQ.1 (by omega)).symm
        have e2 : (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1)) ↔
            D.FallsR ok x (flip mm s) (D.value ll d₀ + D.mark i) :=
          (D.stableR ok x (flip mm s) hQ.1 (by omega)).symm
        rw [propext e1,propext e2]
        exact (D.pair_capR ok x s mm hQ).trans (ind_le_one _)
      have hflip := (flipEquiv mm).sum_comp (fun s =>
        ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) *
          ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)))
      change (∑ s, ind (D.mark ll ∈ D.LR ok x (flip mm s) (D.ht ll)) *
          ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1))) = _ at hflip
      simp only [hA] at hflip
      have hsplit : ∑ s : J → Bool, D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) =
          ∑ s : J → Bool, (ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
            ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) *
              (ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) +
               ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1)))) := by
        unfold gexc
        rw [sum_add_distrib,sum_add_distrib]
        congr 1
        simp only [mul_add,sum_add_distrib]
        rw [hflip]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        ring
      rw [hsplit]
      calc ∑ s : J → Bool, (ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
            ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) *
              (ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) +
               ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1))))
          ≤ ∑ _s : J → Bool, (1 : ℝ) := sum_le_sum fun s _ => by
            have h1 := hB s
            have h0 := ind_nonneg (D.mark ll ∈ D.LR ok x s (D.ht ll))
            have hc : ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
                ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) = 1 := by
              by_cases h : D.mark ll ∈ D.LR ok x s (D.ht ll) <;> simp [ind,h]
            nlinarith
        _ = samples J := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one,samples]
    rw [D.mass_four_eq ok i kk x]
    calc _ ≤ ∑ s : J → Bool, miss (D.mark i) x * miss (D.mark kk) x *
          D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) := sum_le_sum fun s _ => hpt s
      _ = miss (D.mark i) x * miss (D.mark kk) x * ∑ s : J → Bool,
          D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hG hm0

/-- A point `P` below `kk` that is not an exceptional slot: `4 F(P) ≤ samples · N` with
`E[I_i I_kk N] ≤ 1/4` (basic estimate if `h_o ≠ z`; nonslot estimate if `h_o = z`). -/
theorem point_estP (hh : D.Distinct) (complete : D.Coordinates) {i kk : J}
    (hik : D.ht kk < D.ht i) {P : A} (hP0 : P ≠ 0) (hPb : D.Below (D.ht kk) P)
    (hslot : ∀ ll d, P = D.value ll d → D.mark ll ≠ D.mark i + D.mark kk) :
    ∃ N : D.HomEstF (D.ht i), (∀ x, 4 * D.massR ok x P ≤ samples J * N.val x) ∧
      D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * N.val x) ≤ 1/4 := by
  have hPK : D.Below (D.ht i) P := fun l hl => hPb l (by omega)
  have hik' : i ≠ kk := fun e => by rw [e] at hik; exact lt_irrefl _ hik
  obtain ⟨t,ht⟩ := complete P hP0
  have htk : t < D.ht kk := D.lower_top ht hPb
  cases ho : D.owner t with
  | none =>
    refine ⟨HomEstF.zero D _, fun x => ?_, ?_⟩
    · rw [D.massR_zero_of_unowned ok ht ho x, HomEstF.val_zero]
      norm_num
    · simp only [HomEstF.val_zero, mul_zero, D.E_const]
      norm_num
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hoi : i ≠ o := fun e => by rw [e] at hik; omega
    have hok : kk ≠ o := fun e => by rw [e] at htk; exact lt_irrefl _ htk
    by_cases hz : D.mark o = D.mark i + D.mark kk
    · have hns : D.Nonslot P := by
        intro l d e
        have hl : D.ht l = D.ht o := D.unique_top (by rw [e]; exact D.top l d) ht
        have hlo : l = o := D.inj hl
        rw [hlo] at e
        exact hslot o d e hz
      obtain ⟨N,hN,hE⟩ := D.nonslot_estP ok complete hP0 hns hPK
        (fun x => miss (D.mark i) x * miss (D.mark kk) x) (c := 1/8) (by norm_num)
        (fun o₁ o' ho₁ hlt => by
          have h1 : o₁ = o := D.inj (D.unique_top ho₁ ht)
          rw [h1] at hlt ⊢
          have hio' : i ≠ o' := fun e => by rw [e] at hik; omega
          have hko' : kk ≠ o' := fun e => by rw [e] at htk; omega
          have hz' : D.mark o' ≠ D.mark i + D.mark kk := fun e => by
            have := hh.inj (e.trans hz.symm)
            rw [this] at hlt
            exact lt_irrefl _ hlt
          have h3 := D.fair_three hh complete hik' hio' hko' hz'
          have hmono : D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x *
              miss (D.mark o) x * miss (D.mark o') x) ≤
              D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * miss (D.mark o') x) := by
            apply D.ev_mono 0 (fun _ => fair)
            intro x
            have a1 := miss_bounds (D.mark i) x
            have a2 := miss_bounds (D.mark kk) x
            have a3 := miss_bounds (D.mark o) x
            have a4 := miss_bounds (D.mark o') x
            have h0 : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x * miss (D.mark o') x :=
              mul_nonneg (mul_nonneg a1.1 a2.1) a4.1
            have := mul_le_mul_of_nonneg_left a3.2 h0
            linarith only [this]
          linarith only [h3, hmono])
      exact ⟨N, hN, by linarith only [hE]⟩
    · obtain ⟨N,hN,hE⟩ := D.basic_estP ok complete hP0 hPK
        (fun x => miss (D.mark i) x * miss (D.mark kk) x) (c := 1/8) (by norm_num)
        (fun o₁ ho₁ => by
          have h1 : o₁ = o := D.inj (D.unique_top ho₁ ht)
          rw [h1, D.fair_three hh complete hik' hoi hok hz])
      refine ⟨N.smul 2 (by norm_num), fun x => ?_, ?_⟩
      · rw [HomEstF.val_smul]
        have := hN x
        linarith only [this]
      · simp only [HomEstF.val_smul]
        have e : (fun x => miss (D.mark i) x * miss (D.mark kk) x * (2 * N.val x)) =
            fun x => 2 * (miss (D.mark i) x * miss (D.mark kk) x * N.val x) := by
          funext x
          ring
        rw [e, D.E_mul]
        linarith only [hE]

/-- **Claim 3 in estimate form** (Draft 8254–8262, 8281–8326), with the family estimates. -/
theorem claim3_estP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (i : J) {r : A} (hr : D.Top (D.ht i) r) (hs : D.Nonslot r) (hu : ¬D.Represented r) :
    ∃ G : D.HomEstF (D.ht i), (∀ x, D.massR (D.paperRule T) x r ≤ samples J * G.val x) ∧
      16 * D.E 0 G.val ≤ 1 := by
  have hne (b : Bool) : r + D.value i b ≠ 0 := D.translate_ne hs i b
  have hbl (b : Bool) : D.Below (D.ht i) (r + D.value i b) := D.translate i hr b
  have hns (b : Bool) : D.Nonslot (r + D.value i b) := by
    intro k c e
    apply hu
    have hk : D.ht k < D.ht i := D.lower_top (D.top k c) (e ▸ hbl b)
    refine ⟨i,k,b,c,hk,?_⟩
    calc r = r + D.value i b + D.value i b := by rw [add_assoc,double_zero,add_zero]
      _ = D.value k c + D.value i b := by rw [e]
      _ = D.value i b + D.value k c := add_comm _ _
  obtain ⟨m,hm⟩ := complete _ (hh.nz i)
  have hmi : m < D.ht i := D.lower_top hm (D.mark_lower i)
  have hiK : D.Below (D.ht i) (D.mark i) := D.mark_lower i
  obtain ⟨t₁,ht₁⟩ := complete _ (hne true)
  obtain ⟨t₂,ht₂⟩ := complete _ (hne false)
  have hsum : (r + D.value i true) + (r + D.value i false) = D.mark i := by
    rw [add_add_add_comm,double_zero,zero_add]
    exact D.partner i true
  have hsum' : (r + D.value i false) + (r + D.value i true) = D.mark i := by
    rw [add_comm]; exact hsum
  by_cases hA : t₁ ≤ m ∧ t₂ ≤ m
  · -- case A: both translates have top at most `m`
    have hcomp : ∀ b : Bool, (∀ t, D.Top t (r + D.value i b) → t ≤ m) →
        ∃ N : D.HomEstF (D.ht i),
          (∀ x, 4 * D.massR (D.paperRule T) x (r + D.value i b) ≤ samples J * N.val x) ∧
          D.E 0 (fun x => miss (D.mark i) x * N.val x) ≤ 1/4 := by
      intro b hle
      obtain ⟨N,hN,hE⟩ := D.nonslot_estP (D.paperRule T) complete (hne b) (hns b) (hbl b)
        (fun x => miss (D.mark i) x) (c := 1/8) (by norm_num) (fun o o' ho hlt => by
          have hom : D.ht o ≤ m := hle _ ho
          have hio : i ≠ o := fun e => by rw [e] at hmi; omega
          have hio' : i ≠ o' := fun e => by rw [e] at hmi; omega
          have hoo' : o ≠ o' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
          obtain ⟨tq,hto⟩ := complete _ (hh.nz o)
          have hto_lt : tq < m := by have := D.lower_top hto (D.mark_lower o); omega
          have hsumtop : D.Top m (D.mark o + D.mark i) := D.top_add_lt hto hm hto_lt
          have hx : D.mark o' ≠ D.mark i + D.mark o := fun e => by
            have hb' : D.Below m (D.mark o') := fun l hl => D.mark_lower o' l (by omega)
            rw [e, add_comm] at hb'
            have h0 := hb' m le_rfl
            rw [hsumtop.2] at h0
            exact one_ne_zero h0
          rw [D.fair_three hh complete hio hio' hoo' hx])
      exact ⟨N, hN, by linarith only [hE]⟩
    obtain ⟨N₁,h₁,e₁⟩ := hcomp true (fun t ht => (D.unique_top ht ht₁) ▸ hA.1)
    obtain ⟨N₂,h₂,e₂⟩ := hcomp false (fun t ht => (D.unique_top ht ht₂) ▸ hA.2)
    refine ⟨((N₁.add N₂).mulMiss (D.mark i) hiK).smul (1/8) (by norm_num), fun x => ?_, ?_⟩
    · rw [HomEstF.val_smul, HomEstF.val_mulMiss, HomEstF.val_add]
      have hr2 := D.recurrenceR (D.paperRule T) x i hr
      have hm1 := (miss_bounds (D.mark i) x).1
      have k1 := h₁ x
      have k2 := h₂ x
      have h3 : miss (D.mark i) x * (4 * D.massR (D.paperRule T) x (r + D.value i true) +
          4 * D.massR (D.paperRule T) x (r + D.value i false)) ≤
          miss (D.mark i) x * (samples J * N₁.val x + samples J * N₂.val x) :=
        mul_le_mul_of_nonneg_left (by linarith only [k1, k2]) hm1
      nlinarith [hr2, h3]
    · rw [E_etaP]
      simp only [HomEstF.val_smul, HomEstF.val_mulMiss, HomEstF.val_add]
      have e : (fun x => 1/8 * (miss (D.mark i) x * (N₁.val x + N₂.val x))) =
          fun x => 1/8 * (miss (D.mark i) x * N₁.val x) + 1/8 * (miss (D.mark i) x * N₂.val x) := by
        funext x
        ring
      rw [e, D.E_add, D.E_mul, D.E_mul]
      linarith only [e₁, e₂]
  · -- case B: common top `kk > m`
    have heq : t₁ = t₂ := by
      by_contra hne'
      apply hA
      rcases Nat.lt_or_gt_of_ne hne' with h|h
      · have := D.unique_top (hsum ▸ D.top_add_lt ht₁ ht₂ h) hm
        exact ⟨by omega,by omega⟩
      · have := D.unique_top (hsum' ▸ D.top_add_lt ht₂ ht₁ h) hm
        exact ⟨by omega,by omega⟩
    subst heq
    cases hk : D.owner t₁ with
    | none =>
      refine ⟨HomEstF.zero D _, fun x => ?_, ?_⟩
      · rw [HomEstF.val_zero, mul_zero]
        have hr2 := D.recurrenceR (D.paperRule T) x i hr
        rw [D.massR_zero_of_unowned _ ht₁ hk x, D.massR_zero_of_unowned _ ht₂ hk x] at hr2
        linarith only [hr2]
      · rw [E_etaP]
        simp only [HomEstF.val_zero, D.E_const]
        norm_num
    | some kk =>
      obtain rfl := (D.owner_eq _ _).mp hk
      have hki : D.ht kk < D.ht i := D.lower_top ht₁ (hbl true)
      have hik' : i ≠ kk := fun e => by rw [e] at hki; exact lt_irrefl _ hki
      have htb : ∀ b, D.Top (D.ht kk) (r + D.value i b) := fun b => by
        cases b
        · exact ht₂
        · exact ht₁
      have hkK : D.Below (D.ht i) (D.mark kk) := fun l hl => D.mark_lower kk l (by omega)
      by_cases hex : ∃ (b c : Bool) (ll : J) (d : Bool),
          r + D.value i b + D.value kk c = D.value ll d ∧ D.mark ll = D.mark i + D.mark kk
      · -- an exceptional slot point: `4 F(r) ≤ I_i I_kk` pointwise
        obtain ⟨b₀,c₀,ll,d₀,hP,hz⟩ := hex
        have hpt4 : ∀ x, 4 * D.massR (D.paperRule T) x r ≤
            miss (D.mark i) x * miss (D.mark kk) x * samples J := by
          intro x
          rcases lt_trichotomy m (D.ht ll) with h|h|h
          · exact D.exc_high_ptP _ hki hr htb hP hz hm h x
          · exact D.exc_eq_ptP T hki hr htb hP hz (hR i ll (h ▸ hm)) x
          · exact D.exc_low_ptP _ hki hr htb hP hz hm h x
        refine ⟨HomEstF.term (1/4) (by norm_num) [D.mark i, D.mark kk] (fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl|rfl
          · exact hiK
          · exact hkK), fun x => ?_, ?_⟩
        · rw [HomEstF.val_term, mprodP_cons, mprodP_cons, mprodP_nil, mul_one]
          have := hpt4 x
          nlinarith [this]
        · rw [E_etaP]
          simp only [HomEstF.val_term, mprodP_cons, mprodP_nil, mul_one]
          rw [D.E_mul, D.fair_two hh complete hik']
          norm_num
      · -- no exceptional slot point: each point costs `1/64`
        push Not at hex
        have hpt (b c : Bool) : r + D.value i b + D.value kk c ≠ 0 := by
          intro e
          apply hu
          refine ⟨i,kk,b,c,hki,?_⟩
          calc r = (r + D.value i b + D.value kk c) + (D.value i b + D.value kk c) := by
                rw [add_assoc r (D.value i b) (D.value kk c),add_assoc,double_zero,add_zero]
            _ = D.value i b + D.value kk c := by rw [e,zero_add]
        have hpts : ∀ b c, ∃ N : D.HomEstF (D.ht i),
            (∀ x, 4 * D.massR (D.paperRule T) x (r + D.value i b + D.value kk c) ≤
              samples J * N.val x) ∧
            D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * N.val x) ≤ 1/4 :=
          fun b c => D.point_estP _ hh complete hki (hpt b c) (D.translate kk (htb b) c)
            (fun ll d e => hex b c ll d e)
        obtain ⟨N₁,h₁,e₁⟩ := hpts true true
        obtain ⟨N₂,h₂,e₂⟩ := hpts true false
        obtain ⟨N₃,h₃,e₃⟩ := hpts false true
        obtain ⟨N₄,h₄,e₄⟩ := hpts false false
        refine ⟨((((N₁.add N₂).add (N₃.add N₄)).mulMiss (D.mark kk) hkK).mulMiss (D.mark i)
          hiK).smul (1/16) (by norm_num), fun x => ?_, ?_⟩
        · rw [HomEstF.val_smul, HomEstF.val_mulMiss, HomEstF.val_mulMiss, HomEstF.val_add,
            HomEstF.val_add, HomEstF.val_add]
          have e1 := D.recurrenceR (D.paperRule T) x i hr
          have e2 := D.recurrenceR (D.paperRule T) x kk (htb true)
          have e3 := D.recurrenceR (D.paperRule T) x kk (htb false)
          have mi := (miss_bounds (D.mark i) x).1
          have mk := (miss_bounds (D.mark kk) x).1
          have h2' := mul_le_mul_of_nonneg_left e2 mi
          have h3' := mul_le_mul_of_nonneg_left e3 mi
          have hp : miss (D.mark i) x * (miss (D.mark kk) x *
              (4 * D.massR (D.paperRule T) x (r + D.value i true + D.value kk true) +
                4 * D.massR (D.paperRule T) x (r + D.value i true + D.value kk false) +
                (4 * D.massR (D.paperRule T) x (r + D.value i false + D.value kk true) +
                4 * D.massR (D.paperRule T) x (r + D.value i false + D.value kk false)))) ≤
              miss (D.mark i) x * (miss (D.mark kk) x *
                (samples J * N₁.val x + samples J * N₂.val x +
                  (samples J * N₃.val x + samples J * N₄.val x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by linarith only [h₁ x, h₂ x, h₃ x, h₄ x]) mk) mi
          nlinarith [e1, h2', h3', hp]
        · rw [E_etaP]
          simp only [HomEstF.val_smul, HomEstF.val_mulMiss, HomEstF.val_add]
          have e : (fun x => 1/16 * (miss (D.mark i) x * (miss (D.mark kk) x *
              (N₁.val x + N₂.val x + (N₃.val x + N₄.val x))))) =
              fun x => 1/16 * (miss (D.mark i) x * miss (D.mark kk) x * N₁.val x) +
                1/16 * (miss (D.mark i) x * miss (D.mark kk) x * N₂.val x) +
                1/16 * (miss (D.mark i) x * miss (D.mark kk) x * N₃.val x) +
                1/16 * (miss (D.mark i) x * miss (D.mark kk) x * N₄.val x) := by
            funext x
            ring
          rw [e, D.E_add, D.E_add, D.E_add, D.E_mul, D.E_mul, D.E_mul, D.E_mul]
          linarith only [e₁, e₂, e₃, e₄]

/-- **`Claim3EstOpen` holds** for the paper's rule, given the tests `{h_m, h_i + e_m}` of
`R_i` at every marked top (Draft 8204–8205). -/
theorem claim3EstOpen_ofP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i) :
    D.Claim3EstOpen T := by
  intro i r hr hs hu
  obtain ⟨G,hG,hE⟩ := D.claim3_estP hh complete T hR i hr hs hu
  have e : G.toP.val = G.val := funext (HomEstF.toP_val G)
  refine ⟨G.toP, fun x => ?_, ?_⟩
  · rw [e]
    exact hG x
  · rw [e]
    exact hE

/-- `Claim3EstOpen` for every rule of a family with `DescentA`. -/
theorem claim3EstOpen_descP (hh : D.Distinct) (complete : D.Coordinates)
    {T : PaperTests J A} (P : D.DescentA T) : D.Claim3EstOpen T :=
  D.claim3EstOpen_ofP hh complete T P.hR

/-- **(sig:hom) for every slot, unconditionally** (no open statement): `homAll_ofP` with
`Claim3EstOpen` discharged by `claim3EstOpen_descP`. -/
theorem homAll_descP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b)
    (j : J) (b : Bool) {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    D.HomBoundP w Tf j b d :=
  D.homAll_ofP hh complete w Tf hw hsum P (fun ω => D.claim3EstOpen_descP hh complete (P ω))
    hsingle hdouble hunrep j b hd hd0 hdj

end System
end Reservations.Selection
