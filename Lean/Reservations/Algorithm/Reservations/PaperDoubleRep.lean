import Reservations.PaperDouble

/-!
# sig:accept, part 7: double marks whose witnesses form a representation `u + A`

`h_j = u + A = u' + B` with witnesses `⊆ {u, A}` and remaining opposite tests (Draft
8385–8421). The witness designations cost `7/16`; `R_j` needs `F(A)`, hence lies in them;
each remaining test costs at most `3/64` outside them:

* `t > m`: `opp_highR` (unchanged from the single case);
* tests forcing `u` or `A`: nothing;
* `t < m` (`opp_low_doubleP`, Draft 8413–8421): the event needs `S_{u'} F(B + b)`. For
  `t ≤ top(h_m)` the nonslot estimate (`fresh_childR`) with the fresh bit of `h_j` gives
  `1/32`. Otherwise adding `b` cannot work, since `F(B)` together with the addition of `u'`
  would put `h_j = u' + B` in `L` by (sig:product); so the event needs
  `S_{u'} S_{b'} F(B + h_t)`, again `1/32`.

A test `c` at `t = m` is `u` (forcing `A`) or `u'`, and `c = B` gives `h_j + B = u'`; both
`u'` and `B` would be forced witnesses, so neither is a remaining test when the witnesses are
`u, A` (hypothesis shape of `accept_double_repP`).

* `pair_nonslotP`: a nonzero sum of two slots is a nonslot.
* `accept_double_repP`: `AcceptBound ≥ 15/128`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem top_eqP {y : A} {a c : ℕ} (h1 : D.Top a y) (h2 : D.Top c y) : a = c := by
  have e1 := D.lower_top h1 h2.1
  have e2 := D.lower_top h2 h1.1
  omega

/-- A nonzero sum of two slots is a nonslot. -/
theorem pair_nonslotP (hh : D.Distinct) {qb t : J} {bb e : Bool}
    (h0 : D.value qb bb + D.value t e ≠ 0) : D.Nonslot (D.value qb bb + D.value t e) := by
  have hpart : ∀ (k l : J) (c d f : Bool), D.value k c = D.value l f + D.value k d → False := by
    intro k l c d f h
    have h' : D.value l f = D.value k c + D.value k d := by
      rw [h,add_assoc,double_zero,add_zero]
    by_cases hcd : c = d
    · rw [hcd,double_zero] at h'
      have := (D.top l f).2
      rw [h',map_zero] at this
      exact zero_ne_one this
    · rw [bool_neP hcd,add_comm,D.partner] at h'
      exact hh.sep k l f h'.symm
  intro k c h
  by_cases hqt : qb = t
  · subst hqt
    by_cases he : e = bb
    · subst he
      exact h0 (double_zero _)
    · rw [bool_neP he,D.partner] at h
      exact hh.sep _ k c h
  · have hne : D.ht qb ≠ D.ht t := fun h' => hqt (D.inj h')
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hY : D.Top (D.ht t) (D.value qb bb + D.value t e) := by
        constructor
        · intro l hl
          rw [map_add,(D.top qb bb).1 l (by omega),(D.top t e).1 l hl,add_zero]
        · rw [map_add,(D.top qb bb).1 _ (by omega),(D.top t e).2,zero_add]
      rw [h] at hY
      obtain rfl := D.inj (D.top_eqP (D.top k c) hY)
      exact hpart _ _ _ _ _ h.symm
    · have hY : D.Top (D.ht qb) (D.value qb bb + D.value t e) := by
        constructor
        · intro l hl
          rw [map_add,(D.top qb bb).1 l hl,(D.top t e).1 l (by omega),add_zero]
        · rw [map_add,(D.top qb bb).2,(D.top t e).1 _ (by omega),add_zero]
      rw [h] at hY
      obtain rfl := D.inj (D.top_eqP (D.top k c) hY)
      exact hpart k t c bb e (by rw [← h]; abel)

/-- Union bound for a double mark whose witnesses lie in `{u, A}`: an exclusion is a witness
designation `S_u ∨ S_A`, or a remaining test outside it. -/
theorem excl_double_repP (hh : D.Distinct) (T : PaperTests J A) (Δ : D.DescentM)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J} {bu ba bb : Bool}
    (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value qa ba}) (x : Mask A) (s : J → Bool) :
    ind (D.ExclAt (D.paperRule T) x s j b) ≤
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)) +
      ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) := by
  obtain ⟨hm,hab⟩ := D.double_lowerP hh hqa hA hB
  have hqab : D.ht qa ≠ D.ht qb := fun h => hab (D.inj h)
  have hnn : 0 ≤ ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
      ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) :=
    sum_nonneg fun c _ => ind_nonneg _
  have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
  by_cases hw : (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)
  · rw [ind_oneP hw]
    linarith only [hnn,h1]
  · have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
      intro h
      have hr : D.value mo bu + D.value qa ba ∈ Δ.H := hA ▸ Δ.marks j
      apply D.double_survivesM x s Δ T hopp bu ba bb hqa hqb hr (hA.symm.trans hB)
      rw [← hA]
      exact D.LR_mono _ x s (D.bound j).le h
    by_cases hE : D.ExclAt (D.paperRule T) x s j b
    · obtain ⟨c,hc,hO⟩ : ∃ c ∈ T.opp j b, D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) := by
        rcases hE with h|h
        · exact absurd h hmj'
        · simp only [paperRule,not_and_or,not_forall,not_not] at h
          rcases h with ⟨S',hS',hsub⟩|⟨w',hw',hwL⟩|⟨c,hc,hcm⟩
          · exfalso
            have hmL : D.FallsR (D.paperRule T) x s (D.mark mo) :=
              D.LR_mono _ x s (D.bound j).le (hsub (Finset.mem_coe.mpr (hexcl S' hS')))
            have hFA : D.FallsR (D.paperRule T) x s (D.value qa ba) := by
              rcases lt_or_gt_of_ne hqab with hlt|hlt
              · have hr : D.value qb bb + D.value qa ba ∈ Δ.H := by
                  rw [add_comm,← hm]
                  exact Δ.marks mo
                exact ((D.productM x s Δ T hopp bb ba hlt hr).mp
                  (by rw [add_comm,← hm]; exact hmL)).2
              · have hr : D.value qa ba + D.value qb bb ∈ Δ.H := by
                  rw [← hm]
                  exact Δ.marks mo
                exact ((D.productM x s Δ T hopp ba bb hlt hr).mp (by rw [← hm]; exact hmL)).1
            exact hw (Or.inr (D.falls_designP _ hFA))
          · exfalso
            have hF : D.FallsR (D.paperRule T) x s w' := D.LR_mono _ x s (D.bound j).le hwL
            have hw'' := hwit hw'
            simp only [Finset.mem_insert,Finset.mem_singleton] at hw''
            rcases hw'' with rfl|rfl
            · exact hw (Or.inl (D.falls_designP _ hF))
            · exact hw (Or.inr (D.falls_designP _ hF))
          · exact ⟨c,hc,hcm⟩
      have h2 := Finset.single_le_sum (f := fun c => ind ((D.mark j + c ∈
        D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))))
        (fun c _ => ind_nonneg _) hc
      have h3 : ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) = 1 :=
        ind_oneP ⟨⟨hO,hmj'⟩,hw⟩
      rw [ind_zeroP hw]
      linarith only [h1,h2,h3]
    · rw [ind_zeroP hE]
      linarith only [hnn,ind_nonneg ((x (D.mark mo) = 0 ∧ s mo = bu) ∨
        (x (D.mark qa) = 0 ∧ s qa = ba))]

variable [Fintype J]

theorem mass_halfP (complete : D.Coordinates) (x : Mask A) {a : A} (ha : a ≠ 0) :
    2 * D.massR ok x a ≤ samples J := by
  have hS := samples_pos (J := J)
  obtain ⟨l,hl⟩ := complete a ha
  cases ho : D.owner l with
  | none =>
    rw [D.massR_zero_of_unowned ok hl ho x]
    linarith only [hS]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have h1 := D.mass_capR ok x ll hl
    have h2 := (miss_bounds (D.mark ll) x).2
    nlinarith

/-- The remaining test below `m` for a double mark with witnesses `u, A`: conditional cost at
most `1/32` (Draft 8413–8421). -/
theorem opp_low_doubleP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j mo qa qb t : J}
    {bu ba bb e : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (htm : D.ht t < D.ht mo) (hY0 : D.value qb bb + D.value t e ≠ 0) :
    128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
      3 * samples J := by
  set ok := D.paperRule T with hok
  have hS := samples_pos (J := J)
  obtain ⟨hm,hab⟩ := D.double_lowerP hh hqa hA hB
  have hqab : D.ht qa ≠ D.ht qb := fun h => hab (D.inj h)
  have hbq : D.Below (D.ht mo) (D.value qa ba) := fun l hl => (D.top qa ba).1 l (by omega)
  have hbt : D.Below (D.ht mo) (D.value t e) := fun l hl => (D.top t e).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hA]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjt : j ≠ t := fun h => by rw [h] at hmj; omega
  have hmt : mo ≠ t := fun h => by rw [h] at htm; exact lt_irrefl _ htm
  have hw : D.Top (D.ht mo) (D.mark j + D.value t e) := by
    constructor
    · intro l hl
      rw [map_add,htop.1 l hl,hbt l (by omega),add_zero]
    · rw [map_add,htop.2,hbt _ le_rfl,add_zero]
  set Y := D.value qb bb + D.value t e with hYdef
  have hYb : D.Below (D.ht mo) Y := D.below_add (fun l hl => (D.top qb bb).1 l (by omega)) hbt
  have hwY : D.mark j + D.value t e + D.value mo (!bu) = Y := by
    rw [hB,hYdef]
    calc D.value mo (!bu) + D.value qb bb + D.value t e + D.value mo (!bu)
        = D.value qb bb + D.value t e + (D.value mo (!bu) + D.value mo (!bu)) := by abel
      _ = D.value qb bb + D.value t e := by rw [double_zero,add_zero]
  -- the event needs `S_{u'}`, `F Y`, the actual addition of `u'`, and `h_j ∉ L`
  have hstep : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) ≤
      miss (D.mark mo) x * (ind (s mo = !bu) * ind (D.FallsR ok x s Y ∧
        D.FallsR ok x s (D.value mo (!bu)) ∧ D.mark j ∉ D.LR ok x s (D.ht j))) := by
    intro x s
    by_cases h : (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))
    · obtain ⟨⟨h1,h2⟩,hW⟩ := h
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s mo hw).mp (D.LR_mono ok x s (D.bound j).le h1)
      have hsm : s mo = !bu := bool_neP fun h' => hW (Or.inl ⟨hal.1,h'⟩)
      rw [hsm,hwY] at hmem
      have hFY : D.FallsR ok x s Y := (D.stableR ok x s hYb (D.bound mo).le).mpr hmem
      have hFu : D.FallsR ok x s (D.value mo (!bu)) :=
        (D.slotR_iff ok x s mo (!bu)).mpr ⟨hal,hsm⟩
      exact (ind_le_one _).trans (le_of_eq (by simp [ind,miss,hal.1,hsm,hFY,hFu,h2]))
    · rw [ind_zeroP h]
      exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  obtain ⟨l,hl⟩ := complete Y hY0
  have hlm : l < D.ht mo := D.lower_top hl hYb
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) ≤ 0 := by
      intro x
      have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hstep x s
      simp only [show ∀ s, ind (D.FallsR ok x s Y ∧ D.FallsR ok x s (D.value mo (!bu)) ∧
        D.mark j ∉ D.LR ok x s (D.ht j)) = 0 from fun s =>
          ind_zeroP fun h => D.outsideR ok x s hl ho h.1,mul_zero,sum_const_zero] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 h1
    have he := D.ev_mono 0 (fun _ => fair) D.n hzero
    change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at he
    rw [D.E_const] at he
    linarith only [he,hS]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    obtain ⟨n',hn'⟩ := complete _ (hh.nz mo)
    -- `top(h_m) = max(q_A, q_B) ≥ q_B`
    have hqbn : D.ht qb ≤ n' := by
      by_contra hlt
      have hlt' : n' < D.ht qb := not_le.mp hlt
      rcases lt_or_gt_of_ne hqab with h|h
      · have h1 := hn'.1 (D.ht qb) (by omega)
        rw [hm,map_add,(D.top qa ba).1 _ (by omega),(D.top qb bb).2,zero_add] at h1
        exact one_ne_zero h1
      · have h1 := hn'.1 (D.ht qa) (by omega)
        rw [hm,map_add,(D.top qa ba).2,(D.top qb bb).1 _ (by omega),add_zero] at h1
        exact one_ne_zero h1
    by_cases htn : D.ht t ≤ n'
    · -- nonslot estimate at the fresh bit of `h_m`, then the fresh bit of `h_j`
      have hYn : D.Below (n' + 1) Y :=
        D.below_add (fun l' hl' => (D.top qb bb).1 l' (by omega))
          (fun l' hl' => (D.top t e).1 l' (by omega))
      have hle : ∀ t', D.Top t' Y → t' ≤ n' := fun t' ht' => by
        have := D.lower_top ht' hYn
        omega
      have h16 := D.fresh_childR ok hh complete mo hn' hY0 (D.pair_nonslotP hh hY0) hle
      have hEm : D.Earlier (D.ht mo) (fun x => D.massR ok x Y) :=
        D.earlier_mono (D.earlier_massR ok ll hl) hlm.le
      have hEf : D.Earlier (D.ht mo) (fun x => miss (D.mark mo) x * D.massR ok x Y) := by
        intro l' hl' x
        have h1 := hEm l' hl' x
        have h2 : miss (D.mark mo) (x + D.test l') = miss (D.mark mo) x := by
          simp only [miss,LinearMap.add_apply,D.mark_lower mo l' hl',add_zero]
        simp only [] at h1 ⊢
        rw [h1,h2]
      have hpt : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) ≤
          1/2 * (miss (D.mark j) x * (miss (D.mark mo) x * D.massR ok x Y)) := by
        intro x
        have h1 : ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) ≤
            miss (D.mark mo) x * (D.massR ok x Y / 2) := by
          refine (sum_le_sum fun s _ => (hstep x s).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ind_imp fun h => h.1) (ind_nonneg _))
            (miss_bounds _ x).1)).trans (le_of_eq ?_)
          rw [← mul_sum,coin_avgP mo (!bu) (fun s => ind (D.FallsR ok x s Y))
            (fun s => by simp only [D.flip_lowerR ok x s mo hYb])]
          rfl
        have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
        linarith only [h2]
      have he := D.ev_mono 0 (fun _ => fair) D.n hpt
      change D.E 0 _ ≤ D.E 0 (fun x => 1/2 * (miss (D.mark j) x *
        (miss (D.mark mo) x * D.massR ok x Y))) at he
      rw [D.E_mul,D.fair_draw htop (D.bound mo) hEf] at he
      linarith only [he,h16,hS]
    · -- `t` above `top(h_m)`: `F(B) = 0` on the event, so `S_{b'} F(B + h_t)`
      have hnt : n' < D.ht t := not_le.mp htn
      have hBt : D.Below (D.ht t) (D.value qb bb) := fun l' hl' => (D.top qb bb).1 l' (by omega)
      have hYt : D.Top (D.ht t) Y := by
        constructor
        · intro l' hl'
          rw [hYdef,map_add,hBt l' (by omega),(D.top t e).1 l' hl',add_zero]
        · rw [hYdef,map_add,hBt _ le_rfl,(D.top t e).2,zero_add]
      have hZ0 : D.value qb bb + D.mark t ≠ 0 := by
        intro h0
        apply hh.sep t qb bb
        calc D.mark t = D.value qb bb + D.value qb bb + D.mark t := by rw [double_zero,zero_add]
          _ = D.value qb bb := by rw [add_assoc,h0,add_zero]
      have hZb : D.Below (D.ht t) (D.value qb bb + D.mark t) := D.below_add hBt (D.mark_lower t)
      have hYZ : Y + D.value t (!e) = D.value qb bb + D.mark t := by
        rw [hYdef,add_assoc,D.partner]
      have hYB : Y + D.value t e = D.value qb bb := by
        rw [hYdef,add_assoc,double_zero,add_zero]
      have hstep2 : ∀ x s, ind (D.FallsR ok x s Y ∧ D.FallsR ok x s (D.value mo (!bu)) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ≤
          miss (D.mark t) x * (ind (s t = !e) *
            ind (D.FallsR ok x s (D.value qb bb + D.mark t))) := by
        intro x s
        by_cases h : D.FallsR ok x s Y ∧ D.FallsR ok x s (D.value mo (!bu)) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)
        · obtain ⟨hFY,hFu,hnj⟩ := h
          obtain ⟨hal,hmem⟩ := (D.entryR ok x s t hYt).mp hFY
          have hst : s t = !e := bool_neP fun h' => by
            rw [h',hYB] at hmem
            have hFB : D.FallsR ok x s (D.value qb bb) :=
              (D.stableR ok x s hBt (D.bound t).le).mpr hmem
            have hr : D.value mo (!bu) + D.value qb bb ∈ Δ.H := hB ▸ Δ.marks j
            have hFj := (D.productM x s Δ T hopp (!bu) bb hqb hr).mpr ⟨hFu,hFB⟩
            rw [← hB] at hFj
            exact hnj ((D.stableR ok x s (D.mark_lower j) (D.bound j).le).mp hFj)
          rw [hst,hYZ] at hmem
          have hFZ : D.FallsR ok x s (D.value qb bb + D.mark t) :=
            (D.stableR ok x s hZb (D.bound t).le).mpr hmem
          exact (ind_le_one _).trans (le_of_eq (by simp [ind,miss,hal.1,hst,hFZ]))
        · rw [ind_zeroP h]
          exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
      have hpt : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) ≤
          samples J / 8 * (miss (D.mark j) x * miss (D.mark mo) x * miss (D.mark t) x) := by
        intro x
        have h1 : ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) ≤
            miss (D.mark mo) x * (miss (D.mark t) x *
              (D.massR ok x (D.value qb bb + D.mark t) / 4)) := by
          refine (sum_le_sum fun s _ => (hstep x s).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hstep2 x s) (ind_nonneg _))
            (miss_bounds _ x).1)).trans (le_of_eq ?_)
          have e1 : ∀ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) *
              (miss (D.mark t) x * (ind (s t = !e) *
                ind (D.FallsR ok x s (D.value qb bb + D.mark t))))) =
              miss (D.mark mo) x * miss (D.mark t) x * (ind (s mo = !bu) * (ind (s t = !e) *
                ind (D.FallsR ok x s (D.value qb bb + D.mark t)))) := fun s => by ring
          rw [sum_congr rfl fun s _ => e1 s,← mul_sum,
            coin_avgP mo (!bu) (fun s => ind (s t = !e) *
              ind (D.FallsR ok x s (D.value qb bb + D.mark t)))
              (fun s => by simp only [show (flip mo s) t = s t by simp [flip,hmt.symm],
                D.flip_lowerR ok x s mo (fun l' hl' => hZb l' (by omega))]),
            coin_avgP t (!e) (fun s => ind (D.FallsR ok x s (D.value qb bb + D.mark t)))
              (fun s => by simp only [D.flip_lowerR ok x s t hZb])]
          unfold massR
          ring
        have hcap := D.mass_halfP ok complete x hZ0
        have mj := (miss_bounds (D.mark j) x).1
        have mm := (miss_bounds (D.mark mo) x).1
        have mt := (miss_bounds (D.mark t) x).1
        have h2 : miss (D.mark mo) x * (miss (D.mark t) x *
            (D.massR ok x (D.value qb bb + D.mark t) / 4)) ≤
            miss (D.mark mo) x * (miss (D.mark t) x * (samples J / 8)) := by
          apply mul_le_mul_of_nonneg_left _ mm
          apply mul_le_mul_of_nonneg_left _ mt
          linarith only [hcap]
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) mj
        linarith only [h3]
      have he := D.ev_mono 0 (fun _ => fair) D.n hpt
      change D.E 0 _ ≤ D.E 0 (fun x => samples J / 8 * (miss (D.mark j) x *
        miss (D.mark mo) x * miss (D.mark t) x)) at he
      rw [D.E_mul,D.fair_three hh complete hjm hjt hmt (D.ne_sum_top htop (D.mark_lower mo)
        (fun l' hl' => D.mark_lower t l' (by omega)))] at he
      linarith only [he,hS]

/-- `AcceptBound` for a double mark whose witnesses lie in the representation `{u, A}`, with
remaining tests above `m`, forcing a witness, or below `m` and different from `B`
(Draft 8385–8421, 8435–8437): `7/16 + 2 · 3/64 = 17/32`. -/
theorem accept_double_repP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value qa ba})
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qa ba) := fun l hl => (D.top qa ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hA]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hmq : mo ≠ qa := fun h => by rw [h] at hqa; exact lt_irrefl _ hqa
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjq : j ≠ qa := fun h => by rw [h] at hmj; omega
  have he : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
      D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)) +
        ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_sum,sum_comm,← mul_add,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
      D.excl_double_repP hh T Δ hopp j b hqa hqb hA hB hexcl hwit x s) (miss_bounds _ x).1
  rw [D.E_add,D.E_sum] at he
  have hw7 := D.witness_designR hh complete bu ba hmq hjm hjq
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
      3 * samples J / 64 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
        ∑ c ∈ T.opp j b, 3 * samples J / 128 :=
      Finset.sum_le_sum fun c hc => by
        have hc' : 128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
              ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
            3 * samples J := by
          rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|⟨t,e,htm,rfl,hY0⟩
          · exact D.opp_highR _ hh complete hqa hA hmt htj
          · have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
                ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                  D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
                  ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) = 0 := by
              intro x
              rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero]
            simp only [hzero,D.E_const]
            linarith only [hS]
          · exact D.opp_low_doubleP hh complete T Δ hopp hqa hqb hA hB htm hY0
        linarith only [hc']
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 3 * samples J / 128)
    linarith only [h1,h4]
  rw [D.picked_exclR _ hh complete j b]
  have hdiv : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) / (2 * samples J) ≤ 17/128 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,hw7,hsumopp]
  linarith only [hdiv]

end System
end Reservations.Selection
