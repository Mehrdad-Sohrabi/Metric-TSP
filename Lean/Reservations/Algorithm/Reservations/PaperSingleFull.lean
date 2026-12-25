import Reservations.PaperSingleLow

/-!
# sig:accept, part 4: single representation closes `Z = 0` and the unrepresented `t = m` case

`h_j = u + A` with `u = v_mo(bu)` at `m`, `A = v_qo(ba)` at `q < m`, and `h_j` **single**
(`¬Double j`).

* `single_Z_ne_zero`: for a lower slot `b` at `t < m`, `Z = h_m + A + b ≠ 0`. If `Z = 0`, then
  `h_j = u' + b` would be a second representation with the opposite slot at `m`. This is the
  coordinator's argument, formalized with Lean's `Double`. It discharges the side condition of
  `opp_lowR` that the draft asserts without proof at 8381.
* `single_nonslot`: `h_m + A` is a nonslot.
* `opp_partner_unrepP`: `t = m`, `c = u'`, with `h_m + A` unrepresented (Draft 8377–8380).
  Split on `top(h_m)` against `q`:
  - `top(h_m) ≥ q`: the bit of `h_m` is fresh for `F(h_m + A)`, so the saving `1 - S_u` costs a
    quarter. Claim 3 (`unrep_sixteenthP`) gives `1/16`, hence `3/64`. Claim 3 in estimate form
    is not needed.
  - `top(h_m) < q`: outside `W`, collapse needs `S_{A'}` and `F(h_m + h_q)`. The basic
    estimate with the saving gives `3/64` directly.
* `accept_single_fullP`: `AcceptBound` for every single mark whose opposite tests contain no
  special test `Z = A'`. The test `c = u'` is covered whether or not `h_m + A` is represented,
  given the adjoin rule `Represented (h_j + u') → h_j + u' ∈ H⁺` (Draft 8070–8072).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

/-- In the single case `Z = h_m + A + b ≠ 0` for a lower slot `b` below `m`. -/
theorem single_Z_ne_zero {j mo qo t : J} {bu ba e : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hsingle : ¬D.Double j)
    (htm : D.ht t < D.ht mo) : D.mark mo + D.value qo ba + D.value t e ≠ 0 := by
  intro hZ
  apply hsingle
  refine ⟨mo,qo,t,bu,ba,e,hqm,htm,hrep,?_⟩
  have hb : D.value t e = D.mark mo + D.value qo ba := by
    calc D.value t e = D.mark mo + D.value qo ba + D.value t e + (D.mark mo + D.value qo ba) := by
          rw [add_comm (D.mark mo + D.value qo ba) (D.value t e),add_assoc,double_zero,add_zero]
      _ = D.mark mo + D.value qo ba := by rw [hZ,zero_add]
  rw [hrep,hb,← D.partner mo bu]
  calc D.value mo bu + D.value qo ba
      = D.value mo bu + D.value qo ba + (D.value mo (!bu) + D.value mo (!bu)) := by
        rw [double_zero,add_zero]
    _ = D.value mo (!bu) + (D.value mo bu + D.value mo (!bu) + D.value qo ba) := by abel

/-- In the single case `h_m + A` is a nonslot. -/
theorem single_nonslot {j mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hsingle : ¬D.Double j) :
    D.Nonslot (D.mark mo + D.value qo ba) := by
  intro t e h
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun l hl => (D.top qo ba).1 l (by omega)
  have hb : D.Below (D.ht mo) (D.value t e) := h ▸ D.below_add (D.mark_lower mo) hbq
  have htm : D.ht t < D.ht mo := D.lower_top (D.top t e) hb
  apply D.single_Z_ne_zero hqm hrep hsingle htm (e := e)
  rw [h,double_zero]

variable [Fintype J]

/-- `t = m`, `c = u'`, `h_m + A` unrepresented (Draft 8377–8380). -/
theorem opp_partner_unrepP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    {j mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hsingle : ¬D.Double j)
    (hun : ¬D.Represented (D.mark mo + D.value qo ba)) :
    128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
      3 * samples J := by
  set ok := D.paperRule T
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjq : j ≠ qo := fun h => by rw [h] at hmj; omega
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  set w := D.mark mo + D.value qo ba with hwdef
  have hww : D.mark j + D.value mo (!bu) = w := by
    rw [hrep,hwdef,← D.partner mo bu]
    abel
  have hwb : D.Below (D.ht mo) w := D.below_add (D.mark_lower mo) hbq
  have hw0 : w ≠ 0 := by
    intro h
    have := D.single_nonslot hqm hrep hsingle qo ba
    apply this
    rw [hwdef] at h
    calc D.mark mo + D.value qo ba = 0 := h
      _ = D.value qo ba + D.value qo ba := (double_zero _).symm
      _ = _ := by
        exfalso
        have h2 : D.mark mo = D.value qo ba := by
          calc D.mark mo = D.mark mo + D.value qo ba + D.value qo ba := by
                rw [add_assoc,double_zero,add_zero]
            _ = D.value qo ba := by rw [h,zero_add]
        exact hh.sep mo qo ba h2
  -- the test is contained in `F w ∧ ¬S_u`
  have hpt : ∀ x s, ind ((D.mark j + D.value mo (!bu) ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      ind (D.FallsR ok x s w ∧ ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨
        (x (D.mark qo) = 0 ∧ s qo = ba))) := fun x s => ind_imp fun h =>
    ⟨by rw [← hww]; exact D.LR_mono ok x s (D.bound j).le h.1.1,h.2⟩
  obtain ⟨m',hm'⟩ := complete _ (hh.nz mo)
  have hm'm : m' < D.ht mo := D.lower_top hm' (D.mark_lower mo)
  by_cases hmq' : D.ht qo ≤ m'
  · -- `top(h_m) ≥ q`: the bit of `h_m` is fresh for `F w`
    have hwb' : D.Below (m' + 1) w := D.below_add hm'.1 (fun l hl => (D.top qo ba).1 l (by omega))
    obtain ⟨l,hl⟩ := complete w hw0
    have hlm : l ≤ m' := by have := D.lower_top hl hwb'; omega
    cases ho : D.owner l with
    | none =>
      have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value mo (!bu) ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) = 0 := by
        intro x
        rw [sum_eq_zero fun s _ => ind_zeroP fun h =>
          D.outsideR ok x s hl ho (by rw [← hww]; exact D.LR_mono ok x s (D.bound j).le h.1.1),
          mul_zero]
      simp only [hzero,D.E_const]
      linarith only [hS]
    | some o =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have h16 := D.unrep_sixteenthP hh complete T hR o hl
        (D.single_nonslot hqm hrep hsingle) hun
      have hEw : D.Earlier m' (fun x => D.massR ok x w) :=
        D.earlier_mono (D.earlier_massR ok o hl) hlm
      -- coin average at `mo`
      have hcoin : ∀ x, ∑ s : J → Bool, ind (D.FallsR ok x s w ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
          D.massR ok x w - miss (D.mark mo) x * D.massR ok x w / 2 := by
        intro x
        have h1 : ∀ s, ind (D.FallsR ok x s w ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
            ind (D.FallsR ok x s w) - miss (D.mark mo) x * (ind (s mo = bu) *
              ind (D.FallsR ok x s w)) := fun s => by
          rw [show ind (D.FallsR ok x s w) - miss (D.mark mo) x * (ind (s mo = bu) *
              ind (D.FallsR ok x s w)) = ind (D.FallsR ok x s w) *
                ind (¬(x (D.mark mo) = 0 ∧ s mo = bu)) by rw [D.ind_not_design]; ring,
            ← ind_and]
          exact ind_imp fun h => ⟨h.1,fun h' => h.2 (Or.inl h')⟩
        refine (sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
        rw [sum_sub_distrib,← mul_sum,coin_avgP mo bu _ (fun s => by
          rw [D.flip_lowerR ok x s mo hwb])]
        unfold massR
        ring
      have he : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value mo (!bu) ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
          D.E 0 (fun x => miss (D.mark j) x * (D.massR ok x w -
            miss (D.mark mo) x * D.massR ok x w / 2)) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        exact mul_le_mul_of_nonneg_left ((sum_le_sum fun s _ => hpt x s).trans (hcoin x))
          (miss_bounds _ x).1
      have hEf : D.Earlier (D.ht mo) (fun x => D.massR ok x w -
          miss (D.mark mo) x * D.massR ok x w / 2) := by
        intro l' hl' x
        have h1 := D.earlier_mono hEw (show m' ≤ D.ht mo by omega) l' hl' x
        have h2 : miss (D.mark mo) (x + D.test l') = miss (D.mark mo) x := by
          simp only [miss,LinearMap.add_apply,D.mark_lower mo l' hl',add_zero]
        simp only [] at h1 ⊢
        rw [h1,h2]
      rw [D.fair_draw htop (D.bound mo) hEf] at he
      have hdist : D.E 0 (fun x => D.massR ok x w - miss (D.mark mo) x * D.massR ok x w / 2) =
          D.E 0 (fun x => D.massR ok x w) - D.E 0 (fun x => miss (D.mark mo) x *
            D.massR ok x w) / 2 := by
        rw [show (fun x => D.massR ok x w - miss (D.mark mo) x * D.massR ok x w / 2) =
          fun x => D.massR ok x w - (miss (D.mark mo) x * D.massR ok x w) / 2 by rfl,D.E_sub,
          D.E_div]
      rw [hdist,D.fair_draw hm' (lt_trans hm'm (D.bound mo)) hEw] at he
      linarith only [he,h16]
  · -- `top(h_m) < q`: collapse needs `S_{A'}` and `F(h_m + h_q)`
    replace hmq' : m' < D.ht qo := not_le.mp hmq'
    have hwq : D.Top (D.ht qo) w := by
      constructor
      · intro l hl
        rw [hwdef,map_add,hm'.1 l (by omega),(D.top qo ba).1 l hl,add_zero]
      · rw [hwdef,map_add,hm'.1 _ (by omega),(D.top qo ba).2,zero_add]
    set z := D.mark mo + D.mark qo with hzdef
    have hz0 : z ≠ 0 := fun e' => hmq (hh.inj (add_right_cancel (e'.trans (double_zero _).symm)))
    have hzb : D.Below (D.ht qo) z := D.below_add (fun l hl => hm'.1 l (by omega)) (D.mark_lower qo)
    have hwz : w + D.value qo (!ba) = z := by
      rw [hwdef,hzdef,add_assoc,D.partner]
    have hq : ∀ x s, ind (D.FallsR ok x s w ∧ ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨
        (x (D.mark qo) = 0 ∧ s qo = ba))) ≤ miss (D.mark qo) x * (ind (s qo = !ba) *
          (ind (D.FallsR ok x s z) * ind (¬(x (D.mark mo) = 0 ∧ s mo = bu)))) := by
      intro x s
      by_cases h : D.FallsR ok x s w ∧ ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨
        (x (D.mark qo) = 0 ∧ s qo = ba))
      · obtain ⟨hF,hW⟩ := h
        obtain ⟨hal,hmem⟩ := (D.entryR ok x s qo hwq).mp hF
        have hsq : s qo = !ba := by
          by_contra hne
          have h' : s qo = ba := by cases h : s qo <;> cases ba <;> simp_all
          exact hW (Or.inr ⟨hal.1,h'⟩)
        rw [hsq,hwz] at hmem
        have hFz : D.FallsR ok x s z := (D.stableR ok x s hzb (D.bound qo).le).mpr hmem
        have hnu : ¬(x (D.mark mo) = 0 ∧ s mo = bu) := fun h' => hW (Or.inl h')
        refine (ind_le_one _).trans (le_of_eq ?_)
        simp [ind,miss,hal.1,hsq,hFz,hnu]
      · rw [ind_zeroP h]
        exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _)
          (mul_nonneg (ind_nonneg _) (ind_nonneg _)))
    obtain ⟨l,hl⟩ := complete z hz0
    have hlq : l < D.ht qo := D.lower_top hl hzb
    cases ho : D.owner l with
    | none =>
      have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value mo (!bu) ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤ 0 := by
        intro x
        have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
          (hpt x s).trans (hq x s)
        simp only [show ∀ s, ind (D.FallsR ok x s z) = 0 from fun s =>
          ind_zeroP (D.outsideR ok x s hl ho),zero_mul,mul_zero,sum_const_zero] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 h1
      have he := D.ev_mono 0 (fun _ => fair) D.n hzero
      change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at he
      rw [D.E_const] at he
      linarith only [he,hS]
    | some ll =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have hllq : ll ≠ qo := fun h => by rw [h] at hlq; exact lt_irrefl _ hlq
      have hllm : ll ≠ mo := fun h => by rw [h] at hlq; omega
      have hjl : j ≠ ll := fun h => by rw [h] at hmj; omega
      refine D.save_three hh complete hjq hjl hllq.symm
        (D.ne_sum_top htop (fun l' hl' => D.mark_lower qo l' (by omega))
          (fun l' hl' => D.mark_lower ll l' (by omega))) (c := mo) (fun x => ?_)
      have h1 : ∑ s : J → Bool,
          ind ((D.mark j + D.value mo (!bu) ∈ D.LR ok x s (D.ht j) ∧
            D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
          miss (D.mark qo) x * (miss (D.mark ll) x *
            (samples J - miss (D.mark mo) x * (samples J / 2)) / 4) := by
        refine (sum_le_sum fun s _ => (hpt x s).trans (hq x s)).trans ?_
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (miss_bounds _ x).1
        rw [coin_avgP qo (!ba) _ (fun s => by
          rw [D.flip_lowerR ok x s qo hzb,show (flip qo s) mo = s mo by simp [flip,hmq]])]
        have hp := D.pair_avgP ok x ll hl (fun s => ind (¬(x (D.mark mo) = 0 ∧ s mo = bu)))
          (fun s => ind_nonneg _) (fun s => by simp only [flip,hllm.symm,↓reduceIte])
        have hK : ∑ s : J → Bool, ind (¬(x (D.mark mo) = 0 ∧ s mo = bu)) =
            samples J - miss (D.mark mo) x * (samples J / 2) := by
          simp only [D.ind_not_design]
          rw [sum_sub_distrib,← mul_sum,coin_halfP,sum_const,card_univ,nsmul_eq_mul,mul_one,
            samples]
        rw [hK] at hp
        linarith only [hp]
      have mj := (miss_bounds (D.mark j) x).1
      have h3 := mul_le_mul_of_nonneg_left h1 mj
      nlinarith

/-- `AcceptBound` for every single mark without a special test. The test `c = u'` at `t = m`
is covered whether or not `h_m + A` is represented, given the adjoin rule (Draft 8070–8072). -/
theorem accept_single_fullP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧
        D.mark mo + D.value qo ba + D.value t e ≠ D.value qo (!ba))) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep,← D.partner mo bu]
    abel
  refine D.accept_singleP hh complete T Δ hopp j b hqm hrep hwit hexcl (fun c hc => ?_)
  rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|rfl|⟨t,e,htm,rfl,hZs⟩
  · exact D.opp_highR _ hh complete hqm hrep hmt htj
  · have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero]
    simp only [hzero,D.E_const]
    linarith only [samples_pos (J := J)]
  · by_cases hrp : D.Represented (D.mark mo + D.value qo ba)
    · have hH := hadj hc hrp
      obtain ⟨o1,o2,c1,c2,h12,hw⟩ := hrp
      rw [hw] at hH
      exact D.opp_partnerP hh complete T Δ hopp hqm hrep h12 (hww.trans hw) hH
    · exact D.opp_partner_unrepP hh complete T hR hqm hrep hsingle hrp
  · exact D.opp_lowR _ hh complete hqm hrep htm (D.single_Z_ne_zero hqm hrep hsingle htm) hZs

end System
end Reservations.Selection
