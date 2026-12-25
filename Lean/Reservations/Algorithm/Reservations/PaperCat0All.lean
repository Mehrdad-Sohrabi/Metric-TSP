import Reservations.PaperCat0Side

/-!
# Category 0 (Draft 8501–8524), part 3: the configuration and `Cat0OpenP`

For a single mark `h_j = p + a` with `k < m = top(h_i)` and `h_i`, `h_k`, `r = h_i + a`
represented (Lean: `p = v_{q.k}(q.c)`, `a = v_{q.i}(q.b)`):

* `two_slots_neP`: the sum of two slots is never a slot (distinct system);
* `cat0_not_doubleP`: `h_i` is single, "since `a + c` is not a slot" (Draft 8502–8503);
* `cat0_exc_topP`: the exceptional case `h_m = h_k + h_q` (`q < k`): the witness `w` of
  `h_i = y' + w` has `top(h_t) = k`, `h_t = a' + h_q` (Draft 8519–8522);
* `Cat0DoubleOpenP` (**open**): the `a` side `E(F(a) | I_m = 1) ≥ 5/64` when `h_k` is a
  **double** (Draft 8514–8518: union `7/16`, tests `2/8`, optional `5/32`, partners `1/2 + 1/8`);
* `cat0_ofP`: **`Cat0OpenP`** from `DescentA`, the single test shapes, `AcceptBound`, the witness
  exclusions `{p}, {a}` of `R_j` and `Cat0DoubleOpenP`. Singles `h_k` use `aside_singleP`, the
  exceptional case uses `cat0_exc_mixP`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

theorem slot_neP (j : J) (b : Bool) : D.value j b ≠ 0 := fun h => by
  have he := (D.top j b).2
  rw [h, map_zero] at he
  exact zero_ne_one he

theorem top_add_belowP {n : ℕ} {u v : A} (hu : D.Top n u) (hv : D.Below n v) :
    D.Top n (u + v) := by
  constructor
  · intro l hl
    rw [map_add, hu.1 l hl, hv l (by omega), add_zero]
  · rw [map_add, hu.2, hv n le_rfl, add_zero]

/-- The sum of two slots is never a slot. -/
theorem two_slots_neP (hh : D.Distinct) (o1 o2 o3 : J) (c1 c2 c3 : Bool) :
    D.value o1 c1 + D.value o2 c2 ≠ D.value o3 c3 := by
  intro h
  have key : ∀ {u v : J} {cu cv : Bool}, D.ht u < D.ht v →
      D.value u cu + D.value v cv = D.value o3 c3 → False := by
    intro u v cu cv hlt h
    have ht2 : D.Top (D.ht v) (D.value u cu + D.value v cv) := by
      rw [add_comm]; exact D.repr_top cv cu hlt rfl
    rw [h] at ht2
    have e := D.inj (D.unique_top (D.top o3 c3) ht2)
    subst e
    have h' : D.value u cu = D.value o3 cv + D.value o3 c3 := by
      rw [← h, add_comm (D.value u cu), ← add_assoc, double_zero, zero_add]
    by_cases hc : cv = c3
    · subst hc
      rw [double_zero] at h'
      exact D.slot_neP u cu h'
    · rw [bool_neP hc, add_comm, D.partner] at h'
      exact hh.sep o3 u cu h'.symm
  rcases lt_trichotomy (D.ht o1) (D.ht o2) with hlt|heq|hgt
  · exact key hlt h
  · obtain rfl := D.inj heq
    by_cases hc : c1 = c2
    · subst hc
      rw [double_zero] at h
      exact D.slot_neP o3 c3 h.symm
    · rw [bool_neP hc, add_comm, D.partner] at h
      exact hh.sep o1 o3 c3 h
  · exact key hgt (by rw [add_comm]; exact h)

/-- `h_i` is single in category 0 (Draft 8502–8503). -/
theorem cat0_not_doubleP (hh : D.Distinct) {j : J} (q : D.SinglePair j) {m : ℕ}
    (hm : D.Top m (D.mark q.k)) (hlt : D.ht q.i < m)
    (hr : D.Represented (D.mark q.k + D.value q.i q.b)) : ¬D.Double q.k := by
  rintro ⟨i', k', l', b', d', e', hk', hl', h1, h2⟩
  obtain ⟨o1, o2, c1, c2, h12, hr'⟩ := hr
  have hti : D.ht i' = m := D.unique_top (D.repr_top b' d' hk' h1) hm
  have hba : D.Below m (D.value q.i q.b) := fun l hl => (D.top q.i q.b).1 l (by omega)
  have hto : D.ht o1 = m :=
    D.unique_top (D.repr_top c1 c2 h12 hr') (D.top_add_belowP hm hba)
  have ho : o1 = i' := D.inj (hto.trans hti.symm)
  subst ho
  have gen : ∀ (o3 : J) (bb dd : Bool), D.mark q.k = D.value o1 bb + D.value o3 dd →
      c1 = bb → False := by
    intro o3 bb dd hrep hc
    subst hc
    apply D.two_slots_neP hh o2 o3 q.i c2 dd q.b
    calc D.value o2 c2 + D.value o3 dd
        = (D.value o1 c1 + D.value o1 c1) + (D.value o2 c2 + D.value o3 dd) := by
          rw [double_zero, zero_add]
      _ = (D.value o1 c1 + D.value o2 c2) + (D.value o1 c1 + D.value o3 dd) := by abel
      _ = (D.mark q.k + D.value q.i q.b) + D.mark q.k := by rw [← hr', ← hrep]
      _ = D.value q.i q.b + (D.mark q.k + D.mark q.k) := by abel
      _ = D.value q.i q.b := by rw [double_zero, add_zero]
  by_cases hc : c1 = b'
  · exact gen k' b' d' h1 hc
  · exact gen l' (!b') e' h2 (bool_neP hc)

/-- Two slots whose sum is `v_t(c) + h_o` with `o` below `t` and `h_t + h_o` not a slot are
partners at one owner `u`, and `h_u = v_t(c) + h_o`. -/
theorem pair_of_sumP (hh : D.Distinct) {u v t o : J} {cu cv ct : Bool} (ho : D.ht o < D.ht t)
    (hns : D.Nonslot (D.mark t + D.mark o))
    (h : D.value u cu + D.value v cv = D.value t ct + D.mark o) :
    D.mark u = D.value t ct + D.mark o := by
  have hbo : D.Below (D.ht t) (D.mark o) := fun l hl => D.mark_lower o l (by omega)
  have hT : D.Top (D.ht t) (D.value t ct + D.mark o) := D.top_add_belowP (D.top t ct) hbo
  have key : ∀ {u v : J} {cu cv : Bool}, D.ht u < D.ht v →
      D.value u cu + D.value v cv = D.value t ct + D.mark o → False := by
    intro u v cu cv hlt h
    have ht2 : D.Top (D.ht v) (D.value t ct + D.mark o) := by
      rw [← h, add_comm]; exact D.repr_top cv cu hlt rfl
    have e : v = t := D.inj (D.unique_top ht2 hT)
    rw [e] at h
    have h' : D.value u cu = D.value t cv + D.value t ct + D.mark o := by
      calc D.value u cu = D.value u cu + D.value t cv + D.value t cv := by
            rw [add_assoc, double_zero, add_zero]
        _ = D.value t ct + D.mark o + D.value t cv := by rw [h]
        _ = D.value t cv + D.value t ct + D.mark o := by abel
    by_cases hc : cv = ct
    · rw [hc, double_zero, zero_add] at h'
      exact hh.sep o u cu h'.symm
    · rw [bool_neP hc, add_comm (D.value t (!ct)), D.partner] at h'
      exact hns u cu h'.symm
  rcases lt_trichotomy (D.ht u) (D.ht v) with hlt|heq|hgt
  · exact (key hlt h).elim
  · obtain rfl := D.inj heq
    by_cases hc : cu = cv
    · subst hc
      rw [double_zero] at h
      exfalso
      apply hh.sep o t ct
      calc D.mark o = (D.value t ct + D.mark o) + D.value t ct := by
            rw [add_comm (D.value t ct), add_assoc, double_zero, add_zero]
        _ = D.value t ct := by rw [← h, zero_add]
    · rw [bool_neP hc, add_comm, D.partner] at h
      exact h
  · exact (key hgt (by rw [add_comm]; exact h)).elim

/-- **The exceptional configuration** (Draft 8519–8522): if `h_m = h_k + h_o` with `o < k`, the
witness `w = v_qo(ba)` of `h_i = v_mo(bu) + w` has `h_qo = a' + h_o`, of top `k`. -/
theorem cat0_exc_topP (hh : D.Distinct) {j : J} (q : D.SinglePair j) {mo qo : J} {bu ba : Bool}
    (hqm : D.ht qo < D.ht mo) (hrep : D.mark q.k = D.value mo bu + D.value qo ba)
    (hlt : D.ht q.i < D.ht mo) (hr : D.Represented (D.mark q.k + D.value q.i q.b))
    {o : J} (ho : D.ht o < D.ht q.i) (hx : D.mark mo = D.mark q.i + D.mark o) :
    D.Top (D.ht q.i) (D.mark qo) := by
  obtain ⟨o1, o2, c1, c2, h12, hr'⟩ := hr
  have hm : D.Top (D.ht mo) (D.mark q.k) := D.repr_top bu ba hqm hrep
  have hba : D.Below (D.ht mo) (D.value q.i q.b) := fun l hl => (D.top q.i q.b).1 l (by omega)
  have hto : D.ht o1 = D.ht mo :=
    D.unique_top (D.repr_top c1 c2 h12 hr') (D.top_add_belowP hm hba)
  obtain rfl := D.inj hto
  have hc1 : c1 = !bu := by
    by_contra hc
    have hc' : c1 = bu := by cases c1 <;> cases bu <;> simp_all
    subst hc'
    apply D.two_slots_neP hh o2 q.i qo c2 q.b ba
    calc D.value o2 c2 + D.value q.i q.b
        = (D.value o1 c1 + D.value o1 c1) + (D.value o2 c2 + D.value q.i q.b) := by
          rw [double_zero, zero_add]
      _ = (D.value o1 c1 + D.value o2 c2) + D.value q.i q.b + D.value o1 c1 := by abel
      _ = D.mark q.k + D.value q.i q.b + D.value q.i q.b + D.value o1 c1 := by rw [← hr']
      _ = D.mark q.k + D.value o1 c1 := by rw [add_assoc (D.mark q.k), double_zero, add_zero]
      _ = D.value qo ba := sum_cancelP hrep
  subst hc1
  have hcw : D.value o2 c2 + D.value qo ba = D.value q.i (!q.b) + D.mark o := by
    have hc : D.value o2 c2 = D.mark q.k + D.value q.i q.b + D.value o1 (!bu) := by
      rw [hr', add_comm (D.value o1 (!bu)), add_assoc, double_zero, add_zero]
    calc D.value o2 c2 + D.value qo ba
        = D.value o1 bu + D.value qo ba + D.value q.i q.b + D.value o1 (!bu) + D.value qo ba := by
          rw [hc, hrep]
      _ = (D.value o1 bu + D.value o1 (!bu)) + (D.value qo ba + D.value qo ba) +
            D.value q.i q.b := by abel
      _ = D.mark o1 + D.value q.i q.b := by rw [D.partner, double_zero, add_zero]
      _ = (D.value q.i q.b + D.value q.i (!q.b)) + D.mark o + D.value q.i q.b := by
          rw [hx, D.partner]
      _ = D.value q.i (!q.b) + D.mark o + (D.value q.i q.b + D.value q.i q.b) := by abel
      _ = D.value q.i (!q.b) + D.mark o := by rw [double_zero, add_zero]
  have hns : D.Nonslot (D.mark q.i + D.mark o) := by rw [← hx]; exact hh.sep o1
  have h2 := D.pair_of_sumP hh ho hns (by rw [add_comm]; exact hcw)
  rw [h2]
  exact D.top_add_belowP (D.top q.i (!q.b)) (fun l hl => D.mark_lower o l (by omega))

variable [Fintype J]

/-- **Open statement** (the `a` side for a **double** `h_k`, Draft 8513–8518): given
`I_m = 1` with `h_m ≠ h_k + h_o` for every `o < k`, `E(F(a) | I_m = 1) ≥ 5/64`, averaged over
the optional coins. The draft's budget: witness union `7/16` by homogeneity, remaining tests
`2/8` by doubling, or an optional designation `5/32`; forced partners `1/2 + 1/8`. -/
def Cat0DoubleOpenP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) : Prop :=
  ∀ (k mm : J) (b : Bool), D.Double k → D.ht k < D.ht mm →
    (∀ o, D.ht o < D.ht k → D.mark mm ≠ D.mark k + D.mark o) →
    5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark mm) x *
      D.massR (D.paperRule (Tf ω)) x (D.value k b))

/-- **`Cat0OpenP`** (Draft 8501–8524) from `DescentA`, the single test shapes, `AcceptBound`, the
witness exclusions of `R_j` and the open double case of the `a` side. -/
theorem cat0_ofP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (acc : D.AcceptBoundP w Tf)
    (hu : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hdbl : D.Cat0DoubleOpenP w Tf) :
    D.Cat0OpenP w Tf := by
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
    exact D.cat0_boundP hh complete w Tf hw hsum (fun ω => (P ω).toDescentM)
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
    exact D.cat0_boundP hh complete w Tf hw hsum (fun ω => (P ω).toDescentM)
      (fun ω => (P ω).hopp) q (hu j q) (hA j q) q'.earlier hrep hP (Or.inl ⟨rfl, rfl⟩) hlt hacc
      hcond

end System
end Reservations.Selection
