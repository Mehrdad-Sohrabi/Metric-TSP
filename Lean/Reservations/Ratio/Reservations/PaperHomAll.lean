import Reservations.PaperGainCfg

/-!
# (sig:hom) for every slot, from `DescentA` and claim 3 in estimate form

The second bound of Lemma sig:accept, `E(F(p) | [d]_x = 1) ≥ 3/32` for `d` independent of the
mark (Draft 8325), in the form `3 S ≤ 64 E[(1 - miss_d) massR(p)]`, averaged over the optional
coins:

* `hom_double_tableP`: the (sig:hom) dispatcher for doubles whose witnesses follow the draft's
  table (`DoubleTableP`), mirroring `accept_double_tableP` with `PaperHom3`;
* `hom_single_ofP`: singles with the test shapes `SingleShapesP` (`accept_single_hom_allP`);
* `homAll_ofP`: every slot of every mark, given `Claim3EstOpen` for every rule (singles with the
  partner `u'` and `h_m + A` unrepresented, and unrepresented marks, use it).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

/-- (sig:hom) averaged over the family: `3 S ≤ 64 Σ_ω w_ω E[(1 - miss_d) massR_ω(v_j(b))]`. -/
def HomBoundP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (j : J) (b : Bool)
    (d : A) : Prop :=
  3 * samples J ≤ 64 * ∑ ω, w ω *
    D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (Tf ω)) x (D.value j b))

theorem homBound_of_eachP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (j : J) (b : Bool) (d : A)
    (h : ∀ ω, 3 * samples J ≤ 64 * D.E 0 (fun x => (1 - miss d x) *
      D.massR (D.paperRule (Tf ω)) x (D.value j b))) : D.HomBoundP w Tf j b d := by
  have := mix_lowerP w _ _ hw hsum h
  unfold HomBoundP
  rw [mul_sum]
  refine this.trans (le_of_eq (sum_congr rfl fun ω _ => by ring))

/-- **The (sig:hom) dispatcher for doubles (Draft 8188–8205, 8348–8360).** -/
theorem hom_double_tableP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    {j : J} (h : D.Doubled j) (b : Bool) (htab : D.DoubleTableP h w Tf b)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    D.HomBoundP w Tf j b d := by
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := htab
  have hji : j ≠ h.i := fun e => by
    have h1 := h.top; have h2 : D.ht j = D.ht h.i := congrArg D.ht e; omega
  have hjk : j ≠ h.k := fun e => by
    have h1 := h.top; have h3 := h.lt; have h2 : D.ht j = D.ht h.k := congrArg D.ht e; omega
  have hjl : j ≠ h.l := fun e => by
    have h1 := h.top; have h3 := h.lt'; have h2 : D.ht j = D.ht h.l := congrArg D.ht e; omega
  have hik : h.i ≠ h.k := fun e => by have := h.lt; rw [e] at this; exact lt_irrefl _ this
  have hil : h.i ≠ h.l := fun e => by have := h.lt'; rw [e] at this; exact lt_irrefl _ this
  have hB' : D.mark j = D.value h.i (!!h.d) + D.value h.k h.b := by
    rw [Bool.not_not]; exact h.left
  rcases hcase with hrep|⟨hcard,k₃,c₃,hj3,hW,hnopt,hprob⟩
  · refine D.homBound_of_eachP w Tf hw hsum j b d fun ω => ?_
    rcases hrep ω with ⟨hF,hWit⟩|⟨hF,hWit⟩
    · refine D.accept_double_rep_homP hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
        h.right (hexcl ω) hWit hd hd0 hdj ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt h.lt' h.ne h.left h.right hslots hF
    · refine D.accept_double_rep_homP hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt' h.lt h.right
        hB' (hexcl ω) hWit hd hd0 hdj ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt' h.lt h.ne.symm h.right hB' hslots hF
  · obtain ⟨ω₀⟩ : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      norm_num at hsum
    have hOc : O.card ≤ 2 := by rw [← hO ω₀]; exact (Tf ω₀).opp_two j b
    have hall := D.forced_allP hOc hcard
    have hfour : ∀ y ∈ D.forcedW O j, y = D.value h.i h.d ∨ y = D.value h.k h.b ∨
        y = D.value h.i (!h.d) ∨ y = D.value h.l h.c := by
      intro y hy
      obtain ⟨⟨c,hc,rfl⟩,k,f,hkf⟩ := D.mem_forcedW.mp hy
      obtain ⟨t,e,htj,rfl⟩ := hslots c hc
      rw [hkf]
      exact D.double_slotsP hh h htj (sum_cancelP' hkf)
    have htests : ∀ ω, ∀ c ∈ (Tf ω).opp j b, D.mark j + c ∈ (Tf ω).wit j b := by
      intro ω c hc
      rw [hO ω] at hc
      exact (hW ω).1 (hall c hc)
    by_cases hpart : D.forcedW O j = {D.value h.i h.d, D.value h.i (!h.d)}
    · refine D.homBound_of_eachP w Tf hw hsum j b d fun ω => ?_
      have hWit : (Tf ω).wit j b ⊆ {D.value h.i h.d, D.value h.i (!h.d)} := by
        intro y hy
        have hy' := (hW ω).2 hy
        rcases Finset.mem_insert.mp hy' with rfl|hy''
        · exact absurd hy (hnopt hpart ω)
        · rw [hpart] at hy''; exact hy''
      exact D.accept_double_partners_homP hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt'
        h.left h.right (hexcl ω) (htests ω) hWit hd hd0 hdj
    · have hcard1 : 1 < (D.forcedW O j).card := by omega
      have hpair : ∀ y z, y ∈ D.forcedW O j → z ∈ D.forcedW O j → y ≠ z →
          D.forcedW O j = {y, z} := by
        intro y z hy hz hyz
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl|rfl
          · exact hy
          · exact hz
        · rw [hcard, Finset.card_pair hyz]
      -- per rule, two forced witnesses at distinct owners `k₁ ≠ k₂` covering `A` or `B`
      have hper : ∀ {k₁ k₂ : J} {c₁ c₂ : Bool}, k₁ ≠ k₂ → j ≠ k₁ → j ≠ k₂ →
          D.forcedW O j = {D.value k₁ c₁, D.value k₂ c₂} →
          (D.value h.k h.b ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
            D.value h.l h.c ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A)) →
          D.HomBoundP w Tf j b d := by
        intro k₁ k₂ c₁ c₂ h12 hj1 hj2 hFeq hcov
        refine D.accept_double_opt_homP w Tf j b (fun ω => D.value k₃ c₃ ∈ (Tf ω).wit j b) hw hsum
          hprob fun ω => ?_
        have hwit : (Tf ω).wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃} := by
          intro y hy
          have hy' := (hW ω).2 hy
          rw [hFeq] at hy'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
          tauto
        exact D.accept_double_two_homP hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
          h.right (hexcl ω) (htests ω) h12 hj1 hj2 hj3 hwit hcov hd hd0 hdj
      by_cases hAF : D.value h.k h.b ∈ D.forcedW O j
      · obtain ⟨y,hy,hyA⟩ := Finset.exists_mem_ne hcard1 (D.value h.k h.b)
        rcases hfour y hy with rfl|rfl|rfl|rfl
        · exact hper hik.symm hjk hji (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _))
        · exact absurd rfl hyA
        · exact hper hik.symm hjk hji (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _))
        · exact hper h.ne hjk hjl (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _))
      · by_cases hBF : D.value h.l h.c ∈ D.forcedW O j
        · obtain ⟨y,hy,hyB⟩ := Finset.exists_mem_ne hcard1 (D.value h.l h.c)
          rcases hfour y hy with rfl|rfl|rfl|rfl
          · exact hper hil.symm hjl hji (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _))
          · exact absurd hy hAF
          · exact hper hil.symm hjl hji (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _))
          · exact absurd rfl hyB
        · exfalso
          apply hpart
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rcases hfour y hy with rfl|rfl|rfl|rfl
            · exact Finset.mem_insert_self _ _
            · exact absurd hy hAF
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
            · exact absurd hy hBF
          · rw [hcard]
            exact Finset.card_le_two

/-- (sig:hom) for a single mark from `DescentA`, the single test shapes and claim 3 in estimate
form. -/
theorem hom_single_ofP (hh : D.Distinct) (complete : D.Coordinates) {T : PaperTests J A}
    (P : D.DescentA T) (h3 : D.Claim3EstOpen T) {j : J} (q : D.SinglePair j) (b : Bool)
    (hs : D.SingleShapesP T q b) {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0)
    (hdj : d ≠ D.mark j) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  obtain ⟨hwit,hexcl,hslots⟩ := hs
  have hrep : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  refine D.accept_single_hom_allP hh complete T h3 P.toDescentM P.hopp j b q.earlier hrep
    q.single hwit hexcl (P.hadj j q.k q.i q.c q.b q.earlier hrep q.single b) hd hd0 hdj
    fun c hc => ?_
  obtain ⟨t,e,htj,rfl⟩ := hslots c hc
  rcases lt_trichotomy (D.ht q.k) (D.ht t) with hlt|heq|hgt
  · exact Or.inl ⟨t,e,hlt,htj,rfl⟩
  · have hkt : q.k = t := D.inj heq
    subst hkt
    by_cases he : e = q.c
    · subst he
      exact Or.inr (Or.inl (Or.inr (sum_cancelP hrep)))
    · rw [bool_neP he]
      exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr ⟨t,e,hgt,rfl⟩))

/-- **(sig:hom) for every slot** (Lemma sig:accept, second bound), averaged over the optional
coins, from `DescentA`, the test shapes of all three kinds of marks, and claim 3 in estimate
form for every rule. -/
theorem homAll_ofP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω)) (h3 : ∀ ω, D.Claim3EstOpen (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b)
    (j : J) (b : Bool) {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    D.HomBoundP w Tf j b d := by
  by_cases hrep : D.Represented (D.mark j)
  · by_cases hdb : D.Double j
    · obtain ⟨h,htab⟩ := hdouble j b hdb
      exact D.hom_double_tableP hh complete w Tf hw hsum (fun ω => (P ω).toDescentM)
        (fun ω => (P ω).hopp) h b htab hd hd0 hdj
    · obtain ⟨q,hq⟩ := hsingle j b hdb hrep
      exact D.homBound_of_eachP w Tf hw hsum j b d fun ω =>
        D.hom_single_ofP hh complete (P ω) (h3 ω) q b (hq ω) hd hd0 hdj
  · refine D.homBound_of_eachP w Tf hw hsum j b d fun ω => ?_
    obtain ⟨hwit,hexcl,hoppl,hdel⟩ := hunrep j b hrep ω
    exact D.accept_unrep_homP hh complete (Tf ω) (h3 ω) (P ω).toDescentM (P ω).hopp j b hrep
      hwit hexcl hoppl hdel hd hd0 hdj

end System
end Reservations.Selection
