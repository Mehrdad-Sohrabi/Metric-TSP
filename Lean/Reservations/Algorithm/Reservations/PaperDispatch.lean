import Reservations.PaperHom3
import Reservations.GainReduction

/-!
# sig:accept, assembly: the witness-choice table and `AcceptBound` from one structure

**The table (Draft 8188–8205).** For a double `h_j = u + A = u' + B` (`h : D.Doubled j`:
`u = v_i(d)`, `A = v_k(b)`, `u' = v_i(!d)`, `B = v_l(c)`) and a designation, the forced
witnesses are the slots `h_j + c` for the reduced tests `c` (`forcedW`). With fewer than two
forced witnesses the witnesses are both slots of a representation containing every forced one;
with two, those two are kept, and in the cases of the draft's table one more witness is included
with independent probability `5/16`. `DoubleTableP` states this for a family of rules `T ω` that
differ only in the optional witness (the reduced tests are the same list `O` for every `ω`). The
optional witness may be any slot not owned by `j`; the table's choices (`u` for forced `A, B`,
`A` for forced `u, B`) are instances.

`accept_double_tableP` dispatches, up to the symmetry `u ↔ u'`, `A ↔ B`:

* forced witnesses inside one representation: `accept_double_repP` (or its mirror image);
* forced partners `u, u'`: `accept_double_partnersP` (all tests force a witness, by counting);
* two forced witnesses at distinct indices, which then cover `A` or `B`: `accept_double_twoP`
  per rule and `accept_double_optP` for the optional coin.

**One structure.** `DescentA T` extends `DescentM` by the three facts about the rule `T` that
the acceptance proofs use: the reduced tests are tests of `T` (`hopp`), the adjoin rule of
`H⁺` for singles (`hadj`, Draft 8070–8072), and the exclusion `{h_m, h_j + e_m}` of `R_j`
(`hR`, Draft 8181–8182, used by claim 3). `acceptBound_ofP`: given `DescentA` for every rule of
the family, the single-mark test shapes (`SingleShapesP`) and the table at every double,
`AcceptBoundP` holds: every slot of every represented mark is selected with probability at least
`15/128`, averaged over the optional coins.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

theorem value_ne_htP {k l : J} (c e : Bool) (h : k ≠ l) : D.value k c ≠ D.value l e := by
  intro he
  have h2 : D.Top (D.ht l) (D.value k c) := by rw [he]; exact D.top l e
  exact h (D.inj (D.unique_top (D.top k c) h2))

theorem value_flip_neP (hh : D.Distinct) (k : J) (c : Bool) : D.value k c ≠ D.value k (!c) := by
  intro he
  have h := D.partner k c
  rw [he, double_zero] at h
  exact hh.nz k h.symm

theorem sum_cancelP {a b c : A} (h : a = b + c) : a + b = c := by
  rw [h, add_comm b c, add_assoc, double_zero, add_zero]

theorem sum_cancelP' {a b c : A} (h : a + b = c) : a = b + c := by
  rw [← h, add_comm a b, ← add_assoc, double_zero, zero_add]

theorem eq_of_sum_zeroP {a c : A} (h : a + c = 0) : c = a := by
  rw [← add_zero c, ← double_zero a, ← add_assoc, add_comm c a, h, zero_add]

/-- The representations of a double: if `h_j = c + w` with `c` a slot below `j` and `w` a slot,
then `w` is one of `u, A, u', B`. -/
theorem double_slotsP (hh : D.Distinct) {j : J} (h : D.Doubled j) {t k : J} {e f : Bool}
    (htj : D.ht t < D.ht j) (he : D.mark j = D.value t e + D.value k f) :
    D.value k f = D.value h.i h.d ∨ D.value k f = D.value h.k h.b ∨
      D.value k f = D.value h.i (!h.d) ∨ D.value k f = D.value h.l h.c := by
  have htop : D.Top (D.ht h.i) (D.mark j) := D.repr_top h.d h.b h.lt h.left
  rcases lt_trichotomy (D.ht t) (D.ht k) with hlt|heq|hgt
  · have h2 : D.Top (D.ht k) (D.mark j) := D.repr_top f e hlt (he.trans (add_comm _ _))
    have hk : k = h.i := D.inj (D.unique_top h2 htop)
    subst hk
    by_cases hf : f = h.d
    · rw [hf]; exact Or.inl rfl
    · rw [bool_neP hf]; exact Or.inr (Or.inr (Or.inl rfl))
  · have htk : t = k := D.inj heq
    subst htk
    by_cases hef : e = f
    · subst hef
      rw [double_zero] at he
      exact absurd he (hh.nz j)
    · rw [bool_neP (Ne.symm hef), D.partner] at he
      have hjt : j = t := hh.inj he
      subst hjt
      exact absurd htj (lt_irrefl _)
  · have h2 : D.Top (D.ht t) (D.mark j) := D.repr_top e f hgt he
    have ht : t = h.i := D.inj (D.unique_top h2 htop)
    subst ht
    have hkf : D.mark j + D.value h.i e = D.value k f := sum_cancelP he
    by_cases hed : e = h.d
    · rw [hed, sum_cancelP h.left] at hkf
      exact Or.inr (Or.inl hkf.symm)
    · rw [bool_neP hed, sum_cancelP h.right] at hkf
      exact Or.inr (Or.inr (Or.inr hkf.symm))

/-- The forced witnesses for the reduced test list `O` at `j` (Draft 8193–8194): the slots
`h_j + c` with `c ∈ O`. -/
def forcedW (O : Finset A) (j : J) : Finset A :=
  (O.image (fun c => D.mark j + c)).filter (fun w => ∃ k e, w = D.value k e)

theorem mem_forcedW {O : Finset A} {j : J} {w : A} :
    w ∈ D.forcedW O j ↔ (∃ c ∈ O, D.mark j + c = w) ∧ ∃ k e, w = D.value k e := by
  unfold forcedW
  rw [Finset.mem_filter, Finset.mem_image]

/-- Tests of a double whose forced witnesses lie in the representation `{u, A}`: each test is
above `m`, forces `u` or `A`, or lies below `m` and differs from `B` (the shapes of
`accept_double_repP`). -/
theorem rep_casesP (hh : D.Distinct) {j mo qa qb : J} {bu ba bb : Bool}
    (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo) (hab : qa ≠ qb)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb) {O : Finset A}
    (hslots : ∀ c ∈ O, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e)
    (hF : D.forcedW O j ⊆ {D.value mo bu, D.value qa ba}) :
    ∀ c ∈ O, (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0) := by
  have hmqa : mo ≠ qa := fun e => by rw [e] at hqa; exact lt_irrefl _ hqa
  have hmqb : mo ≠ qb := fun e => by rw [e] at hqb; exact lt_irrefl _ hqb
  have hnot : ∀ c ∈ O, ∀ w, D.mark j + c = w → (∃ k e, w = D.value k e) →
      w = D.value mo bu ∨ w = D.value qa ba := by
    intro c hc w hw hs
    have hm : w ∈ D.forcedW O j := D.mem_forcedW.mpr ⟨⟨c,hc,hw⟩,hs⟩
    have := hF hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  intro c hc
  obtain ⟨t,e,htj,rfl⟩ := hslots c hc
  rcases lt_trichotomy (D.ht mo) (D.ht t) with hlt|heq|hgt
  · exact Or.inl ⟨t,e,hlt,htj,rfl⟩
  · have hmt : mo = t := D.inj heq
    subst hmt
    by_cases he : e = bu
    · subst he
      exact Or.inr (Or.inl (Or.inr (sum_cancelP hA)))
    · exfalso
      rw [bool_neP he] at hc
      have hw := sum_cancelP hB
      rcases hnot _ hc _ hw ⟨qb,bb,rfl⟩ with h1|h1
      · exact D.value_ne_htP bb bu hmqb.symm h1
      · exact D.value_ne_htP bb ba hab.symm h1
  · refine Or.inr (Or.inr ⟨t,e,hgt,rfl,fun h0 => ?_⟩)
    have hc' : D.value t e = D.value qb bb := eq_of_sum_zeroP h0
    rw [hc'] at hc
    have hw : D.mark j + D.value qb bb = D.value mo (!bu) :=
      sum_cancelP (hB.trans (add_comm _ _))
    rcases hnot _ hc _ hw ⟨mo,!bu,rfl⟩ with h1|h1
    · exact D.value_flip_neP hh mo bu h1.symm
    · exact D.value_ne_htP (!bu) ba hmqa h1

/-- The draft's witness choice (Draft 8188–8205) at designation `b` of a double
`h_j = u + A = u' + B`, for a family of rules `T ω` with the same reduced tests `O` (lower slots)
and the exclusion `R_j ⊆ {h_m, h_j + e_m}`. Either the witnesses lie in a representation that
contains every forced witness (fewer than two forced, or two forced forming a representation),
or there are two forced witnesses, all kept, plus an optional witness `o` (never with forced
partners) included with probability at most `5/16`. -/
def DoubleTableP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (T : Ω → PaperTests J A) (b : Bool) : Prop :=
  ∃ O : Finset A, (∀ ω, (T ω).opp j b = O) ∧
    (∀ c ∈ O, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e) ∧
    (∀ ω, ∀ S ∈ (T ω).excl j, D.mark h.i ∈ S) ∧
    ((∀ ω, (D.forcedW O j ⊆ {D.value h.i h.d, D.value h.k h.b} ∧
          (T ω).wit j b ⊆ {D.value h.i h.d, D.value h.k h.b}) ∨
        (D.forcedW O j ⊆ {D.value h.i (!h.d), D.value h.l h.c} ∧
          (T ω).wit j b ⊆ {D.value h.i (!h.d), D.value h.l h.c})) ∨
      ((D.forcedW O j).card = 2 ∧ ∃ (k₃ : J) (c₃ : Bool), j ≠ k₃ ∧
        (∀ ω, D.forcedW O j ⊆ (T ω).wit j b ∧
          (T ω).wit j b ⊆ insert (D.value k₃ c₃) (D.forcedW O j)) ∧
        (D.forcedW O j = {D.value h.i h.d, D.value h.i (!h.d)} →
          ∀ ω, D.value k₃ c₃ ∉ (T ω).wit j b) ∧
        ∑ ω, w ω * ind (D.value k₃ c₃ ∈ (T ω).wit j b) ≤ 5/16))

/-- A convex combination of numbers at least `c` is at least `c`. -/
theorem mix_lowerP {Ω : Type} [Fintype Ω] (w f : Ω → ℝ) (c : ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hsum : ∑ ω, w ω = 1) (h : ∀ ω, c ≤ f ω) : c ≤ ∑ ω, w ω * f ω := by
  calc c = ∑ ω, w ω * c := by rw [← sum_mul, hsum, one_mul]
    _ ≤ ∑ ω, w ω * f ω := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)

/-- With two forced witnesses and at most two tests, every test forces a witness. -/
theorem forced_allP {O : Finset A} {j : J} (hO : O.card ≤ 2) (hF : (D.forcedW O j).card = 2) :
    ∀ c ∈ O, D.mark j + c ∈ D.forcedW O j := by
  by_contra hne
  push Not at hne
  obtain ⟨c₀,hc₀,hn⟩ := hne
  have hsub : D.forcedW O j ⊆ (O.erase c₀).image (fun c => D.mark j + c) := by
    intro w hw
    obtain ⟨⟨c,hc,rfl⟩,hs⟩ := D.mem_forcedW.mp hw
    refine Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨fun e => ?_,hc⟩,rfl⟩
    subst e
    exact hn hw
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem hc₀] at h1
  omega

variable [Fintype J]

/-- Two forced witnesses `value k₁ c₁, value k₂ c₂` at distinct owners covering `A` or `B`, with the
optional witness `o`: the per-rule bound of `accept_double_twoP`. -/
theorem two_forcedP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} (T : Ω → PaperTests J A)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (T ω).opp j b) {j : J}
    (h : D.Doubled j) (b : Bool) {O : Finset A} (hO : ∀ ω, (T ω).opp j b = O)
    (hexcl : ∀ ω, ∀ S ∈ (T ω).excl j, D.mark h.i ∈ S)
    (hall : ∀ c ∈ O, D.mark j + c ∈ D.forcedW O j) {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool}
    (h12 : k₁ ≠ k₂) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂) (hj3 : j ≠ k₃)
    (hFeq : D.forcedW O j = {D.value k₁ c₁, D.value k₂ c₂})
    (hcov : D.value h.k h.b ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
      D.value h.l h.c ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A))
    (hW : ∀ ω, D.forcedW O j ⊆ (T ω).wit j b ∧
      (T ω).wit j b ⊆ insert (D.value k₃ c₃) (D.forcedW O j)) (ω : Ω) :
    9/64 - ind (D.value k₃ c₃ ∈ (T ω).wit j b) * (1/16) ≤
      D.pickedR (D.paperRule (T ω)) j b := by
  have htests : ∀ c ∈ (T ω).opp j b, D.mark j + c ∈ (T ω).wit j b := by
    intro c hc
    rw [hO ω] at hc
    exact (hW ω).1 (hall c hc)
  have hwit : (T ω).wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃} := by
    intro y hy
    have hy' := (hW ω).2 hy
    rw [hFeq] at hy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
    tauto
  exact D.accept_double_twoP hh complete (T ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left h.right
    (hexcl ω) htests h12 hj1 hj2 hj3 hwit hcov

/-- **The dispatcher (Draft 8188–8205).** Every designation of a double whose witnesses follow
the draft's table is selected with probability at least `15/128`, averaged over the optional
coin. -/
theorem accept_double_tableP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (T : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (T ω).opp j b)
    {j : J} (h : D.Doubled j) (b : Bool) (htab : D.DoubleTableP h w T b) :
    15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (T ω)) j b := by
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
  · -- the witnesses form a representation
    refine mix_lowerP w _ _ hw hsum fun ω => ?_
    rcases hrep ω with ⟨hF,hWit⟩|⟨hF,hWit⟩
    · refine D.accept_double_repP hh complete (T ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left h.right
        (hexcl ω) hWit ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt h.lt' h.ne h.left h.right hslots hF
    · refine D.accept_double_repP hh complete (T ω) (Δ ω) (hopp ω) j b h.lt' h.lt h.right hB'
        (hexcl ω) hWit ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt' h.lt h.ne.symm h.right hB' hslots hF
  · -- two forced witnesses
    obtain ⟨ω₀⟩ : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      norm_num at hsum
    have hOc : O.card ≤ 2 := by rw [← hO ω₀]; exact (T ω₀).opp_two j b
    have hall := D.forced_allP hOc hcard
    -- every forced witness is one of `u, A, u', B`
    have hfour : ∀ y ∈ D.forcedW O j, y = D.value h.i h.d ∨ y = D.value h.k h.b ∨
        y = D.value h.i (!h.d) ∨ y = D.value h.l h.c := by
      intro y hy
      obtain ⟨⟨c,hc,rfl⟩,k,f,hkf⟩ := D.mem_forcedW.mp hy
      obtain ⟨t,e,htj,rfl⟩ := hslots c hc
      rw [hkf]
      exact D.double_slotsP hh h htj (sum_cancelP' hkf)
    by_cases hpart : D.forcedW O j = {D.value h.i h.d, D.value h.i (!h.d)}
    · -- forced partners
      refine mix_lowerP w _ _ hw hsum fun ω => ?_
      have hWit : (T ω).wit j b ⊆ {D.value h.i h.d, D.value h.i (!h.d)} := by
        intro y hy
        have hy' := (hW ω).2 hy
        rcases Finset.mem_insert.mp hy' with rfl|hy''
        · exact absurd hy (hnopt hpart ω)
        · rw [hpart] at hy''; exact hy''
      have htests : ∀ c ∈ (T ω).opp j b, D.mark j + c ∈ (T ω).wit j b := by
        intro c hc
        rw [hO ω] at hc
        exact (hW ω).1 (hall c hc)
      exact D.accept_double_partnersP hh complete (T ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
        h.right (hexcl ω) htests hWit
    · -- two forced witnesses at distinct owners, covering `A` or `B`
      have hcard1 : 1 < (D.forcedW O j).card := by omega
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
      have hfin : (∀ ω, 9/64 - ind (D.value k₃ c₃ ∈ (T ω).wit j b) * (1/16) ≤
          D.pickedR (D.paperRule (T ω)) j b) → 15/128 ≤ ∑ ω, w ω *
            D.pickedR (D.paperRule (T ω)) j b := fun hb =>
        D.accept_double_optP w T j b (fun ω => D.value k₃ c₃ ∈ (T ω).wit j b) hw hsum hprob hb
      by_cases hAF : D.value h.k h.b ∈ D.forcedW O j
      · obtain ⟨y,hy,hyA⟩ := Finset.exists_mem_ne hcard1 (D.value h.k h.b)
        rcases hfour y hy with rfl|rfl|rfl|rfl
        · refine hfin fun ω => D.two_forcedP hh complete T Δ hopp h b hO hexcl hall
            hik.symm hjk hji hj3 (hpair _ _ hAF hy hyA.symm) (Or.inl (Finset.mem_insert_self _ _))
            hW ω
        · exact absurd rfl hyA
        · refine hfin fun ω => D.two_forcedP hh complete T Δ hopp h b hO hexcl hall
            hik.symm hjk hji hj3 (hpair _ _ hAF hy hyA.symm) (Or.inl (Finset.mem_insert_self _ _))
            hW ω
        · refine hfin fun ω => D.two_forcedP hh complete T Δ hopp h b hO hexcl hall
            h.ne hjk hjl hj3 (hpair _ _ hAF hy hyA.symm) (Or.inl (Finset.mem_insert_self _ _))
            hW ω
      · by_cases hBF : D.value h.l h.c ∈ D.forcedW O j
        · obtain ⟨y,hy,hyB⟩ := Finset.exists_mem_ne hcard1 (D.value h.l h.c)
          rcases hfour y hy with rfl|rfl|rfl|rfl
          · refine hfin fun ω => D.two_forcedP hh complete T Δ hopp h b hO hexcl hall
              hil.symm hjl hji hj3 (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _)) hW ω
          · exact absurd hy hAF
          · refine hfin fun ω => D.two_forcedP hh complete T Δ hopp h b hO hexcl hall
              hil.symm hjl hji hj3 (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _)) hW ω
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

variable (T : PaperTests J A) in
/-- What the acceptance proofs use from the descending pass and the rule `T`: the outputs of
`DescentM`, the reduced tests are tests of `T` (`hopp`), the adjoin rule of `H⁺` at a single
mark `h_j = u + A` (`hadj`: `h_j + u' = h_m + A` enters `H⁺` when represented and the partner is tested),
and the exclusion `{h_m, h_j + e_m}` of `R_j` at every marked top (`hR`, Draft 8181–8182). -/
structure DescentA extends D.DescentM where
  hopp : ∀ j b, red j b ⊆ T.opp j b
  hadj : ∀ (j mo qo : J) (bu ba : Bool), D.ht qo < D.ht mo →
    D.mark j = D.value mo bu + D.value qo ba → ¬D.Double j →
    ∀ b, D.value mo (!bu) ∈ T.opp j b →
    D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ H
  hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
    ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i

/-- The tests of a single mark `h_j = u + A` (`q.k` the upper owner with `u = v_{q.k}(q.c)`,
`A = v_{q.i}(q.b)`; Draft 8181–8185, 8085–8092): no witnesses in `T.wit`; every exclusion set of
`R_j` contains `u` or `A` or is the pair `{h_m, h_j + e_m}`; the opposite tests are lower slots. -/
def SingleShapesP (T : PaperTests J A) {j : J} (q : D.SinglePair j) (b : Bool) : Prop :=
  T.wit j b = ∅ ∧
  (∀ S ∈ T.excl j, D.value q.k q.c ∈ S ∨ D.value q.i q.b ∈ S ∨
      (D.mark q.k ∈ S ∧ D.mark j + D.value q.k true ∈ S)) ∧
  ∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e

/-- sig:accept for a single mark from `DescentA` and the single test shapes. -/
theorem accept_single_ofP (hh : D.Distinct) (complete : D.Coordinates) {T : PaperTests J A}
    (P : D.DescentA T) {j : J} (q : D.SinglePair j) (b : Bool) (hs : D.SingleShapesP T q b) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  obtain ⟨hwit,hexcl,hslots⟩ := hs
  have hrep : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  exact D.accept_single_slotsP hh complete T P.hR P.toDescentM P.hopp j b q.earlier hrep q.single
    hwit hexcl (P.hadj j q.k q.i q.c q.b q.earlier hrep q.single b) hslots

/-- `AcceptBound` for the paper's rule (first bound of Lemma sig:accept): every slot of every
represented mark is selected with probability at least `15/128`, averaged over the family of
rules `T ω` (the optional witness coins) with weights `w`. -/
def AcceptBoundP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → PaperTests J A) : Prop :=
  ∀ j b, D.Represented (D.mark j) → 15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (T ω)) j b

/-- **`AcceptBound` for every single and double mark** from `DescentA` for each rule of the
family, the single test shapes, and the witness table at every double. -/
theorem acceptBound_ofP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (T : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (T ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (T ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w T b) :
    D.AcceptBoundP w T := by
  intro j b hrep
  by_cases hd : D.Double j
  · obtain ⟨h,htab⟩ := hdouble j b hd
    exact D.accept_double_tableP hh complete w T hw hsum (fun ω => (P ω).toDescentM)
      (fun ω => (P ω).hopp) h b htab
  · obtain ⟨q,hq⟩ := hsingle j b hd hrep
    exact mix_lowerP w _ _ hw hsum fun ω => D.accept_single_ofP hh complete (P ω) q b (hq ω)

/-- The same bound for a single deterministic rule (no optional coins). -/
theorem acceptBound_ofP_one (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (P : D.DescentA T)
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, D.SingleShapesP T q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j,
      D.DoubleTableP h (fun _ : Unit => (1:ℝ)) (fun _ => T) b) :
    ∀ j b, D.Represented (D.mark j) → 15/128 ≤ D.pickedR (D.paperRule T) j b := by
  intro j b hrep
  have h := D.acceptBound_ofP hh complete (fun _ : Unit => (1:ℝ)) (fun _ => T)
    (fun _ => zero_le_one) (by simp) (fun _ => P)
    (fun j b hd hr => by obtain ⟨q,hq⟩ := hsingle j b hd hr; exact ⟨q,fun _ => hq⟩)
    hdouble j b hrep
  simpa using h

end System
end Reservations.Selection
