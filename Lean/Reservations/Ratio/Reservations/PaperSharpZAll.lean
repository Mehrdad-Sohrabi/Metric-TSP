import Reservations.PaperSharpZOpt

/-!
# The lower-slot bound for every design with separated pairs

The two hypotheses about XORs involve only the marks and their
representations. They impose no further conditions on the mixture.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

def SharpBoundZ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (j : J) (b : Bool)
    (d : A) : Prop :=
  7 * samples J ≤ 128 * ∑ ω, w ω *
    D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (Tf ω)) x (D.value j b))

theorem sharp_each_Z {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (j : J) (b : Bool) (d : A)
    (h : ∀ ω, 7 * samples J ≤ 128 * D.E 0 (fun x => (1 - miss d x) *
      D.massR (D.paperRule (Tf ω)) x (D.value j b))) : D.SharpBoundZ w Tf j b d := by
  have := mix_lowerP w _ _ hw hsum h
  unfold SharpBoundZ
  rw [mul_sum]
  refine this.trans (le_of_eq (sum_congr rfl fun ω _ => by ring))

/-- **The (sig:hom) dispatcher for doubles (Draft 8188–8205, 8348–8360).** -/
theorem sharp_table_Z (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    {j : J} (h : D.Doubled j) (b : Bool) (htab : D.DoubleTableP h w Tf b)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (g : D.Regular) {k : J} (eqd : d = D.mark k)
    (nc : D.NoComplement j k) (nl : D.NoLowerPair j k) :
    D.SharpBoundZ w Tf j b d := by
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
  · refine D.sharp_each_Z w Tf hw hsum j b d fun ω => ?_
    rcases hrep ω with ⟨hF,hWit⟩|⟨hF,hWit⟩
    · refine D.sharp_double_Z hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
        h.right (hexcl ω) hWit hd hd0 hdj g eqd nc ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt h.lt' h.ne h.left h.right hslots hF
    · refine D.sharp_double_Z hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt' h.lt h.right
        hB' (hexcl ω) hWit hd hd0 hdj g eqd nc ?_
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
    · refine D.sharp_each_Z w Tf hw hsum j b d fun ω => ?_
      have hWit : (Tf ω).wit j b ⊆ {D.value h.i h.d, D.value h.i (!h.d)} := by
        intro y hy
        have hy' := (hW ω).2 hy
        rcases Finset.mem_insert.mp hy' with rfl|hy''
        · exact absurd hy (hnopt hpart ω)
        · rw [hpart] at hy''; exact hy''
      exact D.sharp_partners_Z hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt'
        h.left h.right (hexcl ω) (htests ω) hWit hd hd0 hdj
    · have n1 := nc h.lt h.left
      have n2 := nc h.lt' h.right
      rw [add_comm (D.mark h.i)] at n1 n2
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
      -- per rule, two forced witnesses at distinct owners `k₁ ≠ k₂` covering `A` or `B`
      have hper : ∀ {k₁ k₂ : J} {c₁ c₂ : Bool}, k₁ ≠ k₂ → j ≠ k₁ → j ≠ k₂ →
          D.forcedW O j = {D.value k₁ c₁, D.value k₂ c₂} →
          (D.value h.k h.b ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
            D.value h.l h.c ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A)) →
          (D.mark k₁ + D.mark k₂ ≠ D.mark k ∧
            D.mark k₁ + D.mark k₂ ≠ D.mark j + D.mark k) →
          D.SharpBoundZ w Tf j b d := by
        intro k₁ k₂ c₁ c₂ h12 hj1 hj2 hFeq hcov sep
        refine D.sharp_opt_Z w Tf j b (fun ω => D.value k₃ c₃ ∈ (Tf ω).wit j b) hw hsum
          hprob fun ω => ?_
        have hwit : (Tf ω).wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃} := by
          intro y hy
          have hy' := (hW ω).2 hy
          rw [hFeq] at hy'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
          tauto
        exact D.sharp_two_Z hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
          h.right (hexcl ω) (htests ω) h12 hj1 hj2 hj3 hwit hcov hd hd0 hdj g eqd sep
      by_cases hAF : D.value h.k h.b ∈ D.forcedW O j
      · obtain ⟨y,hy,hyA⟩ := Finset.exists_mem_ne hcard1 (D.value h.k h.b)
        rcases hfour y hy with rfl|rfl|rfl|rfl
        · exact hper hik.symm hjk hji (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _)) n1
        · exact absurd rfl hyA
        · exact hper hik.symm hjk hji (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _)) n1
        · exact hper h.ne hjk hjl (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _)) (nl h)
      · by_cases hBF : D.value h.l h.c ∈ D.forcedW O j
        · obtain ⟨y,hy,hyB⟩ := Finset.exists_mem_ne hcard1 (D.value h.l h.c)
          rcases hfour y hy with rfl|rfl|rfl|rfl
          · exact hper hil.symm hjl hji (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _)) n2
          · exact absurd hy hAF
          · exact hper hil.symm hjl hji (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _)) n2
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


namespace SelectiveScan
variable {D} {Ω : Type} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem sharp_rep_Z (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {i k : J} (b : Bool) (ik : i ≠ k) (rep : D.Represented (D.mark i))
    (nc : D.NoComplement i k) (nl : D.NoLowerPair i k) :
    D.SharpBoundZ M.w M.tests i b (D.mark k) := by
  have ne : D.mark k ≠ D.mark i := fun he => ik (hh.inj he.symm)
  by_cases hd : D.Double i
  · obtain ⟨h,tab⟩ := S.doubles i b hd
    exact D.sharp_table_Z hh g.complete M.w M.tests M.nonnegative M.unit
      (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp) h b tab
      (D.mark_below k) (hh.nz k) ne g rfl nc nl
  obtain ⟨q,hq⟩ := S.singles i b hd rep
  exact D.sharp_each_Z M.w M.tests M.nonnegative M.unit i b (D.mark k) fun ω =>
    D.sharp_single_Z_of hh g.complete (M.descent ω) (D.claim3EstOpen_descP hh g.complete
      (M.descent ω)) q b (hq ω) (D.mark_below k) (hh.nz k) ne g rfl nc

end SelectiveScan
end Reservations.Selection.System
