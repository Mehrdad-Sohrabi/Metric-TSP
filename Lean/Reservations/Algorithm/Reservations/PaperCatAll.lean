import Reservations.PaperCatDouble
import Reservations.PaperExclusion112

/-!
# Closing the double case of the category 0 estimate in §13

We dispatch the witness table as in the inhomogeneous comparison,
now conditioned on the second mark also having bit zero.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem aside_optional {Ω J : Type} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (opt : Ω → Prop) (F : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (hprob : ∑ ω, w ω * ind (opt ω) ≤ 5/16)
    (h : ∀ ω, 9 * samples J / 128 - ind (opt ω) * (samples J / 16) ≤ F ω) :
    5 * samples J / 128 ≤ ∑ ω, w ω * F ω := by
  have hS := samples_pos (J := J)
  calc
    5 * samples J / 128 ≤ 9 * samples J / 128 -
        (∑ ω, w ω * ind (opt ω)) * (samples J / 16) := by
      linarith only [hS,mul_le_mul_of_nonneg_right hprob hS.le]
    _ = ∑ ω, w ω * (9 * samples J / 128 - ind (opt ω) * (samples J / 16)) := by
      simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,hsum,one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)

theorem aside_table (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    {j : J} (h : D.Doubled j) (b : Bool) (htab : D.DoubleTableP h w Tf b)
    {m : J} (H : D.IndepAt j m) :
    5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark m) x *
        D.massR (D.paperRule (Tf ω)) x (D.value j b)) := by
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := htab
  have hji := h.top
  have hjk := h.lt.trans h.top
  have hjl := h.lt'.trans h.top
  have hik : h.i ≠ h.k := fun e => by have := h.lt; rw [e] at this; exact lt_irrefl _ this
  have hil : h.i ≠ h.l := fun e => by have := h.lt'; rw [e] at this; exact lt_irrefl _ this
  have hB' : D.mark j = D.value h.i (!!h.d) + D.value h.k h.b := by
    rw [Bool.not_not]; exact h.left
  rcases hcase with hrep|⟨hcard,k₃,c₃,hj3,hW,hnopt,hprob⟩
  · refine mix_lowerP w _ _ hw hsum fun ω => ?_
    rcases hrep ω with ⟨hF,hWit⟩|⟨hF,hWit⟩
    · refine D.aside_double_rep hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
        h.right (hexcl ω) hWit H ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt h.lt' h.ne h.left h.right hslots hF
    · refine D.aside_double_rep hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt' h.lt h.right
        hB' (hexcl ω) hWit H ?_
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
    · refine mix_lowerP w _ _ hw hsum fun ω => ?_
      have hWit : (Tf ω).wit j b ⊆ {D.value h.i h.d, D.value h.i (!h.d)} := by
        intro y hy
        have hy' := (hW ω).2 hy
        rcases Finset.mem_insert.mp hy' with rfl|hy''
        · exact absurd hy (hnopt hpart ω)
        · rw [hpart] at hy''; exact hy''
      exact D.aside_double_partners hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt'
        h.left h.right (hexcl ω) (htests ω) hWit H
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
      have hper : ∀ {k₁ k₂ : J} {c₁ c₂ : Bool}, k₁ ≠ k₂ → D.ht k₁ < D.ht j → D.ht k₂ < D.ht j →
          D.forcedW O j = {D.value k₁ c₁, D.value k₂ c₂} →
          (D.value h.k h.b ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
            D.value h.l h.c ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A)) →
          5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark m) x *
        D.massR (D.paperRule (Tf ω)) x (D.value j b)) := by
        intro k₁ k₂ c₁ c₂ h12 hj1 hj2 hFeq hcov
        refine aside_optional w (fun ω => D.value k₃ c₃ ∈ (Tf ω).wit j b) _ hw hsum hprob fun ω => ?_
        have hwit : (Tf ω).wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃} := by
          intro y hy
          have hy' := (hW ω).2 hy
          rw [hFeq] at hy'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
          tauto
        exact D.aside_double_two hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
          h.right (hexcl ω) (htests ω) h12 hj1 hj2 H hj3 hwit hcov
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


namespace SelectiveScan
variable {D} {Ω : Type} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem double_side (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) :
    D.Cat0DoubleOpenP M.w M.tests := by
  intro j m b hd hm h
  obtain ⟨p,hp⟩ := S.doubles j b hd
  exact D.aside_table hh g.complete M.w M.tests M.nonnegative M.unit
    (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp)
    p b hp ⟨hm,h⟩

theorem cat0 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) :
    D.Cat0OpenP M.w M.tests :=
  D.cat0_ofP hh g M.w M.tests M.nonnegative M.unit M.descent S.singles
    (fun j b _ => M.accepted hh g S j b) S.upper S.lower (M.double_side hh g S)

end SelectiveScan
end Reservations.Selection.System
