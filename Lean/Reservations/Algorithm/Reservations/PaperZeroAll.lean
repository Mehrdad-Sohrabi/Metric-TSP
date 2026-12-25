import Reservations.PaperZeroDouble

/-!
# The positive homogeneous witness estimate in §13

The tested slot is free of the additional zero equation. The explicit
exception concerns an unrepresented mark with a marked top.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1900000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem zero_table (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    {j : J} (h : D.Doubled j) (b : Bool) (htab : D.DoubleTableP h w Tf b)
    {d : A} (H : D.ZeroRow j d) :
    5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss d x *
        D.massR (D.paperRule (Tf ω)) x (D.value j b)) := by
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := htab
  have hji := h.top
  have hjk := h.lt.trans h.top
  have hjl := h.lt'.trans h.top
  have hik : h.i ≠ h.k := fun e => by have := h.lt; rw [e] at this; exact lt_irrefl _ this
  have hil : h.i ≠ h.l := fun e => by have := h.lt'; rw [e] at this; exact lt_irrefl _ this
  have hB' : D.mark j = D.value h.i (!!h.d) + D.value h.k h.b := by
    rw [Bool.not_not]; exact h.left
  have hi := H.free hik h.left
  have hk := H.free hik.symm (h.left.trans (add_comm _ _))
  have hl := H.free hil.symm (h.right.trans (add_comm _ _))
  rcases hcase with hrep|⟨hcard,k₃,c₃,hj3,hW,hnopt,hprob⟩
  · refine mix_lowerP w _ _ hw hsum fun ω => ?_
    rcases hrep ω with ⟨hF,hWit⟩|⟨hF,hWit⟩
    · refine D.zero_double_rep hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
        h.right (hexcl ω) hWit H ?_
      rw [hO ω]
      exact D.rep_casesP hh h.lt h.lt' h.ne h.left h.right hslots hF
    · refine D.zero_double_rep hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt' h.lt h.right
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
      exact D.zero_double_partners hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt'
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
          D.mark k₁ ≠ d + D.mark j → D.mark k₂ ≠ d + D.mark j →
          D.forcedW O j = {D.value k₁ c₁, D.value k₂ c₂} →
          (D.value h.k h.b ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
            D.value h.l h.c ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A)) →
          5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss d x *
        D.massR (D.paperRule (Tf ω)) x (D.value j b)) := by
        intro k₁ k₂ c₁ c₂ h12 hj1 hj2 f1 f2 hFeq hcov
        refine aside_optional w (fun ω => D.value k₃ c₃ ∈ (Tf ω).wit j b) _ hw hsum hprob fun ω => ?_
        have hwit : (Tf ω).wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃} := by
          intro y hy
          have hy' := (hW ω).2 hy
          rw [hFeq] at hy'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
          tauto
        exact D.zero_double_two hh complete (Tf ω) (Δ ω) (hopp ω) j b h.lt h.lt' h.left
          h.right (hexcl ω) (htests ω) h12 hj1 hj2 H f1 f2 hj3 hwit hcov
      by_cases hAF : D.value h.k h.b ∈ D.forcedW O j
      · obtain ⟨y,hy,hyA⟩ := Finset.exists_mem_ne hcard1 (D.value h.k h.b)
        rcases hfour y hy with rfl|rfl|rfl|rfl
        · exact hper hik.symm hjk hji hk hi (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _))
        · exact absurd rfl hyA
        · exact hper hik.symm hjk hji hk hi (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _))
        · exact hper h.ne hjk hjl hk hl (hpair _ _ hAF hy hyA.symm)
            (Or.inl (Finset.mem_insert_self _ _))
      · by_cases hBF : D.value h.l h.c ∈ D.forcedW O j
        · obtain ⟨y,hy,hyB⟩ := Finset.exists_mem_ne hcard1 (D.value h.l h.c)
          rcases hfour y hy with rfl|rfl|rfl|rfl
          · exact hper hil.symm hjl hji hl hi (hpair _ _ hBF hy hyB.symm)
              (Or.inr (Finset.mem_insert_self _ _))
          · exact absurd hy hAF
          · exact hper hil.symm hjl hji hl hi (hpair _ _ hBF hy hyB.symm)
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

def zeroMass (j : J) (b : Bool) (d : A) :=
  ∑ ω, M.w ω * D.E 0 (fun x => miss d x *
    D.massR (D.paperRule (M.tests ω)) x (D.value j b))

theorem zero_mass (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (b : Bool) {d : A} (H : D.ZeroRow j d)
    (exc : ¬D.Represented (D.mark j) →
      ∀ mm, D.Top (D.ht mm) (D.mark j) → D.mark mm ≠ d + D.mark j) :
    samples J / 32 ≤ M.zeroMass j b d := by
  have hs := samples_pos (J := J)
  by_cases hd : D.Double j
  · obtain ⟨p,hp⟩ := S.doubles j b hd
    apply le_trans _ (D.zero_table hh g.complete M.w M.tests M.nonnegative M.unit
      (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp) p b hp H)
    linarith only [hs]
  unfold zeroMass
  apply mix_lowerP M.w _ _ M.nonnegative M.unit
  intro ω
  let P := M.descent ω
  by_cases hr : D.Represented (D.mark j)
  · obtain ⟨q,hq⟩ := S.singles j b hd hr
    have pair := q.pair.trans (add_comm _ _)
    have ne := D.ht_ne q.earlier
    have side := D.side_ofP hh g.complete P q b (hq ω)
    apply le_trans _ (D.aside_single_zero hh g.complete (M.tests ω) P.toDescentM P.hopp
      j b q.earlier pair side H.low H.nz (H.diff j le_rfl) (H.diff q.k q.below.le)
      (H.diff q.i (q.earlier.trans q.below).le) (H.free ne pair) (H.free ne.symm q.pair))
    linarith only [hs]
  obtain ⟨hw,hex,hop,hdel⟩ := S.unrep j b hr ω
  exact D.accept_unrep_zero hh g.complete _ P.hR P.toDescentM P.hopp j b hr hw hex hop hdel
    H.low H.nz (H.diff j le_rfl)
    (fun mm ht => ⟨H.diff mm (D.lower_top ht (D.mark_lower j)).le,exc hr mm ht⟩)

theorem zero_slot (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    (j : J) (b : Bool) (k : J) (c : Bool) :
    samples J / 32 ≤ M.zeroMass j b (D.value k c) := by
  have H : D.ZeroRow j (D.value k c) := by
    refine ⟨fun l hl => (D.top k c).1 l ((D.bound k).trans_le hl),D.slot_neP k c,
      fun i _ e => hh.sep i k c e.symm,?_⟩
    rintro ⟨i,v,a,d,_,eq⟩
    exact D.two_slots_neP hh i v k a d c eq.symm
  apply M.zero_mass hh g S b H
  intro _ mm ht he
  have eq : D.value k c = D.mark j + D.mark mm := by
    rw [he,add_comm (D.value k c),← add_assoc,double_zero,zero_add]
  have top : D.Top (D.ht mm) (D.value k c) := by
    rw [eq]
    exact D.top_add_belowP ht (D.mark_lower mm)
  obtain rfl := D.inj (D.unique_top (D.top k c) top)
  apply hh.sep j k (!c)
  exact add_left_cancel (show D.value k c + D.mark j = D.value k c + D.value k (!c) from
    he.symm.trans (D.partner k c).symm)

end SelectiveScan
end Reservations.Selection.System
