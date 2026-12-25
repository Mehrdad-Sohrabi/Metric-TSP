import Reservations.ChainOrder

/-!
# Rule (iii) at a wall: advance purchases for all admissible inners

This assembles the draft's rule (iii) purchase argument (proof of Lemma
`head:cover`, "For (iii), admissible inners form at most two nested chains …")
for a subtour point `x`, a wall `D` with cut at most three and a root `r ∉ D`.

The flexible directions `j : ι` have masses `mass j` and nonempty opposite cells
`A j`. Every admissible inner `I ∈ F` puts each opposite cell on one side
(`A j ⊆ I` or `A j ⊆ Y = (D ∪ I)ᶜ`). Absence of a witness means
`m(I) ≥ δ_I` and `m(Y) ≥ (e - a_I)/2`, and the wall is retained with
`M_f ≥ e`. A column `aux j k` from direction `j` to direction `k` costs at most
`base + ex j + ex k` and enters the row of every inner containing `A j` whose
complement contains `A k`.

Then `rule_iii_wall` gives one nonnegative vector meeting every deficit
`δ_I = missing x D I`, at total cost at most `base·e/2 + ∑ ex j · mass j`.
With `base = 2Js⁺(D)` and `ex j = J(s_j - s⁺(D))` this is
`J(s⁺e + ∑_j m_j (s_j - s⁺))`, the rule (iii) part of `J·Z_η`.

The proof splits the inners into two chains (`Admissible.two_chains`), takes
`d_L`, `d_R` as the largest deficits on the chains (`missing_two`,
`missing_inside` give `d_L + d_R ≤ e/2` and `δ_I + d_R ≤ (e - a_I)/2`), lays the
directions out with `chain_order`, and applies `rule_iii`.
-/
noncomputable section
namespace Reservations.TwoChain
open Finset TSPGap

section Reindex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (e : Fin N ≃ ι)

/-- A function on `ι` read along the enumeration `e`, zero beyond it. -/
def along (f : ι → ℝ) (k : ℕ) : ℝ := if h : k < N then f (e ⟨k,h⟩) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem along_nonneg {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) (k : ℕ) : 0 ≤ along e f k := by
  unfold along
  split_ifs
  · exact hf _
  · exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
theorem along_mul (f g : ι → ℝ) (k : ℕ) :
    along e f k * along e g k = along e (fun j => f j * g j) k := by
  unfold along
  split_ifs <;> simp

theorem sum_along (f : ι → ℝ) (T : Finset ι) {t : ℕ} (ht : t ≤ N)
    (hT : ∀ i : Fin N, e i ∈ T ↔ i.val < t) :
    ∑ k ∈ range t, along e f k = ∑ j ∈ T, f j := by
  have h1 : ∑ k ∈ range t, along e f k = ∑ k ∈ range N, if k < t then along e f k else 0 := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_range]
    omega
  have h2 : ∑ k ∈ range N, (if k < t then along e f k else 0) =
      ∑ i : Fin N, if i.val < t then f (e i) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if k < t then along e f k else 0)]
    refine sum_congr rfl fun i _ => ?_
    simp [along,i.isLt]
  have h3 : ∑ i : Fin N, (if i.val < t then f (e i) else 0) =
      ∑ i : Fin N, if e i ∈ T then f (e i) else 0 :=
    sum_congr rfl fun i _ => by simp only [hT]
  have h4 : ∑ i : Fin N, (if e i ∈ T then f (e i) else 0) = ∑ j ∈ T, f j := by
    refine (Equiv.sum_comp e (fun j => if j ∈ T then f j else 0)).trans ?_
    show ∑ j, (if j ∈ T then f j else 0) = _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [h1,h2,h3,h4]

theorem sum_along_all (f : ι → ℝ) : ∑ k ∈ range N, along e f k = ∑ j, f j :=
  sum_along e f univ le_rfl fun i => by simp [i.isLt]

end Reindex

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D : Finset (Fin n)} {r : Fin n}

/-- The rule (iii) advance purchases at a wall `D` with cut at most three. -/
theorem rule_iii_wall (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 3)
    (hD2 : 2 ≤ cutSum x D)
    (F : Finset (Finset (Fin n))) (hF : ∀ I ∈ F, Admissible.Side x D r I)
    {ι : Type} [Fintype ι] [DecidableEq ι] (mass : ι → ℝ) (mnn : ∀ j, 0 ≤ mass j)
    (A : ι → Finset (Fin n)) (Ane : ∀ j, (A j).Nonempty)
    (split : ∀ I ∈ F, ∀ j, A j ⊆ I ∨ A j ⊆ (D ∪ I)ᶜ)
    (nowit : ∀ I ∈ F,
      Admissible.missing x D I ≤ ∑ j ∈ univ.filter (fun j => A j ⊆ I), mass j ∧
      ((cutSum x D - 2) - (cutSum x I - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (D ∪ I)ᶜ), mass j)
    (big : cutSum x D - 2 ≤ ∑ j, mass j)
    {C : Type} [Fintype C] [DecidableEq C] (aux : ι → ι → C) (cost : C → ℝ) (base : ℝ)
    (ex : ι → ℝ) (hb : 0 ≤ base) (hex : ∀ j, 0 ≤ ex j)
    (hw : ∀ j k, j ≠ k → cost (aux j k) ≤ base + ex j + ex k)
    (f : Finset (Fin n) → C → ℝ) (hf : ∀ I c, 0 ≤ f I c)
    (enters : ∀ I ∈ F, ∀ j k, A j ⊆ I → A k ⊆ (D ∪ I)ᶜ → f I (aux j k) = 1) :
    ∃ v : C → ℝ, 0 ≤ v ∧ (∀ I ∈ F, Admissible.missing x D I ≤ ∑ c, f I c * v c) ∧
      ∑ c, cost c * v c ≤ base * ((cutSum x D - 2) / 2) + ∑ j, ex j * mass j := by
  have he : 0 ≤ (cutSum x D - 2) / 2 := by linarith
  have exm : 0 ≤ ∑ j, ex j * mass j := sum_nonneg fun j _ => mul_nonneg (hex j) (mnn j)
  -- with no flexible direction every deficit is nonpositive
  rcases isEmpty_or_nonempty ι with hι|hι
  · refine ⟨0,le_rfl,fun I hI => ?_,?_⟩
    · have h := (nowit I hI).1
      rw [univ_eq_empty,filter_empty,sum_empty] at h
      simpa using h
    · simp only [Pi.zero_apply,mul_zero,sum_const_zero]
      exact add_nonneg (mul_nonneg hb he) exm
  obtain ⟨C₁,C₂,hFC,ch1,ch2,dis⟩ := Admissible.two_chains hx hr hD F hF
  have mem1 : ∀ I ∈ C₁, I ∈ F := fun I h => hFC ▸ mem_union_left _ h
  have mem2 : ∀ I ∈ C₂, I ∈ F := fun I h => hFC ▸ mem_union_right _ h
  -- the side `Y` of an inner contains the root and the other chain's members
  have rootY : ∀ I ∈ F, r ∈ (D ∪ I)ᶜ := fun I hI =>
    mem_compl.mpr fun h => (mem_union.mp h).elim hr (hF I hI).root
  have insideY : ∀ I ∈ F, ∀ J ∈ F, Disjoint I J → J ⊆ (D ∪ I)ᶜ := by
    intro I hI J hJ dIJ v hv
    refine mem_compl.mpr fun h => (mem_union.mp h).elim (fun hd => ?_) (fun hi => ?_)
    · exact disjoint_left.mp (hF J hJ).off hv hd
    · exact disjoint_left.mp dIJ hi hv
  have restY : ∀ I ∈ F, ∀ J ∈ F, ((D ∪ I)ᶜ \ J).Nonempty := fun I hI J hJ =>
    ⟨r,mem_sdiff.mpr ⟨rootY I hI,(hF J hJ).root⟩⟩
  have jY : ∀ I ∈ F, 0 ≤ (cutSum x (D ∪ I)ᶜ - 2) / 2 := by
    intro I hI
    obtain ⟨i,hi⟩ := (hF I hI).ne
    have := Admissible.cut_ge hx ⟨r,rootY I hI⟩ (r := i)
      (fun h => (mem_compl.mp h) (mem_union_right _ hi))
    linarith
  have eqI : ∀ I ∈ F, Admissible.missing x D I =
      ((cutSum x D - 2) - (cutSum x I - 2) - (cutSum x (D ∪ I)ᶜ - 2)) / 2 :=
    fun I hI => Admissible.missing_eq (hF I hI).off
  -- the largest deficits on the two chains
  set L : ℝ := if h : C₁.Nonempty then C₁.sup' h (Admissible.missing x D) else 0 with hLdef
  set R : ℝ := if h : C₂.Nonempty then C₂.sup' h (Admissible.missing x D) else 0 with hRdef
  have mpos : ∀ I ∈ F, 0 < Admissible.missing x D I := fun I hI =>
    sub_pos.mpr (hF I hI).small
  have Lmax : ∀ I ∈ C₁, Admissible.missing x D I ≤ L := by
    intro I hI
    rw [hLdef,dif_pos ⟨I,hI⟩]
    exact le_sup' _ hI
  have Rmax : ∀ I ∈ C₂, Admissible.missing x D I ≤ R := by
    intro I hI
    rw [hRdef,dif_pos ⟨I,hI⟩]
    exact le_sup' _ hI
  have Lnn : 0 ≤ L := by
    by_cases h : C₁.Nonempty
    · obtain ⟨I,hI⟩ := h
      exact (mpos I (mem1 I hI)).le.trans (Lmax I hI)
    · rw [hLdef,dif_neg h]
  have Rnn : 0 ≤ R := by
    by_cases h : C₂.Nonempty
    · obtain ⟨I,hI⟩ := h
      exact (mpos I (mem2 I hI)).le.trans (Rmax I hI)
    · rw [hRdef,dif_neg h]
  have Lat : C₁.Nonempty → ∃ I ∈ C₁, L = Admissible.missing x D I := by
    intro h
    obtain ⟨I,hI,eq⟩ := exists_mem_eq_sup' h (Admissible.missing x D)
    exact ⟨I,hI,by rw [hLdef,dif_pos h,eq]⟩
  have Rat : C₂.Nonempty → ∃ I ∈ C₂, R = Admissible.missing x D I := by
    intro h
    obtain ⟨I,hI,eq⟩ := exists_mem_eq_sup' h (Admissible.missing x D)
    exact ⟨I,hI,by rw [hRdef,dif_pos h,eq]⟩
  have L0 : ¬C₁.Nonempty → L = 0 := fun h => by rw [hLdef,dif_neg h]
  have R0 : ¬C₂.Nonempty → R = 0 := fun h => by rw [hRdef,dif_neg h]
  -- `d_L + d_R ≤ e/2`
  have LR : L + R ≤ (cutSum x D - 2) / 2 := by
    by_cases h1 : C₁.Nonempty <;> by_cases h2 : C₂.Nonempty
    · obtain ⟨I,hI,eI⟩ := Lat h1
      obtain ⟨J,hJ,eJ⟩ := Rat h2
      rw [eI,eJ]
      exact Admissible.missing_two hx hr (hF I (mem1 I hI)) (hF J (mem2 J hJ)) (dis I hI J hJ)
    · obtain ⟨I,hI,eI⟩ := Lat h1
      rw [eI,R0 h2,add_zero]
      exact Admissible.missing_le hx hr (hF I (mem1 I hI))
    · obtain ⟨J,hJ,eJ⟩ := Rat h2
      rw [eJ,L0 h1,zero_add]
      exact Admissible.missing_le hx hr (hF J (mem2 J hJ))
    · rw [L0 h1,R0 h2,add_zero]
      exact he
  -- `δ_I + d_R ≤ (e - a_I)/2` on the left, symmetrically on the right
  have leftY : ∀ I ∈ C₁, Admissible.missing x D I + R ≤
      ((cutSum x D - 2) - (cutSum x I - 2)) / 2 := by
    intro I hI
    have hIF := mem1 I hI
    have eq := eqI I hIF
    by_cases h2 : C₂.Nonempty
    · obtain ⟨J,hJ,eJ⟩ := Rat h2
      have hJF := mem2 J hJ
      have := Admissible.missing_inside hx (hF I hIF) (hF J hJF)
        (insideY I hIF J hJF (dis I hI J hJ)) (restY I hIF J hJF)
      rw [eJ]
      linarith
    · rw [R0 h2]
      have := jY I hIF
      linarith
  have rightY : ∀ I ∈ C₂, Admissible.missing x D I + L ≤
      ((cutSum x D - 2) - (cutSum x I - 2)) / 2 := by
    intro I hI
    have hIF := mem2 I hI
    have eq := eqI I hIF
    by_cases h1 : C₁.Nonempty
    · obtain ⟨J,hJ,eJ⟩ := Lat h1
      have hJF := mem1 J hJ
      have := Admissible.missing_inside hx (hF I hIF) (hF J hJF)
        (insideY I hIF J hJF (dis J hJ I hI).symm) (restY I hIF J hJF)
      rw [eJ]
      linarith
    · rw [L0 h1]
      have := jY I hIF
      linarith
  -- the flexible directions of each inner, and their two chains
  set S : Finset (Fin n) → Finset ι := fun I => univ.filter fun j => A j ⊆ I with hS
  have S_mono : ∀ {I I'}, I ⊆ I' → S I ⊆ S I' := fun h j hj =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans h⟩
  have chainS : ∀ {𝓒 : Finset (Finset (Fin n))}, IsChain (· ⊆ ·) (𝓒 : Set (Finset (Fin n))) →
      IsChain (· ⊆ ·) ((𝓒.image S : Finset (Finset ι)) : Set (Finset ι)) := by
    intro 𝓒 ch a ha b hb hab
    obtain ⟨I,hI,rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨I',hI',rfl⟩ := mem_image.mp (mem_coe.mp hb)
    have ne : I ≠ I' := fun h => hab (by rw [h])
    rcases ch (mem_coe.mpr hI) (mem_coe.mpr hI') ne with h|h
    · exact .inl (S_mono h)
    · exact .inr (S_mono h)
  have disS : ∀ a ∈ C₁.image S, ∀ b ∈ C₂.image S, Disjoint a b := by
    intro a ha b hb
    obtain ⟨I,hI,rfl⟩ := mem_image.mp ha
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨v,hv⟩ := Ane j
    exact disjoint_left.mp (dis I hI J hJ) ((mem_filter.mp hj).2 hv) ((mem_filter.mp hj').2 hv)
  obtain ⟨e,hL,hR⟩ := chain_order (C₁.image S) (C₂.image S) (chainS ch1) (chainS ch2) disS
  choose! tL htL hL using hL
  choose! tR htR hR using hR
  -- the other side of an inner holds exactly the remaining directions
  have compl : ∀ I ∈ F, univ \ S I = univ.filter fun j => A j ⊆ (D ∪ I)ᶜ := by
    intro I hI
    ext j
    simp only [mem_sdiff,mem_univ,true_and,mem_filter,S]
    constructor
    · intro h
      exact (split I hI j).resolve_left h
    · intro h h'
      obtain ⟨v,hv⟩ := Ane j
      exact (mem_compl.mp (h hv)) (mem_union_right _ (h' hv))
  -- the layout
  have total : ∑ k ∈ range (Fintype.card ι), along e mass k = ∑ j, mass j := sum_along_all e mass
  let P : Data := {
    N := Fintype.card ι
    m := along e mass
    L := L
    R := R
    nn := along_nonneg e mnn
    hL := Lnn
    hR := Rnn
    fit := by rw [total]; linarith }
  have hM : P.M = ∑ j, mass j := total
  obtain ⟨d₀⟩ := hι
  let e' : ℕ → ι := fun k => if h : k < Fintype.card ι then e ⟨k,h⟩ else d₀
  have e'_eq : ∀ k (h : k < Fintype.card ι), e' k = e ⟨k,h⟩ := fun k h => dif_pos h
  let col : ℕ → ℕ → C := fun i k => aux (e' i) (e' k)
  -- prefix and suffix masses
  have prefixL : ∀ I ∈ C₁, P.pos (tL (S I)) = ∑ j ∈ S I, mass j := fun I hI =>
    sum_along e mass (S I) (htL _ (mem_image_of_mem S hI)) (hL _ (mem_image_of_mem S hI))
  have prefixR : ∀ I ∈ C₂, P.pos (tR (S I)) = ∑ j ∈ univ \ S I, mass j := by
    intro I hI
    refine sum_along e mass (univ \ S I) (htR _ (mem_image_of_mem S hI)) fun i => ?_
    rw [mem_sdiff,hR _ (mem_image_of_mem S hI)]
    simp only [mem_univ,true_and,not_le]
  have split_sum : ∀ I, ∑ j, mass j = ∑ j ∈ S I, mass j + ∑ j ∈ univ \ S I, mass j := by
    intro I
    rw [add_comm,sum_sdiff (subset_univ _)]
  obtain ⟨v,vnn,cover,costv⟩ := rule_iii P col F (fun I => decide (I ∈ C₁))
    (fun I => if I ∈ C₁ then tL (S I) else tR (S I)) (Admissible.missing x D) f hf
    (by
      intro I hI
      by_cases h : I ∈ C₁
      · rw [if_pos h]
        exact htL _ (mem_image_of_mem S h)
      · rw [if_neg h]
        have h2 : I ∈ C₂ := (mem_union.mp (hFC ▸ hI)).resolve_left h
        exact htR _ (mem_image_of_mem S h2))
    (by
      intro I hI hl i hi k hk hkN
      have h : I ∈ C₁ := of_decide_eq_true hl
      simp only [if_pos h] at hi hk
      have hiN : i < Fintype.card ι := lt_of_lt_of_le hi (htL _ (mem_image_of_mem S h))
      have ini : e ⟨i,hiN⟩ ∈ S I := (hL _ (mem_image_of_mem S h) ⟨i,hiN⟩).mpr hi
      have outk : e ⟨k,hkN⟩ ∉ S I := fun h' =>
        absurd ((hL _ (mem_image_of_mem S h) ⟨k,hkN⟩).mp h') (not_lt.mpr hk)
      show f I (aux (e' i) (e' k)) = 1
      rw [e'_eq i hiN,e'_eq k hkN]
      refine enters I hI _ _ (mem_filter.mp ini).2 ?_
      exact (split I hI _).resolve_left fun h' => outk (mem_filter.mpr ⟨mem_univ _,h'⟩))
    (by
      intro I hI hl i hi hiN k hk
      have h : I ∉ C₁ := fun h' => by simp [h'] at hl
      have h2 : I ∈ C₂ := (mem_union.mp (hFC ▸ hI)).resolve_left h
      simp only [if_neg h] at hi hk
      have hkN : k < Fintype.card ι := lt_of_lt_of_le hk (htR _ (mem_image_of_mem S h2))
      have ini : e ⟨i,hiN⟩ ∈ S I := (hR _ (mem_image_of_mem S h2) ⟨i,hiN⟩).mpr hi
      have outk : e ⟨k,hkN⟩ ∉ S I := fun h' =>
        absurd ((hR _ (mem_image_of_mem S h2) ⟨k,hkN⟩).mp h') (not_le.mpr hk)
      show f I (aux (e' i) (e' k)) = 1
      rw [e'_eq i hiN,e'_eq k hkN]
      refine enters I hI _ _ (mem_filter.mp ini).2 ?_
      exact (split I hI _).resolve_left fun h' => outk (mem_filter.mpr ⟨mem_univ _,h'⟩))
    (by
      intro I hI hl
      have h : I ∈ C₁ := of_decide_eq_true hl
      simp only [if_pos h]
      have pre := prefixL I h
      have sp := split_sum I
      have nw := nowit I hI
      have ly := leftY I h
      rw [compl I hI] at sp
      refine ⟨by rw [pre]; exact nw.1,Lmax I h,?_⟩
      rw [hM,pre]
      linarith [nw.2])
    (by
      intro I hI hl
      have h : I ∉ C₁ := fun h' => by simp [h'] at hl
      have h2 : I ∈ C₂ := (mem_union.mp (hFC ▸ hI)).resolve_left h
      simp only [if_neg h]
      have pre := prefixR I h2
      have sp := split_sum I
      have nw := nowit I hI
      have ry := rightY I h2
      rw [compl I hI] at sp pre
      refine ⟨?_,Rmax I h2,?_⟩
      · rw [hM,pre]
        linarith [nw.1]
      · rw [pre]
        linarith [nw.2])
    cost base (along e ex) hb (along_nonneg e hex)
    (by
      intro i hi k hk hik
      show cost (aux (e' i) (e' k)) ≤ base + along e ex i + along e ex k
      rw [e'_eq i hi,e'_eq k hk]
      have : e ⟨i,hi⟩ ≠ e ⟨k,hk⟩ := fun h' => hik (congrArg Fin.val (e.injective h'))
      have ai : along e ex i = ex (e ⟨i,hi⟩) := dif_pos hi
      have ak : along e ex k = ex (e ⟨k,hk⟩) := dif_pos hk
      rw [ai,ak]
      exact hw _ _ this)
  refine ⟨v,vnn,cover,costv.trans ?_⟩
  have exsum : ∑ i ∈ range P.N, along e ex i * P.m i = ∑ j, ex j * mass j := by
    change ∑ i ∈ range (Fintype.card ι), along e ex i * along e mass i = _
    simp_rw [along_mul]
    exact sum_along_all e _
  rw [exsum]
  have := mul_le_mul_of_nonneg_left LR hb
  change base * (L + R) + _ ≤ _
  linarith

/-- A wall row whose inner avoids the twin is not deficient once an advance vector gives it
at least its unscaled missing volume `1 - x'(W, V' ∖ O)`, where `x'` is the split point and
the wall cell is `O ∖ W`. So the rows of a rule (iii) wall that `rule_iii_wall` covers
(applied to the split point, with the twin as root) need no supplementary price in
`OnFlows.of_prices_adv`. -/
theorem not_deficient {n : ℕ} {x : Twins.Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) {W O : Finset (Fin (n+1))} (hW : Fin.last n ∉ W)
    (hWO : W ⊆ O) {cov : ℝ}
    (hcov : Admissible.missing (splitPoint x r) (O \ W) W ≤ cov) :
    1 ≤ Twins.incoming x r scale W O + cov := by
  rw [Twins.incoming_eq x r scale hW]
  unfold Admissible.missing at hcov
  rw [sdiff_union_of_subset hWO] at hcov
  have nn : 0 ≤ pairSum (splitPoint x r) W Oᶜ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Twins.split_feasible hx r).1 _
  have := mul_le_mul_of_nonneg_right hs nn
  linarith

/-- Rule (iii) on the actual wall rows: on the split point `x'`, with the twin as root, a wall
`D` of cut at most three and the admissible inners `F`, one advance vector makes every row
`(I, I ∪ D)` non-deficient (`incoming + coverage ≥ 1`), at cost at most
`base·e/2 + ∑ ex j · mass j`. -/
theorem rule_iii_rows {n : ℕ} {x : Twins.Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) {D : Finset (Fin (n+1))} (hr : Fin.last n ∉ D)
    (hD : cutSum (splitPoint x r) D ≤ 3) (hD2 : 2 ≤ cutSum (splitPoint x r) D)
    (F : Finset (Finset (Fin (n+1))))
    (hF : ∀ I ∈ F, Admissible.Side (splitPoint x r) D (Fin.last n) I)
    {ι : Type} [Fintype ι] [DecidableEq ι] (mass : ι → ℝ) (mnn : ∀ j, 0 ≤ mass j)
    (A : ι → Finset (Fin (n+1))) (Ane : ∀ j, (A j).Nonempty)
    (split : ∀ I ∈ F, ∀ j, A j ⊆ I ∨ A j ⊆ (D ∪ I)ᶜ)
    (nowit : ∀ I ∈ F,
      Admissible.missing (splitPoint x r) D I ≤ ∑ j ∈ univ.filter (fun j => A j ⊆ I), mass j ∧
      ((cutSum (splitPoint x r) D - 2) - (cutSum (splitPoint x r) I - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (D ∪ I)ᶜ), mass j)
    (big : cutSum (splitPoint x r) D - 2 ≤ ∑ j, mass j)
    {C : Type} [Fintype C] [DecidableEq C] (aux : ι → ι → C) (cost : C → ℝ) (base : ℝ)
    (ex : ι → ℝ) (hb : 0 ≤ base) (hex : ∀ j, 0 ≤ ex j)
    (hw : ∀ j k, j ≠ k → cost (aux j k) ≤ base + ex j + ex k)
    (f : Finset (Fin (n+1)) → C → ℝ) (hf : ∀ I c, 0 ≤ f I c)
    (enters : ∀ I ∈ F, ∀ j k, A j ⊆ I → A k ⊆ (D ∪ I)ᶜ → f I (aux j k) = 1) :
    ∃ v : C → ℝ, 0 ≤ v ∧
      (∀ I ∈ F, 1 ≤ Twins.incoming x r scale I (I ∪ D) + ∑ c, f I c * v c) ∧
      ∑ c, cost c * v c ≤
        base * ((cutSum (splitPoint x r) D - 2) / 2) + ∑ j, ex j * mass j := by
  obtain ⟨v,vnn,cover,costv⟩ := rule_iii_wall (Twins.split_feasible hx r) hr hD hD2 F hF
    mass mnn A Ane split nowit big aux cost base ex hb hex hw f hf enters
  refine ⟨v,vnn,fun I hI => not_deficient hx r hs (hF I hI).root subset_union_left ?_,costv⟩
  rw [union_sdiff_cancel_left (hF I hI).off]
  exact cover I hI

end Reservations.TwoChain
