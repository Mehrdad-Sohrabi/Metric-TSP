import Reservations.Twins

/-!
# Admissible inner sets at a wall

Fix a subtour point, a wall `D` and a root `r` outside it. A side is a
nonempty set outside `D` avoiding `r` that sends less than one to the rest
of the complement of `D`. These are the admissible inners of rule (iii) in
§"When to retain a wall", without the condition on original cells.

* Every side sends more than one to `D`, and so does the complement of a
  side outside `D`.
* If the wall cut is at most four, sides are laminar: two crossing sides
  split the complement of `D` into four parts with less than two between them,
  while the four cut constraints need at least `3 - e/2`.
* If the wall cut is at most three, no three disjoint sets outside `D` can
  each send more than one to `D`; in particular no two disjoint sides lie in
  a third, so sides form at most two chains.
* With `e` the excess of the wall cut and `δ_I = 1 - x(I,Y)` the missing
  volume of a side, `δ_I = (e - a_I - j_Y)/2 ≤ e/2`, two disjoint sides
  satisfy `δ_L + δ_R ≤ e/2`, and a side inside the complement `Y` of another
  side has `δ ≤ j_Y/2`.
-/
noncomputable section
namespace Reservations.Admissible
open Finset TSPGap
set_option maxHeartbeats 4000000

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ}

theorem pnn (hx : x ∈ subtourLP n) (S T : Finset (Fin n)) : 0 ≤ pairSum x S T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hx.1 _

theorem pair_mono (hx : x ∈ subtourLP n) (S : Finset (Fin n)) {T T' : Finset (Fin n)}
    (h : T ⊆ T') : pairSum x S T ≤ pairSum x S T' :=
  sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hx.1 _

theorem cut_ge (hx : x ∈ subtourLP n) {S : Finset (Fin n)} (ne : S.Nonempty) {r : Fin n}
    (hr : r ∉ S) : 2 ≤ cutSum x S :=
  hx.2.2 S ne fun h => hr (h ▸ mem_univ r)

/-- A set split into two disjoint parts. -/
theorem pair_two (S : Finset (Fin n)) {T U : Finset (Fin n)} (h : Disjoint T U) :
    pairSum x S (T ∪ U) = pairSum x S T + pairSum x S U :=
  pairSum_union_right x S h

/-- The cut of `P` when the cities split into `P` and four further disjoint sets. -/
theorem cut_four {P Q₁ Q₂ Q₃ Q₄ : Finset (Fin n)}
    (h₁₂ : Disjoint Q₁ Q₂) (h₁₃ : Disjoint Q₁ Q₃) (h₁₄ : Disjoint Q₁ Q₄)
    (h₂₃ : Disjoint Q₂ Q₃) (h₂₄ : Disjoint Q₂ Q₄) (h₃₄ : Disjoint Q₃ Q₄)
    (hc : Pᶜ = Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄) :
    cutSum x P = pairSum x P Q₁ + pairSum x P Q₂ + pairSum x P Q₃ + pairSum x P Q₄ := by
  rw [cutSum_eq_pairSum,hc,pair_two _ (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨h₁₄,h₂₄⟩,h₃₄⟩),
    pair_two _ (disjoint_union_left.mpr ⟨h₁₃,h₂₃⟩),pair_two _ h₁₂]

/-- The cut of `P` when the cities split into `P` and three further disjoint sets. -/
theorem cut_three {P Q₁ Q₂ Q₃ : Finset (Fin n)}
    (h₁₂ : Disjoint Q₁ Q₂) (h₁₃ : Disjoint Q₁ Q₃) (h₂₃ : Disjoint Q₂ Q₃)
    (hc : Pᶜ = Q₁ ∪ Q₂ ∪ Q₃) :
    cutSum x P = pairSum x P Q₁ + pairSum x P Q₂ + pairSum x P Q₃ := by
  rw [cutSum_eq_pairSum,hc,pair_two _ (disjoint_union_left.mpr ⟨h₁₃,h₂₃⟩),pair_two _ h₁₂]

/-- The cut of `P` when the cities split into `P` and two further disjoint sets. -/
theorem cut_two {P Q₁ Q₂ : Finset (Fin n)} (h₁₂ : Disjoint Q₁ Q₂) (hc : Pᶜ = Q₁ ∪ Q₂) :
    cutSum x P = pairSum x P Q₁ + pairSum x P Q₂ := by
  rw [cutSum_eq_pairSum,hc,pair_two _ h₁₂]

/-- A side of the wall `D` with root `r`. -/
structure Side (x : Sym2 (Fin n) → ℝ) (D : Finset (Fin n)) (r : Fin n) (I : Finset (Fin n)) :
    Prop where
  ne : I.Nonempty
  off : Disjoint I D
  root : r ∉ I
  small : pairSum x I (D ∪ I)ᶜ < 1

variable {D I J : Finset (Fin n)} {r : Fin n}

/-- The missing volume of a side. -/
def missing (x : Sym2 (Fin n) → ℝ) (D I : Finset (Fin n)) := 1 - pairSum x I (D ∪ I)ᶜ

theorem compl_side (h : Disjoint I D) : Iᶜ = D ∪ (D ∪ I)ᶜ := by
  ext v
  simp only [mem_compl,mem_union]
  constructor
  · intro hv
    by_cases hd : v ∈ D
    · exact .inl hd
    · exact .inr fun h' => h'.elim hd hv
  · rintro (hd|hv) hi
    · exact disjoint_left.mp h hi hd
    · exact hv (.inr hi)

theorem Side.into (hx : x ∈ subtourLP n) (h : Side x D r I) : 1 < pairSum x I D := by
  have hc := cut_ge hx h.ne h.root
  rw [cut_two (disjoint_left.mpr fun v hv hv' => (mem_compl.mp hv') (mem_union_left _ hv))
    (compl_side h.off)] at hc
  linarith only [hc,h.small]

theorem Side.away (hx : x ∈ subtourLP n) (hr : r ∉ D) (h : Side x D r I) :
    1 < pairSum x (D ∪ I)ᶜ D := by
  have ne : ((D ∪ I)ᶜ).Nonempty :=
    ⟨r,mem_compl.mpr fun h' => (mem_union.mp h').elim hr h.root⟩
  obtain ⟨i,hi⟩ := h.ne
  have hc := cut_ge hx ne (r := i) (fun h' => (mem_compl.mp h') (mem_union_right _ hi))
  rw [cut_two h.off.symm (compl_compl _)] at hc
  rw [pairSum_comm x _ I] at hc
  linarith only [hc,h.small]

/-- Three disjoint sets outside the wall, each sending more than one to it. -/
theorem three (hx : x ∈ subtourLP n) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : Disjoint A D) (hB : Disjoint B D) (hC : Disjoint C D)
    (ha : 1 < pairSum x A D) (hb : 1 < pairSum x B D) (hc : 1 < pairSum x C D) :
    3 < cutSum x D := by
  have sub : A ∪ B ∪ C ⊆ Dᶜ := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · exact mem_compl.mpr (disjoint_left.mp hA hv)
      · exact mem_compl.mpr (disjoint_left.mp hB hv)
    · exact mem_compl.mpr (disjoint_left.mp hC hv)
  have h := pair_mono hx D sub
  rw [← cutSum_eq_pairSum,pair_two _ (disjoint_union_left.mpr ⟨hAC,hBC⟩),pair_two _ hAB,
    pairSum_comm x D A,pairSum_comm x D B,pairSum_comm x D C] at h
  linarith only [h,ha,hb,hc]

/-- No three pairwise disjoint sides when the wall cut is at most three. -/
theorem no_three (hx : x ∈ subtourLP n) (hD : cutSum x D ≤ 3) {A B C : Finset (Fin n)}
    (hA : Side x D r A) (hB : Side x D r B) (hC : Side x D r C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) : False := by
  have := three hx hAB hAC hBC hA.off hB.off hC.off (hA.into hx) (hB.into hx) (hC.into hx)
  linarith

/-- No two disjoint sides inside a third when the wall cut is at most three. -/
theorem no_two_inside (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 3)
    {A B C : Finset (Fin n)} (hA : Side x D r A) (hB : Side x D r B) (hC : Side x D r C)
    (hAB : Disjoint A B) (hAC : A ⊆ C) (hBC : B ⊆ C) : False := by
  have dY : ∀ {P}, P ⊆ C → Disjoint P (D ∪ C)ᶜ := fun hP =>
    disjoint_left.mpr fun v hv hv' => (mem_compl.mp hv') (mem_union_right _ (hP hv))
  have dD : Disjoint (D ∪ C)ᶜ D :=
    disjoint_left.mpr fun v hv hv' => (mem_compl.mp hv) (mem_union_left _ hv')
  have := three hx hAB (dY hAC) (dY hBC) hA.off hB.off dD (hA.into hx) (hB.into hx)
    (hC.away hx hr)
  linarith

/-- Sides are laminar when the wall cut is at most four. -/
theorem laminar (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 4)
    (h₁ : Side x D r I) (h₂ : Side x D r J) :
    I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := by
  by_contra! hcon
  obtain ⟨n₁,n₂,n₃⟩ := hcon
  obtain ⟨b,hb⟩ := Finset.not_subset.mp n₁
  obtain ⟨c,hc⟩ := Finset.not_subset.mp n₂
  obtain ⟨a,ha⟩ := not_disjoint_iff.mp n₃
  set A := I ∩ J with hA
  set B := I \ J with hB
  set C := J \ I with hC
  set E := (D ∪ (I ∪ J))ᶜ with hE
  have iD : ∀ v, v ∈ I → v ∉ D := fun v h h' => disjoint_left.mp h₁.off h h'
  have jD : ∀ v, v ∈ J → v ∉ D := fun v h h' => disjoint_left.mp h₂.off h h'
  have mA : ∀ v, v ∈ A ↔ v ∈ I ∧ v ∈ J := fun v => mem_inter
  have mB : ∀ v, v ∈ B ↔ v ∈ I ∧ v ∉ J := fun v => mem_sdiff
  have mC : ∀ v, v ∈ C ↔ v ∈ J ∧ v ∉ I := fun v => mem_sdiff
  have mE : ∀ v, v ∈ E ↔ v ∉ D ∧ v ∉ I ∧ v ∉ J := fun v => by
    rw [hE,mem_compl,mem_union,mem_union]
    tauto
  have dis : ∀ {P Q : Finset (Fin n)}, (∀ v, v ∈ P → v ∈ Q → False) → Disjoint P Q :=
    fun h => disjoint_left.mpr fun v hp hq => h v hp hq
  have dAB : Disjoint A B := dis fun v h h' => by rw [mA] at h; rw [mB] at h'; tauto
  have dAC : Disjoint A C := dis fun v h h' => by rw [mA] at h; rw [mC] at h'; tauto
  have dBC : Disjoint B C := dis fun v h h' => by rw [mB] at h; rw [mC] at h'; tauto
  have dAD : Disjoint A D := dis fun v h h' => by rw [mA] at h; exact iD v h.1 h'
  have dBD : Disjoint B D := dis fun v h h' => by rw [mB] at h; exact iD v h.1 h'
  have dCD : Disjoint C D := dis fun v h h' => by rw [mC] at h; exact jD v h.1 h'
  have dAE : Disjoint A E := dis fun v h h' => by rw [mA] at h; rw [mE] at h'; tauto
  have dBE : Disjoint B E := dis fun v h h' => by rw [mB] at h; rw [mE] at h'; tauto
  have dCE : Disjoint C E := dis fun v h h' => by rw [mC] at h; rw [mE] at h'; tauto
  have dDE : Disjoint D E := dis fun v h h' => by rw [mE] at h'; tauto
  have setEq : ∀ {P Q : Finset (Fin n)}, (∀ v, v ∈ P ↔ v ∈ Q) → P = Q := fun h => ext h
  have cA : Aᶜ = B ∪ C ∪ D ∪ E := setEq fun v => by
    simp only [mem_compl,mem_union,mA,mB,mC,mE]; have := iD v; have := jD v; tauto
  have cB : Bᶜ = A ∪ C ∪ D ∪ E := setEq fun v => by
    simp only [mem_compl,mem_union,mA,mB,mC,mE]; have := iD v; have := jD v; tauto
  have cC : Cᶜ = A ∪ B ∪ D ∪ E := setEq fun v => by
    simp only [mem_compl,mem_union,mA,mB,mC,mE]; have := iD v; have := jD v; tauto
  have cE : Eᶜ = A ∪ B ∪ C ∪ D := setEq fun v => by
    simp only [mem_compl,mem_union,mA,mB,mC,mE]; have := iD v; have := jD v; tauto
  have cD : Dᶜ = A ∪ B ∪ C ∪ E := setEq fun v => by
    simp only [mem_compl,mem_union,mA,mB,mC,mE]; have := iD v; have := jD v; tauto
  have kA := cut_four (x := x) dBC dBD dBE dCD dCE dDE cA
  have kB := cut_four (x := x) dAC dAD dAE dCD dCE dDE cB
  have kC := cut_four (x := x) dAB dAD dAE dBD dBE dDE cC
  have kE := cut_four (x := x) dAB dAC dAD dBC dBD dCD cE
  have kD := cut_four (x := x) dAB dAC dAE dBC dBE dCE cD
  have eI : I = A ∪ B := setEq fun v => by
    simp only [mem_union,mA,mB]; tauto
  have eJ : J = A ∪ C := setEq fun v => by
    simp only [mem_union,mA,mC]; tauto
  have rI : (D ∪ I)ᶜ = C ∪ E := setEq fun v => by
    simp only [mem_compl,mem_union,mC,mE]; have := iD v; have := jD v; tauto
  have rJ : (D ∪ J)ᶜ = B ∪ E := setEq fun v => by
    simp only [mem_compl,mem_union,mB,mE]; have := iD v; have := jD v; tauto
  have s₁ := h₁.small
  have s₂ := h₂.small
  rw [rI,pair_two _ dCE] at s₁
  rw [rJ,pair_two _ dBE] at s₂
  rw [eI,pairSum_union_left x _ dAB,pairSum_union_left x _ dAB] at s₁
  rw [eJ,pairSum_union_left x _ dAC,pairSum_union_left x _ dAC] at s₂
  have hrE : r ∈ E := (mE r).mpr ⟨hr,h₁.root,h₂.root⟩
  have hAne : A.Nonempty := ⟨a,(mA a).mpr ha⟩
  have gA := cut_ge hx hAne (r := r) (fun h => disjoint_left.mp dAE h hrE)
  have gB := cut_ge hx ⟨b,(mB b).mpr hb⟩ (r := r) (fun h => disjoint_left.mp dBE h hrE)
  have gC := cut_ge hx ⟨c,(mC c).mpr hc⟩ (r := r) (fun h => disjoint_left.mp dCE h hrE)
  have gE := cut_ge hx ⟨r,hrE⟩ (r := a) (fun h => disjoint_left.mp dAE ((mA a).mpr ha) h)
  have p := pnn hx
  have sAB := pairSum_comm x A B
  have sAC := pairSum_comm x A C
  have sAD := pairSum_comm x A D
  have sAE := pairSum_comm x A E
  have sBC := pairSum_comm x B C
  have sBD := pairSum_comm x B D
  have sBE := pairSum_comm x B E
  have sCD := pairSum_comm x C D
  have sCE := pairSum_comm x C E
  have sDE := pairSum_comm x D E
  linarith only [kA,kB,kC,kE,kD,s₁,s₂,gA,gB,gC,gE,hD,sAB,sAC,sAD,sAE,sBC,sBD,sBE,sCD,sCE,sDE,
    p A B,p A C,p A E,p B C,p B E,p C E]

/-- The missing volume of a side, in terms of the three excesses. -/
theorem missing_eq (h : Disjoint I D) :
    missing x D I = ((cutSum x D - 2) - (cutSum x I - 2) - (cutSum x (D ∪ I)ᶜ - 2)) / 2 := by
  have dDY : Disjoint D (D ∪ I)ᶜ :=
    disjoint_left.mpr fun v hv hv' => (mem_compl.mp hv') (mem_union_left _ hv)
  have dIY : Disjoint I (D ∪ I)ᶜ :=
    disjoint_left.mpr fun v hv hv' => (mem_compl.mp hv') (mem_union_right _ hv)
  have cI := cut_two (x := x) dDY (compl_side h)
  have cY := cut_two (x := x) h.symm (compl_compl (D ∪ I))
  have cD := cut_two (x := x) dIY (show Dᶜ = I ∪ (D ∪ I)ᶜ from by
    ext v
    simp only [mem_compl,mem_union]
    have := fun hv : v ∈ I => disjoint_left.mp h hv
    tauto)
  have s1 := pairSum_comm x I D
  have s2 := pairSum_comm x I (D ∪ I)ᶜ
  have s3 := pairSum_comm x D (D ∪ I)ᶜ
  unfold missing
  linarith only [cI,cY,cD,s1,s2,s3]

/-- A single side misses at most half the excess of the wall. -/
theorem missing_le (hx : x ∈ subtourLP n) (hr : r ∉ D) (h : Side x D r I) :
    missing x D I ≤ (cutSum x D - 2) / 2 := by
  rw [missing_eq h.off]
  have gI := cut_ge hx h.ne h.root
  obtain ⟨i,hi⟩ := h.ne
  have gY := cut_ge hx (r := i) ⟨r,mem_compl.mpr fun h' => (mem_union.mp h').elim hr h.root⟩
    (fun h' => (mem_compl.mp h') (mem_union_right _ hi))
  linarith only [gI,gY]

/-- Two disjoint sides together miss at most half the excess of the wall. -/
theorem missing_two (hx : x ∈ subtourLP n) (hr : r ∉ D) (hI : Side x D r I) (hJ : Side x D r J)
    (hIJ : Disjoint I J) :
    missing x D I + missing x D J ≤ (cutSum x D - 2) / 2 := by
  set Z := (D ∪ (I ∪ J))ᶜ with hZ
  have iD : ∀ v, v ∈ I → v ∉ D := fun v h h' => disjoint_left.mp hI.off h h'
  have jD : ∀ v, v ∈ J → v ∉ D := fun v h h' => disjoint_left.mp hJ.off h h'
  have ij : ∀ v, v ∈ I → v ∉ J := fun v h h' => disjoint_left.mp hIJ h h'
  have mZ : ∀ v, v ∈ Z ↔ v ∉ D ∧ v ∉ I ∧ v ∉ J := fun v => by
    rw [hZ,mem_compl,mem_union,mem_union]
    tauto
  have dis : ∀ {P Q : Finset (Fin n)}, (∀ v, v ∈ P → v ∈ Q → False) → Disjoint P Q :=
    fun h => disjoint_left.mpr fun v hp hq => h v hp hq
  have dIZ : Disjoint I Z := dis fun v h h' => by rw [mZ] at h'; tauto
  have dJZ : Disjoint J Z := dis fun v h h' => by rw [mZ] at h'; tauto
  have dDZ : Disjoint D Z := dis fun v h h' => by rw [mZ] at h'; tauto
  have setEq : ∀ {P Q : Finset (Fin n)}, (∀ v, v ∈ P ↔ v ∈ Q) → P = Q := fun h => ext h
  have cI : Iᶜ = J ∪ D ∪ Z := setEq fun v => by
    simp only [mem_compl,mem_union,mZ]; have := iD v; have := jD v; have := ij v; tauto
  have cJ : Jᶜ = I ∪ D ∪ Z := setEq fun v => by
    simp only [mem_compl,mem_union,mZ]; have := iD v; have := jD v; have := ij v; tauto
  have cZ : Zᶜ = I ∪ J ∪ D := setEq fun v => by
    simp only [mem_compl,mem_union,mZ]; have := iD v; have := jD v; have := ij v; tauto
  have cD : Dᶜ = I ∪ J ∪ Z := setEq fun v => by
    simp only [mem_compl,mem_union,mZ]; have := iD v; have := jD v; have := ij v; tauto
  have kI := cut_three (x := x) hJ.off dJZ dDZ cI
  have kJ := cut_three (x := x) hI.off dIZ dDZ cJ
  have kZ := cut_three (x := x) hIJ hI.off hJ.off cZ
  have kD := cut_three (x := x) hIJ dIZ dJZ cD
  have rI : (D ∪ I)ᶜ = J ∪ Z := setEq fun v => by
    simp only [mem_compl,mem_union,mZ]; have := iD v; have := jD v; have := ij v; tauto
  have rJ : (D ∪ J)ᶜ = I ∪ Z := setEq fun v => by
    simp only [mem_compl,mem_union,mZ]; have := iD v; have := jD v; have := ij v; tauto
  have hrZ : r ∈ Z := (mZ r).mpr ⟨hr,hI.root,hJ.root⟩
  obtain ⟨i,hi⟩ := hI.ne
  have gI := cut_ge hx hI.ne hI.root
  have gJ := cut_ge hx hJ.ne hJ.root
  have gZ := cut_ge hx ⟨r,hrZ⟩ (r := i) (fun h => disjoint_left.mp dIZ hi h)
  unfold missing
  rw [rI,pair_two _ dJZ,rJ,pair_two _ dIZ]
  have p := pnn hx
  have sIJ := pairSum_comm x I J
  have sID := pairSum_comm x I D
  have sIZ := pairSum_comm x I Z
  have sJD := pairSum_comm x J D
  have sJZ := pairSum_comm x J Z
  have sDZ := pairSum_comm x D Z
  linarith only [kI,kJ,kZ,kD,gI,gJ,gZ,sIJ,sID,sIZ,sJD,sJZ,sDZ,p I J]

/-- A side `K` inside the complement `Y` of another side `I` misses at most half the
excess of `Y`: the paper's bound `d_R ≤ j_Y/2`. -/
theorem missing_inside (hx : x ∈ subtourLP n) (hI : Side x D r I)
    (hK : Side x D r K) (hKY : K ⊆ (D ∪ I)ᶜ) (hne : ((D ∪ I)ᶜ \ K).Nonempty) :
    missing x D K ≤ (cutSum x (D ∪ I)ᶜ - 2) / 2 := by
  set Y := (D ∪ I)ᶜ with hY
  set W := Y \ K with hW
  have mY : ∀ v, v ∈ Y ↔ v ∉ D ∧ v ∉ I := fun v => by
    rw [hY,mem_compl,mem_union]
    tauto
  have mW : ∀ v, v ∈ W ↔ v ∉ D ∧ v ∉ I ∧ v ∉ K := fun v => by
    rw [hW,mem_sdiff,mY]
    tauto
  have kY : ∀ v, v ∈ K → v ∉ D ∧ v ∉ I := fun v h => (mY v).mp (hKY h)
  have iD : ∀ v, v ∈ I → v ∉ D := fun v h h' => disjoint_left.mp hI.off h h'
  have dis : ∀ {P Q : Finset (Fin n)}, (∀ v, v ∈ P → v ∈ Q → False) → Disjoint P Q :=
    fun h => disjoint_left.mpr fun v hp hq => h v hp hq
  have dDI : Disjoint D I := hI.off.symm
  have dDK : Disjoint D K := dis fun v h h' => (kY v h').1 h
  have dIK : Disjoint I K := dis fun v h h' => (kY v h').2 h
  have dDW : Disjoint D W := dis fun v h h' => ((mW v).mp h').1 h
  have dIW : Disjoint I W := dis fun v h h' => ((mW v).mp h').2.1 h
  have dKW : Disjoint K W := dis fun v h h' => ((mW v).mp h').2.2 h
  have setEq : ∀ {P Q : Finset (Fin n)}, (∀ v, v ∈ P ↔ v ∈ Q) → P = Q := fun h => ext h
  have cW : Wᶜ = D ∪ I ∪ K := setEq fun v => by
    simp only [mem_compl,mem_union,mW]; have := kY v; have := iD v; tauto
  have cK : Kᶜ = D ∪ I ∪ W := setEq fun v => by
    simp only [mem_compl,mem_union,mW]; have := kY v; have := iD v; tauto
  have eY : Y = K ∪ W := setEq fun v => by
    simp only [mem_union,mW,mY]; have := kY v; tauto
  have rK : (D ∪ K)ᶜ = I ∪ W := setEq fun v => by
    simp only [mem_compl,mem_union,mW]; have := kY v; have := iD v; tauto
  have kW := cut_three (x := x) dDI dDK dIK cW
  have kK := cut_three (x := x) dDI dDW dIW cK
  have kY' := cut_two (x := x) dDI (show Yᶜ = D ∪ I from compl_compl _)
  rw [eY,pairSum_union_left x _ dKW,pairSum_union_left x _ dKW] at kY'
  obtain ⟨i,hi⟩ := hI.ne
  have gW := cut_ge hx hne (r := i) (fun h => ((mW i).mp h).2.1 hi)
  have gK := cut_ge hx hK.ne hK.root
  unfold missing
  rw [← hY,eY] at *
  rw [rK,pair_two _ dIW]
  have p := pnn hx
  have s := pairSum_comm x K W
  linarith only [kW,kK,kY',gW,gK,s,p K I]

/-- When the wall cut is at most three, the sides of a finite family split into two chains
whose members are disjoint from each other: the two nested chains of rule (iii). -/
theorem two_chains (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 3)
    (F : Finset (Finset (Fin n))) (hF : ∀ I ∈ F, Side x D r I) :
    ∃ C₁ C₂ : Finset (Finset (Fin n)), F = C₁ ∪ C₂ ∧
      IsChain (· ⊆ ·) (C₁ : Set (Finset (Fin n))) ∧ IsChain (· ⊆ ·) (C₂ : Set (Finset (Fin n))) ∧
      ∀ I ∈ C₁, ∀ J ∈ C₂, Disjoint I J := by
  have lam : ∀ I ∈ F, ∀ J ∈ F, I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := fun I hI J hJ =>
    laminar hx hr (by linarith) (hF I hI) (hF J hJ)
  by_cases hd : ∃ I ∈ F, ∃ J ∈ F, Disjoint I J
  · obtain ⟨I,hI,J,hJ,hIJ⟩ := hd
    have meets : ∀ K ∈ F, (¬ Disjoint K I ∧ Disjoint K J) ∨ (Disjoint K I ∧ ¬ Disjoint K J) := by
      intro K hK
      by_cases kI : Disjoint K I <;> by_cases kJ : Disjoint K J
      · exact (no_three hx hD (hF K hK) (hF I hI) (hF J hJ) kI kJ hIJ).elim
      · exact .inr ⟨kI,kJ⟩
      · exact .inl ⟨kI,kJ⟩
      · exfalso
        have sI : I ⊆ K := by
          rcases lam K hK I hI with h|h|h
          · exact absurd (disjoint_of_subset_left h hIJ) kJ
          · exact h
          · exact absurd h kI
        have sJ : J ⊆ K := by
          rcases lam K hK J hJ with h|h|h
          · exact absurd (disjoint_of_subset_left h hIJ.symm) kI
          · exact h
          · exact absurd h kJ
        exact no_two_inside hx hr hD (hF I hI) (hF J hJ) (hF K hK) hIJ sI sJ
    refine ⟨F.filter (fun K => ¬ Disjoint K I),F.filter (fun K => Disjoint K I),
      by ext K; simp only [mem_union,mem_filter]; tauto,?_,?_,?_⟩
    · -- members meeting `I` are nested
      intro K hK K' hK' ne
      obtain ⟨hK,kI⟩ := mem_filter.mp hK
      obtain ⟨hK',kI'⟩ := mem_filter.mp hK'
      have cmpI : ∀ L ∈ F, ¬ Disjoint L I → L ⊆ I ∨ I ⊆ L := fun L hL hn => by
        rcases lam L hL I hI with h|h|h
        · exact .inl h
        · exact .inr h
        · exact absurd h hn
      rcases cmpI K hK kI with a|a <;> rcases cmpI K' hK' kI' with b|b
      · rcases lam K hK K' hK' with h|h|h
        · exact .inl h
        · exact .inr h
        · exact (no_two_inside hx hr hD (hF K hK) (hF K' hK') (hF I hI) h a b).elim
      · exact .inl (a.trans b)
      · exact .inr (b.trans a)
      · rcases lam K hK K' hK' with h|h|h
        · exact .inl h
        · exact .inr h
        · obtain ⟨v,hv⟩ := (hF I hI).ne
          exact absurd (disjoint_left.mp h (a hv) (b hv)) id
    · -- members meeting `J` are nested
      intro K hK K' hK' ne
      obtain ⟨hK,kI⟩ := mem_filter.mp hK
      obtain ⟨hK',kI'⟩ := mem_filter.mp hK'
      have kJ : ¬ Disjoint K J := ((meets K hK).resolve_left fun h => h.1 kI).2
      have kJ' : ¬ Disjoint K' J := ((meets K' hK').resolve_left fun h => h.1 kI').2
      have cmpJ : ∀ L ∈ F, ¬ Disjoint L J → L ⊆ J ∨ J ⊆ L := fun L hL hn => by
        rcases lam L hL J hJ with h|h|h
        · exact .inl h
        · exact .inr h
        · exact absurd h hn
      rcases cmpJ K hK kJ with a|a <;> rcases cmpJ K' hK' kJ' with b|b
      · rcases lam K hK K' hK' with h|h|h
        · exact .inl h
        · exact .inr h
        · exact (no_two_inside hx hr hD (hF K hK) (hF K' hK') (hF J hJ) h a b).elim
      · exact .inl (a.trans b)
      · exact .inr (b.trans a)
      · rcases lam K hK K' hK' with h|h|h
        · exact .inl h
        · exact .inr h
        · obtain ⟨v,hv⟩ := (hF J hJ).ne
          exact absurd (disjoint_left.mp h (a hv) (b hv)) id
    · -- the two chains are disjoint
      intro K hK K' hK'
      obtain ⟨hK,kI⟩ := mem_filter.mp hK
      obtain ⟨hK',kI'⟩ := mem_filter.mp hK'
      have kJ' : ¬ Disjoint K' J := ((meets K' hK').resolve_left fun h => h.1 kI').2
      have kJ : Disjoint K J := ((meets K hK).resolve_right fun h => kI h.1).2
      rcases lam K hK K' hK' with h|h|h
      · exact absurd (disjoint_of_subset_left h kI') kI
      · exact absurd (disjoint_of_subset_left h kJ) kJ'
      · exact h
  · push Not at hd
    refine ⟨F,∅,by simp,?_,by simp,by simp⟩
    intro K hK K' hK' _
    rcases lam K hK K' hK' with h|h|h
    · exact .inl h
    · exact .inr h
    · exact absurd h (hd K hK K' hK')

end Reservations.Admissible
