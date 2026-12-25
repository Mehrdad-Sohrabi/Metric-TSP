import Shift.Affine

/-!
# A finite search for a strict common shift

For every pair of events evaluate the objective at two interior thirds.
Use the line through these points to locate a possible crossing of the
limit. Try the midpoint of the whole interval and the two midpoints on
either side of the crossing. Check all candidates, including breakpoints,
against the original exact rational objective.
-/

namespace Reservations.ShiftMachine
open Column Finset

def first (l h : ℚ) := (2*l+h)/3
def second (l h : ℚ) := (l+2*h)/3
def mid (l h : ℚ) := (l+h)/2

def slope (f : ℚ → ℚ) (l h : ℚ) :=
  (f (second l h) - f (first l h)) / (second l h - first l h)

def crossing (f : ℚ → ℚ) (K l h : ℚ) :=
  first l h + (K - f (first l h)) / slope f l h

def probes (f : ℚ → ℚ) (K l h : ℚ) : List ℚ :=
  let z := crossing f K l h
  [mid l h,mid l z,mid z h]

def choices (rs : Rows) :=
  let e := events rs
  e ++ e.flatMap fun l => e.flatMap fun h => probes (score rs) (limit rs) l h

def select (rs : Rows) := ((choices rs).filter (allowed rs)).headD 1

lemma crossing_eq {f : ℚ → ℚ} {K l h A B : ℚ} (hlh : l < h)
    (ha : A ≠ 0) (hlin : ∀ t ∈ Set.Ioo l h, f t = A*t + B) :
    A * crossing f K l h + B = K := by
  have hp : first l h ∈ Set.Ioo l h := by unfold first; constructor <;> linarith
  have hq : second l h ∈ Set.Ioo l h := by unfold second; constructor <;> linarith
  have hne : second l h - first l h ≠ 0 := by unfold first second; linarith
  have hsl : slope f l h = A := by
    rw [slope,hlin _ hp,hlin _ hq,div_eq_iff hne]
    ring
  rw [crossing,hsl,hlin _ hp,mul_add,mul_div_cancel₀ _ ha]
  ring

lemma probes_good {f : ℚ → ℚ} {K l h s : ℚ} (hs : s ∈ Set.Ioo l h)
    (hf : Piece f l h) (hgood : f s < K) :
    ∃ t ∈ probes f K l h, t ∈ Set.Ioo l h ∧ f t < K := by
  obtain ⟨A,B,hlin⟩ := hf
  rw [hlin _ hs] at hgood
  obtain ⟨hl,hh⟩ := hs
  let z := crossing f K l h
  have hm : mid l h ∈ Set.Ioo l h := by unfold mid; constructor <;> linarith
  by_cases hz : A = 0
  · refine ⟨_,List.mem_cons_self ..,hm,?_⟩
    rw [hlin _ hm]
    simp_all
  have he : A*z+B = K := crossing_eq (hl.trans hh) hz hlin
  rcases lt_or_gt_of_ne hz with ha|ha
  · have hzs : z < s := by
      by_contra! h
      linarith only [he,hgood,mul_le_mul_of_nonpos_left h ha.le]
    let t := mid z h
    have ht : z < t ∧ t < h := by unfold t mid; constructor <;> linarith
    by_cases hzl : l ≤ z
    · have ht' : t ∈ Set.Ioo l h := ⟨hzl.trans_lt ht.1, ht.2⟩
      refine ⟨t,by simp [probes,t,z],ht',?_⟩
      rw [hlin _ ht']
      linarith only [he,mul_lt_mul_of_neg_left ht.1 ha]
    · refine ⟨_,List.mem_cons_self ..,hm,?_⟩
      rw [hlin _ hm]
      have hlt := (lt_of_not_ge hzl).trans hm.1
      linarith only [he,mul_lt_mul_of_neg_left hlt ha]
  · have hsz : s < z := by
      by_contra! h
      linarith only [he,hgood,mul_le_mul_of_nonneg_left h ha.le]
    let t := mid l z
    have ht : l < t ∧ t < z := by unfold t mid; constructor <;> linarith
    by_cases hzh : z ≤ h
    · have ht' : t ∈ Set.Ioo l h := ⟨ht.1,ht.2.trans_le hzh⟩
      refine ⟨t,by simp [probes,t,z],ht',?_⟩
      rw [hlin _ ht']
      linarith only [he,mul_lt_mul_of_pos_left ht.2 ha]
    · refine ⟨_,List.mem_cons_self ..,hm,?_⟩
      rw [hlin _ hm]
      have hlt := hm.2.trans (lt_of_not_ge hzh)
      linarith only [he,mul_lt_mul_of_pos_left hlt ha]

lemma neighbours (rs : Rows) {s : ℚ} (h₁ : 1 < s) (h₂ : s < mu)
    (h : s ∉ events rs) :
    ∃ l ∈ events rs, ∃ r ∈ events rs, 1 ≤ l ∧ r ≤ mu ∧ s ∈ Set.Ioo l r ∧
      ∀ b ∈ events rs, b ∉ Set.Ioo l r := by
  let E := (events rs).toFinset
  have hlo : (E.filter (· < s)).Nonempty :=
    ⟨1,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..),h₁⟩⟩
  have hhi : (E.filter (s < ·)).Nonempty :=
    ⟨mu,mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [events]),h₂⟩⟩
  obtain ⟨l,hl,hlmax⟩ := exists_max_image _ id hlo
  obtain ⟨r,hr,hrmin⟩ := exists_min_image _ id hhi
  obtain ⟨hl,hls⟩ := mem_filter.mp hl
  obtain ⟨hr,hsr⟩ := mem_filter.mp hr
  refine ⟨l,List.mem_toFinset.mp hl,r,List.mem_toFinset.mp hr,hlmax 1 ?_,hrmin mu ?_,
    ⟨hls,hsr⟩,?_⟩
  · exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..),h₁⟩
  · exact mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [events]),h₂⟩
  intro b hb hin
  rcases lt_trichotomy b s with hlt|rfl|hgt
  · exact not_le.mpr hin.1 (hlmax b (mem_filter.mpr ⟨List.mem_toFinset.mpr hb,hlt⟩))
  · exact h hb
  · exact not_le.mpr hin.2 (hrmin b (mem_filter.mpr ⟨List.mem_toFinset.mpr hb,hgt⟩))

lemma choice_complete (rs : Rows) {s : ℚ} (h : Good rs s) :
    ∃ t ∈ choices rs, Good rs t := by
  by_cases he : s ∈ events rs
  · exact ⟨s,List.mem_append_left _ he,h⟩
  obtain ⟨l,hl,r,hr,hl1,hr1,hs,hgap⟩ := neighbours rs h.1 h.2.1 he
  obtain ⟨t,ht,hin,hgood⟩ := probes_good hs (score_piece rs hl1 hgap) h.2.2.2
  refine ⟨t,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨l,hl,List.mem_flatMap.mpr ⟨r,hr,ht⟩⟩),hl1.trans_lt hin.1,hin.2.trans_le hr1,?_,hgood⟩
  intro hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hev : a.1 ∈ events rs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_self ..⟩))
  exact hgap _ hev hin

theorem select_good (rs : Rows) (h : ∃ s, Good rs s) : Good rs (select rs) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht,hg⟩ := choice_complete rs hs
  have hm : t ∈ (choices rs).filter (allowed rs) :=
    List.mem_filter.mpr ⟨ht,(allowed_iff _ _).mpr hg⟩
  have hsel : select rs ∈ (choices rs).filter (allowed rs) := by
    unfold select
    cases e : (choices rs).filter (allowed rs) with
    | nil => exact (List.ne_nil_of_mem hm e).elim
    | cons _ _ => exact List.mem_cons_self ..
  exact (allowed_iff _ _).mp (List.mem_filter.mp hsel).2

end Reservations.ShiftMachine
