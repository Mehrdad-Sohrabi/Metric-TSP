import Reservations.LinkLevels

/-!
# The lifetime of a Kruskal component

Every proper vertex set is considered once. The levels at which it is
a component form an interval. Its first threshold has a left endpoint
given by the layer width. Rounding both endpoints to the common grid
makes the entire interval disappear exactly when they round to the same
price. Zero is retained as the formation price of free components.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec n} {s t : ℝ} {U : Finset (Fin n)}

def band (c : Vec n) (U : Finset (Fin n)) :=
  (levels c).filter (Appears c U)

def members (c : Vec n) : Finset (Finset (Fin n)) :=
  univ.filter fun U => U ≠ univ ∧ (band c U).Nonempty

theorem appears_level (h : t ∈ band c U) : Appears c U t := (mem_filter.mp h).2

theorem member_info (h : U ∈ members c) : U.Nonempty ∧ U ≠ univ := by
  obtain ⟨ne,⟨t,ht⟩⟩ := (mem_filter.mp h).2
  exact ⟨(appears_level ht).nonempty,ne⟩

theorem member_band (h : U ∈ members c) : (band c U).Nonempty :=
  (mem_filter.mp h).2.2

theorem member_nested (h : U ∈ members c) {V : Finset (Fin n)} (g : V ∈ members c)
    (meet : (U ∩ V).Nonempty) : U ⊆ V ∨ V ⊆ U := by
  obtain ⟨a,ha⟩ := member_band h
  obtain ⟨b,hb⟩ := member_band g
  rcases le_total a b with le|le
  · exact .inl ((appears_level ha).nested (appears_level hb) le meet)
  · exact .inr ((appears_level hb).nested (appears_level ha) le (by rw [inter_comm]; exact meet))

def first (c : Vec n) (U : Finset (Fin n)) :=
  if ne : (band c U).Nonempty then (band c U).min' ne else 0

def last (c : Vec n) (U : Finset (Fin n)) :=
  if ne : (band c U).Nonempty then (band c U).max' ne else 0

theorem first_mem (h : U ∈ members c) : first c U ∈ band c U := by
  rw [first,dite_eq_left (member_band h)]
  exact min'_mem _ _

theorem last_mem (h : U ∈ members c) : last c U ∈ band c U := by
  rw [last,dite_eq_left (member_band h)]
  exact max'_mem _ _

theorem interval (h : U ∈ members c) (ht : t ∈ levels c) :
    Appears c U t ↔ first c U ≤ t ∧ t ≤ last c U := by
  constructor
  · intro ha
    have b : t ∈ band c U := mem_filter.mpr ⟨ht,ha⟩
    rw [first,last,dite_eq_left (member_band h),dite_eq_left (member_band h)]
    exact ⟨min'_le _ _ b,le_max' _ _ b⟩
  · rintro ⟨h₁,h₂⟩
    exact (appears_level (first_mem h)).middle (appears_level (last_mem h)) h₁ h₂

def start (hc : IsMetric c) (U : Finset (Fin n)) :=
  first c U - width hc (first c U)

theorem left_bounds (hc : IsMetric c) (ht : t ∈ levels c) :
    0 ≤ t-width hc t ∧ t-width hc t ≤ t := by
  obtain ⟨nn,eq⟩ := (hasWidth hc).choose_spec
  have h := single_le_sum (s := levels c)
    (f := fun a => if a ≤ t then width hc a else 0)
    (fun a ha => by split_ifs; exact nn a ha; exact le_rfl) ht
  rw [ite_eq_left le_rfl] at h
  exact ⟨sub_nonneg.mpr (h.trans_eq (eq t ht)),sub_le_self _ (nn t ht)⟩

theorem bounds (hc : IsMetric c) (h : U ∈ members c) :
    0 ≤ start hc U ∧ start hc U ≤ last c U := by
  have f := first_mem h
  have ht := (mem_filter.mp f).1
  obtain ⟨hn,hl⟩ := left_bounds hc ht
  exact ⟨hn,hl.trans (((interval h ht).mp (appears_level f)).2)⟩

/-- A single component pays the difference of the cumulative prices
at its endpoints. All sums are finite even when the lower endpoint is zero. -/
theorem band_charge (hc : IsMetric c) (s : ℝ) (h : U ∈ members c) :
    (∑ t ∈ levels c, if Appears c U t then jump (width hc) (accumulated s) t else 0) =
    accumulated s (last c U) - accumulated s (start hc U) := by
  let J := jump (width hc) (accumulated s)
  have tel := telescope (levels c) (hasWidth hc).choose_spec.2
    (accumulated s) (by simp [accumulated])
  have fl := (mem_filter.mp (first_mem h)).1
  have ll := (mem_filter.mp (last_mem h)).1
  have le := ((interval h fl).mp (appears_level (first_mem h))).2
  have lhs : accumulated s (start hc U) =
      ∑ t ∈ levels c, if t < first c U then J t else 0 := by
    have hf := tel _ fl
    have hgap : accumulated s (start hc U) = accumulated s (first c U)-J (first c U) := by
      simp [J,jump,start]
    rw [hgap,← hf]
    have hsingle : J (first c U) = ∑ t ∈ levels c, if t = first c U then J t else 0 := by
      rw [sum_ite_eq',ite_eq_left fl]
    rw [hsingle,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    change (if t ≤ first c U then J t else 0) - _ = _
    rcases lt_trichotomy t (first c U) with l|l|l
    · simp [l,l.le,l.ne]
    · subst t; simp
    · simp [l.not_ge,l.not_gt,l.ne']
  rw [lhs,← tel _ ll,← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [interval h ht]
  simp only [J,width]
  by_cases ht' : t < first c U
  · simp [ht',ht'.not_ge,ht'.le.trans le]
  · simp [ht',le_of_not_gt ht']

theorem comp_injective (c : Vec n) (t : ℝ) :
    Function.Injective (fun C : (edgeGraph (low c t)).ConnectedComponent => compVerts C) := by
  intro C D eq
  change compVerts C = compVerts D at eq
  obtain ⟨i,h⟩ := compVerts_nonempty C
  have hi : i ∈ compVerts D := eq ▸ h
  exact (mem_compVerts.mp h).symm.trans (mem_compVerts.mp hi)

theorem component_sum (c : Vec n) (f : Finset (Fin n) → ℝ) (ht : t ∈ levels c)
    (h0 : f univ = 0) :
    (∑ C : (edgeGraph (low c t)).ConnectedComponent, f (compVerts C)) =
      ∑ U ∈ members c, if Appears c U t then f U else 0 := by
  let E := (univ : Finset (edgeGraph (low c t)).ConnectedComponent).image compVerts
  have mem (V) : V ∈ E ↔ Appears c V t := by simp [E,Appears]
  have sub : (members c).filter (fun U => Appears c U t) ⊆ E :=
    fun V hv => (mem V).mpr (mem_filter.mp hv).2
  rw [← sum_filter,← sum_image (comp_injective c t).injOn]
  symm
  refine sum_subset sub fun V hv hn => ?_
  by_cases he : V = univ
  · rw [he,h0]
  · have ha := (mem V).mp hv
    exact (hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he,t,mem_filter.mpr ⟨ht,ha⟩⟩,ha⟩)).elim

theorem cell_sum (hc : IsMetric c) (s : ℝ) (f : Finset (Fin n) → ℝ)
    (h0 : f univ = 0) :
    chargeTotal hc s (fun t => ∑ C : (edgeGraph (low c t)).ConnectedComponent, f (compVerts C)) =
      ∑ U ∈ members c, (accumulated s (last c U)-accumulated s (start hc U))*f U := by
  unfold chargeTotal
  calc
    _ = ∑ t ∈ levels c, ∑ U ∈ members c,
        (if Appears c U t then jump (width hc) (accumulated s) t else 0)*f U := by
      refine sum_congr rfl fun t ht => ?_
      dsimp only
      rw [component_sum c f ht h0,mul_sum]
      refine sum_congr rfl fun U _ => ?_
      split_ifs <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun U hU => ?_
      rw [← sum_mul,band_charge hc s hU]
end Reservations.Grid
