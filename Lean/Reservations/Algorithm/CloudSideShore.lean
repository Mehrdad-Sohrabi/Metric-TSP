import CloudSidePins

/-!
# Exact rounding of the pinned linear program

Use one potential per city and one nonnegative slack per ordered pair.
The objective only charges pairs outside the wall.  A feasible solution
of value below one has a threshold shore of value below one.  The proof
uses finite adjacent levels of the potential, so the machine only needs
thresholds that occur among the rational output coordinates.
-/
noncomputable section
namespace Reservations.Paper.SmallCut
open Finset TSPGap Admissible
set_option maxHeartbeats 1300000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D I : Finset (Fin n)} {r : Fin n} {p : Pins n}

structure Fractional (r : Fin n) (p : Pins n)
    (z : Fin n → ℝ) (f : Fin n → Fin n → ℝ) : Prop where
  lower : ∀ i, 0 ≤ z i
  upper : ∀ i, z i ≤ 1
  source : z p.1 = 1
  second : z p.2.1 = 1
  sink : z p.2.2 = 0
  root : z r = 0
  slack : ∀ i j, 0 ≤ f i j
  diff : ∀ i j, z i - z j ≤ f i j

def shore (D : Finset (Fin n)) (z : Fin n → ℝ) (t : ℝ) :=
  Dᶜ.filter (fun i => t ≤ z i)

def objective (x : Sym2 (Fin n) → ℝ) (D : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :=
  ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, x s(i,j) * f i j

def clipped (z : Fin n → ℝ) (t : ℝ) (i j : Fin n) :=
  max 0 (min t (z i) - z j)

def indicator (I : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ I then 1 else 0

def links (I : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if i ∈ I ∧ j ∉ I then 1 else 0

theorem indicator_feasible (h : feasible D r p I) :
    Fractional r p (indicator I) (links I) := by
  obtain ⟨_,hr,a,b,c⟩ := h
  refine ⟨?_,?_,by simp [indicator,a],by simp [indicator,b],
    by simp [indicator,c],by simp [indicator,hr],?_,?_⟩
  · intro i
    simp only [indicator]
    split <;> norm_num
  · intro i
    simp only [indicator]
    split <;> norm_num
  · intro i j
    simp only [links]
    split <;> norm_num
  · intro i j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> norm_num [indicator,links,hi,hj]

theorem links_cost (h : Disjoint I D) :
    objective x D (links I) = crossing x D I := by
  have ha : Dᶜ.filter (· ∈ I) = I := by
    ext i
    simp only [mem_filter,mem_compl]
    exact ⟨And.right,fun hi => ⟨disjoint_left.mp h hi,hi⟩⟩
  have hb : Dᶜ.filter (· ∉ I) = (D ∪ I)ᶜ := by ext i; simp
  calc
    objective x D (links I) = ∑ i ∈ Dᶜ.filter (· ∈ I),
        ∑ j ∈ Dᶜ.filter (· ∉ I), x s(i,j) := by
      unfold objective
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [if_pos hi,sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ I <;> simp [links,hi,hj]
      · simp [links,hi]
    _ = crossing x D I := by rw [ha,hb]; rfl

theorem shore_off (D : Finset (Fin n)) (z : Fin n → ℝ) (t : ℝ) :
    Disjoint (shore D z t) D :=
  disjoint_left.mpr fun _ hi => mem_compl.mp (mem_filter.mp hi).1

variable {z : Fin n → ℝ} {f : Fin n → Fin n → ℝ}

theorem shore_feasible (hz : Fractional r p z f) (h : feasible D r p I)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : feasible D r p (shore D z t) := by
  obtain ⟨off,_,a,b,_⟩ := h
  refine ⟨shore_off ..,?_,?_,?_,?_⟩
  · exact fun e => ht.not_ge (hz.root ▸ (mem_filter.mp e).2)
  · exact mem_filter.mpr ⟨mem_compl.mpr (disjoint_left.mp off a),hz.source.symm ▸ ht'⟩
  · exact mem_filter.mpr ⟨mem_compl.mpr (disjoint_left.mp off b),hz.second.symm ▸ ht'⟩
  · exact fun e => ht.not_ge (hz.sink ▸ (mem_filter.mp e).2)

theorem adjacent_cost {a b : ℝ} (hab : a < b) (gap : ∀ i, z i ≤ a ∨ b ≤ z i) :
    objective x D (clipped z b) =
      objective x D (clipped z a) + (b-a) * crossing x D (shore D z b) := by
  rw [← links_cost (shore_off ..)]
  unfold objective
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have eq : clipped z b i j =
      clipped z a i j + (b-a) * links (shore D z b) i j := by
    simp only [clipped,links,shore,mem_filter,hi,hj,true_and]
    rcases gap i with ha|hb
    · rw [ite_eq_right (fun h => hab.not_ge (h.1.trans ha)),min_eq_right (ha.trans hab.le),
        min_eq_right ha,mul_zero,add_zero]
    rw [min_eq_left hb,min_eq_left (hab.le.trans hb)]
    rcases gap j with ha|hj'
    · rw [ite_eq_left ⟨hb,fun ge => hab.not_ge (ge.trans ha)⟩,
        max_eq_right (sub_nonneg.mpr (ha.trans hab.le)),max_eq_right (sub_nonneg.mpr ha)]
      ring
    · rw [ite_eq_right (fun h => h.2 hj'),max_eq_left (sub_nonpos.mpr hj'),
        max_eq_left (sub_nonpos.mpr (hab.le.trans hj')),mul_zero,add_zero]
  rw [eq]
  ring

theorem objective_nn (hx : x ∈ subtourLP n) (hz : Fractional r p z f) :
    0 ≤ objective x D f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hx.1 _) (hz.slack i j)

/-- The output threshold is an actual city potential. -/
theorem round (hx : x ∈ subtourLP n) (hz : Fractional r p z f)
    (h : objective x D f < 1) :
    ∃ u, 0 < z u ∧ crossing x D (shore D z (z u)) < 1 := by
  classical
  let G := fun t => objective x D (clipped z t)
  have g0 : G 0 = 0 := by
    unfold G objective
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      rw [clipped,min_eq_left (hz.lower i),max_eq_left (sub_nonpos.mpr (hz.lower j)),mul_zero]
  have g1 : G 1 < 1 := by
    apply lt_of_le_of_lt _ h
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hx.1 _)
    rw [clipped,min_eq_right (hz.upper i)]
    exact max_le (hz.slack i j) (hz.diff i j)
  let bad := univ.filter (fun i => G (z i) < z i)
  have ne : bad.Nonempty := ⟨p.1,mem_filter.mpr ⟨mem_univ _,by rwa [hz.source]⟩⟩
  obtain ⟨u,hu,low⟩ := bad.exists_min_image z ne
  have gu := (mem_filter.mp hu).2
  have pos : 0 < z u := by
    by_contra! e
    rw [le_antisymm e (hz.lower u),g0] at gu
    exact lt_irrefl _ gu
  let earlier := (insert 0 (univ.image z)).filter (· < z u)
  have hn : earlier.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self ..,pos⟩⟩
  obtain ⟨a,ha,top⟩ := earlier.exists_max_image id hn
  obtain ⟨ha,hau⟩ := mem_filter.mp ha
  have gap : ∀ i, z i ≤ a ∨ z u ≤ z i := by
    intro i
    by_cases hlt : z i < z u
    · exact .inl (top _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem z (mem_univ i)),hlt⟩))
    · exact .inr (not_lt.mp hlt)
  have ga : a ≤ G a := by
    rcases mem_insert.mp ha with h0|other
    · rw [h0,g0]
    obtain ⟨i,_,rfl⟩ := mem_image.mp other
    by_contra! hbad
    exact hau.not_ge (low i (mem_filter.mpr ⟨mem_univ _,hbad⟩))
  refine ⟨u,pos,?_⟩
  have Gstep : G (z u) = G a + (z u-a)*crossing x D (shore D z (z u)) :=
    adjacent_cost hau gap
  by_contra! ge
  linarith only [gu,Gstep,ga,mul_le_mul_of_nonneg_left ge (sub_nonneg.mpr hau.le)]

theorem capture (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 4)
    (hI : Side x D r I) :
    ∃ p : Pins n, feasible D r p I ∧ ∀ z f, Fractional r p z f →
      objective x D f ≤ objective x D (links I) → ∃ u, shore D z (z u) = I := by
  obtain ⟨p,hp,uniq⟩ := unique_small hx hr hD hI
  refine ⟨p,hp,?_⟩
  intro z f hz lo
  rw [links_cost hI.off] at lo
  obtain ⟨u,hpos,small⟩ := round hx hz (lo.trans_lt hI.small)
  exact ⟨u,by_contradiction fun ne =>
    small.not_ge (uniq _ (shore_feasible hz hp hpos (hz.upper u)) ne)⟩

end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.capture

