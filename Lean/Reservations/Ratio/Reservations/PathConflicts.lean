import Reservations.PathLaw
import Reservations.PathDual

/-!
# The penalized independent set on a polygon
There is no need to introduce two extra vertices per soft edge.
Given a fractional triangle cover, prescribe a disagreement of at
least 2/5 on every pair, with equality off the conflict graph. This
makes all triangle inequalities automatic. Only the perimeter bound
on original conflict triangles needs the cover inequality.
-/
noncomputable section
namespace Reservations.Paths.Polygon
open Finset Classical
set_option maxHeartbeats 1600000

structure Problem where
  vertices : Finset ℕ
  edge : ℕ → ℕ → Prop
  outer : Outer vertices edge
  hard : ℕ → ℕ → Prop
  sub : ∀ i j, hard i j → edge i j
  symmetric : ∀ i j, hard i j → hard j i
  weight : ℕ → ℝ
  penalty : ℕ → ℕ → ℝ
  weight_nn : ∀ i ∈ vertices, 0 ≤ weight i
  penalty_nn : ∀ i ∈ vertices, ∀ j ∈ vertices, 0 ≤ penalty i j

def ordered (a b : ℕ) := (min a b,max a b)
theorem ordered_comm (a b : ℕ) : ordered a b = ordered b a := by
  rw [ordered,ordered,min_comm,max_comm]

namespace Problem
variable (P : Problem)

def soft := (P.vertices ×ˢ P.vertices).filter fun e =>
  e.1 < e.2 ∧ P.edge e.1 e.2 ∧ ¬ P.hard e.1 e.2

def triangles := (P.vertices ×ˢ P.vertices ×ˢ P.vertices).filter fun t =>
  P.edge t.1 t.2.1 ∧ P.edge t.1 t.2.2 ∧ P.edge t.2.1 t.2.2

abbrev Resources := ↥P.vertices ⊕ ↥P.soft

def cap : P.Resources → ℝ := Sum.elim (fun i => P.weight i) (fun e => P.penalty e.val.1 e.val.2)

theorem cap_nn : ∀ r, 0 ≤ P.cap r := by
  rintro (i|e)
  · exact P.weight_nn _ i.property
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp e.property).1
  exact P.penalty_nn _ ha _ hb

def uses (t : ↥P.triangles) : P.Resources → Prop :=
  Sum.elim (fun i => i.val = t.val.1 ∨ i.val = t.val.2.1 ∨ i.val = t.val.2.2)
    (fun e => e.val = ordered t.val.1 t.val.2.1 ∨ e.val = ordered t.val.1 t.val.2.2 ∨
      e.val = ordered t.val.2.1 t.val.2.2)

variable {P} (y : P.Resources → ℝ)

def vertex (a : ℕ) := ∑ i : ↥P.vertices, if i.val = a then y (.inl i) else 0
def toll (a b : ℕ) := ∑ i : ↥P.soft, if i.val = ordered a b then y (.inr i) else 0

theorem vertex_at (a : ↥P.vertices) : vertex y a.val = y (.inl a) := by
  rw [vertex,sum_eq_single a]
  · simp
  · intro b _ h
    exact ite_eq_right (fun he => h (Subtype.ext he))
  · simp

theorem toll_at (e : ↥P.soft) : toll y e.val.1 e.val.2 = y (.inr e) := by
  have h := (mem_filter.mp e.property).2.1.le
  have he : ordered e.val.1 e.val.2 = e.val := by rw [ordered,min_eq_left h,max_eq_right h]
  rw [toll,he,sum_eq_single e]
  · simp
  · intro f _ h; exact ite_eq_right fun hf => h (Subtype.ext hf)
  · simp

theorem toll_comm (a b : ℕ) : toll y a b = toll y b a := by
  unfold toll
  rw [ordered_comm]

theorem hard_zero {a b} (hh : P.hard a b) : toll y a b = 0 := by
  refine sum_eq_zero fun e _ => ite_eq_right ?_
  intro h
  have hn := (mem_filter.mp e.property).2.2.2
  rw [h] at hn
  rcases le_total a b with h'|h'
  · exact hn (by rw [ordered,min_eq_left h',max_eq_right h']; exact hh)
  · exact hn (by rw [ordered,min_eq_right h',max_eq_left h']; exact P.symmetric _ _ hh)

theorem cover_triangle (hc : Packing.Cover P.uses y) (hn : ∀ r, 0 ≤ y r ∧ y r ≤ 1)
    {a b c} (ha : a ∈ P.vertices) (hb : b ∈ P.vertices) (hC : c ∈ P.vertices)
    (hab : P.edge a b) (hac : P.edge a c) (hbc : P.edge b c) :
    1 ≤ (vertex y a + vertex y b + vertex y c) + (toll y a b + toll y a c + toll y b c) := by
  let t : ↥P.triangles := ⟨(a,b,c),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hC⟩⟩,hab,hac,hbc⟩⟩
  have hh := hc t
  rw [Fintype.sum_sum_type] at hh
  have bound (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable (A ∨ B ∨ C)] (z : ℝ) (hz : 0 ≤ z) :
      (if A ∨ B ∨ C then z else 0) ≤
        (if A then z else 0) + (if B then z else 0) + (if C then z else 0) := by
    split_ifs <;> first | linarith | tauto
  unfold vertex toll
  simp only [← sum_add_distrib]
  refine hh.trans (add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun e _ => ?_))
  · simp only [uses,t,Sum.elim_inl]
    exact @bound (i.val = a) (i.val = b) (i.val = c) _ _ _ (Classical.propDecidable _) _ (hn (.inl i)).1
  · simp only [uses,t,Sum.elim_inr]
    exact @bound (e.val = ordered a b) (e.val = ordered a c) (e.val = ordered b c) _ _ _ (Classical.propDecidable _) _ (hn (.inr e)).1

def marginal (a : ℕ) := (2 - vertex y a) / 5
def distance (a b : ℕ) :=
  if a ∈ P.vertices ∧ b ∈ P.vertices ∧ P.edge a b then
    max (2/5) (marginal y a + marginal y b - 2*toll y a b / 5)
  else (2:ℝ)/5

theorem marginal_range (hn : ∀ r, 0 ≤ y r ∧ y r ≤ 1) (a : ℕ) :
    1/5 ≤ marginal y a ∧ marginal y a ≤ 2/5 := by
  have h : 0 ≤ vertex y a ∧ vertex y a ≤ 1 := by
    by_cases ha : a ∈ P.vertices
    · rw [show vertex y a = y (.inl ⟨a,ha⟩) from vertex_at y ⟨a,ha⟩]
      exact hn _
    · have hh : vertex y a = 0 := sum_eq_zero fun i _ =>
        ite_eq_right fun h : i.val = a => ha (h ▸ i.property)
      rw [hh]
      norm_num
  unfold marginal
  constructor <;> linarith

theorem distance_range (hn : ∀ r, 0 ≤ y r ∧ y r ≤ 1) (a b : ℕ) :
    2/5 ≤ distance y a b ∧ distance y a b ≤ marginal y a + marginal y b ∧
      distance y a b ≤ 4/5 := by
  have h := marginal_range y hn a
  have h' := marginal_range y hn b
  have ht : 0 ≤ toll y a b := sum_nonneg fun i _ => by split; exact (hn _).1; exact le_rfl
  unfold distance
  split
  · exact ⟨le_max_left _ _,max_le (by linarith) (by linarith),max_le (by norm_num) (by linarith)⟩
  · exact ⟨le_rfl,by linarith,by norm_num⟩

theorem large_distance {a b} (h : 2/5 < distance y a b) :
    (a ∈ P.vertices ∧ b ∈ P.vertices ∧ P.edge a b) ∧
    distance y a b = marginal y a + marginal y b - 2*toll y a b / 5 := by
  unfold distance at h ⊢
  split_ifs at h ⊢
  · rename_i he
    exact ⟨he,max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le⟩
  · exact (lt_irrefl _ h).elim

theorem distances (hc : Packing.Cover P.uses y) (hn : ∀ r, 0 ≤ y r ∧ y r ≤ 1) :
    Distances (marginal y) (distance y) := by
  constructor
  · intro a b
    have he : (a ∈ P.vertices ∧ b ∈ P.vertices ∧ P.edge a b) ↔
        (b ∈ P.vertices ∧ a ∈ P.vertices ∧ P.edge b a) :=
      ⟨fun h => ⟨h.2.1,h.1,P.outer.2.1 _ _ h.2.2⟩,
        fun h => ⟨h.2.1,h.1,P.outer.2.1 _ _ h.2.2⟩⟩
    simp only [distance,he,toll_comm y a b,add_comm (marginal y a)]
  · intro a b _
    obtain ⟨h₁,h₂,h₃⟩ := distance_range y hn a b
    have ha := marginal_range y hn a
    have hb := marginal_range y hn b
    unfold Marginals.Compatible
    refine ⟨by linarith,by linarith,h₂,by linarith⟩
  · intro a b c _ _ _
    have h₁ := distance_range y hn a b
    have h₂ := distance_range y hn a c
    have h₃ := distance_range y hn b c
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    rcases le_or_gt (distance y a b) (2/5) with h|h
    · linarith
    rcases le_or_gt (distance y a c) (2/5) with h'|h'
    · linarith
    rcases le_or_gt (distance y b c) (2/5) with h''|h''
    · linarith
    obtain ⟨⟨ha,hb,hab⟩,hA⟩ := large_distance y h
    obtain ⟨⟨_,hC,hac⟩,hB⟩ := large_distance y h'
    obtain ⟨⟨_,_,hbc⟩,hD⟩ := large_distance y h''
    rw [hA,hB,hD]
    unfold marginal
    linarith only [cover_triangle y hc hn ha hb hC hab hac hbc]

theorem penalty_bound {a b} (ha : a ∈ P.vertices) (hb : b ∈ P.vertices) (he : P.edge a b) :
    (marginal y a + marginal y b - distance y a b)/2 ≤ toll y a b/5 := by
  rw [distance,ite_eq_left (And.intro ha (And.intro hb he))]
  linarith only [le_max_right ((2:ℝ)/5) (marginal y a + marginal y b - 2*toll y a b / 5)]

end Problem
end Reservations.Paths.Polygon
