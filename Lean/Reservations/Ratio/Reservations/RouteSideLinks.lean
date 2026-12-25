import Reservations.RouteSides

/-! # Choosing a single cheap attachment for each side -/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {U V W A : Piece n} {D : Finset (Piece n)} {w : Vec n} {G : Edges n}

def ceiling : ℝ := (Column.mu : ℝ) + 2*toll

theorem ceiling_pos : 0 < ceiling := by norm_num [ceiling,Column.mu,Column.rho,toll]

theorem find_label (ha : R.graph.Adj U V) :
    ∃ e ∈ betweenEdges U V, c e ≤ (Column.mu:ℝ)*R.price := by
  obtain ⟨e,h⟩ := ha.2
  obtain ⟨he,hc⟩ := mem_inter.mp h
  exact ⟨e,he,by rw [price,← d.upper]; exact (mem_filter.mp hc).2.le⟩

structure SideLinks {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d) (s : Step n) where
  link : Finset (Piece n) → Label n
  joins : ∀ D ∈ s.sides R, ∃ U ∈ s.ends, ∃ V ∈ D, R.graph.Adj U V ∧
    link D ∈ betweenEdges U V
  cheap : ∀ D ∈ s.sides R, c (link D) ≤ (Column.mu:ℝ)*R.price

theorem attach (a : s.Available R) : Nonempty (SideLinks R s) := by
  have ex : ∀ D ∈ s.sides R, ∃ e, (∃ U ∈ s.ends, ∃ V ∈ D,
      R.graph.Adj U V ∧ e ∈ betweenEdges U V) ∧ c e ≤ (Column.mu:ℝ)*R.price := by
    intro D hd
    obtain ⟨_,_,U,hu,V,hv,ht⟩ := side_iff.mp hd
    obtain ⟨e,he,hp⟩ := find_label ht
    exact ⟨e,⟨U,hu,V,hv,ht,he⟩,hp⟩
  have : Nonempty (Label n) := ⟨(find_label a.adj).choose⟩
  choose! l h k using ex
  exact ⟨l,h,k⟩

namespace SideLinks
variable (v : SideLinks R s)

def kept := copies (s.sides R) v.link

theorem internal (a : s.Available R) {i : Label n} (hi : i ∈ v.kept) : Internal s.live i := by
  obtain ⟨D,hd,rfl⟩ := mem_copies.mp hi
  obtain ⟨U,hu,V,hV,hadj,he⟩ := v.joins D hd
  have hv := s.rest_sub (in_rest (side_iff.mp hd).2.1 hV)
  exact ⟨_,ends_sub a hu,_,hv,hadj.ne,he⟩

theorem bill (a : s.Available R) (hw : Tariff R w) :
    cost w v.kept ≤ ceiling*R.price*(s.increase R) := by
  rw [kept,cost_copies]
  have h (D) (hd : D ∈ s.sides R) : w (v.link D) ≤ ceiling*R.price := by
    unfold ceiling
    rw [add_mul]
    exact (hw.low _).trans (add_le_add (v.cheap D hd) le_rfl)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.side_count)
    (mul_nonneg ceiling_pos.le (d.positive R.level).le)

theorem connected (a : s.Available R) (hw : Whole A s.live)
    (hf : Agrees R A s.rest) (hk : ∀ i ∈ v.kept, i ∉ cutEdges A)
    (hmain : ∀ U ∈ s.ends, ∀ V ∈ s.C, See A U = See A V) : Agrees R A s.live := by
  have ends (U) (hu : U ∈ s.ends) (V) (hv : V ∈ s.ends) : See A U = See A V := by
    obtain ⟨Y,hy,_⟩ := a.touchU
    exact (hmain _ hu Y hy).trans (hmain _ hv Y hy).symm
  have hit (U) (hu : U ∈ s.ends) (V) (hv : V ∈ s.rest) (he : R.graph.Adj U V) :
      See A U = See A V := by
    let D := cluster R.graph s.rest V
    have hd : D ∈ clusters R.graph s.rest := mem_image_of_mem _ hv
    have hV : V ∈ D := cluster_self _ hv
    by_cases eq : D = s.C
    · exact hmain _ hu _ (eq ▸ hV)
    have hd' := side_iff.mpr ⟨eq,hd,U,hu,V,hV,he⟩
    obtain ⟨X,hx,Y,hy,_,hxy⟩ := v.joins _ hd'
    have h' := (hw _ (ends_sub a hx)).equal (hw _ (s.rest_sub (in_rest hd hy))) hxy
      (hk _ (mem_copies.mpr ⟨D,hd',rfl⟩))
    exact (ends _ hu _ hx).trans (h'.trans (uniform_cluster hd hf hy hV))
  intro U hu V hv he
  by_cases hu' : U ∈ s.ends
  · by_cases hv' : V ∈ s.ends
    · exact ends U hu' V hv'
    exact hit U hu' V (rest_iff.mpr ⟨hv,hv'⟩) he
  by_cases hv' : V ∈ s.ends
  · exact (hit V hv' U (rest_iff.mpr ⟨hu,hu'⟩) he.symm).symm
  exact hf _ (rest_iff.mpr ⟨hu,hu'⟩) _ (rest_iff.mpr ⟨hv,hv'⟩) he

end SideLinks

end Reservations.Bands.Region.Step
