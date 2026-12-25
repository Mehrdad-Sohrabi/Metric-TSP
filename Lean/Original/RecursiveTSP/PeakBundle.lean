import RecursiveTSP.PeakLayout
import RecursiveTSP.CleanSide

/-! Combining the two orientations of each separating bundle. -/
noncomputable section
namespace RecursiveTSP.Classification.PeakLayout
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S U P : Shore n} {g : ↥B.family} {D E T : Labels n}
  (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)

def Goal (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n) (S U : Shore n) :=
  ∃ w, Charges.TerminalCases w ∧ μ.expect (fun T =>
    max (pay links laws hx S T) (pay links laws hx U T)) ≤ beta*0.115*w

theorem Goal.symm {laws : ∀ h, BoundaryLaw μ (links h).data}
    {hx : x ∈ subtourLP n} (h : Goal laws hx U S) : Goal laws hx S U := by
  unfold Goal at h ⊢
  simp_rw [max_comm (pay links laws hx U _)] at h
  exact h

def reverse (l : PeakLayout links P S U) (h : P ∩ U = P \ S) : PeakLayout links P U S where
  sep := l.sep
  ne := l.ne
  small := l.small
  cross g hg := by rw [union_comm]; exact l.cross g hg
  touch g hg := by rw [union_comm]; exact l.touch g hg
  live g hg := (l.live g hg).symm
  above g hg k hk hh := by
    rw [union_comm (active links U),same_interface h,LaminarTree.between_swap]
    exact l.above g hg k hk hh.symm

theorem A_nonneg {w : ℝ} (hw : 0 ≤ w) (hh : w ≤ 1/2) : 0 ≤ Charges.A w := by
  unfold Charges.A Charges.m₁
  linarith only [mul_le_mul_of_nonneg_right hh hw,hh]

theorem B_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ Charges.B w := by
  unfold Charges.B
  positivity

theorem add_charge (S : Shore n) (hd : Disjoint D E) (T : Labels n) :
    charge links laws hx S (D ∪ E) T =
      charge links laws hx S D T + charge links laws hx S E T := by
  unfold charge
  rw [sum_union hd]
  split <;> simp

theorem charge_le_of_cover (S : Shore n) (F : Labels n) (hs : F ⊆ D ∪ E) (T : Labels n) :
    charge links laws hx S F T ≤
      charge links laws hx S D T + charge links laws hx S E T := by
  unfold charge
  split
  · refine (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => (nonnegative links laws hx T e).2)).trans ?_
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun e _ => (nonnegative links laws hx T e).2)
  simp

def joint (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (S U : Shore n) (g : ↥B.family) (T : Labels n) :=
  max (charge links laws hx S (g.val ∩ cutEdges S) T)
    (charge links laws hx U (g.val ∩ cutEdges U) T)

theorem joint_symm (g : ↥B.family) : joint laws hx U S g = joint laws hx S U g := by
  funext T
  exact max_comm _ _

theorem charge_bundle (g : ↥B.family) (S : Shore n) (T : Labels n) :
    charge links laws hx S (g.val ∩ cutEdges S) T =
      if Odd (T ∩ cutEdges S).card then beta * (∑ e ∈ g.val ∩ cutEdges S, x e) *
        (links g).cleanChance (laws g) hx T else 0 := by
  rw [charge,mul_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hge := (mem_inter.mp he).1
  have hm : e ∈ B.marked := mem_biUnion.mpr ⟨_,g.property,hge⟩
  rw [cleanDiscount,failed_on links laws hx g e hge,Acceptance.discount,
    ite_eq_left hm,acceptance,Acceptance.ofPlans_on_bundle hx _ g e hge,
    ← mul_sub]
  rfl

theorem joint_bound (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S)
    (he : S ∪ U = (links g).A ∨ S ∪ U = (links g).B)
    (hs : 1/2 ≤ (links g).side μ S) :
    let w := (links g).side μ S - 1/2
    μ.expect (joint laws a.hx S U g) ≤ beta * 0.115 *
      ((∑ e ∈ g.val ∩ cutEdges S, x e) * Charges.A w + Charges.E w) := by
  have hh := (links g).clean_side_bound (laws g) a.hx (opposite_disjoint s t a h).symm he
    s.small.nonempty t.small.nonempty s.small.mass t.small.mass hs
  have heq : joint laws a.hx S U g = fun T => max
      (if Odd (T ∩ cutEdges S).card then beta * (∑ e ∈ g.val ∩ cutEdges S, x e) *
        (links g).cleanChance (laws g) a.hx T else 0)
      (if Odd (T ∩ cutEdges U).card then beta * (∑ e ∈ g.val ∩ cutEdges U, x e) *
        (links g).cleanChance (laws g) a.hx T else 0) := by
    funext T
    rw [joint,charge_bundle,charge_bundle]
  rw [heq]
  exact hh

theorem oriented (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S)
    (he : S ∪ U = (links g).A ∨ S ∪ U = (links g).B)
    (hs : 1/2 ≤ (links g).side μ S) :
    ∃ w : ℝ, 0 ≤ w ∧ μ.expect (joint laws a.hx S U g) ≤
      beta * 0.115 * ((1/2+w+0.006)*Charges.A w + Charges.E w) := by
  have hw := sub_nonneg.mpr hs
  have hu : (links g).side μ S - 1/2 ≤ 1/2 := by linarith only [((links g).side_range μ a.hx S).2]
  refine ⟨_,hw,(joint_bound laws s t a h he hs).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg beta_pos.le (by norm_num))
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (A_nonneg hw hu)
  linarith only [((links g).side_mass μ a.hx S).2]

theorem oriented_either (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S) (l : PeakLayout links P S U)
    (hg : g ∈ l.sep) (he : S ∪ U = (links g).A ∨ S ∪ U = (links g).B) :
    ∃ w : ℝ, 0 ≤ w ∧ μ.expect (joint laws a.hx S U g) ≤
      beta * 0.115 * ((1/2+w+0.006)*Charges.A w + Charges.E w) := by
  by_cases hs : 1/2 ≤ (links g).side μ S
  · exact oriented laws s t a h he hs
  have hh := (links g).side_add μ a.hx (opposite_disjoint s t a h).symm (l.cross g hg)
  rw [joint_symm laws a.hx g]
  rw [union_comm] at he
  exact oriented laws t s a (flip h) he (by linarith)

end RecursiveTSP.Classification.PeakLayout
