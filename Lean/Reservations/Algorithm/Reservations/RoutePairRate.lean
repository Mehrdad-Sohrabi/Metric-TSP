import Reservations.PathBundleSets

/-! # The net gain at a qualifying pair -/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {U V W A : Piece n} {D : Finset (Piece n)} {w : Vec n} {G : Edges n}

def spreadCost (z : ℝ) :=
  if (Column.h:ℝ) ≤ z then (Column.rho:ℝ) else (Column.rho:ℝ) + 2*toll

def profit (s : Step n) (x : Vec n) :=
  min ((s.trial x).z - spreadCost (s.trial x).x*(1-(s.trial x).x))
    (2-ceiling-(Column.mu:ℝ)*(s.trial x).b)

theorem Choice.bounds (a : s.Choice R) (hx : x ∈ subtourLP n) :
    0 ≤ (s.trial x).x ∧ 0 ≤ (s.trial x).b ∧ (s.trial x).b ≤ (Column.theta:ℝ) ∧
      (Column.f:ℝ) ≤ (s.trial x).z := by
  obtain ⟨h1,h2⟩ := a.toAvailable.trial_fields
  have hz := a.eligible.2
  exact ⟨h1.symm ▸ s.z_nonneg hx,h2.symm ▸ (show 0 ≤ s.b x from sum_nonneg fun i _ => hx.1 i),
    hz.1,(Incidence.paperPolicy.threshold_min _).trans hz.2⟩

theorem Choice.profitable (a : s.Choice R) (hx : x ∈ subtourLP n) :
    0.12755 ≤ s.profit x := by
  obtain ⟨hp,hb,ht,hf⟩ := a.bounds hx
  rw [profit,le_min_iff]
  unfold spreadCost ceiling toll
  unfold Incidence.Trial.z at hf ⊢
  split <;>
    norm_num [Column.f,Column.h,Column.theta,Column.rho,Column.mu,Column.fH] at * <;>
    constructor <;> linarith

theorem Choice.admissible (a : s.Choice R) (hx : x ∈ subtourLP n) :
    0 ≤ (s.trial x).x+(s.trial x).b ∧ (s.trial x).x+(s.trial x).b ≤ 1 ∧
    1 ≤ ∑ i ∈ offers s.U s.C, x i := by
  obtain ⟨h,hb,_,hf⟩ := a.bounds hx
  have hU := R.child_excess hx (a.sub a.left)
  have hh : (s.trial x).b =
      cutSum x s.U - (s.trial x).x - ∑ i ∈ offers s.U s.C, x i := by
    rw [offers,sum_betweenEdges x a.toAvailable.leftC]
    rfl
  rw [Incidence.Trial.z] at hf
  norm_num [Column.f] at hf
  exact ⟨add_nonneg h hb,by linarith only [hf],by linarith only [hf,hh,hU]⟩

theorem least_lower {E : Labels n} (he : E.Nonempty) (h : ∀ i ∈ E, Internal R.children i) (hw : Tariff R w) :
    R.price ≤ Bands.least w E := by
  obtain ⟨i,hi,hm⟩ := E.exists_min_image w he
  rw [Bands.least_eq hi hm]
  obtain ⟨U,hu,V,hv,ne,hl⟩ := h i hi
  exact ((R.mem_children.mp hu).1.price (R.children_disjoint hu hv ne) hl).trans (hw.high _)

theorem least_label {E : Labels n} (h : ∀ i ∈ E, Internal R.children i)
    (he : E.Nonempty) : R.price ≤ Bands.least c E := by
  have hh : Tariff R c := ⟨fun _ => le_rfl,fun _ =>
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) toll_pos.le)
      (d.positive R.level).le)⟩
  exact least_lower he h hh

end Reservations.Bands.Region.Step
