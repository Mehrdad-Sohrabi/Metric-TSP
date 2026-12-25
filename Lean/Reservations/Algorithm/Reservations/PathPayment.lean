import Reservations.PathRebate

/-!
# Tracing the selected labels back to the tracked regional bill
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Position
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon Paths.Polygon.Problem
set_option maxHeartbeats 2200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {D : Diagram} {B : Line D.layout n}
  {H chords : Labels q.final.card} (z : q.Position B H chords)
  {stop : ℝ} (hx : x ∈ subtourLP n) (hq : q.Full)
  (t : Vec n) (ht : ∀ b, 0 ≤ t b)
  (g : Paths.Search.Prices q.F ((q.quotations chords t ht).rate H stop) stop)

open RecursiveTSP.Pricing

def chain (p : ℕ) := s(z.idx p,z.idx (p+1))

theorem inj_cells {i j : ℕ} (hi : B.cell i = q.U (z.idx i))
    (hj : B.cell j = q.U (z.idx j)) (he : z.idx i = z.idx j) : i = j := by
  have hh := hi.trans ((congrArg q.U he).trans hj.symm)
  obtain ⟨a,ha⟩ := (R.mem_children.mp (q.final_sub (q.U_mem (z.idx i)))).1.nonempty
  exact by_contra fun hn => disjoint_left.mp (B.disjoint i j hn) (hi.symm ▸ ha)
    (hj.symm ▸ he ▸ ha)

theorem chain_inj : Set.InjOn z.chain B.positions := by
  intro i hi j hj he
  obtain ⟨hi₁,hi₂⟩ := z.placed i hi
  obtain ⟨hj₁,hj₂⟩ := z.placed j hj
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact z.inj_cells hi₁ hj₁ h₁
  have h := z.inj_cells hi₁ hj₂ h₁
  have h' := z.inj_cells hi₂ hj₁ h₂
  omega

theorem tracking_bound {T : Labels q.final.card} (hsub : H ⊆ T)
    {l : Label q.final.card → Label n} (hl : ∀ j ∈ B.positions, B.label j = l (z.chain j))
    {A : Finset ℕ} (ha : (z.data t ht hx hq g).problem.stable A) :
    (∑ e ∈ T, c (l e)) + (z.physical hx hq t ht g).prices.spent A ≤
      ∑ e ∈ T, q.trackedCost c t R.price (q.quotations chords t ht) H stop e (l e) := by
  let Q := q.quotations chords t ht
  let charge (e) : ℝ := if e ∈ H ∨ Q.rate H stop e < stop then R.price*t (l e) else 0
  have nn e : 0 ≤ charge e := by
    unfold charge
    split
    · exact mul_nonneg (d.positive R.level).le (ht _)
    exact le_rfl
  have hc : A.image D.layout.slot ⊆ B.positions := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact B.slot_mem (ha.1 hi)
  have hh : (A.image D.layout.slot).image z.chain ⊆ T := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact hsub (z.path _ (hc hp))
  have hsum := sum_le_sum_of_subset_of_nonneg hh (f := charge) (fun e _ _ => nn e)
  have hinj : Set.InjOn D.layout.slot A :=
    (z.data t ht hx hq g).layout.slot_inj ha
  rw [sum_image (z.chain_inj.mono hc),sum_image hinj] at hsum
  have he : (z.physical hx hq t ht g).prices.spent A =
      ∑ i ∈ A, R.price*t (B.reserve i) :=
    Paths.Polygon.Problem.Prices.selected_sum ha (fun i => R.price*t (B.reserve i))
  change _ ≤ ∑ e ∈ T, (c (l e)+charge e)
  rw [he,sum_add_distrib]
  apply add_le_add le_rfl
  refine le_trans (le_of_eq ?_) hsum
  refine sum_congr rfl fun i hi => ?_
  have hp := B.slot_mem (show i ∈ D.vertices from ha.1 hi)
  change R.price*t (B.label (D.layout.slot i)) = _
  rw [hl _ hp]
  unfold charge
  exact (ite_eq_left (Or.inl (show z.chain _ ∈ H from z.path _ hp))).symm

end Reservations.Bands.Region.Schedule.Position
