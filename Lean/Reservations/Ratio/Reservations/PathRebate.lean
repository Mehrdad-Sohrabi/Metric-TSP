import Reservations.PathActual

/-!
# Paying every selected soft-conflict bill from the search discount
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

theorem idx_inj : Set.InjOn z.idx D.vertices := by
  intro i hi j hj he
  have hh := (z.vertex hi).trans ((congrArg q.U he).trans (z.vertex hj).symm)
  obtain ⟨a,ha⟩ := (R.mem_children.mp (q.final_sub (z.survivor hi))).1.nonempty
  exact by_contra fun hn => disjoint_left.mp (B.disjoint i j hn) ha (hh ▸ ha)

theorem pair_inj : Function.Injective z.pair := by
  intro e f hh
  obtain ⟨he,he',helt,_⟩ := D.layout.incident e
  obtain ⟨hf,hf',hflt,_⟩ := D.layout.incident f
  rcases Sym2.eq_iff.mp hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext (z.idx_inj he hf h₁) (z.idx_inj he' hf' h₂))
  have h₃ := z.idx_inj he hf' h₁
  have h₄ := z.idx_inj he' hf h₂
  omega

theorem covered (e : D.skeleton.Soft) :
    (z.data t ht hx hq g).tags.geometry.covered e ≤
      Incidence.mass x q.U (z.pair e)*(q.quotations chords t ht).discount g (z.pair e) := by
  let Q := q.quotations chords t ht
  obtain ⟨hi,hj,_⟩ := D.layout.incident e
  have hd := Q.covered g (e := z.pair e) (mem_inter.mp (z.chord e)).2
  have hs : Incidence.mass x q.U (z.pair e) = pairSum x (B.cell e.val.1) (B.cell e.val.2) := by
    rw [z.vertex hi,z.vertex hj]
    rfl
  rw [hs]
  change μ*pairSum x (B.cell e.val.1) (B.cell e.val.2)*
    unitH (Q.basic (z.pair e)) (g.capped (z.pair e)) ≤ _
  rw [mul_comm μ,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (pairSum_nonneg hx.1 _ _)

theorem rebate :
    (∑ e, (z.data t ht hx hq g).tags.geometry.covered e) ≤
      ∑ e ∈ q.F \ H, Incidence.mass x q.U e*(q.quotations chords t ht).discount g e := by
  let Q := q.quotations chords t ht
  have hs : univ.image z.pair ⊆ q.F \ H := by
    intro d hd
    obtain ⟨e,_,rfl⟩ := mem_image.mp hd
    exact (mem_inter.mp (z.chord e)).1
  have hh := sum_le_sum_of_subset_of_nonneg hs
    (f := fun e => Incidence.mass x q.U e*Q.discount g e)
    (fun e he _ => mul_nonneg
      ((Q.sum_mass x (mem_sdiff.mp he).1) ▸ (sum_nonneg fun b _ => hx.1 b))
      (Q.discount_nn g (mem_sdiff.mp he).1))
  rw [sum_image z.pair_inj.injOn] at hh
  exact (sum_le_sum (s := univ) (fun e _ => z.covered hx hq t ht g e)).trans hh

end Reservations.Bands.Region.Schedule.Position
