import Reservations.CycleBridge

/-!
# From exact rational inputs to the real subtour relaxation

A machine encodes rational prices with zero diagonal. The supremum used in
the integrality ratio allows real prices and does not constrain the unused
loop coordinates to zero. Here a bound on the cyclic order on rational data
is transferred to every real instance. No uniformity in the chosen order is
needed for this implication.
-/

noncomputable section
namespace Reservations.Public
open TSPGap Finset

variable {n : ℕ}

/-- The input-only conclusion of the machine suffices. Rational prices and
rational LP points are enough, with a single factor independent of both. -/
def OnRational (n : ℕ) (r : ℝ) : Prop :=
  ∀ d : Sym2 (Fin n) → ℚ,
    (∀ e, 0 ≤ d e) → (∀ v, d s(v,v) = 0) →
    (∀ i j k, d s(i,k) ≤ d s(i,j) + d s(j,k)) →
    ∀ x ∈ subtourLP n, RationalData x →
    ∃ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, (d s(σ i,σ (finRotate n i)) : ℝ)) ≤
      r * lpCost (fun e => (d e : ℝ)) x

private theorem zero_loops {c : Vec n} (hc : IsMetric c) (rc : RationalData c) :
    ∃ d : Sym2 (Fin n) → ℚ,
      (∀ e, 0 ≤ d e) ∧ (∀ v, d s(v,v) = 0) ∧
      (∀ i j k, d s(i,k) ≤ d s(i,j) + d s(j,k)) ∧
      ∀ e, ¬e.IsDiag → c e = (d e : ℝ) := by
  choose q hq using rc
  let d : Sym2 (Fin n) → ℚ := fun e => if e.IsDiag then 0 else q e
  have agree : ∀ e, ¬e.IsDiag → c e = (d e : ℝ) := by
    intro e he
    simpa only [d, ite_eq_right he] using hq e
  have pos : ∀ e, 0 ≤ d e := by
    intro e
    by_cases he : e.IsDiag
    · simp [d, he]
    · exact (Rat.cast_nonneg (K := ℝ)).mp ((agree e he) ▸ hc.nonneg e)
  refine ⟨d,pos,fun v => ite_eq_left (Sym2.mk_isDiag_iff.mpr rfl),?_,agree⟩
  intro i j k
  by_cases ik : i = k
  · subst k
    rw [show d s(i,i) = 0 from ite_eq_left (Sym2.mk_isDiag_iff.mpr rfl)]
    exact add_nonneg (pos _) (pos _)
  by_cases ij : i = j
  · subst j; exact le_add_of_nonneg_left (pos _)
  by_cases jk : j = k
  · subst k; exact le_add_of_nonneg_right (pos _)
  have h := hc.triangle i j k
  rw [agree _ (mt Sym2.mk_isDiag_iff.mp ik), agree _ (mt Sym2.mk_isDiag_iff.mp ij),
    agree _ (mt Sym2.mk_isDiag_iff.mp jk)] at h
  exact_mod_cast h

theorem real_tour_of_rational_cycles (hn : 3 ≤ n) {r : ℝ} (alg : OnRational n r)
    {c x : Vec n} (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    TourAt c (r * lpCost c x) := by
  refine real_of_rational r ?_ hc hx
  intro d y hd hy rd ry
  obtain ⟨q,hq,hdiag,htri,h⟩ := zero_loops hd rd
  obtain ⟨σ,hs⟩ := alg q hq hdiag htri y hy ry
  let q' : Vec n := fun e => (q e : ℝ)
  obtain ⟨v,w,hw,hcost⟩ := tour_of_cyclic hn (c := q') σ hs
  have lp : lpCost d y = lpCost q' y := by
    exact sum_congr rfl fun e he => congrArg (· * y e) (h e (mem_filter.mp he).2)
  have tour : tourCost d w = tourCost q' w := by
    exact congrArg List.sum (List.map_congr_left (fun e he => h e
      ((⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet he))))
  exact ⟨v,w,hw,by rw [lp, tour]; exact hcost⟩

end Reservations.Public
