import Reservations.PaperHighRegular

/-!
# Verified gains for paired marks in §13

If the mark sum is a slot and the marked tops are distinct,
complementary witnesses cannot occur. When there is only one
uncovered postponed test this yields the full 36/256. Without
any restriction on the other test the same argument gives 33/256.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1500000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem different_tops (hh : D.Distinct) (g : D.Regular) {j : J} (q : D.SinglePair j)
    (slot : ∃ t e, D.mark q.k + D.mark q.i = D.value t e)
    (diff : D.height (D.mark q.k) ≠ D.height (D.mark q.i)) : ¬D.Complementary q := by
  obtain ⟨t,e,ht⟩ := slot
  rintro ⟨m,a,u,v,am,rep,comp⟩
  have eq : D.mark q.k + (D.mark m + D.mark a) = D.value m (!u) + D.value a (!v) := by
    rw [rep,add_add_add_comm,← D.partner m u,← D.partner a v,← add_assoc (D.value m u),
      double_zero,zero_add,← add_assoc (D.value a v),double_zero,zero_add]
  rcases comp with f|f
  · rw [f,ht] at eq
    exact D.two_slots_neP hh m a t (!u) (!v) e eq.symm
  rw [f,←add_assoc,double_zero,zero_add] at eq
  have h1 := D.unique_top (D.repr_top u v am rep) (D.height_top g (hh.nz q.k))
  have h2 := D.unique_top (D.repr_top (!u) (!v) am eq) (D.height_top g (hh.nz q.i))
  exact diff (h1.symm.trans h2)

namespace SelectiveScan
variable {D} [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

theorem high_standard (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (noncomp : ¬ D.Complementary q) {r : ℝ} (sel : ∀ ω, D.HighSelect q (M.tests ω) r)
    (b : Bool) : r + 3/64 ≤ M.gain j b := by
  apply M.net_avg hh g S q _ b
  intro ω
  by_cases hd : D.Double q.k
  · obtain ⟨p,tab⟩ := S.doubles q.k q.c hd
    exact D.net_double hh g M.tests M.w M.descent q p hl tab postponed ω noncomp (sel ω)
  obtain ⟨p,hp⟩ := S.singles q.k q.c hd hr
  exact D.net_single hh g _ (M.descent ω) q hl p (hp ω) noncomp (sel ω)

theorem high_105 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (noncomp : ¬ D.Complementary q) (few : ∀ ω, D.OneLater (M.tests ω) q)
    (b : Bool) : 36/256 ≤ M.gain j b := by
  linarith only [M.high_standard hh g S q hl hr postponed noncomp (r:=24/256)
    (fun ω => Or.inr ⟨le_rfl,few ω⟩) b]

theorem high_33 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (noncomp : ¬ D.Complementary q) (b : Bool) : 33/256 ≤ M.gain j b := by
  linarith only [M.high_standard hh g S q hl hr postponed noncomp (r:=21/256)
    (fun _ => Or.inl le_rfl) b]

def KnownPaired {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  (e ≤ 0 ∧ ¬ D.Complementary q) ∨
  ((∀ ω, D.OneLater (M.tests ω) q) ∧ (e ≤ 70 ∨ (e ≤ 105 ∧ ¬ D.Complementary q)))

theorem known_paired (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) {e : ℝ}
    (need : 0 < e ∨ ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (known : M.KnownPaired q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  rcases known with ⟨le,nc⟩|⟨few,le|⟨le,nc⟩⟩
  · exact count_shiftP le (g₀:=33/256) (by norm_num [Signed.T])
      (M.high_33 hh g S q hl hr (need.resolve_left (not_lt.mpr le)) nc b)
  · exact count_shiftP le (g₀:=35/256) (by norm_num [Signed.T])
      (M.one_later hh g S q hl hr few b)
  have nonempty : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    simpa using M.unit
  obtain ⟨ω⟩ := nonempty
  exact count_shiftP le (g₀:=36/256) (by norm_num [Signed.T])
    (M.high_105 hh g S q hl hr ⟨ω,D.one_later_nonzero (few ω)⟩ nc few b)

structure HighCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
  early : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q
  unrep : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → ¬D.Represented (D.mark q.k) → extra D N j ≤ 211
  categoryOne : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    ¬D.Represented (D.mark q.i) → extra D N j ≤ 176
  high : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    D.Represented (D.mark q.i) →
    (0 < extra D N j ∨ ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0) →
    ¬M.KnownPaired q (extra D N j) →
    ∀ b, 33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

theorem paired_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (C : M.HighCounts Z N) : M.PairedCounts Z N := by
  refine ⟨C.loss,C.low,C.early,C.unrep,C.categoryOne,?_⟩
  intro j q hz hl hr lower need b
  by_cases h : M.KnownPaired q (extra D N j)
  · exact M.known_paired hh g S q hl hr need h b
  exact C.high j q hz hl hr lower need h b

theorem to_single_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (C : M.HighCounts Z N) : M.SingleCounts Z N :=
  M.single_counts hh g S (M.paired_counts hh g S C)

end SelectiveScan
end Reservations.Selection.System
