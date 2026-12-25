import Reservations.PaperSharpGain

/-!
# Paired-mark count reduction in §13

In the distinct-top case the presence of a slot sum suffices for
count 70, and for count 105 when all tests are early. Without a
slot sum the same estimates remain valid under the explicit XOR
conditions on the representation and lower-slot witnesses.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1500000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Separated (i k : J) : Prop := D.NoComplement i k ∧ D.NoLowerPair i k

theorem slot_separated (hh : D.Distinct) (g : D.Regular) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (diff : D.height (D.mark i) ≠ D.height (D.mark k)) : D.Separated i k :=
  ⟨D.separated_pair hh g slot diff,D.separated_forced hh g slot diff⟩

theorem Separated.noncomp {D : System I J A} {j : J} {q : D.SinglePair j}
    (h : D.Separated q.k q.i) : ¬ D.Complementary q := by
  rintro ⟨m,a,u,v,am,rep,e⟩
  exact e.elim (h.1 am rep).1 (h.1 am rep).2

namespace SelectiveScan
variable {D} [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def SharpPaired {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  D.Separated q.i q.k ∧
  ((e ≤ 35) ∨ (e ≤ 70 ∧ (¬D.Complementary q ∨ ∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0)) ∨
    (e ≤ 105 ∧ D.Separated q.k q.i ∧ ∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0))

omit [Fintype J] in
theorem distinct_sharp (hh : D.Distinct) (g : D.Regular) {j : J} (q : D.SinglePair j)
    (slot : ∃ t e, D.mark q.k + D.mark q.i = D.value t e)
    (diff : D.height (D.mark q.k) ≠ D.height (D.mark q.i)) {e : ℝ}
    (counts : e ≤ 70 ∨ (e ≤ 105 ∧ ∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0)) :
    M.SharpPaired q e := by
  have hi := D.slot_separated hh g slot diff
  have hk := D.slot_separated hh g (i:=q.i) (k:=q.k) (by rw [add_comm]; exact slot) diff.symm
  refine ⟨hk,Or.inr ?_⟩
  rcases counts with le|⟨le,h⟩
  · exact Or.inl ⟨le,Or.inl hi.noncomp⟩
  exact Or.inr ⟨le,hi,h⟩

theorem sharp_paired (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) (hr : D.Represented (D.mark q.k))
    (lower : D.Represented (D.mark q.i)) {e : ℝ} (h : M.SharpPaired q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  obtain ⟨⟨nc,nl⟩,h⟩ := h
  have hz := M.sharp_rep_Z hh g S q.b (D.ht_ne q.earlier).symm lower nc nl
  by_cases post : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0
  · have no : ¬∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0 := not_forall.mpr post
    rcases h with le|⟨le,comp⟩|⟨_,_,bad⟩
    · have price : ∀ ω, ∃ W, D.NetPrice (M.tests ω) q W (5/64) := by
        intro ω
        obtain ⟨W,p⟩ := M.high_designs hh g S q hl hr post ω
        exact ⟨W,p.net_price le_rfl⟩
      apply count_shiftP le (g₀:=34/256) (by norm_num [Signed.T])
      linarith only [M.net_sharp_avg hh g S q hz price b]
    · exact count_shiftP le (g₀:=35/256) (by norm_num [Signed.T])
        (M.sharp_late hh g S q hl hr post (comp.resolve_right no) hz b)
    exact (no bad).elim
  push Not at post
  have avg := M.sharp_free hh g S q hl early post hz b
  obtain ⟨_,hY⟩ := D.hg_hom_pair hh g.complete M.w M.tests M.nonnegative M.unit
    M.descent S.singles S.doubles S.unrep q
  obtain ⟨_,Y⟩ := D.hg_XY_avg M.w M.tests M.nonnegative q (M.accepted hh g S) hY
  rcases h with le|⟨le,_⟩|⟨le,⟨nc',nl'⟩,_⟩
  · apply count_shiftP le (g₀:=34/256) (by norm_num [Signed.T])
    linarith only [avg,Y]
  · apply count_shiftP le (g₀:=35/256) (by norm_num [Signed.T])
    linarith only [avg,Y]
  have hY' := M.sharp_rep_Z hh g S q.c (D.ht_ne q.earlier) hr nc' nl'
  apply count_shiftP le (g₀:=36/256) (by norm_num [Signed.T])
  linarith only [avg,D.sharp_Y_avg M.w M.tests M.nonnegative q hY']

structure SharpCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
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
    ¬M.SharpPaired q (extra D N j) →
    ∀ b, 33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

theorem high_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals}
    (early : ∀ j (q : D.SinglePair j), Z j = .single q →
      D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q)
    (C : M.SharpCounts Z N) : M.HighCounts Z N := by
  refine ⟨C.loss,C.low,early,C.unrep,C.categoryOne,?_⟩
  intro j q hz hl hr lower need unknown b
  by_cases h : M.SharpPaired q (extra D N j)
  · exact M.sharp_paired hh g S q hl (early j q hz hl) hr lower h b
  exact C.high j q hz hl hr lower need unknown h b

theorem sharp_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals}
    (early : ∀ j (q : D.SinglePair j), Z j = .single q →
      D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q)
    (C : M.SharpCounts Z N) : M.SingleCounts Z N :=
  M.to_single_counts hh g S (M.high_counts hh g S early C)

end SelectiveScan
end Reservations.Selection.System
