import Reservations.IsoTodayMass

/-!
# §13, the entire ordinary 640 comparison

For a singleton i distinct from the lower slot owner, prefer the pair
of complete slot planes (a,D) and (s,h_s). The upper mark H can be
fresh or an arbitrary linear combination of these planes. This avoids
assuming independent marginal events at the two endpoints.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}
    (reg : D.Coordinates) (hh : D.Distinct)
    (lt : D.ht i < D.ht q.k) (different : q.i ≠ i)

def tailRow (q : D.SinglePair j) := D.mark q.k + D.value q.i q.b

def W (q : D.SinglePair j) := D.mark q.i + tailRow q

theorem W_eq (q : D.SinglePair j) : W q = D.mark q.k + D.value q.i (!q.b) := by
  rw [W,tailRow,add_comm,add_assoc,D.mark_partner]

theorem W_ne (hh : D.Distinct) (q : D.SinglePair j) : W q ≠ 0 := by
  rw [W_eq]
  intro e
  exact hh.sep _ _ _ (add_right_cancel (e.trans (double_zero _).symm))

theorem expansion (q : D.SinglePair j) (w : Base) (i : J) (b : Bool) :
    combination (D.pairRows q.i i q.b b) w =
    w 0 • D.value q.i q.b + w 1 • D.mark q.i + D.plane i b (w 2) (w 3) := by
  simp [combination,pairRows,Fin.sum_univ_succ,plane,add_assoc]

theorem read_mark (w : Base) (h : D.mark q.k = combination (D.pairRows q.i i q.b b) w)
    (ev : eligible q i b x s) :
    x (D.mark q.k) = w 0 * x (D.value q.i q.b) + w 1 * x (D.mark q.i) := by
  have pc := ev.2
  rw [h,expansion]
  simp [plane,map_smul,pc.1,pc.2.1]

theorem ordinary_coefficients
    (avoid : ∀ u v : F, W q ≠ D.plane i b u v)
    (w : Base) (h : D.mark q.k = combination (D.pairRows q.i i q.b b) w) :
    ¬(w 0 = 1 ∧ w 1 = 1) := by
  rintro ⟨a,d⟩
  apply avoid (w 2) (w 3)
  rw [W_eq,h,expansion,a,d,one_smul,one_smul,D.mark_partner,
    add_right_comm,double_zero,zero_add]

theorem split_basis {R : Type} [Fintype R] {p : R → A} {a : A}
    (fr : D.Fresh p) (ha : D.Below D.n a) :
    (∃ w, a = combination p w) ∨ D.Fresh (adjoin a p) := by
  by_cases he : ∃ w, a = combination p w
  · exact .inl he
  right
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change (∑ i,x i • adjoin a p i) = 0 at hx
    rw [Fintype.sum_option] at hx
    change x none • a + combination p (x ∘ some) = 0 at hx
    have h0 : x none = 0 := by
      rcases binary (x none) with e|e
      · exact e
      rw [e,one_smul] at hx
      exact (he ⟨x ∘ some,add_right_cancel (hx.trans (double_zero _).symm)⟩).elim
    rw [h0,zero_smul,zero_add] at hx
    have hh : x ∘ some = 0 := fr.inj (hx.trans (map_zero _).symm)
    funext i
    cases i with
    | none => exact h0
    | some i => exact congrFun hh i
  · rintro (_|i)
    · exact ha
    exact fr.bounded _

include reg hh lt different
theorem dependent (avoid : ∀ u v : F, W q ≠ D.plane i b u v)
    (w : Base) (h : D.mark q.k = combination (D.pairRows q.i i q.b b) w) :
    16384 * charge q i b ≤ 2 * (640:ℝ) := by
  have fr := D.single_fresh hh different q.earlier lt q.c q.b b
  have hf : Function.Injective (ids q i) := D.classify3 different q.earlier lt
  have test := dependent_sum _ _ (ordinary_coefficients avoid w h)
  refine mass_table reg fr (ids q i) hf (tags q b) (dependentGrid (w 0) (w 1))
    64 640 (by norm_num) test ?_
  intro x s ev
  have ok := live_hit ev
  rw [read_mark w h ev] at ok
  exact ok

theorem independent (fr : D.Fresh (adjoin (D.mark q.k) (D.pairRows q.i i q.b b))) :
    16384 * charge q i b ≤ 2 * (640:ℝ) := by
  have h0 := D.adjoin_fresh fr (D.top q.k q.c) (D.bound _)
    (by
      rintro (_|t)
      · exact D.mark_lower _
      exact D.pair_lower _ _ q.earlier lt t)
  have hf : Function.Injective (ids q i) := D.classify3 different q.earlier lt
  refine mass_table reg h0 (ids q i) hf (tags q b) freeGrid
    32 640 (by norm_num) free_sum ?_
  exact fun _ _ ev => live_hit ev

theorem ordinary (avoid : ∀ u v : F, W q ≠ D.plane i b u v) :
    16384 * charge q i b ≤ 2 * (640:ℝ) := by
  rcases split_basis (D.pair_fresh hh different q.b b)
    (D.mark_below q.k) with ⟨w,h⟩|fr
  · exact dependent reg hh lt different avoid w h
  exact independent reg hh lt different fr

omit different in
theorem reduce (avoid : q.i ≠ i → W q ≠ D.mark i)
    (off : D.Nonslot (W q)) :
    16384 * charge q i b ≤ 2 * (640:ℝ) := by
  by_cases ne : q.i = i
  · subst i
    exact same_slot reg hh q b
  apply ordinary reg hh lt ne
  intro u v he
  rcases D.plane_values i b u v with a|a|⟨c,a⟩
  · exact W_ne hh q (he.trans a)
  · exact avoid ne (he.trans a)
  exact off i c (he.trans a)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.reduce
