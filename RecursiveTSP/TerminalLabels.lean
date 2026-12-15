import RecursiveTSP.TerminalParity
import RecursiveTSP.TerminalReference

/-!
# Terminal payments on the contributing labels

On a nonexceptional label the accepted odd probability is at most
0.115 × 0.63. The clean multiplier removes outcomes from acceptance,
so the same bound applies after all three rank tests. Labels in the
exceptional set only use the unconditional acceptance probability.
-/

noncomputable section
namespace RecursiveTSP.TerminalReference
open TSPGap Finset Exterior CleanLabels Retention

variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : RootEdge n} {B : Bundles c x}
  (links : ∀ h : ↥B.family, Link x r h.val)
  (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
  {S P : Shore n} {D E : Labels n}

/-- A condition only on the geometry of the bundles represented in D.
Unmarked labels may be included since their clean discounts vanish. -/
def nonexceptional (S : Shore n) (D : Labels n) : Prop :=
  ∀ e ∈ D, ∀ h : ↥B.family, e ∈ h.val → S ⊆ (links h).U ∨ S ⊆ (links h).V

def charge (S : Shore n) (D T : Labels n) :=
  if Odd (T ∩ cutEdges S).card then ∑ e ∈ D, cleanDiscount links laws hx T e else 0

theorem charge_nonneg (S : Shore n) (D T : Labels n) :
    0 ≤ charge links laws hx S D T :=
  ite_nonneg (sum_nonneg fun e _ => (nonnegative links laws hx T e).2) le_rfl

theorem charge_le (S : Shore n) (D T : Labels n) :
    charge links laws hx S D T ≤ beta * ∑ e ∈ D, x e := by
  unfold charge
  split
  · rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    exact le_trans (sub_le_self _ (nonnegative links laws hx T e).1)
      ((acceptance links laws hx).discount_le hx T e)
  exact mul_nonneg beta_pos.le (sum_nonneg fun e _ => hx.1 e)

private def acceptedOdd (S : Shore n) (e : Sym2 (Fin n)) (T : Labels n) :=
  if Odd (T ∩ cutEdges S).card then (acceptance links laws hx).prob T e else 0

private theorem acceptedOdd_le (hn : S.Nonempty) (hc : cutSum x S ≤ 2.006)
    (hs : nonexceptional links S D) (e : Sym2 (Fin n)) (he : e ∈ D) :
    μ.expect (acceptedOdd links laws hx S e) ≤ 0.115 * 0.63 := by
  by_cases hm : e ∈ B.marked
  · obtain ⟨H,hH,heH⟩ := mem_biUnion.mp hm
    let h : ↥B.family := ⟨H,hH⟩
    have ha (T : Labels n) : (acceptance links laws hx).prob T e =
        ((laws h).plan hx).chance hx T :=
      Acceptance.ofPlans_on_bundle hx _ h e heH T
    change μ.expect (fun T => acceptedOdd links laws hx S e T) ≤ _
    simp only [acceptedOdd,ha]
    exact (links h).one_side_probability (laws h) hx hn (hs e he h heH) hc
  change μ.expect (fun T => acceptedOdd links laws hx S e T) ≤ _
  simp only [acceptedOdd,acceptance,Acceptance.ofPlans,dite_eq_right hm,ite_self,μ.expect_const]
  norm_num

private theorem dominated (S : Shore n) (D T : Labels n) :
    charge links laws hx S D T ≤
      ∑ e ∈ D, beta * x e * acceptedOdd links laws hx S e T := by
  unfold charge acceptedOdd
  split
  · refine sum_le_sum fun e _ => ?_
    refine le_trans (sub_le_self _ (nonnegative links laws hx T e).1) ?_
    rw [Acceptance.discount]
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg beta_pos.le (hx.1 e)) ((acceptance links laws hx).bounds T e).1
  · simp

private theorem expectation_from_rates {a : ℝ}
    (hs : ∀ e ∈ D, μ.expect (acceptedOdd links laws hx S e) ≤ a) :
    μ.expect (charge links laws hx S D) ≤ beta * a * ∑ e ∈ D, x e := by
  refine le_trans (avg_mono μ (fun T _ => dominated links laws hx S D T)) ?_
  rw [avg_sum μ D (fun e T => beta * x e * acceptedOdd links laws hx S e T),mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [μ.expect_mul_left]
  exact (mul_le_mul_of_nonneg_left (hs e he) (mul_nonneg beta_pos.le (hx.1 e))).trans_eq
    (by ring)

/-- The first inequality of the one-terminal estimate, before dividing by βp. -/
theorem charge_mean (hn : S.Nonempty) (hc : cutSum x S ≤ 2.006)
    (hs : nonexceptional links S D) :
    μ.expect (charge links laws hx S D) ≤ beta * (0.115 * 0.63) * ∑ e ∈ D, x e :=
  expectation_from_rates links laws hx (acceptedOdd_le links laws hx hn hc hs)

theorem exceptional_mean (S : Shore n) (E : Labels n) :
    μ.expect (charge links laws hx S E) ≤ beta * 0.115 * ∑ e ∈ E, x e := by
  apply expectation_from_rates
  intro e _
  by_cases hm : e ∈ B.marked
  · refine le_trans (avg_mono μ ?_) ((acceptance links laws hx).mean e hm).le
    intro T _
    unfold acceptedOdd
    split
    · exact le_rfl
    exact ((acceptance links laws hx).bounds T e).1
  change μ.expect (fun T => acceptedOdd links laws hx S e T) ≤ _
  simp only [acceptedOdd,acceptance,Acceptance.ofPlans,dite_eq_right hm,ite_self,μ.expect_const]
  norm_num

/-- Combining both classes of contributing labels on a single terminal. -/
theorem mixed_mean (hn : S.Nonempty) (hc : cutSum x S ≤ 2.006)
    (hs : nonexceptional links S D) (he : (∑ e ∈ E, x e) ≤ 0.003 + 0.00025)
    (hd : Disjoint D E) :
    μ.expect (charge links laws hx S (D ∪ E)) ≤
      beta * 0.115 * (0.63 * (∑ e ∈ D, x e) + 0.003 + 0.00025) := by
  have ha : charge links laws hx S (D ∪ E) =
      fun T => charge links laws hx S D T + charge links laws hx S E T := by
    funext T
    unfold charge
    rw [sum_union hd]
    split <;> simp
  rw [ha,μ.expect_add]
  linarith only [charge_mean links laws hx hn hc hs,exceptional_mean links laws hx S E,
    mul_le_mul_of_nonneg_left he beta_pos.le]

theorem single_mean_on_labels {g : ShorePair n} (hn : S.Nonempty) (hc : cutSum x S ≤ 2.006)
    (hs : nonexceptional links S D)
    (hpeak : ∀ T, μ.prob T ≠ 0 → g.peak T ≤
      charge links laws hx S D T / (∑ e ∈ D, x e)) :
    ∃ z, UnmarkedEstimate z ∧ μ.expect g.peak ≤ beta*0.115*z := by
  refine single_mean hx D (acceptedOdd links laws hx S) ?_
    (acceptedOdd_le links laws hx hn hc hs)
  exact fun T hT => (hpeak T hT).trans
    (div_le_div_of_nonneg_right (dominated links laws hx S D T) (sum_nonneg fun e _ => hx.1 e))

/-- A one-orientation multiplier attached to the active terminal. -/
def singleGroup (S : Shore n) (D : Labels n) : ShorePair n where
  left := S
  right := S
  one T := charge links laws hx S D T / (∑ e ∈ D, x e)
  two _ := 0
  one_nn T := div_nonneg (charge_nonneg links laws hx S D T) (sum_nonneg fun e _ => hx.1 e)
  two_nn _ := le_rfl

theorem singleGroup_mean (hn : S.Nonempty) (hc : cutSum x S ≤ 2.006)
    (hs : nonexceptional links S D) :
    ∃ z, UnmarkedEstimate z ∧
      μ.expect (singleGroup links laws hx S D).peak ≤ beta*0.115*z := by
  apply single_mean_on_labels links laws hx hn hc hs
  intro T _
  exact max_le le_rfl ((singleGroup links laws hx S D).one_nn T)

theorem singleGroup_bill {ν : TreeDist n (referencePoint r x)} (T : Labels n)
    {g : Sym2 (Fin n) → Labels n → ShorePair n}
    (h : SplitWitness r S P) (hP : cutSum x P ≤ 2.003)
    (hS : cutSum x S ≤ 2.00025) (hu : Disjoint (interface P S) B.marked)
    (hm : D ∪ E ⊆ cutEdges S \ interface P S) (hd : Disjoint D E)
    (he : (∑ e ∈ E, x e) ≤ 0.003 + 0.00025)
    (hg : ∀ R, ν.prob R ≠ 0 → keep P S R → ∀ e ∈ interface P S ∩ R,
      g e R = singleGroup links laws hx S D) :
    charge links laws hx S (D ∪ E) T ≤ bill B ν g T S + directResidual B S := by
  let z := (singleGroup links laws hx S D).one T
  have hu' : z ≤ beta ∧ (∑ e ∈ D, x e)*z = charge links laws hx S D T := by
    have hn := charge_nonneg links laws hx S D T
    have hc := charge_le links laws hx S D T
    change charge links laws hx S D T / (∑ e ∈ D, x e) ≤ beta ∧
      (∑ e ∈ D, x e)*(charge links laws hx S D T / (∑ e ∈ D, x e)) = _
    rcases (sum_nonneg (s := D) (fun e _ => hx.1 e)).eq_or_lt with hz|hp
    · rw [← hz,mul_zero] at hc
      rw [← hz,div_zero,zero_mul,hn.antisymm hc]
      exact ⟨hc.trans beta_pos.le,rfl⟩
    exact ⟨(div_le_iff₀ hp).mpr hc,mul_div_cancel₀ _ hp.ne'⟩
  apply single_bill (d := ∑ e ∈ D, x e) (z := z) h hx hP hS hu _ he
    ((singleGroup links laws hx S D).one_nn T) hu'.1
  · rw [hu'.2,mul_comm _ beta]
    have hh : charge links laws hx S (D ∪ E) T =
        charge links laws hx S D T + charge links laws hx S E T := by
      unfold charge
      rw [sum_union hd]
      split <;> simp
    rw [hh]
    exact add_le_add le_rfl (charge_le links laws hx S E T)
  · intro R hR hk e he'
    rw [hg R hR hk e he',ShorePair.bill,ite_eq_left
      (singleton_subset_iff.mpr (interface_subset P S (mem_inter.mp he').1)),
      ite_eq_left (.inl rfl)]
  · rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hm (fun e _ _ => hx.1 e)

end RecursiveTSP.TerminalReference
