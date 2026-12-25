import RecursiveTSP.PartnerRates

/-!
# Covering the clean discount on a retained cut

An odd cut has a failing partner because the two classes partition its
boundary. Charge this partner the residual mass, and cover the remaining
discounted labels by their four possible interface tests. No bound on an
averaged charge is used here.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap Exterior
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
    {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
    {S : Shore n} {T R : Labels n}

/-- The two reference edges split the labels of the actual cut. -/
structure Frontier (d : ∀ e, PartnerTests B r μ e) (S : Shore n) (R : Labels n) where
  f : Sym2 (Fin n)
  g : Sym2 (Fin n)
  F : Labels n
  G : Labels n
  hf : f ∈ cutEdges S ∩ R
  hg : g ∈ cutEdges S ∩ R
  left : F ∈ (d f).residual.left.sets ∨ F ∈ (d f).residual.right.sets
  right : G ∈ (d g).residual.left.sets ∨ G ∈ (d g).residual.right.sets
  boundary : F ∪ G = cutEdges S
  disjoint : Disjoint F G

variable {d : ∀ e, PartnerTests B r μ e}

theorem ResidualTests.detect {q : ResidualTests x r} {F : Labels n}
    (hf : F ∈ q.left.sets ∨ F ∈ q.right.sets) (h : (F ∩ T).card ≠ 1) :
    q.fail T := by
  rcases show (F ∩ T).card = 0 ∨ 2 ≤ (F ∩ T).card by omega with h₀ | h₂
  · exact .inl (hf.imp (fun hl => ⟨F,hl,h₀⟩) (fun hr => ⟨F,hr,h₀⟩))
  exact .inr (hf.imp (fun hl => ⟨F,hl,h₂⟩) (fun hr => ⟨F,hr,h₂⟩))

theorem Frontier.payer (w : Frontier d S R) (hx : x ∈ subtourLP n)
    (ho : Odd (cutEdges S ∩ T).card) :
    ∃ f ∈ cutEdges S ∩ R, (d f).event hx 0 T = 1 := by
  classical
  have hd : Disjoint (w.F ∩ T) (w.G ∩ T) :=
    Disjoint.mono inter_subset_left inter_subset_left w.disjoint
  rw [← w.boundary,union_inter_distrib_right,card_union_of_disjoint hd,Nat.odd_iff] at ho
  by_cases h : (w.F ∩ T).card = 1
  · refine ⟨w.g,w.hg,?_⟩
    simp [PartnerTests.event,ResidualTests.detect w.right
      (show (w.G ∩ T).card ≠ 1 by omega)]
  exact ⟨w.f,w.hf,by simp [PartnerTests.event,ResidualTests.detect w.left h]⟩

/-- The four interface tests may cover overlapping sets of labels.
The residual remainder only needs a bound on its LP mass. -/
structure PartnerCover (d : ∀ e, PartnerTests B r μ e) (hx : x ∈ subtourLP n)
    (S : Shore n) (R T : Labels n) (clean : Sym2 (Fin n) → ℝ) where
  frontier : Frontier d S R
  remainder : Labels n
  residual : (∑ e ∈ remainder, x e) ≤ 0.017+1.5*0.00025
  groups : Sym2 (Fin n) → Fin 5 → Labels n
  mass : ∀ f ∈ cutEdges S ∩ R, ∀ i ≠ 0, (∑ e ∈ groups f i, x e) ≤ 1.003
  support : ∀ e ∈ cutEdges S, clean e ≠ 0 → e ∉ remainder →
    ∃ f ∈ cutEdges S ∩ R, ∃ i ≠ 0, e ∈ groups f i ∧
      clean e ≤ beta * x e * (d f).event hx i T

theorem PartnerCover.bound {hx : x ∈ subtourLP n} {clean : Sym2 (Fin n) → ℝ}
    (w : PartnerCover d hx S R T clean) (hc : ∀ e, clean e ≤ beta * x e)
    (ho : Odd (cutEdges S ∩ T).card)
    (event : Fin 5 → Labels n → Sym2 (Fin n) → Labels n → ℝ)
    (he : ∀ i f, event i R f T = (d f).event hx i T) :
    cutSum clean S ≤ ∑ f ∈ edgeFinset n, if f ∈ cutEdges S then eventCost event R f T else 0 := by
  obtain ⟨payer,hp,hpay⟩ := w.frontier.payer hx ho
  let slots (f : Sym2 (Fin n)) (i : Fin 5) := if i = 0 then w.remainder else w.groups f i
  let weight (f : Sym2 (Fin n)) (i : Fin 5) (e : Sym2 (Fin n)) :=
    if e ∈ slots f i then beta*x e*(d f).event hx i T else 0
  have hn (f : Sym2 (Fin n)) (i : Fin 5) (e : Sym2 (Fin n)) : 0 ≤ weight f i e :=
    ite_nonneg (mul_nonneg (mul_nonneg beta_pos.le (hx.1 e)) ((d f).event_nn hx i T)) le_rfl
  have hmass (f) (hf : f ∈ cutEdges S ∩ R) (i : Fin 5) :
      (∑ e ∈ slots f i, x e) ≤ amp i := by
    by_cases h : i = 0
    · simpa [slots,amp,h] using w.residual
    simp only [slots,amp,ite_eq_right h]; linarith only [w.mass f hf i h]
  have hcover (e) (he' : e ∈ cutEdges S) :
      clean e ≤ ∑ f ∈ cutEdges S ∩ R, ∑ i, weight f i e := by
    by_cases hz : clean e = 0
    · rw [hz]
      exact sum_nonneg fun f _ => sum_nonneg fun i _ => hn f i e
    have hw : ∃ f ∈ cutEdges S ∩ R, ∃ i, clean e ≤ weight f i e := by
      by_cases hr : e ∈ w.remainder
      · exact ⟨payer,hp,0,by simpa [weight,slots,hr,hpay] using hc e⟩
      obtain ⟨f,hf,i,hi,hm,hle⟩ := w.support e he' hz hr
      exact ⟨f,hf,i,by simpa [weight,slots,hi,hm] using hle⟩
    obtain ⟨f,hf,i,hi⟩ := hw
    exact (hi.trans (single_le_sum (fun j _ => hn f j e) (mem_univ i))).trans
      (single_le_sum (fun g _ => sum_nonneg fun j _ => hn g j e) hf)
  refine le_trans (sum_le_sum hcover) ?_
  rw [sum_comm, sum_ite_mem,inter_eq_right.mpr (cutEdges_subset_edgeFinset'' S)]
  simp only [eventCost, ← sum_filter,filter_mem_eq_inter]
  refine sum_le_sum fun f hf => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [he]
  simp only [weight,← sum_filter,← sum_mul,← mul_sum]
  have hsub : (cutEdges S).filter (fun e => e ∈ slots f i) ⊆ slots f i :=
    fun _ h => (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e)).trans (hmass f hf i))
    beta_pos.le) ((d f).event_nn hx i T)

end RecursiveTSP.Retention
