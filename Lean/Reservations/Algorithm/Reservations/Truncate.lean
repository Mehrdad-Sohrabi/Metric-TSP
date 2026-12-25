import Reservations.SingleExit
import Reservations.MultiMean

/-!
# Restricting an exterior exchange to a small sampled cut

The cutoff involves the full parent cut, including both draws at the
root. After fixing those draws its conjunction with the single-exit
test still depends only on the sampled edges outside the parent.
Consequently it preserves the conditional repair cost.
-/

noncomputable section
namespace Reservations.Exterior.Trees.Candidate
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} (d : Candidate c x)

/-- Number of sampled edges in the parent cut, counted with multiplicity. -/
def totalExits (T : Sample n) (i j : RootLabel n) :=
  Exchange.count (sampled T i j) (cutEdges (d.P.image Fin.castSucc))

def truncReward (T : Sample n) (i j : RootLabel n) :=
  if d.totalExits T i j ≤ 21 then d.positiveReward T i j else 0

def truncProb (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) :=
  splitMean hx (asLaw μ) (fun T i j =>
    if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 ∧ d.totalExits T i j ≤ 21
    then (1:ℝ) else 0)

def truncRaw (T : Sample n) (i j : RootLabel n) :=
  if d.totalExits T i j ≤ 21 then d.reward T i j else 0

def few (i j : RootLabel n) (T : Finset (Edge n)) : Prop :=
  Exchange.count (({i.val} : Edges (n+1)) + {j.val} + T.val.map (Sym2.map Fin.castSucc))
    (cutEdges (d.P.image Fin.castSucc)) ≤ 21

theorem few_iff (i j : RootLabel n) (T : Sample n) :
    d.few i j T.val ↔ d.totalExits T i j ≤ 21 := by
  rw [few, totalExits, sampled, add_assoc, Multiset.singleton_add, Multiset.singleton_add]

theorem few_outside (i j : RootLabel n) : OutsideDetermined d.P (d.few i j) := by
  let D := cutEdges (d.P.image Fin.castSucc)
  have heq (T : Finset (Edge n)) :
      Exchange.count (T.val.map (Sym2.map Fin.castSucc)) D =
      Exchange.count ((outsidePart d.P T).val.map (Sym2.map Fin.castSucc)) D := by
    have hparts : (insidePart d.P T).val + (outsidePart d.P T).val = T.val := by
      have hp : (insidePart d.P T).disjUnion (outsidePart d.P T)
          (disjoint_inside_outside d.P T T) = T := by
        rw [disjUnion_eq_union, union_parts]
      exact congrArg Finset.val hp
    have hz : Exchange.count ((insidePart d.P T).val.map (Sym2.map Fin.castSucc)) D = 0 := by
      apply count_zero
      intro e he
      obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp he
      have hin := (mem_insidePart.mp (mem_val.mp hf)).2
      intro h
      obtain ⟨u,_,v,hv,rfl⟩ := mem_cutEdges_iff''.mp ((map_cut_edge d.P f).mp h)
      exact mem_compl.mp hv (hin v (Sym2.mem_mk_right _ _))
    rw [← hparts, Multiset.map_add, count_add,hz,zero_add]
  intro T T' h
  unfold few
  rw [count_add, count_add _ (T'.val.map _),heq T,heq T',h]

theorem fixed_draw_trunc (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hp : 0 < μ.probEvent (InducesTreeOn d.P)) (i j : RootLabel n) :
    (asLaw μ).avg (fun T => d.truncRaw T i j) =
      d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) *
        (asLaw μ).avg (fun T => if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 ∧
          d.totalExits T i j ≤ 21 then (1:ℝ) else 0) := by
  let B := fun T => d.sole i j T ∧ d.few i j T
  have hb : OutsideDetermined d.P B := fun T T' h =>
    and_congr (d.sole_outside i j T T' h) (d.few_outside i j T T' h)
  let J := fun T => B T ∧ InducesTreeOn d.P T
  let I := fun T : Sample n => if J T.val then (1:ℝ) else 0
  have he (T : Sample n) : d.truncRaw T i j =
      (d.s * (1 - d.b)) * I T -
        (d.s * d.ρ) * eventDeficit d.P d.U B T := by
    unfold I J truncRaw reward eventDeficit reduction B
    by_cases h : InducesTreeOn d.P T.val <;> by_cases hs : d.exits T i j = 1 <;>
      by_cases hf : d.totalExits T i j ≤ 21 <;>
        simp [h, d.sole_iff i j T, d.few_iff i j T, hs, hf]; ring
  have hi : (asLaw μ).avg I = μ.probEvent J := asLaw_event μ J
  have hIeq : (fun T : Sample n => if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 ∧
      d.totalExits T i j ≤ 21 then (1:ℝ) else 0) = I := by
    funext T
    simp [I,J,B,d.sole_iff i j T,d.few_iff i j T,and_comm]
  rw [hIeq,funext he, Law.avg_sub _ (fun T => d.s * (1-d.b) * I T)
      (fun T => d.s * d.ρ * eventDeficit d.P d.U B T),
      Law.avg_smul _ _ I, hi, Law.avg_smul _ _ (eventDeficit d.P d.U B),
      cond_deficit_factor μ hμ d.P d.U d.right hp B hb]
  unfold repairs J
  ring

/-- The small-cut restriction does not change the repair factor. -/
theorem trunc_factor (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (hp : 0 < μ.probEvent (InducesTreeOn d.P)) :
    splitMean hx (asLaw μ) d.truncRaw =
      d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) * d.truncProb hx μ := by
  rw [split_reverse, truncProb,split_reverse]
  simp_rw [d.fixed_draw_trunc μ hμ hp]
  simp only [Law.avg_smul]

theorem truncProb_nonneg (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) :
    0 ≤ d.truncProb hx μ := by
  have h := splitMean_mono hx (asLaw μ) (f := fun _ _ _ => 0)
    (g := fun T i j => if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 ∧
      d.totalExits T i j ≤ 21 then (1:ℝ) else 0) (by intro T i j; split <;> simp)
  simpa only [truncProb,splitMean,Law.avg_const] using h

theorem trunc_discount (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : excess x d.P < 2) :
    d.s * d.discount * d.truncProb hx μ ≤ splitMean hx (asLaw μ) d.truncReward := by
  obtain ⟨_,hgain,heq⟩ := repair_mean hx μ hμ d.P d.U d.sub d.right he
  have hrep : repairs μ d.P d.U ≤ 1 - d.b + (excess x d.P + excess x d.U)/2 := by
    unfold Candidate.b
    linarith only [hgain,heq]
  have hp := tree_probability_pos hx μ d.P (d.left.mono d.sub) he
  calc
    _ ≤ d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) * d.truncProb hx μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hrep d.extra) _) d.base)
        (d.truncProb_nonneg hx μ)
    _ = _ := (d.trunc_factor hx μ hμ hp).symm
    _ ≤ _ := splitMean_mono hx _ (by
      intro T i j
      unfold truncRaw truncReward positiveReward
      split
      · exact le_max_right _ _
      · exact le_rfl)

end Reservations.Exterior.Trees.Candidate
