import Reservations.BernSingleton
import Reservations.Conditioned
import TSPGap.FaceStability

/-!
# Conditional Bernoulli count laws

The event that P induces a tree is a minimum-cost face of the graphic
matroid, with cost one on labels not internal to P. The stable face
theorem gives a Bernoulli rank law for every set of tree labels.
Independent root choices add two Bernoulli factors to the generating
polynomial. Complementing a count after padding supplies the law for the
number of repairs on a child side.
-/

noncomputable section
namespace Reservations.Exterior.Trials
open Finset Polynomial TSPGap TSPGap.Bernoulli
open scoped Classical
set_option maxHeartbeats 900000

variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ] [Fintype ι]

def generating (p : Law Ω) (Y : Ω → ℕ) : ℝ[X] :=
  ∑ w, C (p.mass w) * X ^ (Y w)

def trials (a : ι → ℝ) : ℝ[X] := ∏ i, (C (a i) * X + C (1-a i))

def IndependentSum (p : Law Ω) (Y : Ω → ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ),
    (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ generating p Y = trials a

theorem coefficient (p : Law Ω) (Y : Ω → ℕ) (k : ℕ) :
    (generating p Y).coeff k = p.avg (fun t => if Y t = k then (1:ℝ) else 0) := by
  simp only [generating,finsetSum_coeff,coeff_C_mul_X_pow,Law.avg,mul_ite,mul_one,mul_zero]
  exact sum_congr rfl fun i _ => by simp [eq_comm]

theorem gen_eval (p : Law Ω) (Y : Ω → ℕ) (z : ℝ) :
    (generating p Y).eval z = p.avg (fun w => z ^ Y w) := by
  simp only [generating,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Law.avg]

theorem trials_eval (a : ι → ℝ) (z : ℝ) :
    (trials a).eval z = ∏ i, (a i * z + (1-a i)) := by
  simp only [trials,eval_prod,eval_add,eval_mul,eval_X,eval_C]

theorem gen_mean (p : Law Ω) (Y : Ω → ℕ) :
    (derivative (generating p Y)).eval 1 = p.avg (fun t => (Y t : ℝ)) := by
  simp only [generating,map_sum,derivative_C_mul,derivative_X_pow,eval_finsetSum,
    eval_mul,eval_pow,eval_X,one_pow,eval_C,mul_one,Law.avg]

theorem trials_mean (a : ι → ℝ) :
    (derivative (trials a)).eval 1 = ∑ i, a i := by
  simp only [trials,derivative_prod_finset,eval_finsetSum,eval_prod,eval_mul,eval_add,
    eval_X,eval_C,mul_one,add_sub_cancel,map_add,derivative_C,derivative_C_mul,derivative_X,
    add_zero,prod_const_one,one_mul]

theorem of_probabilities (p : Law Ω) (Y : Ω → ℕ) (a : ι → ℝ) [DecidableEq ι]
    (h : ∀ k : ℕ, p.avg (fun t => if Y t = k then (1:ℝ) else 0) = probCount a k) :
    generating p Y = trials a := by
  ext k
  exact (coefficient p Y k).trans ((h k).trans (probCount_eq_coeff a k))

theorem IndependentSum.lower {p : Law Ω} {Y : Ω → ℕ} (h : IndependentSum p Y)
    {m : ℝ} (hm : p.avg (fun t => (Y t : ℝ)) = m) :
    m * line m ≤ p.avg (fun t => if Y t = 1 then (1:ℝ) else 0) ∧
    (m ≤ 1.4 → m * Real.exp (-m) ≤ p.avg (fun t => if Y t = 1 then (1:ℝ) else 0)) := by
  obtain ⟨ι,fi,a,ha,he⟩ := h
  have hs : (∑ i, a i) = m := by rw [← trials_mean,← he,gen_mean,hm]
  rw [← coefficient,he,trials,← probCount_eq_coeff]
  exact ⟨singleton_line a ha hs,singleton_exp a ha hs⟩

theorem binary (p : Law Ω) (Y : Ω → ℕ) (hy : ∀ t, Y t ≤ 1) :
    IndependentSum p Y := by
  let a := p.avg (fun t => (Y t : ℝ))
  have ha : 0 ≤ a := sum_nonneg fun t _ => mul_nonneg (p.nonneg _) (Nat.cast_nonneg _)
  have ha1 : a ≤ 1 := by
    refine (p.avg_mono (g := fun _ => (1:ℝ)) ?_).trans_eq (p.avg_const 1)
    intro t
    exact_mod_cast hy t
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => ⟨ha,ha1⟩,?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro z _
  change (generating p Y).eval z = (trials (fun _ : Unit => a)).eval z
  rw [gen_eval,trials_eval,Fintype.prod_unique]
  have h (t : Ω) : z ^ Y t = (Y t : ℝ)*z + (1 - (Y t : ℝ)) := by
    have ht := hy t
    rcases (by omega : Y t = 0 ∨ Y t = 1) with h|h <;> simp [h]
  rw [funext h,p.avg_add (fun t => (Y t : ℝ)*z) (fun t => 1-(Y t : ℝ)),
    p.avg_mul_const _ (fun t => (Y t : ℝ)),p.avg_sub (fun _ => 1) (fun t => (Y t : ℝ)),
    p.avg_const]

open Reservations.Exterior.Trees.Count

theorem IndependentSum.join {p : Law Ω} {q : Law Γ} {Y : Ω → ℕ} {Z : Γ → ℕ}
    (hy : IndependentSum p Y) (hz : IndependentSum q Z) :
    IndependentSum (joint p q) (plus Y Z) := by
  obtain ⟨ι,_,a,ha,he⟩ := hy
  obtain ⟨κ,_,b,hb,hf⟩ := hz
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a b,?_,?_⟩
  · rintro (i|j)
    · exact ha i
    · exact hb j
  have hg : trials (Sum.elim a b) = trials a * trials b := by
    unfold trials
    rw [Fintype.prod_sum_type]
    rfl
  rw [hg,← he,← hf]
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro z _
  simp only [Set.mem_ofPred_eq,eval_mul,gen_eval,joint_avg,plus,pow_add]
  simp_rw [q.avg_smul _ (fun u => z ^ Z u)]
  exact p.avg_mul_const _ _

theorem IndependentSum.congr {p : Law Ω} {Y Z : Ω → ℕ} (hy : IndependentSum p Y)
    (h : ∀ t, p.mass t ≠ 0 → Y t = Z t) : IndependentSum p Z := by
  obtain ⟨ι,_,a,ha,he⟩ := hy
  refine ⟨ι,inferInstance,a,ha,?_⟩
  rw [← he]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : p.mass t = 0
  · simp [ht]
  · rw [h t ht]

theorem positive_top (a : ι → ℝ) [DecidableEq ι] (ha : ∀ i, 0 < a i) :
    0 < probCount a (Fintype.card ι) := by
  have h : (univ : Finset ι).powersetCard (Fintype.card ι) = {univ} := by
    ext S
    simp only [mem_powersetCard,mem_singleton]
    exact ⟨fun hs => eq_of_subset_of_card_le hs.1 (by rw [hs.2,card_univ]),
      fun hs => by simp [hs]⟩
  rw [probCount_def,h,sum_singleton,atomProb]
  simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one]
  exact prod_pos fun i _ => ha i

/-- The omitted zeros in a rank law become certain successes on
    complementing the count. -/
theorem complement (p : Law Ω) (Y : Ω → ℕ) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (he : generating p Y = trials a)
    (L : ℕ) (hl : ∀ t, p.mass t ≠ 0 → Y t ≤ L) :
    IndependentSum p (fun t => L - Y t) := by
  have hL : Fintype.card ι ≤ L := by
    by_contra h
    have htop := positive_top a (fun i => (ha i).1)
    rw [probCount_eq_coeff,← show generating p Y = ∏ i, (C (a i)*X + C (1-a i)) from he,
      coefficient] at htop
    refine htop.ne' (sum_eq_zero fun t _ => ?_)
    by_cases ht : p.mass t = 0
    · rw [ht,zero_mul]
    · dsimp only
      rw [ite_eq_right (show Y t ≠ Fintype.card ι from fun e => h (e ▸ hl t ht)),mul_zero]
  let k := L - Fintype.card ι
  let b := fun i => 1-a i
  let one := fun _ : Fin k => (1:ℝ)
  refine ⟨ι ⊕ Fin k,inferInstance,Sum.elim b one,?_,?_⟩
  · rintro (i|j)
    · exact ⟨sub_nonneg.mpr (ha i).2,sub_le_self _ (ha i).1.le⟩
    · exact ⟨zero_le_one,le_rfl⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro z hz
  have h0 : 0 < z := hz
  have e : p.avg (fun t => z ^ (L - Y t)) = z^L * p.avg (fun t => (z⁻¹)^Y t) := by
    rw [← p.avg_smul _ (fun t => (z⁻¹)^Y t)]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : p.mass t = 0
    · simp [ht]
    · dsimp only
      rw [pow_sub₀ _ h0.ne' (hl t ht),inv_pow]
  simp only [Set.mem_ofPred_eq,gen_eval,e,← gen_eval p Y,he,trials_eval,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,b,one,sub_self,one_mul,add_zero,prod_const,card_univ,Fintype.card_fin]
  have hh (i : ι) : (1-a i)*z+(1-(1-a i)) = z * (a i*z⁻¹+(1-a i)) := by
    field_simp
    ring
  simp_rw [hh]
  rw [prod_mul_distrib,prod_const,card_univ,mul_right_comm,← pow_add,
    show Fintype.card ι + k = L from Nat.add_sub_of_le hL]

end Reservations.Exterior.Trials

namespace Reservations.Exterior.Trees.Conditioned
open Finset TSPGap Trials Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 900000

variable {n : ℕ} {y : Vec n} {x : Vec (n+1)} (P : Finset (Fin n))

def outerCost (e : Edge n) : ℕ := if e ∈ internalEdges P then 0 else 1

theorem rank_split {T : Finset (Edge n)} (ht : IsSpanningTree n T) :
    (internalEdges P ∩ T).card + setCost (outerCost P) T = n-1 := by
  have h : setCost (outerCost P) T = (T \ internalEdges P).card := by
    rw [setCost,show T \ internalEdges P = T.filter (fun e => e ∉ internalEdges P) from by ext; simp,
      card_filter]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ internalEdges P <;> simp [outerCost,he]
  rw [h,inter_comm,card_inter_add_card_sdiff,ht.2.1]

theorem region_law (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) (D : Finset (Edge n)) :
    ∃ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i ∧ a i ≤ 1) ∧
      generating (onRegion μ P hp) (times D) = trials a := by
  let r := (n-1) - (P.card-1)
  have hmin (T) (ht : μ.prob T ≠ 0) : r ≤ setCost (outerCost P) T := by
    have h1 := rank_split P (μ.support_spanningTree T ht)
    have h2 := card_internal_inter_add_one_le (μ.support_spanningTree T ht) hP
    unfold r
    omega
  have he (T) : faceWeight μ.prob (outerCost P) r T =
      if InducesTreeOn P T then μ.prob T else 0 := by
    by_cases ht : μ.prob T = 0
    · simp [faceWeight,ht]
    have hs := μ.support_spanningTree T ht
    have hh : setCost (outerCost P) T = r ↔ InducesTreeOn P T := by
      rw [tree_event_card hP hs]
      have h1 := rank_split P hs
      have h2 : P.card ≤ n := by simpa only [card_univ,Fintype.card_fin] using card_le_univ P
      unfold r
      omega
    simp only [faceWeight,hh]
  have htot : totalMass (faceWeight μ.prob (outerCost P) r) = μ.probEvent (InducesTreeOn P) := by
    rw [totalMass,probEvent_filter,sum_filter]
    exact sum_congr rfl fun T _ => he T
  obtain ⟨k,a,ha,hlaw⟩ := exists_bernoulli_rank_law_faceDist hμ.treeRealStable
    μ.fixedRankWeight μ.weightNonneg hmin (htot.symm ▸ hp) D
  refine ⟨k,a,ha,of_probabilities _ _ a ?_⟩
  intro j
  unfold times
  rw [onRegion_event μ P hp (fun T => (T ∩ D).card = j),← hlaw j,
    weightMass_eq_filter_sum,probEvent_filter,sum_filter,sum_filter,sum_div]
  apply sum_congr rfl
  intro T _
  by_cases h : (T ∩ D).card = j <;> by_cases hi : InducesTreeOn P T <;>
    simp [faceDist,htot,he,h,hi]

/-- Conditional count for arbitrary labels, including the two independent
    root copies. No disjointness from the internal region is needed. -/
theorem sampled_bernoulli (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) (D : Finset (Edge (n+1))) :
    IndependentSum (draws P hx μ hp) (total D) := by
  obtain ⟨k,a,ha,he⟩ := region_law P μ hμ hP hp (lifted D)
  have tree : IndependentSum (onRegion μ P hp) (times (lifted D)) :=
    ⟨Fin k,inferInstance,a,fun i => ⟨(ha i).1.le,(ha i).2⟩,he⟩
  have root := binary (rootLaw hx) (bit D) (fun t => by unfold bit; split <;> decide)
  rw [total_eq,draws]
  exact (tree.join root).join root

/-- A complementary rank on the other side of a candidate cut counts
    precisely the repairs required there. -/
theorem repairs_law (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (U : Finset (Fin n)) (ho : (P \ U).Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    IndependentSum (onRegion μ P hp) (fun T => deficit T.val (P \ U)) ∧
    (onRegion μ P hp).avg (fun T => (deficit T.val (P \ U) : ℝ)) = repairs μ P U := by
  let D := internalEdges (P \ U)
  let l := (P \ U).card-1
  have hb (T : Sample n) : times D T ≤ l := by
    have h := card_internal_inter_add_one_le (mem_treeFamily.mp T.property) ho
    unfold times D l
    rw [inter_comm]
    omega
  have he (T : Sample n) : deficit T.val (P \ U) = l - times D T := by
    unfold deficit D times l
    rw [inter_comm]
  constructor
  · obtain ⟨k,a,ha,ha'⟩ := region_law P μ hμ (ho.mono sdiff_subset) hp D
    exact (complement _ _ a ha ha' l (fun T _ => hb T)).congr (fun T _ => (he T).symm)
  · have hh (T : Sample n) : (deficit T.val (P \ U) : ℝ) = (l:ℝ) - ∑ e ∈ D, present e T := by
      rw [he,Nat.cast_sub (hb T),times_sum]
    have hc (e : Edge n) : (onRegion μ P hp).avg (present e) = conditionalEdge μ P e :=
      onRegion_event μ P hp (fun T => e ∈ T)
    rw [funext hh,Law.avg_sub _ (fun _ => (l:ℝ)) (fun T => ∑ e ∈ D, present e T),
      Law.avg_const,Law.avg_sum _ D present]
    simp_rw [hc]
    rfl

theorem repairs_singleton (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (U : Finset (Fin n)) (ho : (P \ U).Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    repairs μ P U * line (repairs μ P U) ≤
      (onRegion μ P hp).avg (fun T => if deficit T.val (P \ U) = 1 then (1:ℝ) else 0) := by
  obtain ⟨hs,hm⟩ := repairs_law P μ hμ U ho hp
  exact (hs.lower hm).1

end Reservations.Exterior.Trees.Conditioned
