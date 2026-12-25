import Reservations.MultiMean

/-!
# Counting dropped singleton proposals

A singleton proposal rejected by the 21-exit cutoff contributes at least
21 ordered pairs of distinct exit occurrences. Counting these pairs keeps
the loss proportional to the exit mass of the proposing child.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ} {c x : Vec (n+1)}

theorem scale_split (hx : x ∈ subtourLP (n+1)) (q : Law (Sample n))
    (f : Sample n → RootLabel n → RootLabel n → ℝ) (a : ℝ) :
    splitMean hx q (fun T i j => a*f T i j) = a*splitMean hx q f := by
  unfold splitMean Law.avg
  simp only [mul_sum]
  refine sum_congr rfl fun T _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem cutoff (a b : ℕ) (hab : a ≤ b) (P : Prop) [Decidable P] :
    21*((if P ∧ a = 1 then (1:ℝ) else 0) -
        (if P ∧ a = 1 ∧ b ≤ 21 then (1:ℝ) else 0)) ≤ (a:ℝ)*((b:ℝ)-1) := by
  by_cases ha : a = 0
  · simp [ha]
  have hp : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (sub_nonneg.mpr hp)
  by_cases h : P ∧ a = 1
  · rcases h with ⟨h,rfl⟩
    by_cases hb : b ≤ 21
    · simpa [h,hb] using nn
    have h' : (22:ℝ) ≤ b := by exact_mod_cast (by omega : 22 ≤ b)
    simp [h,hb]
    linarith
  · have h' : ¬(P ∧ a = 1 ∧ b ≤ 21) := fun k => h ⟨k.1,k.2.1⟩
    simpa only [h,h',ite_false,sub_self,mul_zero] using nn

theorem cut_lp (x : Vec (n+1)) (P : Shore n) :
    lpCost (indicator (cutEdges (P.image Fin.castSucc))) x = 2 + excess x P := by
  let S := P.image Fin.castSucc
  have sub : cutEdges S ⊆ edgeFinset (n+1) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,fun h => mem_compl.mp hv ((Sym2.mk_isDiag_iff.mp h) ▸ hu)⟩
  have eq : (edgeFinset (n+1)).filter (fun e => e ∈ cutEdges S) = cutEdges S := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  unfold lpCost
  simp only [indicator,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,eq]
  unfold excess cutSum S
  ring

namespace Candidate
variable (d : Candidate c x)

theorem labels_sub : d.labels ⊆ cutEdges (d.P.image Fin.castSucc) := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,u,image_subset_image d.sub hu,v,hv,rfl⟩

theorem count_le_all (T : Sample n) (i j : RootLabel n) :
    d.exits T i j ≤ Exchange.count (sampled T i j) (cutEdges (d.P.image Fin.castSucc)) := by
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro e h; exact d.labels_sub h

def original (T : Sample n) (i j : RootLabel n) : ℝ :=
  if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 then 1 else 0

theorem original_prob (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) :
    splitMean hx (asLaw μ) d.original = d.probability hx μ := by
  rw [split_reverse]
  refine congrArg (rootLaw hx).avg (funext fun i => congrArg (rootLaw hx).avg (funext fun j => ?_))
  rw [← asLaw_event μ (fun T => d.sole i j T ∧ InducesTreeOn d.P T)]
  refine congrArg (asLaw μ).avg (funext fun T => ?_)
  simp [original,d.sole_iff,and_comm]

end Candidate
end Reservations.Exterior.Trees
