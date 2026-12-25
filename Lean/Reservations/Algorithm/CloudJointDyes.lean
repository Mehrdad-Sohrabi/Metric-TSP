import CloudJointColorsPair
import CloudJointTintSelect
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin

/-! # Two actual index lists and the half-payment bound -/
namespace Reservations.Paper.Cable.Coloring
open Finset Manuscript.Sparse
set_option maxHeartbeats 1140000
set_option maxRecDepth 8000

def sites (b : Bool) (ls : List Entry) : List ℕ := chosen b (labels ls)
def batch (m : ℕ) (b : Bool) (ls : List Entry) : Finset (Fin m) :=
  univ.filter fun i => i.val ∈ sites b ls

variable {m : ℕ} {a : Fin m → Entry} {l : List (Fin m)}

theorem batch_spec (rank : ∀ i ∈ l, (a i).1 = i.val) (b : Bool) :
    batch m b (l.map a) =
      picks (label (l.map a) ∘ a) l.length l (0,0) (0,1) b := by
  let r := label (l.map a) ∘ a
  have eq : labels (l.map a) = l.map r := List.map_map (g:=label (l.map a)) (f:=a)
  have ix (i) (hi : i ∈ l) : (r i).1 = i.val := rank i hi
  ext i
  rw [batch,Finset.mem_filter,and_iff_right (mem_univ i)]
  simp only [mem_filter,sites,chosen,eq,List.mem_map,List.mem_filter,
    beq_iff_eq,color_eq,List.length_map,picks,List.mem_toFinset]
  constructor
  · rintro ⟨t,⟨⟨j,hj,rfl⟩,ht⟩,e⟩
    have same : j = i := Fin.ext ((ix j hj).symm.trans e)
    exact same ▸ ⟨hj,ht⟩
  rintro ⟨hi,h⟩
  exact ⟨r i,⟨⟨i,hi,rfl⟩,h⟩,ix i hi⟩

theorem batch_sub (rank : ∀ i ∈ l, (a i).1 = i.val) (b : Bool) :
    batch m b (l.map a) ⊆ l.toFinset := by
  rw [batch_spec rank]
  exact filter_subset _ _

theorem batch_cuts (rank : ∀ i ∈ l, (a i).1 = i.val) (desc : l.Pairwise (· > ·))
    (M : MarkedCuts l.toFinset (fun i => (a i).2.2.2.toFinset)
      (fun i => (a i).2.1) (fun i => (a i).2.2.1)) (b : Bool) :
    FreeCuts (batch m b (l.map a)) (fun i => (a i).2.2.2.toFinset)
      (fun i => (a i).2.1) (fun i => (a i).2.2.1) := by
  have ord (i) (hi : i ∈ l) (j) (hj : j ∈ l) : (a i).1 < (a j).1 ↔ i < j := by
    rw [rank i hi,rank j hj]
    exact Iff.rfl
  have cuts := eval_free l.length le_rfl (marked ord M) desc
    (show ((0,0) : Key) ≠ (0,1) by decide)
  rw [batch_spec rank]
  cases b
  · exact cuts.second
  exact cuts.first

theorem batch_half (rank : ∀ i ∈ l, (a i).1 = i.val) (w : Fin m → ℝ) :
    ∃ b, (∑ i ∈ l.toFinset, w i) ≤ 2 * ∑ i ∈ batch m b (l.map a), w i := by
  have rest : l.toFinset \ batch m true (l.map a) = batch m false (l.map a) := by
    rw [batch_spec rank,batch_spec rank]
    ext i
    simp only [picks,mem_sdiff,mem_filter]
    by_cases hi : i ∈ l.toFinset <;> simp [hi]
  have sum := sum_sdiff (batch_sub rank true) (f:=w)
  rw [rest] at sum
  rcases le_total (∑ i ∈ batch m false (l.map a), w i)
    (∑ i ∈ batch m true (l.map a), w i) with h|h
  · exact ⟨true,by linarith⟩
  exact ⟨false,by linarith⟩
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.batch_cuts
#print axioms Reservations.Paper.Cable.Coloring.batch_half
