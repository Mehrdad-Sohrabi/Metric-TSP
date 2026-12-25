import CloudCoverHalves

/-! Degrees at the old vertices are unchanged. Each midpoint
has even degree exactly when both arms agree. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 7700

variable {V E : Type} {G : MGraph V E} {n k : ℕ} (A : Layout G n k)

theorem degree_sum (H : Finset (Sym2 (Fin (n+k)))) (v : Fin (n+k)) :
    degreeIn H v = ∑ e ∈ H, if v ∈ e then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  rfl

theorem node_mem (v : V) (b : Bool) (e : E) :
    A.node v ∈ A.arm b e ↔ v = A.tip e b := by
  simp [arm, Sym2.mem_iff,A.node_inj.eq_iff,A.separate]

theorem midpoint_mem (i : E) (b : Bool) (e : E) :
    A.mid i ∈ A.arm b e ↔ i = e := by
  simp [arm, Sym2.mem_iff,A.mid_inj.eq_iff,Ne.symm (A.separate (A.tip e b) i)]

theorem node_degree (S : Finset E) (v : V) :
    degreeIn (A.lift S) (A.node v) = G.deg S v := by
  have hG : G.deg S v = ∑ e ∈ S, if v ∈ G.ends e then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  rw [degree_sum,lift,A.sum_halves,←Finset.sum_add_distrib,hG]
  refine sum_congr rfl fun e _ => ?_
  simp only [A.node_mem,tip,Bool.false_eq_true,↓reduceIte,A.ends,Sym2.mem_iff]
  by_cases hv : v = A.src e
  · subst v
    simp [A.split e]
  simp [hv]

theorem midpoint_degree (S T : Finset E) (e : E) :
    degreeIn (A.halves S T) (A.mid e) =
      (if e ∈ S then 1 else 0) + (if e ∈ T then 1 else 0) := by
  rw [degree_sum,A.sum_halves]
  simp only [A.midpoint_mem]
  rw [Finset.sum_ite_eq,Finset.sum_ite_eq]

theorem mid_even (S : Finset E) (e : E) : A.mid e ∉ oddVerts (A.lift S) := by
  rw [oddVerts,mem_filter,lift,A.midpoint_degree]
  exact fun h => Nat.not_even_iff_odd.mpr h.2 (Even.add_self _)

theorem lifted_iff [Fintype V] [Fintype E] (S T : Finset E) :
    IsJoin (oddVerts (A.lift S)) (A.lift T) ↔ G.IsJoin (G.odd S) T := by
  constructor
  · intro hj
    apply G.isJoin_iff.mpr
    intro v
    have hh : A.node v ∈ oddVerts (A.lift S) ↔ A.node v ∈ oddVerts (A.lift T) := by
      rw [show oddVerts (A.lift T) = oddVerts (A.lift S) from hj]
    simpa only [oddVerts,mem_filter,mem_univ,true_and,A.node_degree,G.mem_odd] using hh
  intro hj
  unfold IsJoin
  ext a
  induction a using Fin.addCases with
  | left u =>
    obtain ⟨v,rfl⟩ := A.box.surjective u
    change A.node v ∈ oddVerts (A.lift T) ↔ A.node v ∈ oddVerts (A.lift S)
    simp only [oddVerts,mem_filter,mem_univ,true_and,A.node_degree]
    exact ((G.isJoin_iff.mp hj) v).symm.trans G.mem_odd
  | right i =>
    obtain ⟨e,rfl⟩ := A.pos.surjective i
    exact iff_of_false (A.mid_even T e) (A.mid_even S e)

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.lifted_iff
