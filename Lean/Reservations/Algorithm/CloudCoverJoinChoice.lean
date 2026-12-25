import CloudCoverJoinSupply
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover active occurrences, including parallel copies with
different signs. Their total coefficient is at least that of any
even subgraph on the same multigraph. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP
open scoped Classical symmDiff
set_option maxHeartbeats 1750000
set_option maxRecDepth 8100
variable {V E : Type} [Fintype E] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : E → ℚ}
  {H : Finset (Sym2 (Fin (n+k)))} {L : Edges}

def picked (B : Layout G n k) (X : List ℕ) := univ.filter fun e => (B.pos e).val ∈ X

theorem arm_seen (h : Represents L H.val) (e : E) (b : Bool) :
    L.any (samePair (leg n b (B.item d e))) = true ↔ B.arm b e ∈ H := by
  obtain ⟨u,v,eq,es⟩ := B.leg_names d b e
  rw [eq,es,List.any_eq_true]
  have hs : (∃ p ∈ L, samePair (u.val,v.val) p = true) ↔
      ∃ p ∈ L, s(p.1,p.2) = s(u.val,v.val) := by
    simp only [samePair_iff,eq_comm (a:=s(u.val,v.val))]
  rw [hs,edge_names h (u.val,v.val)]
  constructor
  · rintro ⟨i,j,hj,he⟩
    obtain rfl := Fin.ext (congrArg Prod.fst he)
    obtain rfl := Fin.ext (congrArg Prod.snd he)
    exact hj
  exact fun hx => ⟨u,v,hx,rfl⟩

theorem revised_iff (h : Represents L H.val) (e : E) :
    revised n L (B.item d e) = true ↔ e ∈ favorable d ∆ B.pull H false := by
  have hp : positive (B.item d e) = true ↔ e ∈ favorable d := by
    simp [positive,item,favorable]
    exact ⟨fun he => of_decide_eq_true he,fun he => decide_eq_true he⟩
  rw [revised,mem_symmDiff,B.pull_mem,← hp,← arm_seen (d:=d) h]
  cases positive (B.item d e) <;> cases L.any (samePair (leg n false (B.item d e))) <;> decide

theorem read_selected {solve : JoinSolver} (h : Lists A (B.item d))
    (out : Represents (solve (request (n,A))) H.val) :
    B.picked (select solve (n,A)) = favorable d ∆ B.pull H false := by
  ext i
  rw [picked,mem_filter,select,List.mem_map]
  simp only [List.mem_filter,h.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨⟨e,rfl⟩,he⟩,eq⟩
    have eEq : e = i := B.pos.injective (Fin.ext eq)
    subst e
    exact (revised_iff out i).mp he
  exact fun hi => ⟨_,⟨⟨i,rfl⟩,(revised_iff out i).mpr hi⟩,rfl⟩

theorem complement_cost (d : E → ℚ) (J : Finset E) :
    (∑ i ∈ favorable d ∆ J, (d i:ℝ)) =
      (∑ i ∈ favorable d, (d i:ℝ)) - ∑ i ∈ J, |(d i:ℝ)| := by
  have h := Parity.corrected_score (Function.Embedding.refl E) (fun i => (d i:ℝ)) J
  simpa only [Parity.corrected,Parity.positives,Finset.map_refl,Function.Embedding.refl_apply,
    Rat.cast_pos,Finset.sum_ite_mem,univ_inter,←sum_filter,favorable] using h

variable [Fintype V]

theorem select_spec {solve : JoinSolver} (hs : Solves solve) (h : Lists A (B.item d)) :
    let X := B.picked (select solve (n,A))
    G.IsEven X ∧ ∀ Y, G.IsEven Y → (∑ i ∈ Y, (d i:ℝ)) ≤ ∑ i ∈ X, (d i:ℝ) := by
  obtain ⟨H,best,out⟩ := solve_spec hs h
  have choice := (prices h).cheapest best
  dsimp only
  rw [read_selected h out]
  have first : G.IsJoin (G.odd (favorable d)) (favorable d) := rfl
  refine ⟨G.isEven_symmDiff_of_isJoin first choice.join,fun Y hy => ?_⟩
  have opt := choice.optimal _ ((G.isJoin_symmDiff_iff first Y).mpr hy)
  have cap := complement_cost d (favorable d ∆ Y)
  rw [symmDiff_symmDiff_cancel_left] at cap
  rw [cap,complement_cost]
  exact sub_le_sub_left opt _

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.select_spec
