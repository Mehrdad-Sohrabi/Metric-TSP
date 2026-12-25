import CloudCoverZero
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Identifying the free part of the threshold virtual graph. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical MetricTSP TSPGap Flex SmallCut Laminar Grid RecursiveTSP Bands
set_option maxHeartbeats 1800000
set_option maxRecDepth 8400
variable {n : ℕ} {c : Prices n} {x : Vec n} {es : Edges} {T : Finset (Label n)}
  {d : Bands (realCost c) x} (hn : 0 < n)
  {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d)
  (por : Fin (Fintype.card C.Edge + (zeroEdges (realCost c) T).card) → Label n → ℝ)
  (ht : IsKruskal (-(realCost c)) T) (root : Fin n)

local notation "H" => chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por ht root
local notation "Z" => zeroEdges (realCost c) T

private theorem free_pair (k : Fin (Z).card) :
    ((H (Fin.natAdd _ k)).head false).val = {(((Z).equivFin.symm k).val.out.1)} ∧
    ((H (Fin.natAdd _ k)).head true).val = {(((Z).equivFin.symm k).val.out.2)} := by
  rw [chainHeads_free]
  have sub (h : Heads (Ret d hn keep htop hsingle)) (b : Bool) (i : Fin n)
      (hs : h.side b = {i}) : (h.head b).val = {i} := by
    have h₁ := h.inside b
    rw [hs] at h₁
    obtain ⟨j,hj⟩ := (Ret d hn keep htop hsingle).ne _ (h.head b).property
    have eq : j = i := mem_singleton.mp (h₁ hj)
    exact Subset.antisymm h₁ (singleton_subset_iff.mpr (eq ▸ hj))
  exact ⟨sub _ _ _ (freeHeads_spec d hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) ht k).1,sub _ _ _ (freeHeads_spec d hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) ht k).2⟩

theorem free_edges_listed (h : Represents es T.val) :
    ListsFree H (freeEdges (input c) es) := by
  intro U V
  rw [freeEdges_spec h]
  constructor
  · rintro ⟨i,j,hm,rfl,rfl⟩
    let k := (Z).equivFin ⟨s(i,j),hm⟩
    have out : s(((Z).equivFin.symm k).val.out.1,((Z).equivFin.symm k).val.out.2) = s(i,j) := by
      exact (Quot.out_eq ((Z).equivFin.symm k).val).trans (by simp [k])
    obtain ⟨a,b⟩ := free_pair hn (htop:=htop) (hsingle:=hsingle) C por ht root k
    rcases Sym2.eq_iff.mp out with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · exact ⟨k,false,by rw [a,e₁],by change ((H _).head true).val = _;rw [b,e₂]⟩
    · exact ⟨k,true,by rw [b,e₂],by change ((H _).head false).val = _;rw [a,e₁]⟩
  · rintro ⟨k,t,rfl,rfl⟩
    have hm : s(((Z).equivFin.symm k).val.out.1,((Z).equivFin.symm k).val.out.2) ∈ Z := by
      rw [show s(((Z).equivFin.symm k).val.out.1,((Z).equivFin.symm k).val.out.2) =
        ((Z).equivFin.symm k).val from Quot.out_eq _]
      exact ((Z).equivFin.symm k).property
    obtain ⟨a,b⟩ := free_pair hn (htop:=htop) (hsingle:=hsingle) C por ht root k
    cases t
    · exact ⟨_,_,hm,a.symm,b.symm⟩
    exact ⟨_,_,(by rw [Sym2.eq_swap];exact hm),b.symm,a.symm⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.free_edges_listed
