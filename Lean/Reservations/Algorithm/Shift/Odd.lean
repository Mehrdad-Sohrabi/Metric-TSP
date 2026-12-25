import Shift.Reserve

/-! # Identifying reservation decisions by parity off the mate label -/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {T : Prim.Links n}
  {Q : P.Realized T} {i : Fin P.m} {r : LabelsRow}

structure OddChoice (Q : P.Realized T) where
  K : Fin P.m → Sym2 (Fin n)
  R : Fin P.m → Sym2 (Fin n)
  swapped : Q.plan.swapped K R
  odd : ∀ i, Odd (crossings (Q.plan.U i) (Q.plan.G + copies univ K))

namespace OddChoice
variable (o : OddChoice Q)

noncomputable def kept := Q.plan.G + copies univ o.K
noncomputable def held := copies univ o.R

lemma split_tree : o.kept + o.held = T.val := by
  unfold held kept
  rw [add_assoc,copies_swap _ _ _ _ o.swapped,← add_assoc]
  exact Q.full

lemma distinct : o.kept.Nodup ∧ Disjoint o.kept o.held := by
  have h : (o.kept + o.held).Nodup := o.split_tree.symm ▸ T.nodup
  exact ⟨(Multiset.nodup_add.mp h).1,(Multiset.nodup_add.mp h).2.2⟩

lemma R_mem (i : Fin P.m) : o.R i ∈ o.held := mem_copies.mpr ⟨i,mem_univ _,rfl⟩

lemma K_mem (i : Fin P.m) : o.K i ∈ o.kept :=
  Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩))

def mask (Q : P.Realized T) (i : Fin P.m) (e : Sym2 (Fin n)) : Prop :=
  e ∈ cutEdges (Q.plan.U i) ∧ e ≠ Q.plan.a i

instance (Q : P.Realized T) (i : Fin P.m) : DecidablePred (mask Q i) :=
  fun _ => instDecidableAnd

lemma omit_held : T.val.filter (fun e => e ∉ o.held) = o.kept := by
  rw [← o.split_tree,Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun _ he => Multiset.disjoint_left.mp o.distinct.2 he),
    Multiset.filter_eq_nil.mpr (fun _ he h => h he),add_zero]

lemma mask_filter (i : Fin P.m) :
    T.val.filter (fun e => mask Q i e ∧ e ∉ o.held) = o.kept.filter (mask Q i) := by
  rw [← Multiset.filter_filter,o.omit_held]

lemma forecast_exact {fs : Edges} (hr : Actual Q r i)
    (he : (fs.filter (outside r)).length = (o.kept.filter (mask Q i)).card) :
    Names (forecast fs r) (o.R i) := by
  have ho := Nat.odd_iff.mp (o.odd i)
  change (o.kept.filter (fun e => e ∈ cutEdges (Q.plan.U i))).card % 2 = 1 at ho
  rw [forecast,he]
  rcases o.swapped i with ⟨hk,hr'⟩ | ⟨hk,hr'⟩
  · have hm : Q.plan.a i ∈ o.kept := hk ▸ o.K_mem i
    obtain ⟨M,hM⟩ := Multiset.exists_cons_of_mem hm
    have hn := o.distinct.1
    rw [hM,Multiset.nodup_cons] at hn
    have heq : M.filter (mask Q i) = M.filter (fun e => e ∈ cutEdges (Q.plan.U i)) :=
      Multiset.filter_congr fun _ h => and_iff_left
        (fun he => hn.1 (he ▸ h))
    rw [hM,Multiset.filter_cons_of_pos _ (Q.plan.across i),Multiset.card_cons] at ho
    have hnot (k : ℕ) (h : (k+1)%2 = 1) : k%2 ≠ 1 := by omega
    rw [hM,Multiset.filter_cons_of_neg _ (show ¬mask Q i (Q.plan.a i) from fun h => h.2 rfl),
      heq,ite_eq_right (hnot _ ho),hr']
    exact hr.2.2.1
  · have hm : Q.plan.a i ∉ o.kept :=
      Multiset.disjoint_right.mp o.distinct.2 (hr' ▸ o.R_mem i)
    have heq : o.kept.filter (mask Q i) = o.kept.filter (fun e => e ∈ cutEdges (Q.plan.U i)) :=
      Multiset.filter_congr fun _ h => and_iff_left (fun he => hm (he ▸ h))
    rw [heq,ite_eq_left ho,hr']
    exact hr.2.1

end OddChoice
end Reservations.ShiftMachine
