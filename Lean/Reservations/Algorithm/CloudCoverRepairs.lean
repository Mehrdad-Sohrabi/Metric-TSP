import CloudCoverPairing
import CloudCoverLeast
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Both orders of each pair are printed. Positions are one-based
to agree with the primary assignment records. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar RecursiveTSP Purchase Bands Grid Cover Twins
open SmallCut Flex MetricTSP Paths.Graphic
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500

abbrev Repair := Pair × ℕ

def repair (n : ℕ) (cs : List ℚ) (D : Sides) (p : Pair) : Repair :=
  let V := (D.getD p.1 ([],[])).2
  let U := (D.getD p.2 ([],[])).2
  ((p.1+1,p.2+1),Cable.tie (Flex.minimum ((n,cs),U,V))+1)

def repairs (n : ℕ) (cs : List ℚ) (D : Sides) :=
  (partners n D).map (repair n cs D)

noncomputable section
open scoped Classical
variable {n m : ℕ} {c x : Vec n} {d : Bands c x} {T T₀ : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {cs : List ℚ} {D : Sides}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {hx : x ∈ subtourLP n}

def mateRow (b : Dir (Fin m) → ℕ) (least : Fin m → Edge n) (i : Dir (Fin m)) : Repair :=
  ((b i+1,b (i.1,!i.2)+1),Scan.number (least i.1)+1)

local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por
local notation "Z" => zeroEdges c T

theorem repair_spec (ht : IsKruskal (-c) T) (hc : edgeVec n cs = c)
    (hm : IsMetric c) (h₀ : IsKruskal (-c) T₀) (L : d.Schedules hx)
    (tie : FirstMinimum d) {a : Dir (Fin (Fintype.card C.Edge + (Z).card)) ≃ Fin D.length}
    (h : Channels (H ht r) D a) (i : Dir (Fin (Fintype.card C.Edge + (Z).card))) :
    repair n cs D (mateId a i) =
      mateRow (fun j => (a j).val) ((C.fullPrescription T).links L hm h₀).least i := by
  refine Prod.ext rfl (congrArg Nat.succ ?_)
  let U := (D.getD (a (i.1,!i.2)).val ([],[])).2
  let V := (D.getD (a i).val ([],[])).2
  have l : members n U = ((H ht r) i.1).side i.2 := by
    simpa only [Bool.not_not] using (h (i.1,!i.2)).2
  have t : members n V = ((H ht r) i.1).side (!i.2) := (h i).2
  suffices (∀ j b (A B : Cell), members n A = ((H ht r) j).side b →
      members n B = ((H ht r) j).side (!b) →
      Cable.tie (Flex.minimum ((n,cs),A,B)) =
        Scan.number (((C.fullPrescription T).links L hm h₀).least j)) from this _ _ U V l t
  intro j b A B hA hB
  cases j using Fin.addCases with
  | left j =>
    apply Eq.trans _ (congrArg Scan.number (full_least_paid (T:=T) C L hm h₀ j).symm)
    apply paid_minimum hc tie
    intro u v
    rw [chainHeads_paid,chainPaid_side] at hA hB
    simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
      ← mem_members (i:=u),← mem_members (i:=v),Adjacency.labels,mem_betweenEdges_pair,hA,hB]
    cases b <;> simp only [sideOf,Bool.not_false,Bool.not_true,paidAdj] <;> tauto
  | right j =>
    apply Eq.trans _ (congrArg Scan.number (full_least_free (T:=T) C L hm h₀ j).symm)
    apply free_minimum (ht.1.1 _ (mem_filter.mp ((Z).equivFin.symm j).property).1)
    intro u v
    rw [chainHeads_free] at hA hB
    obtain ⟨x,y⟩ := freeHeads_spec d hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) ht j
    let e := ((Z).equivFin.symm j).val
    have eq : s(e.out.1,e.out.2) = e := Quot.out_eq _
    simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
      ← mem_members (i:=u),← mem_members (i:=v),hA,hB]
    change _ ↔ s(u,v) = e
    apply Iff.trans _ (show s(u,v) = s(e.out.1,e.out.2) ↔ s(u,v) = e by rw [eq])
    cases b <;> simp only [Bool.not_false,Bool.not_true,x,y,mem_singleton,Sym2.eq_iff,e] <;> tauto

theorem repairs_listed (ht : IsKruskal (-c) T) (hc : edgeVec n cs = c)
    (hm : IsMetric c) (h₀ : IsKruskal (-c) T₀) (L : d.Schedules hx)
    (tie : FirstMinimum d) {a : Dir (Fin (Fintype.card C.Edge + (Z).card)) ≃ Fin D.length}
    (h : Channels (H ht r) D a) :
    Lists (repairs n cs D)
      (mateRow (fun j => (a j).val) ((C.fullPrescription T).links L hm h₀).least) := by
  have pairs := partners_listed h (complete_labels hn C por ht r) (full_exclusive C hm)
  have listed := pairs.map (repair n cs D)
  simp only [repair_spec ht hc hm h₀ L tie h] at listed
  exact listed

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.repairs_listed
