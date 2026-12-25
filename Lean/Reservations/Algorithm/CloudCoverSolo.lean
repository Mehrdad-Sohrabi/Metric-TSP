import CloudCoverMain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Non-designated slots. The LP column, multiplicity index and
side of the packet together identify each physical occurrence.
Keeping those fields preserves parallel copies of the same edge. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Laminar Multi Wall Purchase Purchase.Offer Purchase.Offer.Diagram Paths.Graphic
set_option maxHeartbeats 2050000
set_option maxRecDepth 9900

abbrev Token := Receipt × Bool

def tokenLabel (p : Token) := if p.2 then p.1.2.2 else p.1.2.1
def chosenSlot (D : List Pair) (p : Token) :=
  !p.2 && (p.1.1.2 == 0) && D.any (fun x => x.2 == p.1.1.1)
def isSolo (D : List Pair) (p : Token) := !(tokenLabel p == 0) && !(chosenSlot D p)

def solo (q : Display) := (q.2.product [false,true]).filter (isSolo q.1)

noncomputable section
open scoped Classical
variable {n m : ℕ} {I C P : Type} [Fintype I] [Fintype C] [DecidableEq I]
    {F : Offer n I P C} {Z : C → ℝ} {c : Edge n → ℝ}
    {take : Dir I ↪ Units Z} {M : Packets c Z take (costs F c)}
    {xs : List ℚ} {a : C ≃ Fin xs.length}
    {d : Dir I → ℕ} {o : Display}

theorem records_nodup (a : C ≃ Fin xs.length) (M : Packets c Z take (costs F c)) :
    (records F a Scan.number Z M.main).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact List.nodup_range.map (fun _ _ e => congrArg (fun p : Receipt => p.1.2) e)
  apply (Finset.nodup_toList univ).imp
  intro i j ne z hi hj
  obtain ⟨u,_,hu⟩ := List.mem_map.mp hi
  obtain ⟨v,_,hv⟩ := List.mem_map.mp hj
  exact ne (a.injective (Fin.ext (congrArg (fun p : Receipt => p.1.1) (hu.trans hv.symm))))

def slotToken (a : C ≃ Fin xs.length) (M : Packets c Z take (costs F c))
    (k : Units Z × Bool) : Token := (issuedRow a Scan.number M k.1,k.2)

theorem slotToken_inj : Function.Injective (slotToken a M) :=
  fun _ _ h => Prod.ext (units_ext (a.injective (Fin.ext (congrArg (fun q : Token => q.1.1.1) h)))
    (congrArg (fun q : Token => q.1.1.2) h)) (congrArg (fun q : Token => q.2) h)

theorem tokenLabel_eq (k : Units Z × Bool) :
    tokenLabel (slotToken a M k) = code Scan.number (M.emit k) := by
  rcases k with ⟨i,_|_⟩ <;> rfl

variable (first : ∀ t, (take t).2.val = 0)
    (mark : o.1.Perm ((univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val))))
    (permutation : o.2.Perm (records F a Scan.number Z M.main))
    (hit : ∀ b, b ∈ o.2 ↔ ∃ k : Units Z, issuedRow a Scan.number M k = b)

include first mark in
theorem chosenSlot_eq (k : Units Z × Bool) :
    chosenSlot o.1 (slotToken a M k) = true ↔ ∃ t, Packets.keep take t = k := by
  simp only [chosenSlot,slotToken,issuedRow,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    List.any_eq_true,mark.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨⟨side,num⟩,p,⟨t,rfl⟩,eq⟩
    have e : (take t).1 = k.1.1 := a.injective (Fin.ext eq)
    refine ⟨t,Prod.ext ?_ side.symm⟩
    have f := first t
    rcases k with ⟨⟨i,r⟩,b⟩
    dsimp only at e num ⊢
    subst i
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (f.trans num.symm)))
  · rintro ⟨t,rfl⟩
    exact ⟨⟨rfl,first t⟩,_,⟨t,rfl⟩,rfl⟩

include first mark in
theorem isSolo_eq (k : Units Z × Bool) :
    isSolo o.1 (slotToken a M k) = true ↔ k ∈ M.rest := by
  simp only [isSolo,tokenLabel_eq,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,beq_iff_eq,
    chosenSlot_eq first mark,Packets.rest,mem_filter,mem_sdiff,mem_univ,true_and,
    Finset.mem_image]
  cases h : M.emit k <;> simp [code,and_comm]

include first mark permutation hit in
theorem solo_listed : Lists (solo o) (fun k : ↥M.rest => slotToken a M k.val) := by
  have nd := permutation.nodup_iff.mpr (records_nodup a M)
  apply lists_of_nodup ((nd.product (show [false,true].Nodup by decide)).filter _)
    (fun i j h => Subtype.ext (slotToken_inj h))
  intro v
  rw [List.mem_filter,show v ∈ o.2 ×ˢ [false,true] ↔
      v.1 ∈ o.2 ∧ v.2 ∈ [false,true] from show (v.1,v.2) ∈ o.2 ×ˢ [false,true] ↔ _ from
      List.mem_product]
  constructor
  · rintro ⟨⟨h,_⟩,valid⟩
    obtain ⟨k,hk⟩ := (hit v.1).mp h
    have eq : slotToken a M (k,v.2) = v := Prod.ext hk rfl
    exact ⟨⟨_,(isSolo_eq first mark _).mp (eq.symm ▸ valid)⟩,eq⟩
  · rintro ⟨⟨⟨k,b⟩,hv⟩,rfl⟩
    exact ⟨⟨(hit _).mpr ⟨k,rfl⟩,by cases b <;> simp [slotToken]⟩,(isSolo_eq first mark _).mpr hv⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.solo_listed
