import CloudCoverChannels
import CloudCoverBasicLabels
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compiling directions, primary labels and extras into the
unnumbered bid format. The result applies unchanged when auxiliary
columns are appended to the ordinary offer. -/
namespace Reservations.Paper.DirectedLP
open Finset Classical TSPGap Cover Paths.Graphic Flex SmallCut Laminar

def primaryBid (p : MatrixInput) (K : Flex.Cells) (D : Sides) (v : PrimarySlot) : Bid :=
  let owner := ownerIndex p.1 K (D.getD v.1 ([],[])).1
  ordinaryBid (v.1+1,(1,owner),v.2) (matrixAt p v.2) (Cable.tie v.2+1)

def primaries (p : MatrixInput) (K : Flex.Cells) (D : Sides) :=
  (slots p.1 D).map (primaryBid p K D)

def ordinary (p : MatrixInput) (r : ℕ) (K : Flex.Cells) (D : Sides) :=
  primaries p K D ++ extras p r

noncomputable section
open Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
variable {n m : ℕ} {L : Family n} {K : Flex.Cells} {D : Sides}
  {heads : Fin m → Heads L}
  {labels : Fin m → Finset (Label n)}
  {a : Dir (Fin m) ≃ Fin D.length} {c : Prices n} {r : Fin n}
  {C : Type} [Fintype C] {F : Offer n (Fin m) L.Node C}

theorem primary_valid (c : Prices n) (h : ListsFamily L K) (hd : Channels heads D a)
    (j : C) (v : Primaries heads labels)
    (hb : F.buy j = .primary v.val.1 s(v.val.2.1,v.val.2.2))
    (he : F.edge j = Cover.CycleTree.Physical.liftPair v.val.2)
    (hp : F.parent v.val.1 = (heads v.val.1.1).owner) :
    ValidBid F (realCost c) Scan.number (nodeNumbers h).id (fun i => (a i).val)
      j (primaryBid (input c) K D (entry a v)) := by
  have ho := ownerIndex_eq h (heads v.val.1.1) v.val.1.2 (hd v.val.1).1
  constructor
  · simp only [primaryBid,entry,ordinaryBid,header,scope,hb,Wall.Scope.direction,code,
      tag,hp,he,plainPair]
    change ((a v.val.1).val+1,(1,ownerIndex n K (D.getD (a v.val.1).val ([],[])).1),
      v.val.2.1.val,v.val.2.2.val) = _
    rw [ho]
    rfl
  · change ((factor * matrixAt (input c) (v.val.2.1.val,v.val.2.2.val) : ℚ) : ℝ) = _
    rw [matrixAt_spec,Rat.cast_mul,factor_eq,costs,hb,Buy.value]
    rfl
  · intro b
    rw [hb]
    cases b
    · change (0,Cable.tie (v.val.2.1.val,v.val.2.2.val)+1) = _
      rw [Cable.tie_eq]
      rfl
    rfl
  · intro b k
    cases b <;> simp [arm,primaryBid,ordinaryBid,blank,triggered,hit,hb]

def printed (c : Prices n) (r : Fin n) (K : Flex.Cells) (D : Sides)
    (a : Dir (Fin m) ≃ Fin D.length) (j : Columns heads labels) :=
  Sum.elim (fun v => primaryBid (input c) K D (entry a v))
    (fun e => extraBid (input c) r.val (plainPair e)) j

theorem ordinary_listed (c : Prices n) (r : Fin n) (K : Flex.Cells) (hd : Channels heads D a)
    (hc : CompleteLabels heads labels) :
    Lists (ordinary (input c) r.val K D)
      (printed (heads:=heads) (labels:=labels) c r K D a) := by
  apply sum_lists
  · exact (slots_listed hd hc).map (primaryBid (input c) K D)
  exact (lists_indices (n+1)).map (extraBid (input c) r.val)

theorem printed_valid (c : Prices n) (r : Fin n) (h : ListsFamily L K)
    (hd : Channels heads D a) (embed : Columns heads labels → C)
    (hb : ∀ j, F.buy (embed j) = (offer r heads labels).buy j)
    (he : ∀ j, F.edge (embed j) = (offer r heads labels).edge j)
    (hp : F.owner = fun i => (heads i).owner) (j : Columns heads labels) :
    ValidBid F (realCost c) Scan.number (nodeNumbers h).id (fun i => (a i).val)
      (embed j) (printed c r K D a j) := by
  cases j with
  | inl v =>
    exact primary_valid c h hd _ v (hb _) (he _) (by rw [parent,hp])
  | inr e => exact extra_valid _ _ c r _ e (hb _) (he _)

theorem ordinary_valid (c : Prices n) (r : Fin n) (h : ListsFamily L K)
    (hd : Channels heads D a) (hc : CompleteLabels heads labels) :
    ValidSheet (offer r heads labels) (realCost c) Scan.number (nodeNumbers h).id
      (fun i => (a i).val) (ordinary (input c) r.val K D) :=
  ⟨_,ordinary_listed c r K hd hc,printed_valid c r h hd id (fun _ => rfl) (fun _ => rfl) rfl⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.ordinary_valid
