import CloudCoverPlaced
import CloudCoverBasicLabels
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! An auxiliary proposal consists of its owner, two representative
cities, a common split side and the four certified arm labels. Prices
are recomputed as the maxima for the two incident directions. -/
namespace Reservations.Paper.DirectedLP
open SmallCut Flex

abbrev Voucher := ℕ × Pair × Pair
abbrev Proposal := (ℕ × Pair) × Cell × Voucher × Voucher

def armPrice (p : MatrixInput) (v : Voucher) : ℚ :=
  let x := matrixAt p v.2.1
  let y := matrixAt p v.2.2
  if decide (x ≤ y) then y else x

def armOffer (S : Cell) (v : Voucher) : Arm :=
  ((Cable.tie v.2.1+1,Cable.tie v.2.2+1),v.1+1,S)

def splitBid (p : MatrixInput) (w : Proposal) : Bid :=
  ((0,(2,w.1.1),w.1.2),factor * (armPrice p w.2.2.2 + armPrice p w.2.2.1),
    armOffer w.2.1 w.2.2.1,armOffer w.2.1 w.2.2.2)

noncomputable section
open Finset Classical TSPGap Cover Multi Wall Paths.Graphic Purchase Purchase.Offer
  Purchase.Offer.Diagram
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
variable {n : ℕ} {I P C A : Type} [PartialOrder P] [DecidableEq P] [Fintype P]
  {V : P → Type} {H : Hierarchy.Cells (Cities n) V} {F : Offer n I P C}
  {D : Diagram F H} (x : Placed D) {S : Cell} (d : Dir I → ℕ) (u : P → ℕ)

def Placed.voucher (b : Bool) : Voucher :=
  (d (x.wall.dir b),plainPair (x.wall.arm b false),plainPair (x.wall.arm b true))

def Placed.proposal (S : Cell) : Proposal :=
  ((u x.wall.q,(x.addr false).val,(x.addr true).val),S,x.voucher d false,x.voucher d true)

def Placed.represents (S : Cell) : Prop :=
  ∀ i : Fin n, i.val ∈ S ↔ i.castSucc ∈ x.wall.side true

theorem Placed.arm_price (c : Prices n) (b : Bool) :
    (armPrice (input c) (x.voucher d b) : ℝ) =
      (x.wall.split (realCost c)).upper b := by
  simp only [armPrice,voucher,plainPair,matrixAt_spec,Special.split,realCost,decide_eq_true_eq]
  split
  · rename_i h
    exact (max_eq_right (by exact_mod_cast h)).symm
  · rename_i h
    exact (max_eq_left (by exact_mod_cast (le_of_not_ge h))).symm

theorem Placed.arm_label (c : Prices n) (b : Bool) :
    (armOffer S (x.voucher d b)).1 =
      face Scan.number b (.auxiliary (x.wall.split (realCost c))) := by
  simp only [armOffer,voucher,plainPair,Cable.tie_eq,face,Special.split]

theorem Placed.trigger (c : Prices n) (h : x.represents S) (hd : Function.Injective d)
    (b : Bool) (G : Offer n I P A) (k : A) :
    triggered (armOffer S (x.voucher d b)) (header G u d k) = true ↔
      splitMatches G (x.wall.split (realCost c)) b k := by
  cases hk : G.buy k with
  | primary t e =>
    obtain ⟨he,hl⟩ := G.primary _ _ _ hk
    have hs : ((G.old k).1.val ∈ S ∨ (G.old k).2.val ∈ S) ↔
        x.wall.sideOf e = true := by
      rw [hl,h,h,Special.sideOf,decide_eq_true_eq]
      constructor
      · rintro (hh|hh)
        · exact ⟨_,Sym2.mem_mk_left _ _,hh⟩
        exact ⟨_,Sym2.mem_mk_right _ _,hh⟩
      · rintro ⟨y,hy,mem⟩
        rcases Sym2.mem_iff.mp hy with rfl|rfl
        · exact .inl mem
        exact .inr mem
    simp [triggered,armOffer,voucher,header,scope,hk,Scope.direction,code,
      hd.eq_iff,he,Cover.CycleTree.Physical.liftPair,splitMatches,Special.split,hs]
  | extra e =>
    simp [triggered,armOffer,voucher,header,scope,hk,Scope.direction,code,splitMatches]
  | auxiliary A =>
    simp [triggered,armOffer,voucher,header,scope,hk,Scope.direction,code,splitMatches]

theorem Placed.bid_valid (c : Prices n) (h : x.represents S) (hd : Function.Injective d)
    (G : Offer n I P A) (j : A)
    (hb : G.buy j = .auxiliary (x.wall.split (realCost c)))
    (he : G.edge j = (x.addr false,x.addr true)) (ho : G.room j = x.wall.q) :
    ValidBid G (realCost c) Scan.number u d j (splitBid (input c) (x.proposal d u S)) := by
  constructor
  · simp [splitBid,proposal,header,scope,hb,Scope.direction,tag,code,he,ho]
  · simp only [splitBid,proposal,Rat.cast_mul,Rat.cast_add,factor_eq,x.arm_price,Diagram.costs,hb,Buy.value]
  · intro b
    rw [hb]
    cases b
    · exact x.arm_label d c false
    exact x.arm_label d c true
  · intro b k
    rw [hit,hb]
    cases b
    · exact x.trigger d u c h hd false G k
    exact x.trigger d u c h hd true G k

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Placed.bid_valid
