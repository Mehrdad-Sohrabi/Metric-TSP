import Reservations.SpecialSplit

/-! Auxiliary endpoints can be chosen anywhere inside the designated
opposite child. Give the program an explicit point there, since the
unpriced mathematical diagram uses an arbitrary witness. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical TSPGap Cover Multi Hierarchy Wall Purchase Purchase.Offer
set_option maxHeartbeats 1850000
set_option maxRecDepth 8100
variable {n : ℕ} {I P C A : Type} [PartialOrder P] [DecidableEq P] [Fintype P]
  {V : P → Type} {H : Cells (Cities n) V} {F : Offer n I P C}
  {D : Diagram F H}

structure Placed (D : Diagram F H) where
  wall : Special D
  addr : Bool → Cities n
  valid : ∀ b, addr b ∈ H.node (H.child wall.q (wall.endpt b))

namespace Placed
variable (x : Placed D)

def col (c : Edge n → ℝ) : AuxCol n I P where
  split := x.wall.split c
  edge := (x.addr false,x.addr true)
  room := x.wall.q
  arm := x.wall.arm
  tail := fun h => (D.exterior _).mpr h ((H.order _ _).mpr (D.below _)
    ((H.order _ _).mpr (H.near x.wall.q (x.wall.endpt true)).le (x.valid true)))
  label _ _ := rfl

theorem arcs (Y : A → Placed D) (c : Edge n → ℝ) :
    (F.withAux (fun a => (Y a).col c)).arcs H =
      (F.withAux (fun a => (Y a).wall.col c)).arcs H := by
  funext q j
  cases j with
  | inl i => rfl
  | inr a =>
    simp only [Offer.arcs,Cells.arcs]
    split
    · rename_i hq
      have h : q = (Y a).wall.q := hq
      subst q
      split
      swap
      · rename_i hn
        exact absurd (show (Y a).wall.q = (Y a).wall.q from rfl) hn
      change H.project (Y a).wall.q ((Y a).addr false,(Y a).addr true) =
        H.project (Y a).wall.q ((Y a).wall.pt false,(Y a).wall.pt true)
      simp only [Cells.project,(H.found _ _ _).mpr ((Y a).valid false),
        (H.found _ _ _).mpr ((Y a).valid true),(H.found _ _ _).mpr ((Y a).wall.pt_mem false),
        (H.found _ _ _).mpr ((Y a).wall.pt_mem true)]
    · rename_i hn
      split
      · rename_i hp
        exact absurd (show q = (Y a).wall.q from hp) hn
      rfl

theorem costs (Y : A → Placed D) (c : Edge n → ℝ) :
    Diagram.costs (F.withAux (fun a => (Y a).col c)) c =
      Diagram.costs (F.withAux (fun a => (Y a).wall.col c)) c := by
  funext j
  cases j <;> rfl

theorem target (Y : A → Placed D) (c : Edge n → ℝ) :
    (F.withAux (fun a => (Y a).col c)).target =
      (F.withAux (fun a => (Y a).wall.col c)).target := by
  funext j
  cases j <;> rfl

def splitData (sps : A → Placed D) (c : Edge n → ℝ) (a : A) :
    SplitData (D.withAux F (fun a => (sps a).col c)) (.inr a) ((sps a).col c).split where
  w := (sps a).wall.w
  endpt := (sps a).wall.endpt
  head := (H.found _ _ _).mpr ((sps a).valid false)
  tail := (H.found _ _ _).mpr ((sps a).valid true)
  side := (sps a).wall.side
  inside b x hx := (H.found _ _ _).mpr ((sps a).wall.inside b x hx)
  tree b := joined_withAux F _ ((sps a).wall.tree b)
  separate := (sps a).wall.separate
  adj := (sps a).wall.adj
  rev := (sps a).wall.rev
  assigned := (sps a).wall.owner
  wall := (sps a).wall.head
  other := (sps a).wall.other
  classify := by
    rintro b (k|a') e hk
    · have hk' : F.buy k = .primary ((sps a).wall.dir b) e := hk
      obtain ⟨h1,h2⟩ := D.eligible k ((sps a).wall.dir b).1 ((sps a).wall.dir b).2 e hk'
      obtain ⟨he,he'⟩ := F.primary k _ e hk'
      rw [he] at h1 h2
      have h1' : (F.old k).1.castSucc ∈ H.node (H.child (sps a).wall.q (sps a).wall.w) := by
        rw [(sps a).wall.head b]
        exact h1
      have h2' : (F.old k).2.castSucc ∈ D.region ((sps a).wall.dir b).1 (!((sps a).wall.dir b).2) := h2
      show (F.edge k).1 ∈ (sps a).wall.side ((sps a).wall.sideOf e)
      rw [he,he',(sps a).wall.sideOf_mk h1' h2']
      show (F.old k).1.castSucc ∈ (sps a).wall.side _
      by_cases hs : (F.old k).1.castSucc ∈ (sps a).wall.side true
      · rw [decide_eq_true hs]
        exact hs
      · rw [decide_eq_false hs]
        rcases (sps a).wall.cover _ h1' with h|h
        · exact h
        · exact absurd h hs
    · simp [withAux] at hk
  choices b v := ⟨(sps a).wall.armIn b v,(sps a).wall.armOut b v⟩


end Placed
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Placed.arcs
