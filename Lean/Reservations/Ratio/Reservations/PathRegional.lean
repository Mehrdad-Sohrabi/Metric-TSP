import Reservations.PathOpening

/-! # One region with arbitrary previously committed edges -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

variable {a b : Kit n} {w' : Vec n}

def Joined (R : Region d) (A : Piece n) := Whole A R.children → Flat A R.P

theorem joined (h : Whole A R.children) (k : Agrees R A R.children) : Flat A R.P :=
  Flat.cover h (fun _ hi => R.children_cover hi)
    (fun _ hu _ hv => k.reach (R.graph_connected _ hu _ hv))

structure Routed (q : Schedule R R.children) (G : Edges n) (a b : Kit n) : Prop where
  pairs : Opening R R.children q.final G a
  rest : q.FinalKit (G+a.1) b

namespace Routed
variable {q} (h : q.Routed G a b)

include h

theorem clean : Clean (a+b) := clean_add.mpr ⟨h.pairs.clean,h.rest.clean⟩

theorem odd : OddAfter G (a+b) := by
  refine h.pairs.odd.seq h.rest.odd ?_
  intro r hr i hi
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (h.pairs.witness r hr)
  exact (h.rest.location i hi).quiet q.final_sub hm hn

theorem witness {r} (hr : r ∈ (a+b).2) : r.shore ∈ R.children := by
  rcases Multiset.mem_add.mp hr with h'|h'
  · exact (mem_sdiff.mp (h.pairs.witness _ h')).1
  exact q.final_sub (q.ordinary_final (h.rest.witness _ h'))

theorem kept {e} (he : e ∈ (a+b).1) : Internal R.children e := by
  rcases Multiset.mem_add.mp he with h'|h'
  · exact h.pairs.location _ h'
  exact (h.rest.location _ h').weaken q.final_sub

theorem contained {e} (he : e ∈ (a+b).1) : ∀ i ∈ e, i ∈ R.P := by
  obtain ⟨U,hu,V,hv,_,hl⟩ := h.kept he
  intro i hi
  exact (endpoints hl hi).elim (fun h => (R.mem_children.mp hu).2 h)
    (fun h => (R.mem_children.mp hv).2 h)

theorem connect (hp : Passed A (a+b)) : Joined R A := by
  obtain ⟨hl,hr⟩ := passed_add.mp hp
  exact fun hw => joined hw (h.pairs.connect A hl hw
    (h.rest.connect A hr (hw.mono q.final_sub)))

end Routed

def reserveBill (w : Vec n) := ∑ s ∈ q.steps, Step.dueStep R s w

def pathBill (w w' : Vec n) (T : Finset (Piece n) → Labels q.final.card)
    (l : Label q.final.card → Label n) :=
  q.reserveBill w' + q.forestBill w T l - rate*R.price*q.target T

def CanRoute (w w' : Vec n) (P : ℝ) := ∀ G : Edges n, ∃ a b : Kit n, q.Routed G a b ∧
  Charge w' c x a + Charge w c x b ≤ P + toll*R.price*q.unpaid (G+a.1)

theorem CanRoute.mono {q : Schedule R R.children} {P Q}
    (h : q.CanRoute w w' P) (hle : P ≤ Q) : q.CanRoute w w' Q := by
  intro G
  obtain ⟨a,b,k,hc⟩ := h G
  exact ⟨a,b,k,hc.trans (add_le_add hle le_rfl)⟩

theorem regional_offer (hx : x ∈ subtourLP n) (hq : q.Full)
    {T : Finset (Piece n) → Labels q.final.card} (ht : ∀ J ∈ q.blocks.blocks, q.OnTree (T J) J l)
    (hw : Tariff R w) (hw' : Tariff R w') :
    q.CanRoute w w' (q.pathBill w w' T l) := by
  intro G
  obtain ⟨a,ha,ca⟩ := opening_offer hx hw' q G
  obtain ⟨b,hb,cb⟩ := q.forest_offer hx hq ht hw (G+a.1)
  refine ⟨a,b,⟨ha,hb⟩,?_⟩
  unfold pathBill reserveBill
  linarith only [ca,cb]

variable {q}

theorem BlockTrees.regional_menu (B : q.BlockTrees)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hl : ∀ e ∈ B.all, l e ∈ labels q.U e)
    (hw : Tariff R w) (hw' : Tariff R w') :
    q.CanRoute w w' (q.reserveBill w' + (∑ e ∈ B.all, w (l e)) - rate*R.price*q.target B.tree) := by
  rw [← B.bill]
  exact q.regional_offer hx hq
    (fun J hj => ⟨hj,(B.best J hj).toForest,fun _ he => hl _ (B.contained hj he)⟩) hw hw'

end Reservations.Bands.Region.Schedule
