import Reservations.PathOrdinaryParts

/-! # Joining the block solutions on the residual graph -/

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

def Agrees {c x : Vec n} {d : Bands c x} (R : Region d) (A : Piece n) (S : Finset (Piece n)) :=
  ∀ U ∈ S, ∀ V ∈ S, R.graph.Adj U V → See A U = See A V

theorem Agrees.reach {S : Finset (Piece n)} (h : Agrees R A S)
    (hr : (Exposure.remaining R.graph S).Reachable U V) : See A U = See A V := by
  refine propagate_reachable hr (fun Y => See A U = See A Y) rfl ?_
  exact fun X Y hx he => hx.trans (h _ he.2.1 _ he.2.2 he.1)

structure FinalKit (q : Schedule R R.children) (G : Edges n) (K : Kit n) : Prop where
  clean : Clean K
  odd : OddAfter G K
  location : ∀ e ∈ K.1, Internal q.final e
  witness : ∀ t ∈ K.2, t.shore ∈ q.ordinary
  connect : ∀ A : Piece n, Passed A K → Whole A q.final → Agrees R A q.final

theorem assemble_blocks {f : Finset (Piece n) → Kit n}
    (h : ∀ J ∈ q.blocks.blocks, q.BlockKit J G (f J)) :
    q.FinalKit G (∑ J ∈ q.blocks.blocks, f J) := by
  refine ⟨clean_sum (fun J hj => (h J hj).clean),OddAfter.family
    (fun J hj => (h J hj).odd) (fun J hj L hl hn => (h J hj).silent (h L hl) hj hl hn),?_,?_,?_⟩
  · intro i hi
    rw [Prod.fst_sum,Multiset.mem_sum] at hi
    obtain ⟨J,hj,hi⟩ := hi
    obtain ⟨U,hu,V,hv,hn,he⟩ := (h J hj).location _ hi
    exact ⟨U,q.blocks.sub _ hj hu,V,q.blocks.sub _ hj hv,hn,he⟩
  · intro r hr
    rw [Prod.snd_sum,Multiset.mem_sum] at hr
    obtain ⟨J,hj,hr⟩ := hr
    exact ((h J hj).witness r hr).2
  intro A hp hw U hu V hv he
  obtain ⟨J,hj,hU,hV⟩ := q.blocks.cover _ hu _ hv he
  exact (h J hj).connect _ (hp.part hj) (hw.mono (q.blocks.sub _ hj)) _ hU _ hV

def unpaid (G : Edges n) : ℕ := (q.oddAt G).card - 1

def target (H : Finset (Piece n) → Labels q.final.card) :=
  ∑ J ∈ q.blocks.blocks, q.award (H J) J

def forestBill (w : Vec n) (H : Finset (Piece n) → Labels q.final.card)
    (l : Label q.final.card → Label n) :=
  ∑ J ∈ q.blocks.blocks, ∑ e ∈ H J, w (l e)

theorem forest_offer (hx : x ∈ subtourLP n) (hq : q.Full)
    {T : Finset (Piece n) → Labels q.final.card} (ht : ∀ J ∈ q.blocks.blocks, q.OnTree (T J) J l)
    (hw : Tariff R w) (G : Edges n) :
    ∃ z : Kit n, q.FinalKit G z ∧ Charge w c x z + rate*R.price*q.target T ≤
      q.forestBill w T l + toll*R.price*q.unpaid G := by
  choose! f hf cf using fun J hj => q.two_offers hx hq (ht J hj) hw G
  have h := sum_le_sum (s := q.blocks.blocks) cf
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← map_sum,← Nat.cast_sum] at h
  refine ⟨_,q.assemble_blocks hf,h.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (q.due_total G))
    (mul_nonneg toll_pos.le (d.positive R.level).le)

namespace BlockTrees
variable {q} (B : q.BlockTrees)

theorem bill (w : Vec n) (l : Label q.final.card → Label n) :
    q.forestBill w B.tree l = ∑ e ∈ B.all, w (l e) := by
  rw [all,sum_biUnion B.disjoint]
  rfl

theorem offer (hx : x ∈ subtourLP n) (hq : q.Full)
    (hl : ∀ e ∈ B.all, l e ∈ labels q.U e) (hw : Tariff R w) (G : Edges n) :
    ∃ z : Kit n, q.FinalKit G z ∧ Charge w c x z + rate*R.price*q.target B.tree ≤
      (∑ e ∈ B.all, w (l e)) + toll*R.price*q.unpaid G := by
  rw [← B.bill]
  exact q.forest_offer hx hq
    (fun J hj => ⟨hj,(B.best J hj).toForest,fun _ he => hl _ (B.contained hj he)⟩) hw G

end BlockTrees

end Reservations.Bands.Region.Schedule
