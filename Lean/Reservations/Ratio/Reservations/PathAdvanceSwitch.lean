import Reservations.PathAdvanceAlternate

/-!
# §6.7. Replacing paid labels while preserving every existing test

A switch may replace several tracked edges. Each existing test must see
the same number of crossings and each cut that needed an old edge must
still be blocked by the new packet. The untracked forest and all bypass
ends stay unchanged. Only the difference in full tracked costs matters.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} {P : PriceRun S B}
  {A : RegionalDirections B P.tree} {G : Edges n}
  {old new keep : Edges n}

namespace Alternative

structure Switch (D : P.Alternative A G J) (old new keep : Edges n) : Prop where
  split : D.keep = old + keep
  clean : ∀ e ∈ new, ¬e.IsDiag
  localEdge : ∀ e ∈ new, Internal J e
  same : ∀ r ∈ D.kit.2, crossings r.shore old = crossings r.shore new
  cuts : ∀ X, Whole X J → (∀ e ∈ new + (keep + copies D.free D.index), e ∉ cutEdges X) →
    ∀ e ∈ old, e ∉ cutEdges X

namespace Switch
variable {D : P.Alternative A G J} (h : D.Switch old new keep)

include h in
theorem split_edges : D.kit.1 = old + (keep + copies D.free D.index) := by
  rw [D.split,h.split,add_assoc]

include h in
theorem valid :
    q.BlockKit J G (new + (keep + copies D.free D.index),D.kit.2) := by
  have rest {e} (he : e ∈ keep + copies D.free D.index) : e ∈ D.kit.1 := by
    rw [h.split_edges]
    exact Multiset.mem_add.mpr (.inr he)
  refine ⟨⟨?_,D.valid.clean.2⟩,?_,?_,D.valid.witness,?_⟩
  · intro e he
    rcases Multiset.mem_add.mp he with hn|hr
    · exact h.clean _ hn
    exact D.valid.clean.1 _ (rest hr)
  · intro r hr
    have ho := D.valid.odd r hr
    rw [h.split_edges,Route.crossed,Route.crossed,h.same _ hr] at ho
    change Odd (crossings r.shore (G + (new + (keep + copies D.free D.index))))
    rwa [Route.crossed,Route.crossed]
  · intro e he
    rcases Multiset.mem_add.mp he with hn|hr
    · exact h.localEdge _ hn
    exact D.valid.location _ (rest hr)
  intro X pass whole
  refine D.valid.connect X ⟨?_,pass.2⟩ whole
  intro e he
  rw [h.split_edges] at he
  rcases Multiset.mem_add.mp he with ho|hr
  · exact h.cuts X whole pass.1 _ ho
  exact pass.1 _ (Multiset.mem_add.mpr (.inr hr))

def result (h : D.Switch old new keep) : P.Alternative A G J where
  kit := (new + (keep + copies D.free D.index),D.kit.2)
  keep := new + keep
  free := D.free
  index := D.index
  valid := h.valid
  split := (add_assoc _ _ _).symm
  sub := D.sub
  forest := D.forest
  belongs := D.belongs
  active := D.active
  change := D.change
  single := D.single

include h in
theorem saving :
    h.result.earned = D.earned +
      (cost c old + cost (fun b => R.price * S.tracking b) old -
        (cost c new + cost (fun b => R.price * S.tracking b) new)) := by
  simp only [earned,credit,result,Route.charge_eq,h.split_edges,h.split,cost_add]
  ring

include h in
theorem accepts {z : ℝ} (hz : 0 ≤ z)
    (base : R.price*P.improved A G J ≤ D.earned)
    (soft : R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned)
    (price : cost c new + cost (fun b => R.price*S.tracking b) new + z ≤
      cost c old + cost (fun b => R.price*S.tracking b) old) :
    P.accepts A G J z := by
  have ends : h.result.ends = D.ends := rfl
  refine ⟨h.result,?_,?_⟩
  · rw [h.saving]
    linarith only [base,price,hz]
  rw [ends,h.saving]
  linarith only [soft,price]

end Switch
end Alternative

theorem accepts_switch (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (shares : A.AllShares)
    (hj : J ∈ q.blocks.blocks) {z : ℝ} (hz : 0 ≤ z)
    (exchange : ∀ D : P.Decision A G J,
      R.price*P.improved A G J ≤ D.earned →
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned →
      ∃ old new keep, (Alternative.ofDecision D).Switch old new keep ∧
        cost c new + cost (fun b => R.price*S.tracking b) new + z ≤
          cost c old + cost (fun b => R.price*S.tracking b) old) :
    P.accepts A G J z := by
  obtain ⟨D,base,soft⟩ := P.respond_soft A G hc hx hq shares hj
  obtain ⟨old,new,keep,h,price⟩ := exchange D base soft
  exact h.accepts hz base soft price

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.accepts_switch
