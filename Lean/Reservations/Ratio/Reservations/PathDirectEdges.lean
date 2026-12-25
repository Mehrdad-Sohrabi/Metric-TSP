import Reservations.PathDirectPrice

/-!
# Direct edges between distinct heavy components
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct
set_option maxHeartbeats 2300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}

variable {H : Labels q.final.card} {e : Label q.final.card}

def directEdges (H : Labels q.final.card) (J : Finset (Piece n)) :=
  q.F.filter fun e => ¬ Paths.Search.joined H e ∧
    ∃ U ∈ q.marked J, ∃ V ∈ usable R.graph J U,
      V ∉ q.ordinary ∧ Sym2.map q.U e = s(U,V)

def Orient (J : Finset (Piece n)) (e : Label q.final.card) (U V : Piece n) :=
  U ∈ q.marked J ∧ V ∈ usable R.graph J U ∧ V ∉ q.ordinary ∧
    Sym2.map q.U e = s(U,V) ∧ q.height J V ≤ q.height J U

theorem orient (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) : ∃ U V, q.Orient J e U V := by
  obtain ⟨_,_,U,hu,V,hv,hn,hs⟩ := mem_filter.mp he
  rcases le_or_gt (q.height J V) (q.height J U) with h|h
  · exact ⟨U,V,hu,hv,hn,hs,h⟩
  have hm : V ∈ q.marked J := by
    by_contra hn
    have hz : q.height J V = 0 := ite_eq_right hn
    rw [hz] at h
    exact (q.height_range hx hq hj U).1.not_gt h
  obtain ⟨hu,hu',_⟩ := mem_filter.mp hu
  exact ⟨V,U,hm,usable_symm hu hv,(mem_sdiff.mp hu').2,hs.trans Sym2.eq_swap,h.le⟩

theorem oriented_mass (he : Sym2.map q.U e = s(U,V)) :
    Incidence.mass x q.U e = pairSum x U V := by
  induction e using Sym2.ind with
  | _ i j =>
    change s(q.U i,q.U j) = s(U,V) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact pairSum_comm _ _ _

end Reservations.Bands.Region.Schedule
