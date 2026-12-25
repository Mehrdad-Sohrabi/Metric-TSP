import Reservations.PathPrescription
import Reservations.PathLabelBook
import Reservations.PathDiscount
import Reservations.PathCandidates

/-!
# Assigning prices to actual witness pairs

Indices are chosen only on surviving children. Irrelevant values
outside the final set are never used in any comparison.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {U V Y Z : Piece n}

structure Indexing (q : Schedule R R.children) where
  pick : Piece n → Fin q.final.card
  loc : ∀ V ∈ q.final, q.U (pick V) = V

namespace Indexing
variable (I : Indexing q)

theorem exists_of_block (hj : J ∈ q.blocks.blocks) : Nonempty (Indexing q) := by
  obtain ⟨U,hU⟩ := q.blocks.nonempty hj
  obtain ⟨j,_⟩ := q.U_onto (q.blocks.sub J hj hU)
  refine ⟨⟨fun V => if h : V ∈ q.final then (q.U_onto h).choose else j,?_⟩⟩
  intro V h
  rw [dite_eq_left h]
  exact (q.U_onto h).choose_spec

def key (U V : Piece n) := s(I.pick U,I.pick V)

theorem swap (U V) : I.key U V = I.key V U := Sym2.eq_swap ..

theorem endpoints (hu : U ∈ q.final) (hv : V ∈ q.final) :
    Sym2.map q.U (I.key U V) = s(U,V) := by
  change s(q.U (I.pick U),q.U (I.pick V)) = _
  rw [I.loc _ hu,I.loc _ hv]

theorem key_of (hu : U ∈ q.final) (hv : V ∈ q.final) {e : Label q.final.card}
    (he : Sym2.map q.U e = s(U,V)) : I.key U V = e :=
  Sym2.map.injective q.U_inj ((I.endpoints hu hv).trans he.symm)

theorem inj (hu : U ∈ q.final) (hv : V ∈ q.final) (hy : Y ∈ q.final) (hz : Z ∈ q.final)
    (eq : I.key U V = I.key Y Z) : (U = Y ∧ V = Z) ∨ (U = Z ∧ V = Y) :=
  Sym2.eq_iff.mp ((I.endpoints hu hv).symm.trans
    ((congrArg (Sym2.map q.U) eq).trans (I.endpoints hy hz)))

theorem mem (hu : U ∈ q.final) (hv : V ∈ q.final) (he : R.graph.Adj U V) :
    I.key U V ∈ q.F :=
  q.mem_F.mpr (by rw [I.loc _ hu,I.loc _ hv];exact he)

theorem mass (hu : U ∈ q.final) (hv : V ∈ q.final) :
    Incidence.mass x q.U (I.key U V) = pairSum x U V := by
  change pairSum x (q.U (I.pick U)) (q.U (I.pick V)) = _
  rw [I.loc _ hu,I.loc _ hv]

theorem labels_eq (hu : U ∈ q.final) (hv : V ∈ q.final) :
    labels q.U (I.key U V) = betweenEdges U V := by
  change betweenEdges (q.U (I.pick U)) (q.U (I.pick V)) = _
  rw [I.loc _ hu,I.loc _ hv]

theorem minimum (chords : Labels q.final.card) (track : Vec n) (hn : ∀ b, 0 ≤ track b)
    (hu : U ∈ q.final) (hv : V ∈ q.final) (he : R.graph.Adj U V) :
    ∃ b ∈ betweenEdges U V, c b = R.price*(1+(q.quotations chords track hn).basic (I.key U V)) := by
  have h := q.label_cheapest chords track hn (I.mem hu hv he)
  rwa [I.labels_eq hu hv] at h

theorem witness_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.blocks.blocks)
    (hb : Biconnected R.graph J) (hu : U ∈ J) (ho : U ∈ q.ordinary)
    (hv : V ∈ usable R.graph J U) :
    1 - q.loss U - pairSum x U V ≤ fh := by
  obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
  obtain ⟨_,_,hn,_,he,_⟩ := mem_filter.mp hh
  have hs : q.neighbors U ⊆ J := fun _ h =>
    q.blocks.absorb J hj _ hu hn _ (q.neighbors_mem h).1 (q.neighbors_mem h).2
  have h := (q.heavy hx hq (q.blocks.sub _ hj) hb hu hs he hl hv).1
  have ht : Incidence.paperPolicy.f+surcharge x V ≤ fh := by
    rw [surcharge,← add_sub_assoc,add_sub_cancel_left]
    have hk : Incidence.paperPolicy.fH = fh := rfl
    rw [← hk]
    unfold Incidence.Policy.threshold
    split
    · exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
    split
    · exact Incidence.paperPolicy.ordered'
    exact le_rfl
  linarith only [h,ht]

variable (Q : Book q.F q.U) (l : Label q.final.card → Label n)

def tag (U V : Piece n) := min ρ (Q.premium (l (I.key U V)))

theorem tag_range (hu : U ∈ q.final) (hv : V ∈ q.final) (he : R.graph.Adj U V)
    (hl : l (I.key U V) ∈ labels q.U (I.key U V)) :
    0 ≤ I.tag Q l U V ∧ I.tag Q l U V ≤ ρ := by
  obtain ⟨ha,_,h⟩ := Q.range _ (I.mem hu hv he) _ hl
  exact ⟨le_min rho_nn (add_nonneg ha h),min_le_left _ _⟩

variable {K : Labels q.final.card} {stop : ℝ} (g : Prices q.F (Q.rate K stop) stop)

theorem charged (hx : x ∈ subtourLP n) (hu : U ∈ q.final) (hv : V ∈ q.final)
    (he : I.key U V ∈ Q.chord) :
    μ*(pairSum x U V)*unitH (Q.basic (I.key U V)) (g.capped (I.key U V)) ≤
      Incidence.mass x q.U (I.key U V) * Q.discount g (I.key U V) := by
  rw [I.mass hu hv,mul_comm μ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Q.covered g he) (pairSum_nonneg hx.1 ..)

theorem same (hu : U ∈ q.final) (hv : V ∈ q.final) (he : R.graph.Adj U V)
    (hk : I.key U V ∈ K) (W : Piece n) :
    g.capped (I.key U W) = g.capped (I.key V W) :=
  g.capped_contracted (I.mem hu hv he) (ite_eq_left hk) _

theorem contracted_zero (hu : U ∈ q.final) (hv : V ∈ q.final) (he : R.graph.Adj U V)
    (hk : I.key U V ∈ K) : g.capped (I.key U V) = 0 :=
  (I.same Q g hu hv he hk V).trans (g.capped_self _)

end Indexing
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Indexing.witness_bound
#print axioms Reservations.Bands.Region.Schedule.Indexing.charged
