import Reservations.SoftTodayCore
import Reservations.SoftTodayRoles

/-!
# Section 6.3, witness selection on the block before a possible edit

The hypotheses concern the local orientation, actual adjacent prices
and soft-edge ownership. The probability law, the role of each triangle
and the simultaneous hard-stable witness set are all conclusions.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph Paths.Coupling
open Paths.Polygon.Problem (ζ)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
  {W J : Finset V} {p t : V → V} {i j k : V}

namespace Candidates

theorem adjacent_role (a : Candidates G H J W p t) (hc : connectedOn H J)
    (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (next : i = p j) (rev : j ≠ p i) : H.Adj i j ∧ j = t i ∧ ¬H.Adj i k := by
  have hard := (a.adj_before hj hc).symm
  rw [← next] at hard
  refine ⟨hard,((a.interior _ hi).limited _ (a.sub hj) hard).resolve_left rev,?_⟩
  intro e
  have h : (remaining H (J.erase j)).Adj i k :=
    ⟨e,mem_erase.mpr ⟨ij.ne,a.sub hi⟩,mem_erase.mpr ⟨jk.ne.symm,a.sub hk⟩⟩
  have d := a.direction _ hj _ (a.sub hk) jk (fun r => ik.ne (next.trans r.symm))
  exact (a.interior _ hj).separated (next ▸ h.reachable.trans d.symm)

structure Priced (F : Table W G.Adj H.Adj) (p t : V → V) : Prop where
  unique : ∀ i ∈ W, ∀ j ∈ W, i = p j → j ≠ p i
  middle : ∀ i ∈ W, ∀ j ∈ W, i = p j → (F.bill j).retained
  common : ∀ i ∈ W, ∀ j ∈ W, i = p j → j = t i → (F.bill i).a = (F.bill j).p
  lower : ∀ i ∈ W, ∀ k ∈ W, G.Adj i k → ¬H.Adj i k →
    (F.bill i).a - (F.bill i).b ≤ F.π i k
  contracted : ∀ i ∈ W, ∀ j ∈ W, H.Adj i j → ∀ k ∈ W, F.y i k = F.y j k
  zero : ∀ i ∈ W, ∀ j ∈ W, H.Adj i j → F.y i j = 0

theorem Priced.triangles (a : Candidates G H J W p t) (b : Biconnected G J)
    (le : H ≤ G) (hc : connectedOn H J)
    {F : Table W G.Adj H.Adj} (h : Priced F p t) : F.Triangles := by
  have step {x y z : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
      (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) (next : x = p y) :
      F.Role x y z := by
    obtain ⟨hard,post,soft⟩ := a.adjacent_role hc hx hy hz xy xz yz next
      (h.unique _ hx _ hy next)
    exact ⟨h.middle _ hx _ hy next,h.common _ hx _ hy next post,hard,soft,
      h.lower _ hx _ hz xz soft⟩
  refine ⟨h.contracted,h.zero,?_⟩
  intro i hi j hj k hk ij ik jk
  rcases a.triangle_role b le hc hi hj hk ij ik jk with r|r|r|r|r|r
  · exact .inl (step hi hj hk ij ik jk r)
  · exact .inr (.inl (step hj hi hk ij.symm jk ik r))
  · exact .inr (.inr (.inl (step hk hj hi jk.symm ik.symm ij.symm r)))
  · exact .inr (.inr (.inr (.inl (step hj hk hi jk ij.symm ik.symm r))))
  · exact .inr (.inr (.inr (.inr (.inl (step hi hk hj ik ij jk.symm r)))))
  exact .inr (.inr (.inr (.inr (.inr (step hk hi hj ik.symm jk.symm ij r)))))

theorem select_soft (a : Candidates G H J W p t) (b : Biconnected G J) (le : H ≤ G)
    (hc : connectedOn H J) {F : Table W G.Adj H.Adj} (h : Priced F p t) :
    ∃ D ⊆ W, Sparse H D ∧
      ζ*(∑ i ∈ W, (F.bill i).w) ≤ (∑ i ∈ W, (F.bill i).credit) +
        (∑ i ∈ W, ∑ j ∈ W, F.rebate i j) +
        ((∑ i ∈ D, (F.bill i).score) - ∑ i ∈ D, ∑ j ∈ D, F.fee i j) := by
  let rates := F.rates (h.triangles a b le hc) (fun e => e.symm) (fun _ e => e.ne rfl)
    (fun e => e.symm)
  have law := b.core_law a.sub (fun _ hv => (a.narrow hv).le) rates.metric
  exact F.select rates law (fun _ => rfl) (fun _ _ => rfl) (fun e => le e)

end Candidates
end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Candidates.select_soft
