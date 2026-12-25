import Reservations.FourNeg

/-!
# The four-exit layer of `draws` from the two-trial law alone

(P2) of `Stage.PairLaws` is proved (`pairP2_draws`). `Stage.PairTwo` keeps only (P1), the
two-trial law of the pair-conditioned law: `4 pairT · pairZ ≤ pairM²`.

* `Stage.pairLaws_of_two`: `PairTwo → PairLaws`;
* `Schedules.PairTwoAll`, `Schedules.pairLawsAll_of_two`;
* `Assembly.exteriorOpen_of_two_cert`: `ExteriorOpen` from a max-entropy limit with `PairTwoAll`
  and `TestCertAll`.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- **(P1) only**: the two-trial law of `draws` given a present pair on the layer `N = 4`. -/
def PairTwo (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P), ∀ i ∈ S,
    ∀ e ∈ Spectral.countSet (outer (castShore P) i), ∀ f ∈ Spectral.countSet (outer (castShore P) i),
      e ≠ f → ∀ j ∈ S,
        4 * Spectral.pairT (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f (Spectral.countSet (outer (castShore P) j)) *
          Spectral.pairZ (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f ≤
          Spectral.pairM (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f (Spectral.countSet (outer (castShore P) j)) ^ 2

theorem pairLaws_of_two {P : Shore n} (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (h : PairTwo L hx ν P hp) :
    PairLaws L hx ν P hp := by
  intro S hS i hi e he f hf hef j hj
  have hCi : Spectral.countSet (outer (castShore P) i) ⊆ designated (castShore P) S :=
    subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hi
  have hCj : Spectral.countSet (outer (castShore P) j) ⊆ designated (castShore P) S :=
    subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hj
  exact ⟨h S hS i hi e he f hf hef j hj,
    Spectral.pairP2_draws P hx ν hν hP hp (designated (castShore P) S)
      (Spectral.countSet (outer (castShore P) j)) hCj (hCi he) (hCi hf) hef⟩

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The two-trial law at every eligible region of positive award. -/
def PairTwoAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.PairTwo H.regionList hx ν (rootFree R.P) hp

theorem pairLawsAll_of_two (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.PairTwoAll ν) : H.PairLawsAll ν := by
  intro R hR hpos hp
  obtain ⟨_, hne, _, _⟩ := scheduled_P R hR
  exact Stage.pairLaws_of_two H.regionList hx ν hν hne hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the two-trial law and the certificate** at a max-entropy
limit. -/
theorem exteriorOpen_of_two_cert (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.PairTwoAll ν ∧ L.TestCertAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, h2, ht⟩ := h
  exact exteriorOpen_of_pairs_cert hn hc unit ⟨ν, hν, L.pairLawsAll_of_two ν hν h2, ht⟩

end Reservations.Assembly
