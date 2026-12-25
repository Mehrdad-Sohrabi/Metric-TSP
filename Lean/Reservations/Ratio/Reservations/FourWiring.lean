import Reservations.FourPairs
import Reservations.TestCert

/-!
# The four-exit layer of `draws` from the two pair-conditioned laws

`Stage.PairLaws`: for every sublist, every ordered pair `e ≠ f` of exits of one child and every
child `j`, the two facts about the law of `draws` given `e, f` present on the layer `N = 4`:

* (P1) the two-trial law `4 pairT · pairZ ≤ pairM²` (the count of the remaining two labels in
  child `j` is a sum of two independent trials: `P(both) = xy ≤ (x + y)²/4`);
* (P2) `ν'_j ≤ ν_j`, cross-multiplied: `pairM · P(N = 4) ≤ pairZ · ν_j`.

`Stage.fourLayer_of_pairLaws`: `PairLaws → FourLayer` (kernel `draws_det`,
`diag_of_contraction`, `four_nu_bounds`, `four_of_pairs`);
`Assembly.exteriorOpen_of_pairs_cert`: `ExteriorOpen` from a max-entropy limit with
`PairLawsAll` and `TestCertAll`.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- **The two pair-conditioned laws of `draws`** on the four-exit layer. -/
def PairLaws (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P), ∀ i ∈ S,
    ∀ e ∈ Spectral.countSet (outer (castShore P) i), ∀ f ∈ Spectral.countSet (outer (castShore P) i),
      e ≠ f → ∀ j ∈ S,
        4 * Spectral.pairT (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f (Spectral.countSet (outer (castShore P) j)) *
          Spectral.pairZ (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f ≤
          Spectral.pairM (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f (Spectral.countSet (outer (castShore P) j)) ^ 2 ∧
        Spectral.pairM (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f (Spectral.countSet (outer (castShore P) j)) *
          (Conditioned.draws P hx ν hp).avg (fun w =>
            if (Spectral.drawSet w ∩ designated (castShore P) S).card = 4 then (1:ℝ) else 0) ≤
          Spectral.pairZ (Conditioned.draws P hx ν hp) Spectral.drawSet
            (designated (castShore P) S) e f *
          (Conditioned.draws P hx ν hp).avg (fun w =>
            if (Spectral.drawSet w ∩ designated (castShore P) S).card = 4 then
              ((Spectral.drawSet w ∩ Spectral.countSet (outer (castShore P) j)).card : ℝ) else 0)

/-- **The four-exit layer from the two pair-conditioned laws.** -/
theorem fourLayer_of_pairLaws {P : Shore n} (hν : IsMaxEntropyLimit ν) (hD : castShore P ∈ D)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P)) (h : PairLaws L hx ν P hp) :
    FourLayer L hx ν P hp := by
  intro S hS a ha
  obtain ⟨K, hK, hK1, hdet⟩ := Spectral.draws_det P hx ν hν hP hp
  have hcount : ∀ w, ∀ i ∈ S, exits (castShore P) w i =
      (Spectral.drawSet w ∩ Spectral.countSet (outer (castShore P) i)).card :=
    fun w i _ => Spectral.total_card _ w
  have hC : ∀ i ∈ S, Spectral.countSet (outer (castShore P) i) ⊆ designated (castShore P) S :=
    fun i hi => subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hi
  have hdisj : (S : Set (Shore (n+1))).PairwiseDisjoint
      (fun U => Spectral.countSet (outer (castShore P) U)) := by
    intro i hi j hj hij
    exact countSet_disjoint (L.child_sub hD (hS hi))
      (L.siblings (castShore P) hD i (hS hi) j (hS hj) hij)
  have hcover : designated (castShore P) S =
      S.biUnion (fun U => Spectral.countSet (outer (castShore P) U)) := rfl
  obtain ⟨V, lam, hl, hV, hKd⟩ := Spectral.diag_of_contraction hK hK1 (designated (castShore P) S)
  obtain ⟨h1, h2⟩ := Spectral.four_nu_bounds (Conditioned.draws P hx ν hp) S (exits (castShore P))
    Spectral.drawSet K hdet (designated (castShore P) S)
    (fun U => Spectral.countSet (outer (castShore P) U)) hC hdisj hcover hcount V lam hl hV hKd a ha
  exact Spectral.four_of_pairs (Conditioned.draws P hx ν hp) S (exits (castShore P))
    Spectral.drawSet (designated (castShore P) S)
    (fun U => Spectral.countSet (outer (castShore P) U)) hC hdisj hcover hcount _ a
    (fun i hi => ⟨(ha i hi).1, (ha i hi).2.2⟩) h1 h2
    (fun i hi e he f hf hef j hj => (h S hS i hi e he f hf hef j hj).1)
    (fun i hi e he f hf hef j hj => (h S hS i hi e he f hf hef j hj).2)

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The two pair-conditioned laws at every eligible region of positive award. -/
def PairLawsAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.PairLaws H.regionList hx ν (rootFree R.P) hp

theorem fourLayerAll_of_pairLaws (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.PairLawsAll ν) : H.FourLayerAll ν := by
  intro R hR hpos hp
  obtain ⟨he, hne, _, _⟩ := scheduled_P R hR
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  exact Stage.fourLayer_of_pairLaws H.regionList hx ν hν hD hne hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the two pair-conditioned laws and the certificate** at a
max-entropy limit. -/
theorem exteriorOpen_of_pairs_cert (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.PairLawsAll ν ∧ L.TestCertAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, h4, ht⟩ := h
  exact exteriorOpen_of_cert hn hc unit ⟨ν, hν, L.fourLayerAll_of_pairLaws ν hν h4, ht⟩

end Reservations.Assembly
