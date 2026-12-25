import Reservations.DetDraws
import Reservations.SpectralDiag

/-!
# Wiring the determinantal law of `draws` into the dense test

The determinantal part of `Stage.DetInputs` is now proved: `Spectral.draws_det` gives the kernel,
the designated exits of a sublist are `Sx = ⋃_{U ∈ S} countSet (outer Q U)`, and sibling children
have disjoint count sets (`outer_apart`). What remains is `RestInputs`: for every determinantal
kernel of `draws` and every orthogonal diagonalization of its designated block, the rest of
`TrialInputs` (parameters, distinguished trials, the two exceptional layers and the
eight-coordinate test), `Stage.SpectralRest`.

* `Stage.RestInputs`, `Stage.detInputs_of_rest`;
* `Schedules.RestInputsAll`, `Schedules.detInputsAll_of_rest`;
* `Assembly.exteriorOpen_of_rest`: `ExteriorOpen` from `RestInputsAll` at a max-entropy limit.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- The labels of a draw. -/
abbrev Ground (n : ℕ) := (Edge n ⊕ RootLabel n) ⊕ RootLabel n

/-- The designated exits of a sublist. -/
def designated (Q : Shore (n+1)) (S : Finset (Shore (n+1))) : Finset (Ground n) :=
  S.biUnion fun U => Spectral.countSet (outer Q U)

/-- **What remains of the dense test**: for every determinantal kernel of `draws` and every
orthogonal diagonalization of its designated block, the rest of `TrialInputs`. -/
def RestInputs (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∀ K : Matrix (Ground n) (Ground n) ℝ,
      Spectral.Determinantal (Conditioned.draws P hx ν hp) Spectral.drawSet K →
    ∀ (V : Matrix (designated (castShore P) S) (designated (castShore P) S) ℝ)
      (lam : designated (castShore P) S → ℝ), Vᵀ * V = 1 →
      Spectral.sub K (designated (castShore P) S) = V * Matrix.diagonal lam * Vᵀ →
      ∀ r : Shore (n+1) → ℝ,
        (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
        SpectralRest hx ν s P hp S r lam
          (Spectral.wts (designated (castShore P) S)
            (fun U => Spectral.countSet (outer (castShore P) U)) V lam
            (means (Conditioned.draws P hx ν hp) (castShore P)))

theorem countSet_disjoint {Q U V : Shore (n+1)} (hu : U ⊆ Q) (sep : Disjoint U V) :
    Disjoint (Spectral.countSet (outer Q U)) (Spectral.countSet (outer Q V)) := by
  have h := outer_apart hu sep
  unfold Spectral.countSet
  rw [disjoint_left]
  intro a ha hb
  rcases a with (a | a) | a
  · simp only [inl_mem_disjSum] at ha hb
    simp only [lifted, mem_filter, mem_univ, true_and] at ha hb
    exact disjoint_left.mp h ha hb
  · simp only [inl_mem_disjSum, inr_mem_disjSum, mem_filter, mem_univ, true_and] at ha hb
    exact disjoint_left.mp h ha hb
  · simp only [inr_mem_disjSum, mem_filter, mem_univ, true_and] at ha hb
    exact disjoint_left.mp h ha hb

/-- **The determinantal inputs from the remaining inputs.** -/
theorem detInputs_of_rest {s : Stage} {P : Shore n} (hν : IsMaxEntropyLimit ν)
    (hD : castShore P ∈ D) (hP : P.Nonempty) (he : excess x P < 2)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (h : RestInputs L hx ν s P hp) :
    DetInputs L hx ν s P hp := by
  intro S hS hM
  obtain ⟨K, hK, hK1, hdet⟩ := Spectral.draws_det P hx ν hν hP hp
  have hcount : ∀ w, ∀ i ∈ S, exits (castShore P) w i =
      (Spectral.drawSet w ∩ Spectral.countSet (outer (castShore P) i)).card :=
    fun w i _ => Spectral.total_card _ w
  refine ⟨Ground n, inferInstance, inferInstance, Spectral.drawSet, K, designated (castShore P) S,
    fun U => Spectral.countSet (outer (castShore P) U), hdet, hK, hK1,
    fun i hi => subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hi,
    ?_, rfl, hcount, ?_, ?_⟩
  · intro i hi j hj hij
    exact countSet_disjoint (L.child_sub hD (hS hi))
      (L.siblings (castShore P) hD i (hS hi) j (hS hj) hij)
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i = 0 := by
      intro i hi
      have hsub : Spectral.countSet (outer (castShore P) i) = ∅ := by
        rw [← subset_empty, ← hne]
        exact subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hi
      unfold means
      refine sum_eq_zero fun w _ => ?_
      show (Conditioned.draws P hx ν hp).mass w * (exits (castShore P) w i : ℝ) = 0
      rw [hcount w i hi, hsub, inter_empty, card_empty, Nat.cast_zero, mul_zero]
    rw [sum_eq_zero hzero] at hM
    have hp2 := (p_bounds hx ν hν hP he).1
    have hr := (range_limit hp2 (p_bounds hx ν hν hP he).2).1
    linarith
  · exact fun V lam hV hKd r hr => h S hS hM K hdet V lam hV hKd r hr

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The remaining inputs at every eligible region of positive award. -/
def RestInputsAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.RestInputs H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem detInputsAll_of_rest (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.RestInputsAll ν) : H.DetInputsAll ν := by
  intro R hR hpos hp
  obtain ⟨he, hne, _, hlt⟩ := scheduled_P R hR
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  exact Stage.detInputs_of_rest H.regionList hx ν hν hD hne hlt hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the remaining inputs** at a max-entropy limit: the determinantal
structure of `draws`, the derivative formulas, the occupancy identity and the diagonalization
are all proved. -/
theorem exteriorOpen_of_rest (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.RestInputsAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, hs⟩ := h
  exact exteriorOpen_of_det hn hc unit ⟨ν, hν, L.detInputsAll_of_rest ν hν hs⟩

end Reservations.Assembly
