import Reservations.DetWiring

/-!
# The remaining inputs, for positive semidefinite contraction kernels only

`Stage.RestInputs` asks for the rest of `TrialInputs` for every determinantal kernel of `draws`.
`RestInputsPSD` asks only for kernels that are positive semidefinite contractions (as produced by
`Spectral.draws_det`), so that `Spectral.draws_top_nonempty` can supply the largest trial `t₁`
(`λ_{t₁} ≥ 1 + M − p`) inside the proof of the rest.

* `Stage.RestInputsPSD`, `Stage.detInputs_of_restPSD`;
* `Schedules.RestInputsPSDAll`, `Schedules.detInputsAll_of_restPSD`;
* `Assembly.exteriorOpen_of_restPSD`.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- The rest of `TrialInputs` for every positive semidefinite contraction kernel of `draws` and
every orthogonal diagonalization of its designated block. -/
def RestInputsPSD (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∀ K : Matrix (Ground n) (Ground n) ℝ,
      Spectral.Determinantal (Conditioned.draws P hx ν hp) Spectral.drawSet K →
      K.PosSemidef → (1 - K).PosSemidef →
    ∀ (V : Matrix (designated (castShore P) S) (designated (castShore P) S) ℝ)
      (lam : designated (castShore P) S → ℝ), Vᵀ * V = 1 →
      Spectral.sub K (designated (castShore P) S) = V * Matrix.diagonal lam * Vᵀ →
      ∀ r : Shore (n+1) → ℝ,
        (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
        SpectralRest hx ν s P hp S r lam
          (Spectral.wts (designated (castShore P) S)
            (fun U => Spectral.countSet (outer (castShore P) U)) V lam
            (means (Conditioned.draws P hx ν hp) (castShore P)))

/-- **The determinantal inputs from the remaining inputs** (PSD kernels only). -/
theorem detInputs_of_restPSD {s : Stage} {P : Shore n} (hν : IsMaxEntropyLimit ν)
    (hD : castShore P ∈ D) (hP : P.Nonempty) (he : excess x P < 2)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (h : RestInputsPSD L hx ν s P hp) :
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
  · exact fun V lam hV hKd r hr => h S hS hM K hdet hK hK1 V lam hV hKd r hr

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The remaining inputs (PSD kernels only) at every eligible region of positive award. -/
def RestInputsPSDAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.RestInputsPSD H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem detInputsAll_of_restPSD (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.RestInputsPSDAll ν) : H.DetInputsAll ν := by
  intro R hR hpos hp
  obtain ⟨he, hne, _, hlt⟩ := scheduled_P R hR
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  exact Stage.detInputs_of_restPSD H.regionList hx ν hν hD hne hlt hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the remaining inputs** (PSD kernels only) at a max-entropy
limit. -/
theorem exteriorOpen_of_restPSD (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.RestInputsPSDAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, hs⟩ := h
  exact exteriorOpen_of_det hn hc unit ⟨ν, hν, L.detInputsAll_of_restPSD ν hν hs⟩

end Reservations.Assembly
