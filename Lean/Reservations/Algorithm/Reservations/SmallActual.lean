import Reservations.TariffSum

/-!
# Physical small-excess rows with both tariffs

The conditional means and the increase of internal incidence are those
of the sampled tree law. At zero mass the corresponding summand is
zero, regardless of the point at which the tariff changes slope.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def early (mix : Bool) := if mix then Stage.combined else Stage.ordinary

theorem early_allowed (m : Bool) {e : ℝ} (he : e ≤ 0.020) :
    (early m).allowed e := by cases m <;> simp [early,allowed] <;> linarith

theorem losses (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    (∑ U ∈ listAt L P, (share P x U-prob hx ν P hp U)) ≤ 2+excess x P-exitMean x ν P := by
  have sub (U) (hu : U ∈ listAt L P) : U ⊆ P := by
    obtain ⟨d,rfl,rfl⟩ := available L h.1 U hu
    exact d.sub
  have hd (U) (hu : U ∈ listAt L P) : labels P U ⊆ cutEdges (P.image Fin.castSucc) :=
    outer_in_cut (image_subset_image (sub _ hu))
  have dis (U) (hu : U ∈ listAt L P) (V) (hv : V ∈ listAt L P) (ne : U ≠ V) :
      Disjoint (labels P U) (labels P V) :=
    outer_apart (image_subset_image (sub U hu))
      (L.siblings _ h.1 _ (from_list L h.1 hu).1 _ (from_list L h.1 hv).1 (cast_inj.ne ne))
  refine le_trans ?_ (Score.lost_mass P hx ν hν hP hp _ _ hd dis)
  refine sum_le_sum fun U hu => ?_
  have he : lpCost (indicator (labels P U)) x = share P x U :=
    L.mass_eq h.1 (from_list L h.1 hu).1
  rw [he]; exact le_rfl

include hx in
theorem touched (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (he : excess x P < 2) (U) (hu : U ∈ listAt L P) :
    0 ≤ touchingGain ν P U ∧ 2*touchingGain ν P U ≤ excess x P := by
  obtain ⟨d,rfl,rfl⟩ := available L h.1 U hu
  obtain ⟨a,b,_⟩ := repair_mean hx ν hν _ _ d.sub d.right he
  exact ⟨a,by linarith only [b]⟩

theorem early_sum (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.020) (m : Bool) :
    demandAt L (early m) P ≤ 3/4*smallRate m*earlyRate m*scoreAt L hx ν (early m) P hp+
      earlyPrice (excess x P)+tollAt L m P := by
  let E := excess x P
  let p := exitMean x ν P
  let ξ := 2+E-p
  let S := listAt L P
  let s := early m
  let Y := value L hx ν s P hp
  have he2 : excess x P < 2 := by linarith
  have hx' : ξ ≤ E/2 := by
    unfold ξ E p
    linarith only [(attachment_interval hx ν hν P hP he2).1]
  have hs := early_allowed m he
  have hz (U) (hu : U ∈ S) : share P x U ≤ 1 := L.mass_le h.1 (from_list L h.1 hu).1
  have hm (U) (hu : U ∈ S) : 0 ≤ prob hx ν P hp U ∧ prob hx ν P hp U ≤ share P x U :=
    ⟨prob_nn _ _ _ _,(L.mean_interval hx h.1 (from_list L h.1 hu).1 ν hν hP hp).2⟩
  have hu (U) (hU : U ∈ S) : 0 ≤ excess x U ∧ excess x U ≤ (Column.y:ℝ) :=
    ⟨eligible.nn L hx h U hU,h.2.2.2 U hU⟩
  have hc (U) (hU : U ∈ S) :=
    actual_child L hx ν hν h.1 he2 hp h.2.1 h.2.2.1 hU (hu U hU).2 hs
  have hf (U) (hU : U ∈ S) (hz : 0 < share P x U) :
      Payoff m (smallPenalty m) (share P x U) (touchingGain ν P U + excess x U/2) (Y U) := by
    have h1 := (hc U hU).2 hz
    cases m <;> exact h1
  have hq := small_sum m S (share P x) (excess x) (touchingGain ν P) (prob hx ν P hp) Y
    (excess_nn hx P hP) he (internal_probability hx ν P hP) hx'
    (all_shares L hx h.1) (losses L hx ν hν h hP hp) hz hm hu (touched L hx ν hν h he2)
    (touching_gain_sum hx ν hν P hP he2 S (list_disjoint L h.1)) (fun i hi => (hc i hi).1) hf
  have hp' : 2+excess x P-ξ = exitMean x ν P := by unfold ξ p E; ring
  rw [hp'] at hq
  cases m <;> exact hq

end Reservations.Exterior.Controls.Region.Stage
