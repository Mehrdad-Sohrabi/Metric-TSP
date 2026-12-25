import Reservations.TariffChild

/-!
# The physical regional hypothesis reduces to one endpoint test

Every candidate uses its scheduled tariff. The score here is exactly
the quantity occurring in the global exterior construction, in units
of the region price.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def prob (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) (U : Shore n) :=
  (Conditioned.draws P hx ν hp).avg (fun z => (total (labels P U) z:ℝ))

def scoreAt (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) :=
  regional (exitMean x ν P) (ν.probEvent (InducesTreeOn P)) (listAt L P)
    (prob hx ν P hp) (value L hx ν s P hp)

def tested (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) :=
  let Q := castShore P
  let E := excess x P
  L.endpointTests Q (Conditioned.draws P hx ν hp) (exitMean x ν P)
    (firstPrice s E x Q) (kinkPrice s E x Q) (breakAt s E x Q)

def eligible (P : Shore n) :=
  castShore P ∈ D ∧ 0 < L.price (castShore P) ∧ L.ρ = ρ ∧
  ∀ U ∈ listAt L P, excess x U ≤ (Column.y:ℝ)

theorem prob_nn (hp : 0 < ν.probEvent (InducesTreeOn P)) (U : Shore n) :
    0 ≤ prob hx ν P hp U := sum_nonneg fun z _ =>
  mul_nonneg ((Conditioned.draws P hx ν hp).nonneg z) (Nat.cast_nonneg _)

theorem share_eq (P U : Shore n) :
    share P x U = mass x (castShore P) (castShore U) := rfl

theorem charge_form (hν : IsMaxEntropyLimit ν) (hD : castShore P ∈ D)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (castShore P)) (s : Stage) :
    let Q := castShore P
    let E := excess x P
    L.price Q * scoreAt L hx ν s P hp =
      L.augmented hx lam_nn δ ν P hp
        (firstPrice s E x Q) (kinkPrice s E x Q) (breakAt s E x Q) := by
  intro Q E
  rw [scoreAt,regional,mul_left_comm]
  apply congrArg (ν.probEvent (InducesTreeOn P) / exitMean x ν P * ·)
  change L.price Q * (∑ U ∈ listAt L P, prob hx ν P hp U * value L hx ν s P hp U) =
    ∑ V ∈ L.children (castShore P), means (Conditioned.draws P hx ν hp) Q V *
      paidChild L hx ν s P hp V
  rw [← list_image L hD,sum_image cast_inj.injOn,mul_sum]
  refine sum_congr rfl fun U hu => ?_
  change L.price Q * (prob hx ν P hp U * value L hx ν s P hp U) =
    prob hx ν P hp U * paidChild L hx ν s P hp (castShore U)
  rw [value]
  split
  · rw [mul_left_comm,mul_div_cancel₀ _ hs.ne']
  · rename_i h
    have hh : prob hx ν P hp U ≤ share P x U :=
      (L.mean_interval hx hD (from_list L hD hu).1 ν hν hP hp).2
    have hz := le_antisymm (hh.trans (le_of_not_gt h)) (prob_nn hx ν hp U)
    rw [hz,zero_mul,zero_mul,mul_zero]

theorem conditional_row (hν : IsMaxEntropyLimit ν) (hD : castShore P ∈ D)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) (hs : 0 < L.price (castShore P))
    {s : Stage} (test : tested L hx ν s P hp) :
    L.Row hx lam_nn δ ν (castShore P) (L.price (castShore P)*scoreAt L hx ν s P hp) := by
  exact .inr ⟨P,rfl,hP,he,hp,_,_,_,threshold_valid L hx s _ hD,test,
    (charge_form L hx ν hν hD hP hp hs s).le⟩

include hx in
theorem eligible.nn (h : eligible L P) (U) (hu : U ∈ listAt L P) :
    0 ≤ excess x U := by
  obtain ⟨_,d,_,he,_⟩ := from_list L h.1 hu
  have hn : U.Nonempty := he ▸ d.left
  exact sub_nonneg.mpr (hx.2.2 _ (hn.image _) (fun k => last_not_mem U (k.symm ▸ mem_univ _)))

theorem score_nn (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {s : Stage} (a : s.allowed (excess x P)) :
    0 ≤ scoreAt L hx ν s P hp := by
  have p0 := (show (0:ℝ) ≤ 2 by norm_num).trans (p_bounds hx ν hν hP he).1
  refine mul_nonneg (div_nonneg hp.le p0) (sum_nonneg fun U hu =>
    mul_nonneg (prob_nn hx ν hp U) ?_)
  exact (actual_child L hx ν hν h.1 he hp h.2.1 h.2.2.1 hu (h.2.2.2 U hu) a).1

include hx in
theorem all_shares (hD : castShore P ∈ D) :
    (∑ U ∈ listAt L P, share P x U) ≤ 2+excess x P := by
  have h := L.total_mass hx hD
  rw [← list_image L hD,sum_image cast_inj.injOn] at h
  refine h.trans ?_
  unfold castShore excess
  linarith

def demandAt (s : Stage) (P : Shore n) :=
  ∑ U ∈ listAt L P, s.priceAt (share P x U)

def tollAt (mix : Bool) (P : Shore n) :=
  ∑ U ∈ listAt L P, fee mix (share P x U) (excess x U)

include hx in
theorem toll_nn (h : eligible L P) (mix : Bool) :
    0 ≤ tollAt L mix P := by
  refine sum_nonneg fun U hu => fee_nn mix ?_ (eligible.nn L hx h U hu)
  exact L.mass_le h.1 (from_list L h.1 hu).1

include hx in
theorem demand_bound (hD : castShore P ∈ D) (s : Stage) :
    demandAt L s P ≤ 2+excess x P :=
  (sum_le_sum (fun _ _ => price_le s _)).trans (all_shares L hx hD)

end Reservations.Exterior.Controls.Region.Stage
