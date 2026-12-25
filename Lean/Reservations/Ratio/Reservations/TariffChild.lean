import Reservations.PhysicalCredit
import Reservations.SmallRegion

/-!
# Testing the tariff on children from a laminar hierarchy

Reindexing by nonroot vertex sets identifies the normalized score of
each child with its physical payment divided by its own parent price.
This includes zero exterior mass, which has zero conditional mean.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def castShore (P : Shore n) := P.image Fin.castSucc

theorem cast_inj : Function.Injective (castShore (n := n)) :=
  image_injective (Fin.castSucc_injective n)

theorem root_omit (P : Shore n) : Bands.rootFree (castShore P) = P := by
  ext i
  simp [Bands.rootFree,castShore]

def listAt (P : Shore n) := (L.children (castShore P)).image Bands.rootFree

theorem from_list (hD : castShore P ∈ D) (hu : U ∈ listAt L P) :
    castShore U ∈ L.children (castShore P) ∧
      ∃ d : Candidate c x, d.P = P ∧ d.U = U ∧ L.price (castShore P) = d.s := by
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨d,hd,hv',hs,_⟩ := L.checked _ hD V hv
  have hU : Bands.rootFree V = d.U := by rw [hv']; exact root_omit _
  rw [hU]
  rw [hv'] at hv
  exact ⟨hv,d,cast_inj hd.symm,rfl,hs⟩

theorem list_image (hD : castShore P ∈ D) :
    (listAt L P).image castShore = L.children (castShore P) := by
  refine Subset.antisymm ?_ ?_
  · intro A ha
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    exact (from_list L hD hu).1
  · intro A ha
    obtain ⟨d,_,h,_,_⟩ := L.checked _ hD A ha
    exact mem_image.mpr ⟨Bands.rootFree A,mem_image_of_mem _ ha,
      Bands.lift_back (h.symm ▸ last_not_mem d.U)⟩

theorem list_disjoint (hD : castShore P ∈ D) (u) (hu : u ∈ listAt L P)
    (v) (hv : v ∈ listAt L P) (ne : u ≠ v) : Disjoint u v := by
  have h := L.siblings _ hD _ (from_list L hD hu).1 _ (from_list L hD hv).1 (cast_inj.ne ne)
  exact disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp h (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)

theorem admissible {s : Stage} {E : ℝ} (a : s.allowed E) :
    Admissible s.mix (s.penalty E) := by
  cases s
  · simp [Admissible,mix,penalty]
  · norm_num [Admissible,mix,penalty]
  · exact ⟨by simp [mix],fun _ => third_beta_bounds a.1 a.2⟩

def firstPrice (s : Stage) (E : ℝ) (x : Vec (n+1)) (Q V : Shore (n+1)) :=
  let z := mass x Q V
  (menu s.mix z (s.penalty E)).S z

def kinkPrice (s : Stage) (E : ℝ) (x : Vec (n+1)) (Q V : Shore (n+1)) :=
  let z := mass x Q V
  (menu s.mix z (s.penalty E)).K z

def breakAt (s : Stage) (E : ℝ) (x : Vec (n+1)) (Q V : Shore (n+1)) :=
  (menu s.mix (mass x Q V) (s.penalty E)).t

include hx in
theorem threshold_valid (s : Stage) (E : ℝ) (hD : castShore P ∈ D)
    (V) (hv : V ∈ L.children (castShore P)) :
    0 ≤ breakAt s E x (castShore P) V ∧ breakAt s E x (castShore P) V ≤ 1 := by
  have h : 0 ≤ mass x (castShore P) V := pairSum_nonneg hx.1 _ _
  have h1 := L.mass_le hD hv
  rcases h.eq_or_lt with h|h
  · rw [breakAt,← h]
    cases s <;> norm_num [menu,mix,mixedPlan,plainPlan,rampRow]
  · obtain ⟨a,b⟩ := menu_open s.mix (s.penalty E) h h1
    exact ⟨a.le,b.le⟩

def paidChild (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (V : Shore (n+1)) :=
  let Q := castShore P
  let r := menu s.mix (mass x Q V) (s.penalty (excess x P))
  (onRegion ν P hp).avg (fun T => L.credit hx lam_nn δ T Q V
    (r.S (mass x Q V)) (r.K (mass x Q V)) r.t) + L.allowance Λ δ Q V

def value (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (U : Shore n) :=
  if 0 < share P x U then paidChild L hx ν s P hp (castShore U) / L.price (castShore P)
  else 0

theorem actual_child (hν : IsMaxEntropyLimit ν) (hD : castShore P ∈ D)
    (he : excess x P < 2) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (castShore P)) (hρ : L.ρ = ρ)
    (hu : U ∈ listAt L P) (hd : excess x U ≤ (Column.y:ℝ))
    {s : Stage} (a : s.allowed (excess x P)) :
    0 ≤ value L hx ν s P hp U ∧
    (0 < share P x U → Payoff s.mix (s.penalty (excess x P)) (share P x U)
      (touchingGain ν P U + excess x U/2) (value L hx ν s P hp U)) := by
  obtain ⟨hv,d,rfl,rfl,hs'⟩ := from_list L hD hu
  by_cases h : 0 < share d.P x d.U
  swap
  · simp [value,h]
  have hb : 0 < d.b := h
  let Q := castShore d.P
  let V := castShore d.U
  let π := vacancy x D Q V
  let ζ := repeatRisk x D Q V
  have sd : 0 < d.s := hs.trans_eq hs'
  have ch : Chances d.b Λ π ζ := L.child_chances hD hv hx lam_nn parameter_bounds.2.1
  have ha := admissible a
  have hy : childMean d hx sd ν hp s.mix (s.penalty (excess x d.P)) π ζ ≤
      value L hx ν s d.P hp d.U := by
    rw [value,ite_eq_left h,le_div_iff₀ hs,hs',mul_comm]
    exact actual_credit d hx sd L hs' hρ ν hp ha hb
  have h0 := childMean_nn d hx sd ν hp ha hb ch
  refine ⟨h0.trans hy,fun _ => ?_⟩
  obtain ⟨j,hj,hj'⟩ := childMean_price d hx sd ν hp hν he hd ha hb ch
  exact ⟨j,hj,hj'.trans (mul_le_mul_of_nonneg_left hy (by norm_num))⟩

end Reservations.Exterior.Controls.Region.Stage
