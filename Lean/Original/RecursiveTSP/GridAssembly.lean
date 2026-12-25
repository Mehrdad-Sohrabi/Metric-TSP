import RecursiveTSP.Blocks
import RecursiveTSP.EndToEnd

/-!
# From concrete removal schedules and residual blocks to local accounts

The finite family of bundles is the union over the actual regions.
A common edge forces its region to be unique. All weighted quantities
and the joint exterior score are determined by the construction.
-/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {T : Labels n}
  {r : RootEdge n} {μ : TreeDist n (r.restrict x)} {hx : x ∈ subtourLP n}

namespace Price.Grid.Schedules
variable (P : Schedules d hx)
  (b : ∀ R : Region d, Region.Blocks (P.localPlan R) r.u₀)

def family : Finset (Labels n) := univ.biUnion fun R => (b R).keep

theorem owner_exists (h : ↥(P.family b)) : ∃ R, h.val ∈ (b R).keep := by
  obtain ⟨R,_,hm⟩ := mem_biUnion.mp h.property
  exact ⟨R,hm⟩

def owner (h : ↥(P.family b)) := (P.owner_exists b h).choose

theorem owner_mem (h : ↥(P.family b)) : h.val ∈ (b (P.owner b h)).keep :=
  (P.owner_exists b h).choose_spec

theorem owner_unique (h : ↥(P.family b)) (R : Region d) (hh : h.val ∈ (b R).keep) :
    P.owner b h = R :=
  Region.P_injective (Subset.antisymm
    ((b _).parent _ (P.owner_mem b h) hh) ((b R).parent _ hh (P.owner_mem b h)))

theorem count (R : Region d) :
    (b R).keep.card ≤ (univ.filter fun h => P.owner b h = R).card := by
  let F := univ.filter fun h => P.owner b h = R
  have hs : (b R).keep ⊆ F.image Subtype.val := by
    intro h hh
    let g : ↥(P.family b) := ⟨h,mem_biUnion.mpr ⟨R,mem_univ _,hh⟩⟩
    exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,P.owner_unique b g R hh⟩,rfl⟩
  exact (card_le_card hs).trans card_image_le

def localAccounts (hT : IsKruskal (-c) T) (hμ : IsMaxEntropyLimit μ)
    (h₀ : c r.edge = 0) : LocalAccounts c x T d r.u₀ where
  recd R := (b R).recd hx hT hμ h₀
  price _ := rfl
  mst R := R.purchase_sum T
  excess _ := rfl
  root _ := rfl
  top _ := le_rfl
  m := P.m
  p := P.p
  site := P.site
  site_price := P.site_price
  discard R := (P.localPlan R).discard
  discard_nn R := (P.localPlan R).discard_nn hx
  missed R := (P.localPlan R).missed
  local_excess R := by
    rw [P.local_sum R Removal.e]
    exact ((P.localPlan R).local_excess hx).le
  removed R := by
    rw [P.local_sum R (fun p => 4 + p.e - 2*p.z)]
    exact (P.localPlan R).removed_bound hx
  missing R := (P.localPlan R).missing hx _
  incidences R := by
    exact (le_of_eq ((P.localPlan R).Q_split (b R).Y)).trans
      ((P.localPlan R).capped_incidence hx (b R).safe)
  charges R := by
    rw [P.local_sum R Removal.e, P.local_sum R (fun p => if 0.2 ≤ p.rate then 1 else 0)]
    exact (P.localPlan R).charges hx
  family := P.family b
  owner := P.owner b
  kept := P.count b
  chosen h := (b (P.owner b h)).chosen h.val (P.owner_mem b h)

end Price.Grid.Schedules

/-- Remaining combinatorial inputs for the grid. Each recorded step
must follow the maximum-rate rule, and the same steps determine the
forest and the residual regions. -/
def ResidualConstruction : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (c x : Sym2 (Fin n) → ℝ), IsMetric c →
    ∀ hx : x ∈ subtourLP n, Hard c x → ∀ r : RootEdge n, x r.edge = 1 →
    c r.edge = 0 → Twin x r → ∀ T : Labels n, IsKruskal (-c) T →
    ∀ d : Grid c x, 0.0046*d.H ≤ 1.0046 * priceGap c x T →
    ∃ P : Grid.Schedules d hx,
      (∀ R : d.Region, Nonempty (Grid.Region.Blocks (P.localPlan R) r.u₀)) ∧
      Nonempty (Pricing.ForestPlan c x P.p)

theorem local_of_residual (h : ResidualConstruction) : LocalDecomposition := by
  intro n hn c x hc hx hard r h₁ h₀ twins T hT d hd μ hμ
  obtain ⟨P,blocks,rem⟩ := h n hn c x hc hx hard r h₁ h₀ twins T hT d hd
  let b := fun R => Classical.choice (blocks R)
  exact ⟨P.localAccounts b hT hμ h₀,fun _ => rfl,fun _ => rfl,rem⟩

theorem ratio_of_residual (h : ResidualConstruction) (route : CleanShoreRouting) :
    integralityRatio Set.univ ≤ 3 / 2 - 1 / 10 ^ 7 :=
  ratio_of_local (local_of_residual h) route

end RecursiveTSP
