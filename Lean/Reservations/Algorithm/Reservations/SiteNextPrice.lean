import Reservations.SiteMixed
/-!
# Price of a simultaneous family, with deactivations (§12.5)

For every forward choice, each inactive connector gives its displaced
edge back. The original reservation income is charged once, including at
the active sites. The surplus at those sites can be retained.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open TSPGap Finset Classical RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 3400000
set_option maxRecDepth 9500
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}

def oldIncome (P : Plan n M) (x d : Vec n) (j : Fin M) :=
  both (P.rate x j) (d (P.alt j)) (d (P.a j)) (d (P.b j))

def oldPrice (P : Plan n M) (x d : Vec n) :=
  cost d P.full - ∑ j, P.oldIncome x d j

namespace SiteData
def surplus (D : SiteData P m k) (x d : Vec n) (t : Terms k) (l : Fin k) :=
  d (P.b (D.site l)) - P.oldIncome x d (D.site l) - t.u l * (1 - t.z l)

theorem surplus_nonneg (D : SiteData P m k) (x d : Vec n) (t : Terms k) (l : Fin k)
    (low : t.u l ≤ d (P.b (D.site l))) (alt : t.u l ≤ d (P.alt (D.site l)))
    (rate : t.z l = P.rate x (D.site l)) (high : t.z l ≤ 1) :
    0 ≤ D.surplus x d t l := by
  have h : P.oldIncome x d (D.site l) ≤ save (t.z l) (d (P.alt (D.site l))) (d (P.b (D.site l))) := by
    rw [rate]
    exact min_le_right _ _
  have p := mul_le_mul_of_nonneg_left (le_min low alt) (sub_nonneg.mpr high)
  unfold surplus
  unfold save at h
  linarith only [h,p]

theorem start_cost (D : SiteData P m k) (d : Vec n) (a : Fin k → Action) :
    cost d (D.start a) + (∑ l, if l ∈ activeOf a then d (D.e l) else 0) =
      cost d P.G := by
  have h : ∀ s : Finset (Fin k),
      cost d (∑ l ∈ s, D.offE l (a l)) + (∑ l ∈ s, if l ∈ activeOf a then d (D.e l) else 0) =
        ∑ l ∈ s, d (D.e l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [cost]
    | @insert l s hl ih =>
      rw [sum_insert hl,sum_insert hl,sum_insert hl,cost_add,add_add_add_comm,ih]
      congr 1
      cases eq : a l <;> simp [eq,offE,activeOf,cost]
  rw [D.split,cost_add,cost_copies,start,cost_add,add_assoc,h]
end SiteData

namespace SiteValidMix
variable (V : SiteValidMix D)
include V

theorem price_split (f : Fin M → ℝ) :
    (∑ i, f i) = (∑ j, f (D.ord j)) + ∑ l, f (D.site l) := by
  have u : (univ : Finset (Fin M)) = (univ.image D.ord) ∪ (univ.image D.site) := by
    ext i
    simpa only [mem_univ,mem_union,mem_image,true_and,true_iff] using V.cover i
  have sep : Disjoint (univ.image D.ord) (univ.image D.site) := by
    rw [disjoint_left]
    rintro i hi hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,eq⟩ := mem_image.mp hk
    exact D.apart j l eq.symm
  rw [u,sum_union sep,sum_image D.mono.injective.injOn,sum_image D.anti.injective.injOn]

theorem benchmark_exact (x d : Vec n) (t : Terms k) (a : Fin k → Action) :
    (V.orders a).benchmark x d t + (∑ l, D.surplus x d t l) +
      (∑ l, if l ∈ activeOf a then d (D.e l) - t.u l * (1 + t.w l) else 0) =
        P.oldPrice x d := by
  have act : (∑ l, if l ∈ activeOf a then d (D.e l) - t.u l * (1 + t.w l) else 0) =
      (∑ l, if l ∈ activeOf a then d (D.e l) else 0) -
      ∑ l, if l ∈ activeOf a then t.u l * (1+t.w l) else 0 := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun l _ => by split <;> simp
  rw [act]
  change cost d (D.start a + copies univ (fun j => P.a (D.ord j)) +
        copies univ (fun j => P.b (D.ord j))) - (∑ j, P.oldIncome x d (D.ord j)) +
      (∑ l, (d (P.a (D.site l)) + t.u l*(1-t.z l) +
        if l ∈ activeOf a then t.u l*(1+t.w l) else 0)) + _ + _ = _
  rw [oldPrice,full,cost_add,cost_add,cost_copies,cost_copies,cost_add,cost_add,
    cost_copies,cost_copies,V.price_split (fun i => d (P.a i)),
    V.price_split (fun i => d (P.b i)),V.price_split (P.oldIncome x d)]
  simp only [SiteData.surplus,sum_add_distrib,sum_sub_distrib]
  linarith only [D.start_cost d a]

theorem benchmark_bound (x d : Vec n) (t : Terms k) (a : Fin k → Action)
    (displace : ∀ l, t.u l * (1+t.w l) ≤ d (D.e l)) :
    (V.orders a).benchmark x d t ≤ P.oldPrice x d - ∑ l, D.surplus x d t l := by
  apply le_sub_iff_add_le.mpr
  rw [← V.benchmark_exact x d t a]
  exact le_add_of_nonneg_right (sum_nonneg fun l _ => ite_nonneg
    (sub_nonneg.mpr (displace l)) le_rfl)
end SiteValidMix
end Reservations.Incidence.Plan
#print axioms Reservations.Incidence.Plan.SiteValidMix.benchmark_bound
