import Reservations.SpokeOmissions
import Reservations.HighSpokes

/-!
# Paying the expensive-spoke loss in (S5)

The network indices are actual site/child incidences. Grouping by site
charges each tested contact premium to its own S2 bound. No independent
weight is assumed for the expensive contacts.
-/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules
set_option maxHeartbeats 2200000
variable {κ : Type*} {n k : ℕ} {h u : ℝ} {c x : Vec n}
    {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T : Finset (Label n)}

/-- Contacts are indexed by the site and final child. -/
structure Rows (L : d.Schedules hx) (N : Network (Fin L.m × Piece n) κ k h) (u : ℝ) where
  sites : Finset (Fin L.m)
  A : Fin L.m → Piece n
  B : Fin L.m → Piece n
  children : Fin L.m → Finset (Piece n)
  cover : ∀ i ∈ N.contacts, i.1 ∈ sites
  exact : ∀ i ∈ sites, N.contacts.filter (fun a => a.1 = i) = (children i).image (Prod.mk i)
  ends : ∀ i ∈ sites, L.Ends i (A i) (B i)
  high : ∀ i ∈ sites, 0.61 ≤ (L.trial i).z
  sub : ∀ i ∈ sites, children i ⊆ (L.step i).rest
  adjacent : ∀ i ∈ sites, ∀ V ∈ children i, (L.contactEdges i (B i) V).Nonempty
  price : ∀ i ∈ sites, ∀ V ∈ children i, N.premium (i,V) = L.contactPremium i (B i) V
  cap : ∀ i ∈ sites, ∀ V ∈ children i, N.v (i,V) ≤ (L.site i).link (B i) V
  same : ∀ i ∈ sites, L.adjustedUnit i = u

namespace Rows
variable {N : Network (Fin L.m × Piece n) κ k h} (R : Rows L N u)

def weight (i : Fin L.m) := ∑ V ∈ R.children i, N.v (i,V)
def expense (i : Fin L.m) :=
  ∑ V ∈ R.children i, min h (L.contactPremium i (R.B i) V) * N.v (i,V)

theorem grouped :
    N.useful = ∑ i ∈ R.sites, (h*R.weight i - R.expense i) := by
  rw [Network.useful,← sum_fiberwise_of_maps_to R.cover]
  apply sum_congr rfl
  intro i hi
  rw [R.exact i hi,sum_image (fun V _ W _ e => (Prod.mk.inj e).2),
    weight,expense,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun V hv => by rw [R.price i hi V hv,sub_mul]

def toll (L : d.Schedules hx) (h : ℝ) (i : Fin L.m) :=
  (L.trial i).z + Bands.ratio + h*max 0 (((L.step i).increase (L.site i):ℝ)-1)

def charges := ∑ i ∈ R.sites, toll L h i

def row (q : ℝ) (i : Fin L.m) :=
  2.70*u*(q/0.734*(R.weight i-1.101-Realized.componentFee L i) - toll L q i)

def reward (q : ℝ) := ∑ i ∈ R.sites, R.row q i

def funds (Q : Realized L T) := ∑ i ∈ R.sites, Grid.spendable Q i

theorem one_site (Q : Realized L T) (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (lo : 0.046 ≤ h) (hi : h ≤ 0.07204) {i} (he : i ∈ R.sites) :
    R.row h i ≤ 2.70*u*((h*R.weight i-R.expense i)/0.734 - h - toll L h i)
      + Grid.spendable Q i := by
  have a := Grid.spoke_funds Q hc hT (R.high i he) (R.ends i he) (R.sub i he)
    (R.adjacent i he) (fun V => N.v (i,V)) (R.cap i he) lo hi
  rw [R.same i he] at a
  unfold row expense
  linear_combination a

theorem funded (Q : Realized L T) (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (lo : 0.046 ≤ h) (hi : h ≤ 0.07204) :
    R.reward h ≤ 2.70*u*N.contribution R.sites.card R.charges +
      R.funds Q + 2.70*u*h/0.734*N.lost := by
  have a := sum_le_sum fun i he => R.one_site Q hc hT lo hi he
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,← sum_div,
    sum_const,nsmul_eq_mul,← R.grouped] at a
  unfold reward Network.contribution Network.needed charges funds
  linear_combination a

end Rows
end Reservations.Spokes
