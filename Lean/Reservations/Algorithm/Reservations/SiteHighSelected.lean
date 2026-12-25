import Reservations.SiteHighMass
import Reservations.SiteLowRates

/-! # Choosing the small contact at a high site (§12)
The allocation to the large member is charged first where necessary.
All prior quantities here are the resulting effective prior incidences.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence Grid Laminar
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V v : Piece n}

def highAssigned (s : Step n) (V : Piece n) :=
  (q.highPositive s).filter fun v => 0 < q.smallRise s V v

def highTime (s : Step n) (V : Piece n) :=
  ∑ v ∈ q.highAssigned s V, q.effectivePrior s V v

theorem highAssigned_mem (hv : v ∈ q.highAssigned s V) :
    v ∈ q.contributes ∧ 0 < q.smallRise s V v :=
  ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩

theorem small_sum (hx : x ∈ subtourLP n) (s : Step n) (V : Piece n) :
    q.smallTotal s V = ∑ v ∈ q.highAssigned s V, q.smallRise s V v := by
  symm
  refine sum_subset (filter_subset _ _) fun v hv hn => ?_
  exact le_antisymm (not_lt.mp fun hr => hn (mem_filter.mpr ⟨hv,hr⟩))
    (q.high_split_nn hx s V v).2

theorem high_time_bounds (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) :
    q.smallTotal s V + q.highTime s V ≤
      ((q.highAssigned s V).card:ℝ)*(oddsQ*paperPolicy.κ₀) ∧
    ((q.highAssigned s V).card:ℝ)*(1-paperPolicy.κ₀) -
      (q.highCapacity s + (cutSum x U-2)) ≤ q.highTime s V := by
  constructor
  · rw [q.small_sum hx,highTime,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv,hr⟩ := q.highAssigned_mem hv
    exact le_sub_iff_add_le.mp (q.high_small hx hq hs h hv hr).1
  have hcap : (∑ v ∈ q.highAssigned s V, R.link U v) ≤ q.highCapacity s + (cutSum x U-2) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => R.link_nn hx _ _)).trans
      (q.high_capacity hx hs h.left)
  have hh : (∑ _v ∈ q.highAssigned s V, (1-paperPolicy.κ₀)) ≤
      ∑ v ∈ q.highAssigned s V, (q.effectivePrior s V v + R.link U v) := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv,hr⟩ := q.highAssigned_mem hv
    exact (q.high_small_contact hx hq hs h hv hr).2.1
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hh
  rw [highTime]
  linarith only [hcap,hh]

theorem high_pool_floor (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hv : v ∈ q.highAssigned s V) :
    (Sites.aStar:ℝ) < 1-paperPolicy.κ₀-q.effectivePrior s V v ∧
    1-paperPolicy.κ₀-q.effectivePrior s V v ≤ 1 ∧
    1-paperPolicy.κ₀-q.effectivePrior s V v ≤ R.link U v := by
  obtain ⟨hv,hr⟩ := q.highAssigned_mem hv
  have hh := (q.high_small hx hq hs h hv hr).1
  have hstar : (Sites.aStar:ℝ) = 1-paperPolicy.κ₀-oddsQ*paperPolicy.κ₀ := by
    change ((1-Column.k0-scQ*Column.k0:ℚ):ℝ) =
      1-(Column.k0:ℝ)-((Column.theta:ℝ)/(1-(Column.theta:ℝ)))*(Column.k0:ℝ)
    unfold scQ
    push_cast
    rfl
  have hz := paperPolicy.nonneg.trans paperPolicy.ordered
  have ht := q.prior_nonneg hx hs hv V
  have hc := (q.high_small_contact hx hq hs h hv hr).2.1
  exact ⟨by linarith only [hstar,hh,hr],by linarith only [hz,ht],by linarith only [hc]⟩

def SmallOffer (s : Step n) (U V : Piece n) (p : ℝ) : Prop :=
  (p = 0 ∧ q.highAssigned s V = ∅) ∨
    ∃ v ∈ q.highAssigned s V,
      p = 1-paperPolicy.κ₀-q.effectivePrior s V v ∧
      (Sites.aStar:ℝ) < p ∧
      (∀ B ∈ q.highAssigned s V, q.effectivePrior s V v ≤ q.effectivePrior s V B) ∧
      ∃ (A : Adjacency d) (portion : Label n → ℝ),
        A.parent = R ∧ A.U = U ∧ A.V = v ∧ ExactDirection A p portion

theorem high_offer (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) : ∃ p, q.SmallOffer s U V p := by
  rcases (q.highAssigned s V).eq_empty_or_nonempty with he|he
  · exact ⟨0,.inl ⟨rfl,he⟩⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image (q.highAssigned s V) (q.effectivePrior s V) he
  obtain ⟨hf,h1,hl⟩ := q.high_pool_floor hx hq hs h hv
  obtain ⟨hv',hr⟩ := q.highAssigned_mem hv
  have hadj := (q.high_small_contact hx hq hs h hv' hr).1
  have hu := (q.selected s hs).toAvailable
  let A : Adjacency d :=
    ⟨R,U,v,hu.sub (Step.ends_sub hu h.left),q.final_sub (mem_filter.mp hv').1,hadj⟩
  have hstar : (0:ℝ) ≤ Sites.aStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.aStar)
  obtain ⟨a,ha⟩ := exactDirection hx A (hstar.trans hf.le) h1 hl
  exact ⟨_,.inr ⟨v,hv,rfl,hf,hmin,A,a,rfl,rfl,rfl,ha⟩⟩

theorem high_offer_time {p : ℝ} (hp : q.SmallOffer s U V p) :
    ((q.highAssigned s V).card:ℝ)*(1-paperPolicy.κ₀-p) ≤ q.highTime s V := by
  rw [highTime,← nsmul_eq_mul,← sum_const]
  rcases hp with ⟨_,he⟩|⟨v,_,he,_,hmin,_⟩
  · rw [he,sum_empty,sum_empty]
  rw [he,sub_sub_cancel]
  exact sum_le_sum hmin

end Reservations.Bands.Region.Schedule
