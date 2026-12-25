import Reservations.PathPairPolicy
import Reservations.PathPairRepair

/-!
# Section 6.3, principal pair reservations at the actual parity

The tracked submultiset D is either empty or a single retained mate.
The net price keeps its descendant charge and subtracts B once for
each tracked mate, as in the global price comparison.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region Region.Step Region.Schedule Grid Paths.Global Route Paths.Pairs
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) (R : d.Region) (s : Region.Step n)

def markBalance (D : Edges n) :=
  cost (L.pairFee R) D - (Column.B:ℝ)*R.price*D.card

def pairPayment := R.price*(s.trial x).z + mateCredit R s +
  mateShare s x*((Column.B:ℝ)*R.price)

def mainAllowance :=
  (2+(Column.rho:ℝ))*R.price + (∑ e ∈ picked s, L.exactFunds e) - pairPayment R s

variable {R s}

theorem kept_mate (a : s.Available R) :
    ∃ p ∈ betweenEdges s.U s.V, ∃ D : Edges n, D ≤ {p} ∧
      c p + L.markBalance R D = L.adjustedMate R s := by
  obtain ⟨b,hb,_⟩ := find_label a.adj
  rw [adjustedMate]
  rcases le_total (L.mateTracked R s - (Column.B:ℝ)*R.price) (mateCost s c) with h|h
  · obtain ⟨p,hp,hm⟩ := (betweenEdges s.U s.V).exists_min_image
      (fun e => c e + L.pairFee R e) ⟨b,hb⟩
    refine ⟨p,hp,{p},le_rfl,?_⟩
    rw [min_eq_left h,mateTracked,mateCost,Bands.least_eq (c := fun e => c e + L.pairFee R e) hp hm]
    simp [markBalance,cost,add_sub_assoc]
  obtain ⟨p,hp,hm⟩ := (betweenEdges s.U s.V).exists_min_image c ⟨b,hb⟩
  refine ⟨p,hp,0,by simp,?_⟩
  rw [min_eq_right h,mateCost,Bands.least_eq hp hm]
  simp [markBalance,cost]

theorem even_package {p b : Label n} {G : Edges n} (a : s.Available R)
    (hx : p ∈ betweenEdges s.U s.V) (hb : b ∈ offers s.U s.C)
    (hp : Even (crossings s.U G)) :
    ∃ K : Kit n, MainKit R s G K ∧ K.1 = {p} ∧
      Charge c c x K = c p + c b * ((s.trial x).x + (s.trial x).b) := by
  refine ⟨({p},{⟨s.U,offers s.U s.C,b⟩}),?_,rfl,?_⟩
  · refine main_kit a ⟨_,a.left,_,a.right,a.adj.ne,hx⟩
      (a.C_internal s.on_left hb) hb ?_ ?_
    · rw [crossed,hit_once (incident (disjoint_uv a) hx)]
      exact hp.add_odd odd_one
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_left hi hn _ hv
    rcases mem_insert.mp hu with rfl|h'
    · exact h
    rw [mem_singleton.mp h']
    exact ((hw _ a.left).equal (hw _ a.right) hx hk).symm.trans h
  rw [charged_link,a.trial_fields.1,a.trial_fields.2,← a.mass_eq]
  rfl

theorem main_reservation (hc : IsMetric c) (a : s.Choice R) (G : Edges n) :
    ∃ (K : Kit n) (D : Edges n), MainKit R s G K ∧ D ≤ K.1 ∧ D.card ≤ 1 ∧
      (∀ p ∈ D, p ∈ betweenEdges s.U s.V) ∧
      Charge c c x K + L.markBalance R D ≤ L.mainAllowance R s := by
  obtain ⟨b,hb,hlo,hcost⟩ := L.exact_repair hc a
  have h := a.toAvailable
  have hs : 0 < R.price := d.positive _
  have eq : L.mainAllowance R s = (Column.mu:ℝ)*R.price +
      R.price*((s.trial x).x+(s.trial x).b) + L.mateBudget s + L.repairFunds s -
      mateCredit R s - mateShare s x*((Column.B:ℝ)*R.price) := by
    rw [mainAllowance,pairPayment,picked,sum_union (picked_disjoint h),mateBudget,
      repairFunds,Incidence.Trial.z,Grid.mu_eq]
    ring
  by_cases he : Even (crossings s.U G)
  · obtain ⟨p,hp,D,hD,hy⟩ := L.kept_mate h
    obtain ⟨K,hk,hpK,hcharge⟩ := even_package h hp hb he
    refine ⟨K,D,hk,hpK.symm ▸ hD,by simpa using Multiset.card_le_card hD,?_,?_⟩
    · intro e he
      rwa [Multiset.mem_singleton.mp (Multiset.mem_of_le hD he)]
    rw [eq,hcharge]
    linarith only [hy,hcost,L.mate_budget hc h]
  obtain ⟨t,ht,ht'⟩ := to_cell h s.on_right
  obtain ⟨K,hk,hcharge⟩ := odd_repair h hb ht (Nat.not_even_iff_odd.mp he)
  refine ⟨K,0,hk,by simp,by simp,by simp,?_⟩
  have h₁ : mateCredit R s ≤ L.mateBudget s := by
    have ha := sum_le_sum (s := betweenEdges s.U s.V) fun _ he => (L.mate_bounds hc h he).1
    have hm : (s.trial x).x = ∑ e ∈ betweenEdges s.U s.V, x e := h.trial_fields.1
    rw [← mul_sum,← hm,mul_comm] at ha
    exact ha
  have hn := (a.bounds hx).1
  have h₂ : mateShare s x*((Column.B:ℝ)*R.price) ≤ (s.trial x).x*R.price := rebate_le hs.le hn
  rw [eq,hcharge,show L.markBalance R 0 = 0 from by simp [markBalance,cost]]
  linarith only [ht',hcost,h₁,h₂,mul_le_mul_of_nonneg_right hlo hn]

end Reservations.Bands.Schedules
