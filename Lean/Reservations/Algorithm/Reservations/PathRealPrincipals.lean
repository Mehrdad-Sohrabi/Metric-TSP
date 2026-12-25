import Reservations.PathPairReserve

/-!
# Section 6.3, the incidences of the principal retained links

Keep the same priced principal choice while recording which of its
two possible contact patterns is used. A principal pair retains just
one link. Its marked submultiset is either that link or empty.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region Region.Step Region.Schedule Grid Paths.Global Route Residual Paths.Pairs
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {R : d.Region} {s : Region.Step n}

def Region.Step.principalSet (s : Region.Step n) :=
  betweenEdges s.U s.V ∪ offers s.V s.C

theorem Region.Step.odd_recorded {t b : Label n} {G : Edges n} (a : s.Available R)
    (hb : b ∈ offers s.U s.C) (ht : t ∈ offers s.V s.C)
    (hp : Odd (crossings s.U G)) :
    ∃ K : Kit n, MainKit R s G K ∧ K.1 = {t} ∧ Charge c c x K = c t + c b * (s.trial x).b := by
  refine ⟨({t},{⟨s.U,offers s.U s.C ∪ betweenEdges s.U s.V,b⟩}),?_,rfl,?_⟩
  · refine main_kit a (a.C_internal s.on_right ht)
      (a.C_internal s.on_left hb) (mem_union_left _ hb) ?_ ?_
    · have hh := absent (disjoint_uv a) a.leftC (show t ∈ betweenEdges s.V (s.C.biUnion id) from ht)
      rw [crossed,quiet (G:={t}) (by simpa using hh),add_zero]
      exact hp
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_right ht hk _ hv
    rcases mem_insert.mp hu with rfl|h'
    · rcases mem_union.mp hi with he|he
      · exact a.uniform hw hf s.on_left he hn _ hv
      exact ((hw _ a.left).equal (hw _ a.right) he hn).trans h
    rw [mem_singleton.mp h']
    exact h
  have eq : cutEdges s.U \ (offers s.U s.C ∪ betweenEdges s.U s.V) =
      s.forbidden \ betweenEdges s.U s.V := by
    ext e
    rw [mem_sdiff,mem_union,mem_sdiff,forbidden,mem_sdiff,offers]
    tauto
  rw [charged_link,a.trial_fields.2,eq]
  rfl

namespace Schedules
variable (L : d.Schedules hx)

theorem record_principal (hc : IsMetric c) (a : s.Choice R) (G : Edges n) :
    ∃ (K : Kit n) (D : Edges n), MainKit R s G K ∧ (∃ e ∈ s.principalSet, K.1 = {e}) ∧ D ≤ K.1 ∧ D.card ≤ 1 ∧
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
    refine ⟨K,D,hk,⟨p,mem_union_left _ hp,hpK⟩,hpK.symm ▸ hD,by simpa using Multiset.card_le_card hD,?_,?_⟩
    · intro e he
      rwa [Multiset.mem_singleton.mp (Multiset.mem_of_le hD he)]
    rw [eq,hcharge]
    linarith only [hy,hcost,L.mate_budget hc h]
  obtain ⟨t,ht,ht'⟩ := to_cell h s.on_right
  obtain ⟨K,hk,htK,hcharge⟩ := odd_recorded h hb ht (Nat.not_even_iff_odd.mp he)
  refine ⟨K,0,hk,⟨t,mem_union_right _ ht,htK⟩,by simp,by simp,by simp,?_⟩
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
