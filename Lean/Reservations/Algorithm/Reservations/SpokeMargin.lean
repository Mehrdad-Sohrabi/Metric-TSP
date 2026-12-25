import Reservations.SpokeWeights
import Reservations.PairPremiumMargin

/-!
# The expensive-spoke bound (S2)

An arbitrary subset of the actual high labels from either member
may be used. Neither a bound on the pair premium nor a restriction
on the number of resulting components is needed.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1450000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A B : Piece n}
    {e : Label n} {t : ℝ} {D : Labels n}

namespace Realized
variable (Q : Realized P T)

theorem corrected_zero (hT : Greedy P.priorityKey T) (h : Q.corrected t i < 1) :
    (∑ e ∈ P.billing t i, x e) ≤ 0 := by
  have h0 : (P.bought T t i).card = 0 := by
    by_contra hn
    have k : 1 ≤ ((P.bought T t i).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (P.bought T t i).card by omega)
    unfold corrected at h
    split at h <;> linarith
  have c0 := Q.counted hT t i
  rw [h0] at c0
  have j : (P.extras T t i).card = 0 := by omega
  have a : t ≤ c (Q.plan.a i) := by
    by_contra! hs
    rw [ite_eq_left hs] at c0
    omega
  have b : t ≤ c (Q.plan.b i) := by
    by_contra! hs
    rw [ite_eq_left hs] at c0
    omega
  have alt : t ≤ c (Q.plan.alt i) :=
    le_of_not_gt fun ht => h.not_ge (Q.corrected_ge hT a (.inl ht))
  have u := Q.no_secondary hT j
  have ht := Q.total_low i t
  rw [ite_eq_right alt.not_gt,ite_eq_right b.not_gt] at u
  rw [ite_eq_right a.not_gt] at ht
  linarith only [u,ht]

theorem corrected_pair (hT : Greedy P.priorityKey T) (h : c (Q.plan.a i) < t) :
    1 ≤ Q.corrected t i := by
  have k := Q.counted hT t i
  rw [ite_eq_left h] at k
  have p : 1 ≤ ((P.bought T t i).card:ℝ) :=
    by exact_mod_cast (show 1 ≤ (P.bought T t i).card by omega)
  exact p.trans (le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl))

def componentFee (P : Schedules d hx) (i : Fin P.m) :=
  if 2 ≤ (P.step i).increase (P.site i) then (0.367:ℝ) else 0

def mateFee (t : ℝ) (i : Fin P.m) := if c (Q.plan.a i) < t then (1.37:ℝ) else 0

theorem spoke_high (hT : Greedy P.priorityKey T) (pair : P.Ends i A B)
    (sub : D ⊆ P.bills (P.topPrice i) i B) (high : ∀ e ∈ D, t ≤ c e) :
    (∑ e ∈ D, x e) ≤ Q.ψ t i + 0.367 + componentFee P i + Q.mateFee t i := by
  obtain ⟨ha,hb⟩ := pair.mem
  have hθ : (P.trial i).b ≤ 0.367 := by
    have g : (P.trial i).eligible Incidence.paperPolicy := (P.selected i).eligible
    exact g.2.1.trans (by norm_num [Incidence.paperPolicy,Column.theta])
  have hsa := P.sent_bound t ha
  have hsb := P.sent_bound (P.topPrice i) hb
  have hd := excluded_bound hb sub high
  have hD : (∑ e ∈ D, x e) ≤ P.sent (P.topPrice i) i B := mass_sub hx sub
  have au := P.cap_min ha
  have eq : P.cap i (P.U i) + P.cap i (P.V i) = P.cap i A + P.cap i B := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have hsent : P.sent t i (P.U i)+P.sent t i (P.V i) = P.sent t i A+P.sent t i B := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have h := Q.total_low i t
  rw [hsent] at h
  have fee : 0 ≤ componentFee P i := ite_nonneg (by norm_num) le_rfl
  rw [Q.corrected_eq,mateFee]
  by_cases lo : c (Q.plan.a i) < t
  · simp only [lo,ite_true] at h ⊢
    have xz : (P.trial i).z + (P.trial i).x ≤ 1 := by
      unfold Incidence.Trial.z
      linarith only [(P.nonnegative i).2.2.1]
    linarith only [h,eq,fee,hsa,hsb,hd,hθ,xz,Q.corrected_pair hT lo]
  simp only [lo,ite_false] at h ⊢
  by_cases c0 : Q.corrected t i < 1
  · linarith only [Q.corrected_nn t i,Q.corrected_zero hT c0,au,eq,fee,hD,hsb,hθ]
  by_cases c1 : Q.corrected t i < 2
  · by_cases q : (P.step i).increase (P.site i) ≤ 1
    · rcases Q.scarce_component hT pair (le_of_not_gt lo) c1 q with a|a
      · linarith only [h,eq,fee,a,hsb,hd,hθ,c0]
      · linarith only [h,eq,fee,hsa,a,hd,hθ,c0]
    · have e : componentFee P i = 0.367 := ite_eq_left (by omega)
      linarith only [h,eq,e,hsa,hsb,hd,hθ,c0]
  · linarith only [h,eq,fee,hsa,hsb,hd,hθ,c1]

end Realized
end Reservations.Bands.Schedules
