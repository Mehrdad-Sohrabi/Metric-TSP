import Reservations.DonorLocal

/-!
# Coupling the seven shared bits

A joint success can be bounded using either one-sided histogram,
bin by bin. Dependence outside these bits is unrestricted. The totals
case also covers a complete pair when there is no representation.
-/
noncomputable section
namespace Reservations.DonorTickets
open Finset
set_option maxHeartbeats 2000000

def cell (l : List ℕ) (i : ℕ) : ℝ := ((l[i]?).getD 0 : ℕ)

theorem overlap_least {a b : List ℕ} (length : a.length = b.length)
    (f : ℕ → ℝ) (ha : ∀ i < a.length, f i ≤ cell a i)
    (hb : ∀ i < a.length, f i ≤ cell b i) :
    (∑ i ∈ range a.length, f i) ≤ (overlap a b:ℝ) := by
  induction a generalizing b f with
  | nil => simp [overlap]
  | cons x a ih =>
    cases b with
    | nil => simp at length
    | cons y b =>
      have h : a.length = b.length := by simpa using length
      have hx : f 0 ≤ (x:ℝ) := by simpa [cell] using ha 0 (by simp)
      have hy : f 0 ≤ (y:ℝ) := by simpa [cell] using hb 0 (by simp)
      have tail := ih h (fun i => f (i+1))
        (fun i hi => by simpa [cell] using ha (i+1) (by simpa using hi))
        (fun i hi => by simpa [cell] using hb (i+1) (by simpa using hi))
      rw [List.length_cons,sum_range_succ',overlap,Nat.cast_add,Nat.cast_min,add_comm]
      exact add_le_add (le_min hx hy) tail

theorem full_profile {p : Profile} (h : p.valid = true) (ha : p.counts.isEmpty = false) :
    p.counts.length = 128 ∧ p.opposite.length = 128 ∧
      ∀ i < 128, cell p.opposite i = cell p.counts (swap i) := by
  simp only [Profile.valid,ha,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
    beq_iff_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1,h.1.2,fun i hi => by unfold cell;rw [h.2 i hi]⟩

/-- Joint event split into left classes. A right incidence sees the
swapped class. Neither bound uses conditional independence. -/
def Coupled (p q : Port) (m : ℝ) : Prop :=
  if p.profile.counts.isEmpty || q.profile.counts.isEmpty then
    m ≤ p.total ∧ m ≤ q.total
  else ∃ f : ℕ → ℝ, m ≤ ∑ i ∈ range 128, f i ∧
    (∀ i < 128, f i ≤ cell p.profile.counts i) ∧
    (∀ i < 128, f i ≤ cell q.profile.counts (swap i))

theorem coupled_weight {p q : Port} {m : ℝ}
    (u : p.profile.valid = true) (v : q.profile.valid = true) (h : Coupled p q m) :
    m ≤ (p.weight q:ℝ) := by
  unfold Port.weight
  unfold Coupled at h
  split
  next z =>
    rw [if_pos z] at h
    rw [Nat.cast_min]
    exact le_min h.1 h.2
  next z =>
    rw [if_neg z] at h
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at z
    obtain ⟨hp,_,_⟩ := full_profile u z.1
    obtain ⟨_,hq,mirror⟩ := full_profile v z.2
    obtain ⟨f,bound,first,second⟩ := h
    refine bound.trans ?_
    rw [←hp]
    apply overlap_least (hp.trans hq.symm)
    · simpa only [hp] using first
    · rw [hp]
      exact fun i hi => (second i hi).trans_eq (mirror i hi).symm

theorem Charts.valid_at {T : Charts} {I : Bool} {r : Row} (h : T.has I r)
    {v : Position} (hv : v ∈ r.ports) : v.port.profile.valid = true :=
  List.all_eq_true.mp (T.checked I).profiles v.port (valid_expansion _ _ r h v hv)

end Reservations.DonorTickets
#print axioms Reservations.DonorTickets.coupled_weight
