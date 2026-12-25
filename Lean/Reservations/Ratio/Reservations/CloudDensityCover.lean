import Reservations.CloudDensityRank

/-! # Funding the suppressed strings by density, §6

The dual pressure bound is tested on arbitrary subsets. On passing from A
to a larger prefix, pressure increments telescope exactly, even if the
first increment is negative. This implements the weighted cut calculation
without making a choice of ordering for ties. -/
noncomputable section
namespace Reservations.Paths.Density
open Finset Column Price
set_option maxHeartbeats 2000000
variable {α : Type*} [DecidableEq α] {E A S : Finset α} {r : Finset α → ℝ}
  {l t b C P : ℝ} {D M X : α → ℝ}

def pressure (r : Finset α → ℝ) (D : α → ℝ) (S : Finset α) :=
  2*(1-(f:ℝ))*S.card - 2*r S - ∑ e ∈ S, D e

theorem pressure_add (r : Finset α → ℝ) (D : α → ℝ) (h : Disjoint A S) :
    pressure r D A + pressure (contract r A) D S = pressure r D (A ∪ S) := by
  unfold pressure contract
  rw [card_union_of_disjoint h,Nat.cast_add,sum_union h]
  ring

def Charges (E : Finset α) (D M X : α → ℝ) : Prop := ∀ e ∈ E, 0 ≤ M e ∧ 0 ≤ X e ∧
  ((X e = M e ∧ D e ≤ 3*M e) ∨ (X e ≤ 2*M e ∧ D e ≤ 2*X e))

def bill (M X p : α → ℝ) (e : α) := (qE:ℝ)*X e + (1-p e)*M e

theorem block (h : Charges A D M X) (ht : t ≤ 1)
    (he : t * A.card = r A) (p : α → ℝ)
    (hs : 2*(f:ℝ)*(1-t) - weight t * (2*(1-(f:ℝ))-2*t) ≤ C*t) :
    2*(f:ℝ)*((A.card:ℝ)-r A) ≤ C * r A + weight t * pressure r D A +
      ∑ e ∈ A, bill M X (extend A t p) e := by
  have hu : weight t * (∑ e ∈ A, D e) ≤ ∑ e ∈ A, bill M X (extend A t p) e := by
    rw [mul_sum]
    refine sum_le_sum fun e h' => ?_
    obtain ⟨hm,hx,hd⟩ := h e h'
    rw [bill,extend,ite_eq_left h']
    exact incidence ht hm hd hx
  rw [pressure,← he]
  linarith only [hu,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem decomposition (hr : RankBounds E r l b) (hl : 0 ≤ l) (hu : l ≤ 1) (hb : b ≤ 1)
    (hd : Charges E D M X)
    (hs : ∀ u : ℝ, 0 ≤ u → u ≤ b →
      2*(f:ℝ)*(1-u) - weight u * (2*(1-(f:ℝ))-2*u) ≤ C*u)
    (hp : ∀ S ⊆ E, pressure r D S ≤ P) :
    ∃ p, Base E r p ∧
    2*(f:ℝ)*((E.card:ℝ)-r E) ≤ C*r E + weight l * P + ∑ e ∈ E, bill M X p e := by
  induction E using strongInductionOn generalizing l r P with
  | _ E ih =>
    have pn : 0 ≤ P := by simpa [pressure,hr.empty] using hp ∅ (empty_subset E)
    rcases E.eq_empty_or_nonempty with h|h
    · subst E
      refine ⟨fun _ => 0, ⟨by simp,?_,by simp [hr.empty]⟩,?_⟩
      · intro S h
        rw [subset_empty.mp h,hr.empty,sum_empty]
      simpa [hr.empty] using mul_nonneg (weight_nn hu) pn
    obtain ⟨A,ha,hn,t,lo,hi,he,hm⟩ := hr.minimum h
    have hd' : Charges (E \ A) D M X := fun e h' => hd e (mem_sdiff.mp h').1
    have hp' : ∀ S ⊆ E \ A, pressure (contract r A) D S ≤ P - pressure r D A := by
      intro S h'
      rw [le_sub_iff_add_le',pressure_add _ _ (disjoint_from h')]
      exact hp _ (union_subset ha (h'.trans sdiff_subset))
    obtain ⟨p,hb',hw⟩ := ih _ (sdiff_ssubset ha hn) (hr.next ha he hm) (hl.trans lo) (hi.trans hb) hd' hp'
    refine ⟨extend A t p,hb'.join hr ha he hm (hl.trans lo) (hi.trans hb),?_⟩
    have ha' : Charges A D M X := fun e h' => hd e (ha h')
    have h₁ := block ha' (hi.trans hb) he p (hs t (hl.trans lo) hi)
    have h₂ := mul_le_mul_of_nonneg_right (decreasing lo) pn
    have h₃ : ∑ e ∈ E \ A, bill M X (extend A t p) e = ∑ e ∈ E \ A, bill M X p e :=
      sum_congr rfl fun e h' => by rw [bill,extend,ite_eq_right (mem_sdiff.mp h').2,bill]
    rw [← sum_sdiff (f:=bill M X (extend A t p)) ha,h₃,← card_decomposition ha]
    rw [contract,union_sdiff_of_subset ha] at hw
    linarith only [h₁,h₂,hw]

end Reservations.Paths.Density
