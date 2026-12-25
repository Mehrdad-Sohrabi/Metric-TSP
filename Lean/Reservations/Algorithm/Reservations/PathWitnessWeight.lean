import Reservations.PathCoveringComparison

/-!
# Sections 6.3–6.4, actual test deficits at one ordinary witness

For any subset of the admissible tests the positive weights sum to
the deficit less the smaller of the deficit and the witness's missing
incidence. Even a witness serving both neighbours has at most one
positive test. The blocked case thus costs only one copy of f.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 2200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {T : Labels q.final.card} {J A : Finset (Piece n)}
  {U V : Piece n}

def testMass (x : Vec n) (U : Piece n) (A : Finset (Piece n)) :=
  ∑ V ∈ A, face x U V

def testShare (U : Piece n) (A : Finset (Piece n)) :=
  min (testMass x U A) (q.loss U)

def testWeight (U : Piece n) (A : Finset (Piece n)) :=
  ∑ V ∈ A, max 0 (q.testCredit U V)

theorem selected_positive (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (ha : A ⊆ q.options T J U) (hv : V ∈ A) (hp : 0 < q.testCredit U V) :
    q.testWeight U A = q.testCredit U V := by
  have hb := (mem_filter.mp hj).1
  have hc := q.credit_unique hx hb (ha hv) hp
  have h : q.testWeight U A ≤ q.prize T J U :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => le_max_left _ _)
  exact le_antisymm (h.trans_eq hc) ((le_max_right (0:ℝ) _).trans
    (single_le_sum (f := fun W => max 0 (q.testCredit U W)) (s := A)
      (fun _ _ => le_max_left _ _) hv))

theorem selected_bill (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (ha : A ⊆ q.options T J U) :
    testMass x U A ≤ q.loss U + q.testWeight U A := by
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  have hb := (mem_filter.mp hj).1
  have hl := q.loss_nn hx (q.ordinary_final ho)
  by_cases h : A = q.options T J U
  · rw [h]
    have hh := q.trial_bill (H := T) hx hb hu
    rw [ite_eq_left ho] at hh
    exact hh
  have h₁ := card_lt_card (show A ⊂ q.options T J U from ⟨ha,fun hn => h (Subset.antisymm ha hn)⟩)
  have h₂ := card_le_card (show q.options T J U ⊆ usable R.graph J U from
    fun _ h => q.options_sub h)
  rw [q.ordinary_degree hb hu ho] at h₂
  rcases (by omega : A.card = 0 ∨ A.card = 1) with he|he
  · rw [testMass,testWeight,card_eq_zero.mp he,sum_empty,sum_empty,add_zero]
    exact hl
  obtain ⟨V,rfl⟩ := card_eq_one.mp he
  rw [testMass,testWeight,sum_singleton,sum_singleton]
  exact q.face_value hl V

theorem selected_weight (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (ha : A ⊆ q.options T J U) :
    q.testWeight U A = testMass x U A - q.testShare U A := by
  have hn : 0 ≤ q.testWeight U A := sum_nonneg fun _ _ => le_max_left _ _
  have hl := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have hb := q.selected_bill hx hj hu ha
  by_cases h : ∃ V ∈ A, 0 < q.testCredit U V
  · obtain ⟨V,hv,hp⟩ := h
    have he := q.selected_positive hx hj ha hv hp
    have hh : face x U V ≤ testMass x U A :=
      single_le_sum (f := face x U) (fun _ _ => face_nn _ _ _) hv
    rw [face] at hh
    rw [testCredit] at hp he
    have ha' : q.loss U ≤ testMass x U A := by
      linarith only [hh,hp,min_le_right (1:ℝ) (pairSum x U V)]
    rw [testShare,min_eq_right ha']
    linarith only [he,hh,hb,min_le_right (1:ℝ) (pairSum x U V)]
  push Not at h
  have he : q.testWeight U A = 0 := sum_eq_zero fun V hv => max_eq_left (h V hv)
  rw [he,testShare,min_eq_left (by linarith only [he,hb] : testMass x U A ≤ q.loss U),sub_self]

theorem raw_deficit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ usable R.graph J U) :
    face x U V ≤ q.loss U + (Column.f:ℝ) + surcharge x V := by
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
  have he := (mem_filter.mp hh).2.2.2.2.1
  have h := (q.heavy hx hq (q.blocks.sub _ hj) hb hu (q.witness_neighbors hj hu ho)
    he hl hv).1
  change 1-(Column.f:ℝ)-q.loss U-surcharge x V < pairSum x U V at h
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  rw [face,sub_le_comm]
  exact le_min (by linarith only [hf,q.loss_nn hx (q.ordinary_final ho),surcharge_nn (x := x) V])
    (by linarith only [h])

theorem blocked_one (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (ha : A ⊆ q.options T J U) :
    q.testWeight U A ≤ (Column.f:ℝ) + ∑ V ∈ A, surcharge x V := by
  by_cases h : ∃ V ∈ A, 0 < q.testCredit U V
  · obtain ⟨V,hv,hp⟩ := h
    have he := q.selected_positive hx hj ha hv hp
    have hb := q.raw_deficit hx hq hj hu (q.options_sub (ha hv))
    have hs := single_le_sum (s := A) (f := surcharge x) (fun _ _ => surcharge_nn _) hv
    rw [testCredit] at he
    rw [face] at hb
    linarith only [he,hb,hs,min_le_right (1:ℝ) (pairSum x U V)]
  push Not at h
  have he : q.testWeight U A = 0 := sum_eq_zero fun V hv => max_eq_left (h V hv)
  rw [he]
  exact add_nonneg Incidence.paperPolicy.nonneg (sum_nonneg fun _ _ => surcharge_nn _)

end Reservations.Bands.Region.Schedule
