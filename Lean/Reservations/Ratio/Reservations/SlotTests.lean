import Reservations.SlotPlan

/-!
# Sufficiency of the three types of payment inequalities
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1250000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
  {u : I → ℝ} {f : Payments J A} {x : Mask A} {s : J → Bool}

theorem invoice_four (hh : D.Distinct) (hf : D.Size f)
    (hm : D.FourMixed f) (h₄ : D.FourSlots f)
    {j : J} {a b : A} (act : x (D.mark j) = 0) (ha : D.Ordinary a)
    (hb : D.Ordinary b) (ne : a ≠ b) (eq : a+b = D.mark j)
    (hp : a ≠ D.value j true) (hv : a ≠ D.value j false)
    (ua : (D.invoice u f x s).single a) (ub : (D.invoice u f x s).single b)
    (hs : D.preferred x s a = D.preferred x s b) :
    1 ≤ (D.invoice u f x s).pairSum D j +
      (D.invoice u f x s).err a + (D.invoice u f x s).err b := by
  by_cases sa : D.slotRow a
  · obtain ⟨i,c,rfl⟩ := sa
    by_cases sb : D.slotRow b
    · obtain ⟨k,d,rfl⟩ := sb
      rw [D.invoice_pair hh,D.invoice_slot hh,D.invoice_slot hh]
      rcases lt_trichotomy (D.ht k) (D.ht i) with h|h|h
      · exact h₄ _ _ _ _ _ _ _ act h eq.symm hs
      · obtain rfl := D.inj h
        have e : c = !d := by cases c <;> cases d <;> first | rfl | exact (ne rfl).elim
        subst c
        rw [add_comm,D.partner] at eq
        obtain rfl := hh.inj eq
        cases d
        · exact (hp rfl).elim
        · exact (hv rfl).elim
      · rw [add_right_comm]
        exact h₄ _ _ _ _ _ _ _ act h (eq.symm.trans (add_comm _ _)) hs.symm
    · exact D.invoice_mixed hh hf hm act hb sb eq.symm hs ub
  by_cases sb : D.slotRow b
  · obtain ⟨i,c,rfl⟩ := sb
    rw [add_right_comm]
    exact D.invoice_mixed hh hf hm act ha sa (eq.symm.trans (add_comm _ _)) hs.symm ua
  · rw [D.invoice_pair hh,D.invoice_other sa,D.invoice_other sb]
    split_ifs <;> linarith only [(hf.range j true x s).1,(hf.range j false x s).1]

theorem invoice_five (hh : D.Distinct) (hf : D.Size f) (h₅ : D.FiveSlots f)
    {j : J} {a b c : A} (act : x (D.mark j) = 0)
    (ha : D.slotRow a) (hb : D.slotRow b) (hc : D.slotRow c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : a+(b+c) = D.mark j)
    (hs : Even (pop (D.preferred x s a)+pop (D.preferred x s b)+pop (D.preferred x s c)))
    (ua : (D.invoice u f x s).err a < 2/3) (ub : (D.invoice u f x s).err b < 2/3)
    (uc : (D.invoice u f x s).err c < 2/3) :
    0 ≤ (D.invoice u f x s).pairSum D j + (D.invoice u f x s).err a +
      (D.invoice u f x s).err b + (D.invoice u f x s).err c := by
  obtain ⟨i,r,rfl⟩ := ha
  obtain ⟨k,t,rfl⟩ := hb
  obtain ⟨l,w,rfl⟩ := hc
  simp only [D.invoice_pair hh,D.invoice_slot hh] at ua ub uc ⊢
  have live (i : J) (r : Bool) (h : f i r x s < 2/3) : x (D.mark i) = 0 :=
    Classical.byContradiction fun hn => not_lt_of_ge (hf.retained i r x s hn) h
  have hi := live i r ua
  have hk := live k t ub
  have hl := live l w uc
  apply h₅ x s j i k l r t w act ab ac bc eq.symm hi hk hl
  simpa [preferred,D.by_slot hh,hi,hk,hl] using hs

theorem invoice_local (hh : D.Distinct) (hf : D.Size f) (hm : D.FourMixed f)
    (h₄ : D.FourSlots f) (h₅ : D.FiveSlots f) : (D.invoice u f x s).Local D := by
  refine ⟨D.invoice_range hf,?_,?_,?_,?_⟩
  · intro a _ hn
    rw [D.invoice_other hn]
    split <;> norm_num
  · intro j hp hv
    have live := D.invoice_active hh hf hp hv
    simp [invoice,preferred,D.by_slot hh,live]
  · intro j a b ha hb ne eq i k hp hv
    exact D.invoice_four hh hf hm h₄ (D.invoice_active hh hf hp hv) ha hb ne eq i k
  · intro j a b c ha hb hc ab ac bc eq hp hv
    exact D.invoice_five hh hf h₅ (D.invoice_active hh hf hp hv) ha hb hc ab ac bc eq

theorem invoice_donors (hh : D.Distinct) (hu : D.UnmarkedSupport u) (hs : D.Single u)
    (hf : D.Size f) (hm : D.FourMixed f) (h₄ : D.FourSlots f) (h₅ : D.FiveSlots f) :
    D.Donors (D.invoice u f) u := by
  refine ⟨fun x s => D.invoice_local hh hf hm h₄ h₅,?_,?_,?_⟩
  · intro x s j b he
    simp [invoice,preferred,D.by_slot hh,he]
  · intro x s j b he _
    simp [invoice,preferred,D.by_slot hh,he]
  · intro x s i hi hx
    obtain ⟨k,_,ht,ho⟩ := hu i hi
    have hn : D.raw i ≠ 0 := by
      intro e
      have h := ht.2
      rw [e,map_zero] at h
      exact zero_ne_one h
    have ns : ¬ D.slotRow (D.raw i) := by
      rintro ⟨j,b,he⟩
      rw [he] at ht
      rw [(D.owner_eq _ _).mpr (D.unique_top (D.top j b) ht)] at ho
      contradiction
    have pos : D.positiveOrd u (D.raw i) ↔ 0 ≤ u i := by
      constructor
      · rintro ⟨l,e,h⟩
        have he := hs (show u l ≠ 0 from ne_of_gt h) hi e
        exact he ▸ h.le
      · exact fun h => ⟨i,rfl,lt_of_le_of_ne h (Ne.symm hi)⟩
    simp [Panel.row,invoice,D.by_other _ _ ns,D.prefer_not_slot x s ns,pos,hx,hn]
    split <;> norm_num

end Reservations.Selection.System
#print axioms Reservations.Selection.System.invoice_donors
