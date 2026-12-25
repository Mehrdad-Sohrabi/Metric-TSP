import Reservations.TransferLoad

/-! At most seven owners are needed to detect all distinct-slot
triple representations of one mark. The top coordinate fixes the
first owner, and either bit of that owner leaves a new fixed top. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8100

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def leader (j : J) (a : A) : J := (D.owner (D.height a)).getD j

def branch (j : J) (b : Bool) : A :=
  D.mark j + D.value (leader D j (D.mark j)) b

def twig (j : J) (b c : Bool) : J :=
  leader D j (branch D j b + D.value (leader D j (branch D j b)) c)

def bank (j : J) : Finset J :=
  insert (leader D j (D.mark j)) (univ.biUnion fun b =>
    insert (leader D j (branch D j b)) (univ.image (twig D j b)))

theorem bank_card (j : J) : (bank D j).card ≤ 7 := by
  have h (b : Bool) :
      (insert (leader D j (branch D j b)) (univ.image (twig D j b))).card ≤ 3 := by
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans (by simp)) _
  apply (card_insert_le _ _).trans
  have hb := sum_le_sum (s:=univ) (fun b _ => h b)
  have hl := card_biUnion_le.trans hb
  simp only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul] at hl
  exact Nat.add_le_add_right hl _

variable {D} {a : A} {j i k l : J} {b c e : Bool}

theorem leader_top (j : J) (t : D.Top (D.ht i) a) : leader D j a = i := by
  have top : D.Top (D.height a) a := by
    unfold System.height
    rw [dite_eq_left (show ∃ m, D.Top m a from ⟨_,t⟩)]
    exact (show ∃ m, D.Top m a from ⟨_,t⟩).choose_spec
  rw [leader,(D.owner_eq _ i).mpr (D.unique_top t top)]
  rfl

theorem ordered_bank (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht k)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) :
    i ∈ bank D j ∧ k ∈ bank D j ∧ l ∈ bank D j := by
  have hz := leader_top j (D.triple_top hk (hl.trans hk) eq)
  have hr : branch D j b = D.value k c + D.value l e := by
    rw [branch,hz,eq,add_comm _ (D.value i b),← add_assoc,double_zero,zero_add]
  have hy := leader_top j (D.repr_top c e hl hr)
  have he : twig D j b c = l := by
    rw [twig,hy,hr,add_comm _ (D.value k c),← add_assoc,double_zero,zero_add]
    exact leader_top j (D.top l e)
  unfold bank
  refine ⟨mem_insert.mpr (.inl hz.symm),mem_insert.mpr (.inr ?_),mem_insert.mpr (.inr ?_)⟩
  · exact mem_biUnion.mpr ⟨b,mem_univ _,mem_insert.mpr (.inl hy.symm)⟩
  exact mem_biUnion.mpr ⟨b,mem_univ _,mem_insert.mpr
    (.inr (mem_image.mpr ⟨c,mem_univ _,he⟩))⟩

theorem highest_bank (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (ne : k ≠ l) (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) :
    i ∈ bank D j ∧ k ∈ bank D j ∧ l ∈ bank D j := by
  rcases lt_or_gt_of_ne (show D.ht k ≠ D.ht l from fun ex => ne (D.inj ex)) with h|h
  · rw [add_comm (D.value k c)] at eq
    exact (and_congr_right fun _ => and_comm).mp (ordered_bank hl h eq)
  exact ordered_bank hk h eq

theorem triple_bank (h₁ : i ≠ k) (h₂ : i ≠ l) (h₃ : k ≠ l)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) :
    i ∈ bank D j ∧ k ∈ bank D j ∧ l ∈ bank D j := by
  have hi : D.ht i ≠ D.ht k := fun ex => h₁ (D.inj ex)
  have hk : D.ht i ≠ D.ht l := fun ex => h₂ (D.inj ex)
  have hl : D.ht k ≠ D.ht l := fun ex => h₃ (D.inj ex)
  by_cases a : D.ht k < D.ht i ∧ D.ht l < D.ht i
  · exact highest_bank a.1 a.2 h₃ eq
  by_cases b' : D.ht i < D.ht k ∧ D.ht l < D.ht k
  · rw [add_left_comm] at eq
    obtain ⟨u,v,w⟩ := highest_bank b'.1 b'.2 h₂ eq
    exact ⟨v,u,w⟩
  rw [← add_assoc,add_comm] at eq
  obtain ⟨u,v,w⟩ := highest_bank (k:=i) (l:=k) (i:=l) (by omega) (by omega) h₁ eq
  exact ⟨v,w,u⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.triple_bank
