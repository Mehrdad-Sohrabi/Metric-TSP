import CloudCoverCompressionExact
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A direction depends only on the Boolean matrix. Its components
have polynomial bit length in the height and width, independently
of the masses or the encoding length of the retained seeds. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

theorem member_size {α : Type} (e : α ↪ List Bool) {x : α} {L : List α} (h : x ∈ L) :
    (e x).length ≤ (encList e L).length := by
  have a := length_encList_sublist e (List.singleton_sublist.mpr h)
  simp only [encList_cons,List.length_append,length_frame,encList_nil,List.length_nil] at a
  omega

theorem list_size {α : Type} (e : α ↪ List Bool) (L : List α) {m : ℕ}
    (h : ∀ x ∈ L, (e x).length ≤ m) :
    (encList e L).length ≤ L.length * (2*m+1) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have a := h x List.mem_cons_self
    have b := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [encList_cons,List.length_append,length_frame,List.length_cons]
    rw [Nat.succ_mul L.length]
    omega

theorem unary_size (n : ℕ) : (encUnary n).length = n := by
  change (List.replicate n true).length = n
  exact List.length_replicate

theorem raw_size (q : List Bool) :
    (encList encBool q).length ≤ q.length * (2*1+1) :=
  list_size _ _ fun x _ => by cases x <;> decide

def overhead (p : ℕ) := 2*p+1+p*(2*(p*3)+1)

theorem overhead_poly : PolyBounded id overhead :=
  (((PolyBounded.const 2).mul .self).add (.const 1)).add
    (PolyBounded.self.mul (((PolyBounded.const 2).mul (PolyBounded.self.mul (.const 3))).add (.const 1)))

theorem input_bound {n p : ℕ} {L : Table} (hv : valid n L = true)
    (hp : n + L.length ≤ p) :
    (dirInputEnc (n,L.map Prod.snd)).length ≤ overhead p := by
  have h : ∀ t ∈ L.map Prod.snd, (encList encBool t).length ≤ p*3 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    have h := raw_size x.2
    rw [(valid_iff n L).mp hv x hx] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have a := list_size _ _ h
  rw [List.length_map] at a
  simp only [dirInputEnc,length_encPair,unary_size,tagsEnc,overhead]
  exact Nat.add_le_add (by omega) (a.trans (Nat.mul_le_mul_right _ (by omega)))

theorem direction_bound {d : Direction} (hd : DirectionPoly d) :
    ∃ P : ℕ → ℕ, PolyBounded id P ∧
      ∀ p n L, valid n L = true → n + L.length ≤ p →
        (linksCode (d n (L.map Prod.snd))).length + 1 ≤ P p := by
  unfold DirectionPoly at hd
  obtain ⟨a,b,h⟩ := hd.polyBounded_length.exists_le
  refine ⟨fun p => a*(overhead p+1)^b+1,
    ((PolyBounded.const a).mul ((overhead_poly.add (.const 1)).pow b)).add (.const 1),?_⟩
  intro p n L hv hp
  exact Nat.add_le_add_right ((h (n,L.map Prod.snd)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (input_bound hv hp) 1) _))) 1

theorem coef_size (q : Pivot) (i : ℕ) :
    (encNat (coef q i).1).length ≤ (linksCode q.2).length + 1 ∧
    (encNat (coef q i).2).length ≤ (linksCode q.2).length + 1 := by
  have h : (pairEnc (coef q i)).length ≤ (linksCode q.2).length + 1 := by
    by_cases he : i < q.2.length
    · rw [coef,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he,Option.getD_some]
      exact (member_size pairEnc (List.getElem_mem _)).trans (Nat.le_succ _)
    rw [coef,List.getD_eq_getElem?_getD,List.getElem?_eq_none (not_lt.mp he),Option.getD_none]
    exact Nat.succ_le_succ (Nat.zero_le _)
  simp only [pairEnc,length_encPair] at h
  omega

theorem mass_size {q : Pivot} {i M : ℕ} (hi : i < q.1.length)
    (h : ∀ x ∈ q.1, (encNat x.1.2).length ≤ M) : (encNat (wt q i)).length ≤ M :=
  h _ (cell_mem hi)

theorem revised_size {q : Pivot} {i j M N : ℕ} (hi : i < q.1.length) (hj : j < q.1.length)
    (h : ∀ x ∈ q.1, (encNat x.1.2).length ≤ M) (g : (linksCode q.2).length+1 ≤ N) :
    (encNat (revised q j i)).length ≤ M+N+1 := by
  have hi' := mass_size hi h
  have hj' := mass_size hj h
  have a := (coef_size q j).1.trans g
  have b := (coef_size q i).2.trans g
  rw [length_encNat_eq_size] at hi' hj' a b ⊢
  apply Nat.size_le.mpr
  have h₁ : wt q i * (coef q j).1 < 2^(M+N) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.size_le.mp hi') (Nat.size_le.mp a)
  have h₂ : wt q j * (coef q i).2 < 2^(M+N) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.size_le.mp hj') (Nat.size_le.mp b)
  rw [pow_succ]
  unfold revised
  omega

end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.direction_bound
#print axioms Reservations.Paper.Fair.Search.Reduce.revised_size
