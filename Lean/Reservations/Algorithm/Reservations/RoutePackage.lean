import Reservations.PathChoiceSystem

/-! # Combining reservation tests as multisets -/

noncomputable section
namespace Reservations.Route
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x w : Vec n} {G F : Edges n} {A U V : Piece n}

structure Rule (n : ℕ) where
  shore : Piece n
  menu : Labels n
  backup : Label n

def Rule.fee (c x : Vec n) (r : Rule n) :=
  c r.backup * ∑ e ∈ cutEdges r.shore \ r.menu, x e

theorem Rule.fee_nn (hc : IsMetric c) (hx : x ∈ subtourLP n) (r : Rule n) :
    0 ≤ Rule.fee c x r :=
  mul_nonneg (hc.nonneg _) (sum_nonneg fun e _ => hx.1 e)

def Rule.held (A : Piece n) (r : Rule n) :=
  r.backup ∉ cutEdges A ∨ ∃ e ∈ r.menu, e ∉ cutEdges A

abbrev Kit (n : ℕ) := Edges n × Multiset (Rule n)

def Charge (w c x : Vec n) : Kit n →+ ℝ where
  toFun K := cost w K.1 + (K.2.map (Rule.fee c x)).sum
  map_zero' := by simp [cost]
  map_add' K L := by
    simp only [Prod.fst_add,Prod.snd_add,cost_add,Multiset.map_add,Multiset.sum_add]
    ring

def Clean (K : Kit n) : Prop :=
  (∀ e ∈ K.1, ¬e.IsDiag) ∧ (∀ r ∈ K.2, ¬r.backup.IsDiag)

def Passed (A : Piece n) (K : Kit n) : Prop :=
  (∀ e ∈ K.1, e ∉ cutEdges A) ∧ ∀ r ∈ K.2, Rule.held A r

def OddAfter (G : Edges n) (K : Kit n) : Prop :=
  ∀ r ∈ K.2, Odd (crossings r.shore (G + K.1))

def Silent (G : Edges n) (K : Kit n) : Prop :=
  ∀ r ∈ K.2, ∀ e ∈ G, e ∉ cutEdges r.shore

def Flat (A U : Piece n) := ∀ u ∈ U, ∀ v ∈ U, (u ∈ A ↔ v ∈ A)

def Unifies (K : Kit n) := ∀ A, Passed A K → Flat A univ

theorem charge_eq (K : Kit n) :
    Charge w c x K = cost w K.1 + (K.2.map (Rule.fee c x)).sum := rfl

theorem crossed (U : Piece n) (G F : Edges n) :
    crossings U (G+F) = crossings U G + crossings U F := by
  rw [crossings,Multiset.filter_add,Multiset.card_add]
  rfl

theorem quiet (h : ∀ e ∈ G, e ∉ cutEdges A) : crossings A G = 0 := by
  rw [crossings,Multiset.filter_eq_nil.mpr h]
  rfl

theorem flat_of_no_cross (u v : Fin n) (h : s(u,v) ∉ cutEdges A) : (u ∈ A ↔ v ∈ A) := by
  rw [mem_cutEdges_pair] at h
  tauto

theorem no_cross_of_flat {u v : Fin n} (h : u ∈ A ↔ v ∈ A) : s(u,v) ∉ cutEdges A := by
  rw [mem_cutEdges_pair]
  tauto

theorem Flat.mono (h : Flat A U) (hs : V ⊆ U) : Flat A V :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem Flat.no_cross (h : Flat A U) {e : Label n} (he : ∀ i ∈ e, i ∈ U) :
    e ∉ cutEdges A := by
  induction e using Sym2.ind with
  | _ i j => exact no_cross_of_flat (h i (he _ <| Sym2.mem_iff.mpr (.inl rfl))
      j (he _ <| Sym2.mem_iff.mpr (.inr rfl)))

variable {K L : Kit n} {I : Type} {f : I → Kit n} {s : Finset I}

theorem clean_add : Clean (K+L) ↔ Clean K ∧ Clean L := by
  simp only [Clean,Prod.fst_add,Prod.snd_add,Multiset.mem_add,or_imp,forall_and]
  tauto

theorem passed_add : Passed A (K+L) ↔ Passed A K ∧ Passed A L := by
  simp only [Passed,Prod.fst_add,Prod.snd_add,Multiset.mem_add,or_imp,forall_and]
  tauto

theorem clean_sum (h : ∀ i ∈ s, Clean (f i)) : Clean (∑ i ∈ s, f i) := by
  simp only [Clean,Prod.fst_sum,Prod.snd_sum,Multiset.mem_sum]
  exact ⟨fun _ ⟨i,hi,he⟩ => (h i hi).1 _ he,fun _ ⟨i,hi,hr⟩ => (h i hi).2 _ hr⟩

theorem Passed.part (h : Passed A (∑ i ∈ s, f i)) {i : I} (hi : i ∈ s) : Passed A (f i) := by
  simp only [Passed,Prod.fst_sum,Prod.snd_sum,Multiset.mem_sum] at h
  exact ⟨fun _ he => h.1 _ ⟨i,hi,he⟩,fun _ hr => h.2 _ ⟨i,hi,hr⟩⟩

theorem OddAfter.seq (h : OddAfter G K) (h' : OddAfter (G+K.1) L)
    (hs : Silent L.1 K) : OddAfter G (K+L) := by
  intro r hr
  rw [Prod.fst_add,← add_assoc]
  rcases Multiset.mem_add.mp hr with hr|hr
  · rw [crossed,quiet (hs _ hr),add_zero]
    exact h _ hr
  exact h' _ hr

theorem OddAfter.parallel (h : OddAfter G K) (h' : OddAfter G L)
    (hs : Silent L.1 K) (ht : Silent K.1 L) : OddAfter G (K+L) := by
  apply h.seq _ hs
  intro r hr
  rw [add_right_comm,crossed,quiet (ht _ hr),add_zero]
  exact h' _ hr

theorem OddAfter.family (h : ∀ i ∈ s, OddAfter G (f i))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Silent (f j).1 (f i)) :
    OddAfter G (∑ i ∈ s, f i) := by
  intro r hr
  rw [Prod.snd_sum,Multiset.mem_sum] at hr
  obtain ⟨i,hi,hr⟩ := hr
  rw [Prod.fst_sum,← add_sum_erase _ _ hi,← add_assoc,crossed]
  have eq : crossings r.shore (∑ j ∈ s.erase i, (f j).1) = 0 := by
    apply quiet
    intro e he
    obtain ⟨j,hj,he⟩ := Multiset.mem_sum.mp he
    exact hs _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm r hr e he
  rw [eq,add_zero]
  exact h i hi r hr

end Reservations.Route
