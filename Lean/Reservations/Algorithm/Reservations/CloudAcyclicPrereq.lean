import Reservations.CloudCycleBoard
import Reservations.CloudCycleSubspine
import Reservations.CloudKruskalCableOrder
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A selected cable enters before the ordinary block. The tested
member reverses exactly when its partner's anchor has already reached
the path joining its final contacts. Only in the other case do we
need that path before inserting the cable itself. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route Bands.Schedules.Realized
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i k : Fin L.m} {j : ℤ}
  {A B S F₀ : Finset (Fin L.m)} {T H : Labels (n+1)}
  {u v y : Fin (n+1)} {e : Label (n+1)} {ext : Fin L.m → Label (n+1)}

def primaryEnd (L : d.Schedules hx) (F₀ : Finset (Fin L.m)) (i : Fin L.m) :=
  if i ∈ F₀ then L.V i else L.U i

def otherEnd (L : d.Schedules hx) (F₀ : Finset (Fin L.m)) (i : Fin L.m) :=
  if i ∈ F₀ then L.U i else L.V i

theorem chosen_ends (L : d.Schedules hx) (F₀ : Finset (Fin L.m)) (i : Fin L.m) :
    L.Ends i (primaryEnd L F₀ i) (otherEnd L F₀ i) := by
  by_cases hi : i ∈ F₀
  · exact .inr ⟨ite_eq_left hi,ite_eq_left hi⟩
  exact .inl ⟨ite_eq_right hi,ite_eq_right hi⟩

def primaryPath (L : d.Schedules hx) (T : Labels (n+1)) (F₀ : Finset (Fin L.m)) (i : Fin L.m) :=
  subspine L T i (L.finalContactsAt i (primaryEnd L F₀ i))

theorem primaryPath_sub : primaryPath L T F₀ i ⊆ spine L T i := by
  apply subspine_sub
  unfold primaryEnd
  split
  · exact subset_union_right
  exact subset_union_left

def revertSide (L : d.Schedules hx) (T : Labels (n+1)) (S A : Finset (Fin L.m))
    (ext : Fin L.m → Label (n+1)) (F₀ : Finset (Fin L.m)) (i : Fin L.m) : Prop :=
  ∃ Y : L.Anchor i (otherEnd L F₀ i) (anchorMass L i),
    ∃ y ∈ Y.A, ∃ e ∈ primaryPath L T F₀ i, ∃ w ∈ e, (edgeGraph (board L T S A ext i)).Reachable y w

def prereq (L : d.Schedules hx) (T : Labels (n+1)) (S A : Finset (Fin L.m))
    (ext : Fin L.m → Label (n+1)) (F₀ : Finset (Fin L.m)) (j : ℤ) (i : Fin L.m) :=
  if i ∈ S ∧ (L.site i).level = j ∧ ¬revertSide L T S A ext F₀ i then
    front L T S j i ∪ primaryPath L T F₀ i
  else front L T S j i

theorem front_prereq : front L T S j i ⊆ prereq L T S A ext F₀ j i := by
  unfold prereq
  split
  · exact subset_union_left
  exact Subset.rfl

theorem path_prereq (hi : i ∈ S) (no : ¬revertSide L T S A ext F₀ i) :
    primaryPath L T F₀ i ⊆ prereq L T S A ext F₀ (L.site i).level i := by
  rw [prereq,ite_eq_left ⟨hi,rfl,no⟩]
  exact subset_union_right

private theorem same_component {u v : Fin (n+1)} (he : s(u,v) ∈ H) (y : Fin (n+1)) :
    (edgeGraph H).Reachable y u ↔ (edgeGraph H).Reachable y v := by
  by_cases eq : u = v
  · rw [eq]
  have path := (edgeGraph_adj.mpr ⟨he,eq⟩).reachable
  exact ⟨fun h => h.trans path,fun h => h.trans path.symm⟩

theorem board_stable (same : ∀ i, (L.site i).level = j → (i ∈ A ↔ i ∈ B))
    (lev : (L.site i).level = j) :
    board L T S A ext i = board L T S B ext i := by
  have eq : (A.filter fun k => k < i).filter (fun k => (L.site k).level = (L.site i).level) =
      (B.filter fun k => k < i).filter (fun k => (L.site k).level = (L.site i).level) := by
    ext k
    simp only [mem_filter]
    apply and_congr_left
    intro l
    exact and_congr_left' (same k (l.trans lev))
  rw [board,board,cables,cables,eq]

theorem revertSide_stable (same : ∀ i, (L.site i).level = j → (i ∈ A ↔ i ∈ B))
    (lev : (L.site i).level = j) :
    revertSide L T S A ext F₀ i ↔ revertSide L T S B ext F₀ i := by
  unfold revertSide
  rw [board_stable same lev]

theorem prereq_stable (same : ∀ i, (L.site i).level = j → (i ∈ A ↔ i ∈ B)) :
    prereq L T S A ext F₀ j = prereq L T S B ext F₀ j := by
  funext i
  by_cases lev : (L.site i).level = j
  · simp only [prereq,revertSide_stable (S:=S) (T:=T) (ext:=ext) (F₀:=F₀) same lev]
  simp only [prereq,lev,false_and,and_false,ite_false]

theorem prereq_mono : Monotone (prereq L T S A ext F₀ j) := by
  intro i k le
  obtain rfl|lt := le.eq_or_lt
  · exact Subset.rfl
  apply Subset.trans _ front_prereq
  unfold prereq
  split
  · rename_i h
    apply union_subset (front_mono le)
    intro e he
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨h.1,lt,h.2.1⟩,
      primaryPath_sub he⟩)
  exact front_mono le

private theorem earlier_member (hk : k ∈ A) (lt : k < i)
    (lev : (L.site k).level = (L.site i).level) (eq : ext k = e) :
    e ∈ board L T S A ext i :=
  mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨hk,lt⟩,lev⟩,eq⟩)

private theorem not_meet_const
    (Y : L.Anchor i (otherEnd L F₀ i) (anchorMass L i)) (hy : y ∈ Y.A)
    (he : s(u,v) ∈ prereq L T S A ext F₀ (L.site i).level i) :
    (edgeGraph (board L T S A ext i)).Reachable y u ↔
    (edgeGraph (board L T S A ext i)).Reachable y v := by
  have same (h : s(u,v) ∈ front L T S (L.site i).level i) :
      (edgeGraph (board L T S A ext i)).Reachable y u ↔
      (edgeGraph (board L T S A ext i)).Reachable y v :=
    same_component (mem_union_left _ h) y
  unfold prereq at he
  split at he
  · rename_i ok
    rcases mem_union.mp he with h|h
    · exact same h
    exact iff_of_false
      (fun r => ok.2.2 ⟨Y,y,hy,_,h,u,Sym2.mem_mk_left _ _,r⟩)
      (fun r => ok.2.2 ⟨Y,y,hy,_,h,v,Sym2.mem_mk_right _ _,r⟩)
  exact same he

theorem prereq_order (C : PathCuts L T S) (sub : A ⊆ S)
    (ends : ∀ i ∈ A, EndsAt L i (ext i)) (F₀ : Finset (Fin L.m)) :
    CableOrder L T A ext 0.025 (prereq L T S A ext F₀) where
  lo := fun _ _ => front_lo.trans front_prereq
  hi := by
    intro j i
    unfold prereq
    split
    · rename_i h
      apply union_subset front_hi
      rw [← h.2.1]
      exact subspine_tree
    exact front_hi
  mono := fun _ => prereq_mono
  cut := by
    intro i hi
    obtain ⟨X,Y,u,hu,v,hv,eq⟩ := ends i hi
    have no := board_separated C sub ends (sub hi) X Y hu hv
    by_cases h : i ∈ F₀
    · have test : ∃ Z : L.Anchor i (otherEnd L F₀ i) (anchorMass L i), u ∈ Z.A := by
        rw [otherEnd,ite_eq_left h]
        exact ⟨X,hu⟩
      obtain ⟨Z,hZ⟩ := test
      refine ⟨(edgeGraph (board L T S A ext i)).Reachable u,⟨u,v,eq,.refl _,no⟩,
        fun _ _ he => not_meet_const Z hZ he,?_⟩
      intro k hk lt lev a b eq
      exact same_component (earlier_member hk lt lev eq) u
    have test : ∃ Z : L.Anchor i (otherEnd L F₀ i) (anchorMass L i), v ∈ Z.A := by
      rw [otherEnd,ite_eq_right h]
      exact ⟨Y,hv⟩
    obtain ⟨Z,hZ⟩ := test
    refine ⟨(edgeGraph (board L T S A ext i)).Reachable v,
      ⟨v,u,eq.trans Sym2.eq_swap,.refl _,fun r => no r.symm⟩,
      fun _ _ he => not_meet_const Z hZ he,?_⟩
    intro k hk lt lev a b eq
    exact same_component (earlier_member hk lt lev eq) v

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.prereq_order
