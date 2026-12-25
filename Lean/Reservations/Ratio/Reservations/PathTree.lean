import Reservations.PathLine

/-!
# Restoration data from a stable choice
Take all labels to each surviving destination. The only lost targets
come from the designated ends of doubly selected soft edges.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem.Line
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1300000

variable {P : Problem} {L : Layout P} {n m : ℕ} {i j p : ℕ} {A : Finset ℕ} {e : Label n}
  (B : Line L n) {c x : Vec n}

def linksTo (i : ℕ) (D : Finset ℕ) :=
  D.biUnion (fun j => betweenEdges (B.cell i) (B.cell j))

theorem at_target {D : Finset ℕ} :
    e ∈ B.linksTo i D ↔ ∃ j ∈ D, Links (B.cell i) (B.cell j) e := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
    exact ⟨j,hj,(mem_filter.mp he).2⟩
  · rintro ⟨j,hj,he⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,he⟩⟩

def strings (h : P.stable A) : Strings ℕ (B.kept A) where
  chosen := A
  cell := B.cell
  pos := id
  next := L.next
  targets := L.usable A
  reserved := B.reserve
  allowed := fun i => B.linksTo i (L.usable A i)
  pieces := by
    intro p u hu v hv
    refine (B.pieces p u hu v hv).mono ?_
    intro a b hab
    exact ⟨Multiset.mem_add.mpr (.inl hab.1),hab.ne⟩
  disjoint := B.disjoint
  successor := fun i hi => B.successor (h.1 hi)
  available := fun i hi => B.at_target.mpr ⟨L.next i,L.next_member h hi,B.successor (h.1 hi)⟩
  positions := fun _ _ _ he => B.at_target.mp he
  oriented := fun _ hi _ hb => L.points _ (h.1 hi) _ (mem_filter.mp hb).1
  chain_edges := by
    intro i hi b hb p h₁ h₂
    have hdir := L.points _ (h.1 hi) _ (mem_filter.mp hb).1
    have hp := B.path _ (h.1 hi) _ (mem_filter.mp hb).1 p (by omega) (by omega)
    by_cases he : p ∈ A.image L.slot
    · obtain ⟨j,hj,hj'⟩ := mem_image.mp he
      refine .inr ⟨j,hj,?_⟩
      have hs := L.step (h.1 hj)
      unfold Layout.slot at hj'
      simp only [id_eq]
      omega
    exact .inl ⟨B.label p,Multiset.mem_add.mpr (.inr (mem_copies.mpr
      ⟨p,mem_sdiff.mpr ⟨hp,he⟩,rfl⟩)),B.links p hp⟩
  confined := fun _ hi _ hb _ hj h' _ hk => L.confined h hi hb hj h' hk
  designated := fun _ hi _ hj he => L.one_direction h hi hj he

def unblocked (h : P.stable A)
    (he : ∀ i ∈ A, Even (crossings (B.cell i) B.fixed)) : (B.strings h).Unblocked where
  base := B.fixed + copies (B.outside A) B.label
  pred := B.predecessor
  back := L.back
  retained := B.predecessor_split h
  even := fun _ hi => B.base_even h hi (he _ hi)
  adjacent := by
    intro i hi
    have hs := L.pred_step (h.1 hi) (B.interior i (h.1 hi)).1
    change length i (L.back i) = 1
    unfold length
    omega
  predecessor := fun _ hi => B.previous (h.1 hi)
  independent := fun _ hi _ hj hn => L.separated h hi hj hn

theorem visit (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (h : P.stable A) (he : ∀ i ∈ A, Even (crossings (B.cell i) B.fixed))
    (hf : ∀ e ∈ B.whole, ¬ e.IsDiag) (hconn : (support B.whole).Connected) :
    TourAt c (cost c B.whole + lpCost c x / 2 -
      ∑ i ∈ A, (B.strings h).saving c x i) := by
  have hwhole := B.reserve_split h
  rw [hwhole] at hf hconn ⊢
  exact (B.strings h).tour hn hc hx (B.unblocked h he)
    (fun e he => hf e (Multiset.mem_add.mpr (.inl he))) hconn

end Reservations.Paths.Polygon.Problem.Line
