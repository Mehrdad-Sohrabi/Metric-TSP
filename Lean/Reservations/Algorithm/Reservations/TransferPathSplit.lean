import Reservations.TransferPathFork

/-!
# Induced sparsity from separation along an edge

A three-neighbor vertex exposes an edge separating two other
neighbors. Split the induced graph into two smaller graphs sharing
that edge and its endpoints. The base case has maximum degree two.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Paths
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {R : Display V A} {p : Mask A} {a b c d e u v : A}


namespace Density
variable {X : Type} (E : X → X → Prop) {K : Finset X}

def arcs (K : Finset X) := (K ×ˢ K).filter (fun r => E r.1 r.2)

theorem mem {a b : X} : (a,b) ∈ arcs E K ↔ a ∈ K ∧ b ∈ K ∧ E a b := by
  simp only [arcs,mem_filter,mem_product,and_assoc]

theorem cardinal (K : Finset X) :
    (arcs E K).card = ∑ x ∈ K, (K.filter (E x)).card := by
  rw [arcs,card_filter,Finset.sum_product]
  simp only [card_filter]

structure Separation (K : Finset X) where
  u : X
  v : X
  f : X → Prop
  hu : u ∈ K
  hv : v ∈ K
  adjacent : E u v
  same : ∀ a ∈ K, ∀ b ∈ K, E a b → a ≠ u → a ≠ v → b ≠ u → b ≠ v → (f a ↔ f b)
  left : ∃ a ∈ K, a ≠ u ∧ a ≠ v ∧ f a
  right : ∃ b ∈ K, b ≠ u ∧ b ≠ v ∧ ¬ f b

variable {E}
theorem split_step (s : Separation E K) (sym : ∀ a b, E a b → E b a)
    (irr : ∀ a, ¬ E a a)
    (ih : ∀ L : Finset X, L ⊂ K → 2 ≤ L.card → (arcs E L).card + 4 ≤ 3 * L.card) :
    (arcs E K).card + 4 ≤ 3 * K.card := by
  let A := K.filter fun a => a = s.u ∨ a = s.v ∨ s.f a
  let B := K.filter fun a => a = s.u ∨ a = s.v ∨ ¬s.f a
  have ne : s.u ≠ s.v := fun e => irr _ (e ▸ s.adjacent)
  have ua : s.u ∈ A := mem_filter.mpr ⟨s.hu,.inl rfl⟩
  have va : s.v ∈ A := mem_filter.mpr ⟨s.hv,.inr (.inl rfl)⟩
  have ub : s.u ∈ B := mem_filter.mpr ⟨s.hu,.inl rfl⟩
  have vb : s.v ∈ B := mem_filter.mpr ⟨s.hv,.inr (.inl rfl)⟩
  have ls : A ⊂ K := by
    obtain ⟨b,hb,bu,bv,bf⟩ := s.right
    exact ⟨filter_subset _ _,fun h => by simpa [A,bu,bv,bf] using h hb⟩
  have rs : B ⊂ K := by
    obtain ⟨a,ha,au,av,af⟩ := s.left
    exact ⟨filter_subset _ _,fun h => by simpa [B,au,av,af] using h ha⟩
  have la := ih A ls (one_lt_card.mpr ⟨s.u,ua,s.v,va,ne⟩)
  have lb := ih B rs (one_lt_card.mpr ⟨s.u,ub,s.v,vb,ne⟩)
  have cup : A ∪ B = K := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    grind only
  have cap : A ∩ B = {s.u,s.v} := by
    ext x
    have hu := s.hu
    have hv := s.hv
    simp only [A,B,mem_inter,mem_filter,mem_insert,mem_singleton]
    grind only
  have cnt := card_union_add_card_inter A B
  rw [cup,cap,card_pair ne] at cnt
  have sub : arcs E K ⊆ arcs E A ∪ arcs E B := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,e⟩ := (mem E).mp h
    have f := s.same a ha b hb e
    simp only [mem_union,mem,A,B,mem_filter]
    grind only
  have ca : 2 ≤ (arcs E A ∩ arcs E B).card := by
    apply one_lt_card.mpr
    exact ⟨(s.u,s.v),mem_inter.mpr ⟨(mem E).mpr ⟨ua,va,s.adjacent⟩,(mem E).mpr ⟨ub,vb,s.adjacent⟩⟩,
      (s.v,s.u),mem_inter.mpr ⟨(mem E).mpr ⟨va,ua,sym _ _ s.adjacent⟩,
        (mem E).mpr ⟨vb,ub,sym _ _ s.adjacent⟩⟩,fun e => ne (congrArg Prod.fst e)⟩
  have step := card_union_add_card_inter (arcs E A) (arcs E B)
  have more := card_le_card sub
  omega

theorem base (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬E a a)
    (tri : ∀ a b c, E a b → E b c → E c a → False)
    (small : ∀ a ∈ K, (K.filter (E a)).card ≤ 2)
    (n : 2 ≤ K.card) : (arcs E K).card + 4 ≤ 3 * K.card := by
  rw [cardinal]
  by_cases n4 : 4 ≤ K.card
  · have b := sum_le_sum small
    simp only [sum_const,smul_eq_mul] at b
    omega
  have symm (a b : X) : E a b ↔ E b a := ⟨sym _ _,sym _ _⟩
  by_cases n2 : K.card = 2
  · obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp n2
    by_cases h : E a b <;> simp [-sum_boole,card_filter,ne,ne.symm,irr,h,symm b a]
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp (show K.card = 3 by omega)
  have ht := tri a b c
  by_cases p : E a b <;> by_cases q : E b c <;> by_cases r : E a c <;>
    simp [-sum_boole,card_filter,ab,ab.symm,ac,ac.symm,bc,bc.symm,irr,p,q,r,symm b a,symm c b,symm c a] at ht ⊢

end Density

end Reservations.Selection.System.Transfer.Paths

#print axioms Reservations.Selection.System.Transfer.Paths.Density.split_step
