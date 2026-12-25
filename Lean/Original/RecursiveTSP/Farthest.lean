import RecursiveTSP.PartnerFamilies
import RecursiveTSP.PartnerRouting

/-!
# Farthest partner tests on actual exterior plans

For each side of a fixed edge the largest admissible middle component
determines the other edge. A marked edge determines its unique bundle,
and the nonempty middle component determines which extremal shore
contains it. Consequently a single conditional tail test suffices.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap Exterior
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R T : Labels n}
    {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
    {e : Sym2 (Fin n)} {s mode : Bool} {q : ℝ}
    {links : ∀ h : ↥B.family, Link x r h.val}

/-- If mode is true, the marked edge is f. Otherwise the marked edge is g. -/
structure FarCandidate (links : ∀ h : ↥B.family, Link x r h.val) (R : Labels n)
    (e : Sym2 (Fin n)) (s mode : Bool) (q : ℝ) where
  p : Pairing x r R
  h : ↥B.family
  U : Shore n
  payer : p.f = e
  side : p.side = s
  middle : p.middleShore
  far : p.farthest
  mark : (if mode then p.f else p.g) ∈ h.val
  extremal : U = (links h).U ∨ U = (links h).V
  inside : p.S ⊂ U
  budget : (∑ a ∈ betweenEdges p.S (U \ p.S), x a) - 1 + (cutSum x U-2)/2 ≤
    (q+3*0.00025)/2

namespace FarCandidate
variable (a b : FarCandidate links R e s mode q)

theorem same : a.p.S = b.p.S ∧ a.h = b.h ∧ a.U = b.U := by
  have hf := a.payer.trans b.payer.symm
  obtain ⟨hs,hg⟩ := a.p.farthest_unique b.p a.middle b.middle a.far b.far hf
    (a.side.trans b.side.symm)
  have hh : a.h = b.h := by
    apply Subtype.ext
    by_contra hn
    have hm := a.mark
    rw [hf,hg] at hm
    exact disjoint_left.mp (B.disjoint a.h.property b.h.property hn) hm b.mark
  refine ⟨hs,hh,?_⟩
  have ha := a.extremal
  rw [hh] at ha
  obtain ⟨u,hu⟩ := a.middle.1.nonempty
  have hu₁ := a.inside.1 hu
  have hu₂ := b.inside.1 (hs ▸ hu)
  rcases ha with h | h <;> rcases b.extremal with k | k
  · exact h.trans k.symm
  · exact (disjoint_left.mp (links b.h).sep (h ▸ hu₁) (k ▸ hu₂)).elim
  · exact (disjoint_left.mp (links b.h).sep.symm (h ▸ hu₁) (k ▸ hu₂)).elim
  exact h.trans k.symm

def test (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n) :
    FarTest x μ q := by
  have he : a.p.S ∪ (a.U \ a.p.S) = a.U := union_sdiff_of_subset a.inside.1
  refine .present ((laws a.h).plan hx) a.p.S (a.U \ a.p.S) (laws a.h).inside
    a.middle.1.nonempty (sdiff_nonempty.mpr a.inside.2) ?_ ?_ ?_
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · rw [he]
    change a.U ⊆ (links a.h).U ∪ (links a.h).V
    exact a.extremal.elim (fun h => h.symm ▸ subset_union_left) (fun h => h.symm ▸ subset_union_right)
  rw [he]
  exact a.budget

theorem weight (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (ht : 2 ≤ (betweenEdges a.p.S (a.U \ a.p.S) ∩ T).card) :
    (b.test laws hx).weight hx T = ((laws a.h).plan hx).chance hx T := by
  obtain ⟨hs,hh,hu⟩ := a.same b
  rw [hs,hu] at ht
  rw [hh]
  exact ite_eq_left ht

end FarCandidate

variable (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)

open Classical in
def chosenTest (R : Labels n) (e : Sym2 (Fin n)) (s mode : Bool) (q : ℝ) : FarTest x μ q :=
  if h : Nonempty (FarCandidate links R e s mode q)
  then (Classical.choice h).test laws hx else .absent

theorem chosen_weight (a : FarCandidate links R e s mode q)
    (ht : 2 ≤ (betweenEdges a.p.S (a.U \ a.p.S) ∩ T).card) :
    (chosenTest links laws hx R e s mode q).weight hx T = ((laws a.h).plan hx).chance hx T := by
  rw [chosenTest,dite_eq_left (show Nonempty (FarCandidate links R e s mode q) from ⟨a⟩)]
  exact a.weight _ laws hx ht

def actualTests (R : Labels n) (e : Sym2 (Fin n)) : PartnerTests B r μ e where
  residual := Pairing.residualTests B r R hx e
  zeroLeft := Pairing.zeroChain r R hx e true
  zeroRight := Pairing.zeroChain r R hx e false
  farLeft := chosenTest links laws hx R e true false (edgeBudget B e)
  farRight := chosenTest links laws hx R e false false (edgeBudget B e)
  reverseLeft := chosenTest links laws hx R e true true 0.003
  reverseRight := chosenTest links laws hx R e false true 0.003
  innerLeft := Pairing.innerChain r R hx e true
  innerRight := Pairing.innerChain r R hx e false

theorem zero_fires (p : Pairing x r R) (hz : p.zeroOK) (h : (p.labels ∩ T).card = 0) :
    (actualTests links laws hx R p.f).event hx 1 T = 1 := by
  classical
  have hm : p.labels ∈ (Pairing.zeroChain r R hx p.f p.side).sets :=
    (Pairing.mem_family (hx := hx)).mpr ⟨p,hz,rfl,rfl,rfl⟩
  have hd : (Pairing.zeroChain r R hx p.f true).miss T ∨
      (Pairing.zeroChain r R hx p.f false).miss T := by
    cases hs : p.side <;> rw [hs] at hm
    · exact Or.inr ⟨_,hm,h⟩
    exact Or.inl ⟨_,hm,h⟩
  simp [PartnerTests.event,actualTests,hd]

theorem inner_fires (p : Pairing x r R) (hi : p.innerOK) (h : 2 ≤ (p.labels ∩ T).card) :
    (actualTests links laws hx R p.f).event hx 4 T = 1 := by
  classical
  have hm : p.labels ∈ (Pairing.innerChain r R hx p.f p.side).sets :=
    (Pairing.mem_family (hx := hx)).mpr ⟨p,hi,rfl,rfl,rfl⟩
  have hd : (Pairing.innerChain r R hx p.f true).many T ∨
      (Pairing.innerChain r R hx p.f false).many T := by
    cases hs : p.side <;> rw [hs] at hm
    · exact Or.inr ⟨_,hm,h⟩
    exact Or.inl ⟨_,hm,h⟩
  simp [PartnerTests.event,actualTests,hd]

theorem far_fires (a : FarCandidate links R e s false (edgeBudget B e))
    (ht : 2 ≤ (betweenEdges a.p.S (a.U \ a.p.S) ∩ T).card) :
    ((laws a.h).plan hx).chance hx T ≤ (actualTests links laws hx R e).event hx 2 T := by
  have h := chosen_weight links laws hx a ht
  simp [PartnerTests.event,actualTests]
  cases s
  · exact h.symm.le.trans (le_add_of_nonneg_left (FarTest.nonnegative _ hx T))
  exact h.symm.le.trans (le_add_of_nonneg_right (FarTest.nonnegative _ hx T))

theorem reverse_fires (a : FarCandidate links R e s true 0.003)
    (ht : 2 ≤ (betweenEdges a.p.S (a.U \ a.p.S) ∩ T).card) :
    ((laws a.h).plan hx).chance hx T ≤ (actualTests links laws hx R e).event hx 3 T := by
  have h := chosen_weight links laws hx a ht
  simp [PartnerTests.event,actualTests]
  cases s
  · exact h.symm.le.trans (le_add_of_nonneg_left (FarTest.nonnegative _ hx T))
  exact h.symm.le.trans (le_add_of_nonneg_right (FarTest.nonnegative _ hx T))

end RecursiveTSP.Retention
