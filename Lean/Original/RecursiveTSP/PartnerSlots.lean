import RecursiveTSP.Farthest
import RecursiveTSP.CleanPart
import RecursiveTSP.CleanWeight
import RecursiveTSP.OddShore

/-!
# The paying partner

The interface containing g either pays at g on the nearest zero test,
pays at a farthest partner, or uses the interior upper tail. The reverse
orientation always uses a different edge or a different test. Each slot
therefore sees at most one interface.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap Exterior CleanLabels Classification
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R T I J : Labels n}
    {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
    {e : Sym2 (Fin n)} {links : ∀ h : ↥B.family, Link x r h.val}
    {laws : ∀ h, BoundaryLaw μ (links h).data} {hx : x ∈ subtourLP n}
    {p : Pairing x r R}

namespace Pairing

open Classical in
def slot (p : Pairing x r R) (T : Labels n) : Sym2 (Fin n) × Fin 5 :=
  if (p.flip.labels ∩ T).card = 0 then (p.g,1)
  else if p.farthest then (p.f,2)
  else if p.flip.farthest then (p.g,3)
  else (p.f,4)

theorem slot_mem (p : Pairing x r R) (T : Labels n) :
    (p.slot T).1 ∈ cutEdges p.S ∩ R ∧ (p.slot T).2 ≠ 0 := by
  unfold slot
  split
  · exact ⟨p.flip.member, by norm_num⟩
  split
  · exact ⟨p.member,by norm_num⟩
  split
  · exact ⟨p.flip.member,by norm_num⟩
  exact ⟨p.member,by norm_num⟩

theorem slot_ne (p : Pairing x r R) (T : Labels n) : p.slot T ≠ p.flip.slot T := by
  classical
  have hf : p.f ≠ p.g := p.pair.diff
  have hg : p.g ≠ p.f := hf.symm
  have h₁ : p.flip.f = p.g := rfl
  have h₂ : p.flip.g = p.f := rfl
  simp only [slot,flip_flip,h₁,h₂]
  split_ifs <;> simp [hf,hg]

def slotEvent (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (p : Pairing x r R) (T : Labels n) : ℝ :=
  (actualTests links laws hx R (p.slot T).1).event hx (p.slot T).2 T

/-- The upper-tail choice after ruling out a zero on side g. -/
theorem slot_tail (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (p : Pairing x r R) (hp : p.middleShore) (h : ↥B.family)
    (hg : p.g ∈ h.val) {U : Shore n} (hu : U = (links h).U ∨ U = (links h).V)
    (hs : p.S ⊂ U)
    (hbudget : (∑ a ∈ betweenEdges p.S (U \ p.S), x a) - 1 + (cutSum x U-2)/2 ≤
      (edgeBudget B p.f+3*0.00025)/2)
    (hbudget' : ¬p.farthest → (∑ a ∈ betweenEdges p.S (U \ p.S), x a) - 1 +
      (cutSum x U-2)/2 ≤ (0.003+3*0.00025)/2)
    (hne : (p.flip.labels ∩ T).card ≠ 0) (ht : 2 ≤ (betweenEdges p.S (U \ p.S) ∩ T).card)
    (hm : 2 ≤ (p.labels ∩ T).card) :
    ((laws h).plan hx).chance hx T ≤ slotEvent links laws hx p T := by
  classical
  unfold slotEvent
  by_cases hf : p.farthest
  · rw [show p.slot T = (p.f,2) by simp [slot,hne,hf]]
    exact far_fires links laws hx
      (⟨p,h,U,rfl,rfl,hp,hf,hg,hu,hs,hbudget⟩ : FarCandidate links R p.f p.side false _) ht
  by_cases hg' : p.flip.farthest
  · rw [show p.slot T = (p.g,3) by simp [slot,hne,hf,hg']]
    exact reverse_fires links laws hx
      (⟨p.flip,h,U,rfl,rfl,hp,hg',hg,hu,hs,hbudget' hf⟩ :
        FarCandidate links R p.g p.flip.side true _) ht
  rw [show p.slot T = (p.f,4) by simp [slot,hne,hf,hg']]
  dsimp only
  rw [inner_fires links laws hx p (p.inner_of_neither hp hf hg' hx) hm]
  exact (((laws h).plan hx).chance_bounds hx T).2

end Pairing

/-- One marked interface, paid using its reference edge g. -/
structure ActivePart (links : ∀ h : ↥B.family, Link x r h.val)
    (p : Pairing x r R) where
  h : ↥B.family
  A : Shore n
  U : Shore n
  V : Shore n
  orient : (A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
    (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)
  edge : p.g ∈ h.val
  small : Small x r p.S
  middle : p.middleShore
  sub : p.S ⊂ U
  mass : 0.991375 ≤ pairSum x p.S V
  fullU : full U R
  fullV : full V R
  zero : p.flip.zeroOK ∨ A ⊆ p.S
  budget : (∑ a ∈ betweenEdges p.S (U \ p.S), x a) - 1 + (cutSum x U-2)/2 ≤
    (edgeBudget B p.f+3*0.00025)/2

/-- Payment and LP mass bound of the interface assigned to g. -/
structure CoveredPart (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (p : Pairing x r R) (T J : Labels n) : Prop where
  mass : (∑ e ∈ J ∩ B.marked, x e) ≤ 1.003
  support : ∀ e ∈ J, cleanDiscount links laws hx T e ≠ 0 →
    cleanDiscount links laws hx T e ≤ beta * x e * Pairing.slotEvent links laws hx p T

theorem CoveredPart.unmarked (hd : Disjoint J B.marked) :
    CoveredPart links laws hx p T J :=
  ⟨by rw [disjoint_iff_inter_eq_empty.mp hd,sum_empty]; norm_num,fun _ he hn => (hn (unmarked_zero links laws hx (disjoint_left.mp hd he) T)).elim⟩

/-- Assemble both orientations, allowing either one to be unmarked. -/
def coverParts (p : Pairing x r R) (hf : p.residualOK B) (hg : p.flip.residualOK B)
    (hi : CoveredPart links laws hx p.flip T I) (hj : CoveredPart links laws hx p T J)
    (hr : (∑ e ∈ cutEdges p.S \ (I ∪ J), x e) ≤ 0.017+1.5*0.00025) :
    PartnerCover (actualTests links laws hx R) hx p.S R T (cleanDiscount links laws hx T) where
  frontier := ⟨p.f,p.g,p.labels,p.flip.labels,p.member,p.flip.member,p.in_residual hf hx,
    p.flip.in_residual hg hx,p.partition,p.disjoint⟩
  remainder := cutEdges p.S \ (I ∪ J)
  residual := hr
  groups f i := if (f,i) = p.slot T then J ∩ B.marked else
    if (f,i) = p.flip.slot T then I ∩ B.marked else ∅
  mass := by
    intro f _ i _
    split
    · exact hj.mass
    split
    · exact hi.mass
    simp
    norm_num
  support := by
    intro e he hz hr
    have hmark : e ∈ B.marked := by_contra fun h => hz (unmarked_zero links laws hx h T)
    have hm : e ∈ I ∪ J := by_contra fun h => hr (mem_sdiff.mpr ⟨he,h⟩)
    rcases mem_union.mp hm with h | h
    · have hp := p.flip.slot_mem T
      refine ⟨_,hp.1,_,hp.2,?_,hi.support e h hz⟩
      simp [Ne.symm (p.slot_ne T),h,hmark]
    have hp := p.slot_mem T
    exact ⟨_,hp.1,_,hp.2,by simp [h,hmark],hj.support e h hz⟩

end RecursiveTSP.Retention
