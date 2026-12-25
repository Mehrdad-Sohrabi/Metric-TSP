import Reservations.ProposalNextRestricted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Agreement of the colors of all distributed supports on a heavy set

Every pair can be joined by a tested row. Two such rows sharing a
pole either share a splitting edge already or can be connected by a
row through their other two poles. This avoids contracting the tree.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
variable {I V A : Type*} (D : Cell I V) {S : Finset V} {G : SimpleGraph V}
  {i j : I} {v u w : V} {p : I → Prop} {f : I → A}

theorem isolate_joint (hv : v ∈ D.rem) (hu : u ∈ D.rem) (hw : w ∈ D.rem)
    (h : Isolates G v u w) (hi : D.hitsBoth v u i) (hj : D.hitsBoth v w j) :
    D.commonSplit G i j := by
  obtain ⟨a,b,hab,ha,hb,hb'⟩ := h
  exact ⟨a,b,hab,⟨⟨v,hv,ha,hi.1⟩,u,hu,hb,hi.2⟩,⟨v,hv,ha,hj.1⟩,w,hw,hb',hj.2⟩

def joined (S : Finset V) (p : I → Prop) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ∃ i ∈ D.live, p i ∧ D.hitsBoth v u i

def sameOnSplits (G : SimpleGraph V) (p : I → Prop) (f : I → A) : Prop :=
  ∀ i ∈ D.live, ∀ j ∈ D.live, p i → p j → D.commonSplit G i j → f i = f j

theorem same_shared (hc : G.Preconnected) (hS : S ⊆ D.rem)
    (h : D.joined S p) (hd : D.sameOnSplits G p f)
    (hv : v ∈ S) (hu : u ∈ S) (hw : w ∈ S) (hvu : v ≠ u) (hvw : v ≠ w)
    (hi : i ∈ D.live) (hj : j ∈ D.live) (pi : p i) (pj : p j)
    (hu' : D.hitsBoth v u i) (hw' : D.hitsBoth v w j) : f i = f j := by
  by_cases he : u = w
  · subst w
    obtain ⟨a,ha,hau⟩ := first_edge (hc v u) hvu
    exact hd i hi j hj pi pj
      ⟨v,a,ha,⟨⟨v,hS hv,.refl _,hu'.1⟩,u,hS hu,hau,hu'.2⟩,⟨v,hS hv,.refl _,hw'.1⟩,
        u,hS hu,hau,hw'.2⟩
  obtain ⟨k,hk,pk,huw⟩ := h u hu w hw he
  rcases one_end hc hvu w with s|s
  · exact hd i hi j hj pi pj (D.isolate_joint (hS hv) (hS hu) (hS hw) s hu' hw')
  have ik := hd i hi k hk pi pk
    (D.isolate_joint (hS hu) (hS hv) (hS hw) s ⟨hu'.2,hu'.1⟩ huw)
  rcases one_end hc hvw u with t|t
  · exact hd i hi j hj pi pj (D.isolate_joint (hS hv) (hS hu) (hS hw) t.swap hu' hw')
  exact ik.trans (hd k hk j hj pk pj
    (D.isolate_joint (hS hw) (hS hu) (hS hv) t.swap ⟨huw.2,huw.1⟩ ⟨hw'.2,hw'.1⟩))

theorem same_several (hc : G.Preconnected) (hS : S ⊆ D.rem)
    (h : D.joined S p) (hd : D.sameOnSplits G p f)
    (hi : i ∈ D.live) (hj : j ∈ D.live) (pi : p i) (pj : p j)
    (hi' : D.several S i) (hj' : D.several S j) : f i = f j := by
  obtain ⟨v,hv,u,hu,hvu,hvi⟩ := hi'
  obtain ⟨w,hw,t,ht,hwt,hwj⟩ := hj'
  by_cases h₀ : v = w
  · subst w
    exact D.same_shared hc hS h hd hv hu ht hvu hwt hi hj pi pj hvi hwj
  obtain ⟨k,hk,pk,hk'⟩ := h v hv w hw h₀
  exact (D.same_shared hc hS h hd hv hu hw hvu h₀ hi hk pi pk hvi hk').trans
    (D.same_shared hc hS h hd hw hv ht (Ne.symm h₀) hwt hk hj pk pj ⟨hk'.2,hk'.1⟩ hwj)

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.same_several
