import RecursiveTSP.PartnerSlots
import RecursiveTSP.ImprovedUpper
import RecursiveTSP.FirstGeometry
import RecursiveTSP.SecondGeometry
import RecursiveTSP.LargerWitness
import RecursiveTSP.LargerRemainder

/-!
# The two interfaces in the larger-shore cases

The primary interface is either unmarked or a whole marked bundle. The
secondary one may contain just part of a marked bundle. When this latter
part reaches an extremal shore the cut is deferred, so for remaining
shores both containments used in the internal tests are strict.
-/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Retention Price Exterior
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
    {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
    {R I J : Labels n} {S D Q K A U V : Shore n}
    {links : ∀ h : ↥B.family, Link x r h.val}

def Primary (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) (I : Labels n) : Prop :=
  Disjoint I B.marked ∨ ∃ h : ↥B.family, I = h.val ∧ ∃ A U V,
    ((A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
      (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)) ∧
    S ⊂ U ∧ A ⊆ S ∧ cutSum x U ≤ 2.00025 ∧ 0.9915 ≤ pairSum x S V

def Secondary (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) (J : Labels n) : Prop :=
  Disjoint J B.marked ∨ ∃ h : ↥B.family, J ⊆ h.val ∧ ∃ A U V,
    ((A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
      (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)) ∧
    S ⊂ U ∧ 0.991375 ≤ pairSum x S V

def BundleRanks (links : ∀ h : ↥B.family, Link x r h.val) (R J : Labels n) : Prop :=
  ∀ h : ↥B.family, ∀ e ∈ h.val, e ∈ J → full (links h).U R ∧ full (links h).V R

theorem BundleRanks.orient (hf : BundleRanks links R J) (h : ↥B.family)
    {e : Sym2 (Fin n)} (he : e ∈ h.val) (hj : e ∈ J)
    (ho : (A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
      (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)) :
    full U R ∧ full V R ∧ Disjoint U V ∧ e ∈ betweenEdges U V ∧
    AvoidsRootEdge r U ∧ cutSum x U ≤ 2.003 := by
  obtain ⟨h₁,h₂⟩ := hf h e he hj
  have h₃ := (links h).extremal_bundle he
  rcases ho with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · exact ⟨h₁,h₂,(links h).sep,h₃,(links h).avoid.mono subset_union_left,
      (links h).left.bound (links h).marked⟩
  exact ⟨h₂,h₁,(links h).sep.symm,by rw [LaminarTree.between_swap]; exact h₃,
    (links h).avoid.mono subset_union_right,(links h).right.bound (links h).marked.flip⟩

theorem Secondary.improved (p : Pairing x r R) (hx : x ∈ subtourLP n)
    (hp : p.middleShore) (hf : p.f ∈ J) (hs : Secondary links p.S J)
    (hr : BundleRanks links R J) (hm : p.f ∈ B.marked) :
    (∑ e ∈ p.labels, x e) ≤ 1+0.00025+0.003/2 := by
  rcases hs with hd | ⟨k,hk,A,U,V,ho,hsub,_⟩
  · exact (disjoint_left.mp hd hf hm).elim
  obtain ⟨hu,hv,hd,he,ha,hcut⟩ := hr.orient k (hk hf) hf ho
  exact p.improved_upper hx hp hsub hd hu hv he ha hcut

/-- Fix witnesses before seeing either tree. All remaining information
is deterministic or concerns internal ranks tested by retention. -/
structure Chosen (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (S : Shore n) where
  w : Witnesses x r S
  K : Shore n
  firstBound : cutSum x w.D₁ ≤ 2.017
  secondBound : cutSum x w.D₂ ≤ 2.00025
  larger : S ⊂ w.D₂
  split : SplitWitness r S (w.D₂ ∩ K)
  firstOK : cutSum x w.D₁ ≤ 2.003 ∨ ∃ h ∈ B.family, interface w.D₁ S = h
  first : Primary links S (interface w.D₁ S)
  second : Secondary links S (interface (w.D₂ ∩ K) S)
  residual : (∑ e ∈ cutEdges S \ (interface w.D₁ S ∪ interface (w.D₂ ∩ K) S), x e) ≤
    0.017+1.5*0.00025
  rank : ∀ R, w.retain R → full K R ∧ BundleRanks links R (interface w.D₁ S) ∧
    BundleRanks links R (interface (w.D₂ ∩ K) S)

theorem choose_larger (a : Actual d links) (laws : ∀ h, BoundaryLaw μ (links h).data)
    (hs : Small x r S) (hn : ¬Deferred links laws a.hx S)
    (hq : Small x r Q) (hlt : S ⊂ Q) (hd : SplitWitness r S D) (he : Same D S Q)
    (hD : (∃ h, D = (links h).A ∪ (links h).B ∧ Separates (links h) S ∧ interface D S = h.val) ∨
      (cutSum x D ≤ 2.003 ∧ Disjoint (interface D S) B.marked)) :
    Nonempty (Chosen d links S) := by
  obtain ⟨K,ha,hk,hw,ht⟩ := a.larger_split hs hq hlt
  obtain ⟨w,h₁,h₂,hk',hsets⟩ := a.larger_witness hs hq hlt hd he hD ha hk hw ht
  have hb : cutSum x D ≤ 2.017 := by
    rcases hD with ⟨h,rfl,_⟩ | ⟨h,_⟩
    · exact (links h).marked.joint
    linarith only [h]
  have hfirst : Primary links S (interface D S) := by
    rcases hD with ⟨h,hc,hsep,hi⟩ | ⟨_,hi⟩
    · exact .inr ⟨h,hi,first_geometry a hs hq hlt he h hc hsep⟩
    exact .inl hi
  have hr := larger_remainder a.hx hs hq hd he hb ha hk hw
  have hsecond : Secondary links S (interface (Q ∩ K) S) := by
    rcases ht with ht | ⟨k,hj,hu⟩
    · exact .inl ht
    exact .inr ⟨k,hj,second_geometry a laws hs hn k hu hj
      (larger_mass a.hx hq ha hk hw) (interface_subset _ _) hr hfirst⟩
  refine ⟨⟨w,K,by rwa [h₁],by rw [h₂]; exact hq.mass,by rwa [h₂],by rwa [h₂],?_,
    by rwa [h₁],by rwa [h₂],by rwa [h₁,h₂],?_⟩⟩
  · rw [h₁]
    rcases hD with ⟨h,_,_,hi⟩ | ⟨h,_⟩
    · exact .inr ⟨h.val,h.property,hi⟩
    exact .inl h
  intro R hret
  rw [h₁,h₂]
  have hmem (h) (e) (hf : e ∈ (h : ↥B.family).val)
      (hm : e ∈ interface D S ∪ interface (Q ∩ K) S) :
      full (links h).U R ∧ full (links h).V R :=
    ⟨Witnesses.retained_full hret (hsets h e hf hm).1,
      Witnesses.retained_full hret (hsets h e hf hm).2⟩
  exact ⟨Witnesses.retained_full hret hk',fun h e hf hm => hmem h e hf (mem_union_left _ hm),
    fun h e hf hm => hmem h e hf (mem_union_right _ hm)⟩

end RecursiveTSP.Classification
