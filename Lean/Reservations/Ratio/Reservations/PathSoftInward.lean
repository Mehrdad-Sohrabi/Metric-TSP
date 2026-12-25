import Reservations.PathSoftLine

/-!
# Section 6.3, existence of an inward endpoint on every soft chord

The two branch witnesses are compared on a crossing segment. If one
has a target outside their connecting path, the other is strictly
inside the extended path. Confinement forces every target of that
other endpoint back into the original path.
-/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3700000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W F : Finset V} {u v w p q s t o : V} {f : V → Y}
    {M : V → V → Prop} {P Q : V → V}

variable {a b x y z r : V}

theorem line (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (d : Interior G H J u p q) :
    ∃ B ⊆ J, ∃ a b, a ≠ b ∧ Segment H B a b ∧ u ∈ B ∧
      ∀ x ∈ J, G.Adj u x → x ∈ B := by
  let f := fun i => (remaining H (J.erase u)).Reachable p i
  have hn : f p ≠ f q := fun he => d.separated (Eq.mp he (show f p from Reachable.refl _))
  obtain ⟨a,ha,b,hb,edge,ne⟩ :=
    broken_edge (h.erase u d.inside) d.flip.right.1 d.right.1 hn
  have sep : ¬(remaining H (J.erase u)).Reachable a b :=
    fun hr => ne (propext ⟨fun r => r.trans hr,fun r => r.trans hr.symm⟩)
  obtain ⟨s⟩ := shortest_exists hc ha hb edge sep
  exact ⟨s.path,s.sub,s.a,s.b,s.link.ne,s.seg,s.center,
    fun _ hx adj => s.confine h le s.center (mem_erase.mp s.left).1.symm
      (mem_erase.mp s.right).1.symm d.full d.different d.limited hx adj⟩

theorem enclosed (h : Biconnected G J) (le : H ≤ G)
    (s : Segment H B a b) (sub : B ⊆ J) (link : G.Adj a b)
    (d : Interior G H J w p q) (hw : w ∈ B) (ha : w ≠ a) (hb : w ≠ b)
    (ht : t ∈ J) (he : G.Adj w t) : t ∈ B := by
  have hs := s.split_pair link.ne hw ha.symm hb.symm (fun x hx => d.limited x (sub hx))
  have card : (usable G J w).card = 2 := by rw [d.full,card_pair d.different]
  have loc : usable G J w ⊆ B := by
    rw [d.full]
    exact insert_subset hs.1 (singleton_subset_iff.mpr hs.2.1)
  let N := remaining G (B.erase w)
  have adj : N.Adj a b := ⟨link,mem_erase.mpr ⟨ha.symm,s.left⟩,mem_erase.mpr ⟨hb.symm,s.right⟩⟩
  have go (x) (hx : x ∈ B.erase w) : N.Reachable x a :=
    (hs.2.2.1 x hx).elim (fun hr => hr.mono (remaining_le le _))
      (fun hr => (hr.mono (remaining_le le _)).trans adj.symm.reachable)
  exact confinement h d.inside card sub loc
    (fun _ hx _ hy => (go _ hx).trans (go _ hy).symm) ht he

def Target (G : SimpleGraph V) (J : Finset V) (P : V → V) (u x : V) :=
  x ∈ J ∧ G.Adj u x ∧ x ≠ P u

def Inward (H : SimpleGraph V) (M : V → V → Prop) (u t : V) :=
  ∀ x, M u x → ∀ B, connectedOn H B → u ∈ B → t ∈ B → x ∈ B

variable [Fintype V]

theorem branches (c : Candidates G H J W P Q) (hu : u ∈ W)
    (ht : Target G J P u t) (hx : Target G J P u x) : Avoid H u t x := by
  have r := (c.direction u hu _ ht.1 ht.2.1 ht.2.2).symm.trans
    (c.direction u hu _ hx.1 hx.2.1 hx.2.2)
  exact r.mono (remaining_mono _ (erase_subset_erase _ (subset_univ _)))

theorem one_inward (h : Biconnected G J) (le : H ≤ G)
    (hc : connectedOn H J) (hf : H.IsAcyclic)
    (c : Candidates G H J W P Q) (hu : u ∈ W) (ht : t ∈ W)
    (ut : Target G J P u t) (tu : Target G J P t u) :
    Inward H (Target G J P) u t ∨ Inward H (Target G J P) t u := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  unfold Inward at hn
  push Not at hn
  obtain ⟨x,hx,K,hK,huK,htK,hn⟩ := hn
  obtain ⟨D,_,a,b,ne,sg,huD,all⟩ := line h le hc (c.interior _ hu)
  have htD := all _ ut.1 ut.2.1
  have hxD := all _ hx.1 hx.2.1
  have htX : t ≠ x := fun he => hn (he ▸ htK)
  have far : ¬Avoid H t u x :=
    between sg hf ne huD hxD htD hx.2.1.ne htX.symm ut.2.1.ne
      (branches c hu hx ut) (avoid hK huK htK hn)
  obtain ⟨B,hB,s⟩ := segment_of_reachable tu.1 hx.1 (hc _ tu.1 _ hx.1)
  have inB : t ∈ B := by_contra fun he => far (avoid s.connected s.left s.right he)
  intro y hy F hF htF huF
  by_contra hny
  have hyB := enclosed h le s hB hx.2.1 (c.interior _ ht)
    inB ut.2.1.ne.symm htX hy.1 hy.2.1
  have uy : u ≠ y := fun he => hny (he ▸ huF)
  have h₁ : Avoid H t y u := branches c ht hy tu
  have h₂ : Avoid H y t u := avoid hF htF huF hny
  have h₃ : Avoid H u t y := avoid (s.erase_left hx.2.1.ne)
    (mem_erase.mpr ⟨ut.2.1.ne.symm,inB⟩) (mem_erase.mpr ⟨uy.symm,hyB⟩)
    (notMem_erase _ _)
  exact between s hf hx.2.1.ne inB hyB s.left hy.2.1.ne uy.symm ut.2.1.ne.symm h₁ h₂ h₃

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.one_inward
