import RecursiveTSP.Decomposition

/-!
# Block decomposition of a connected residual graph

Split at an articulation. Each side retracts walks entering the other
side to the common articulation, even after further deletions. This
allows both the nonarticulation condition and the bridge test to pass
through the induction.
-/
noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B D J K : Finset V} {p u v : V}

omit [DecidableEq V] in
private theorem whole (h : connectedOn G A) (hu : u ∈ A) : cluster G A u = A := by
  ext x
  rw [mem_cluster]
  exact ⟨And.left,fun hx => ⟨hx,h _ hu _ hx⟩⟩

private theorem one (ha : A.Nonempty) (h : connectedOn G A) : (clusters G A).card = 1 := by
  have he : clusters G A = {A} := by
    ext B
    rw [clusters,mem_image,mem_singleton]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact whole h hv
    · rintro rfl
      obtain ⟨v,hv⟩ := ha
      exact ⟨v,hv,whole h hv⟩
  rw [he,card_singleton]

private structure Side (G : SimpleGraph V) (A B : Finset V) (p : V) : Prop where
  pivot : p ∈ B
  sub : B ⊆ A
  closed : ∀ u ∈ B, u ≠ p → ∀ v ∈ A, G.Adj u v → v ∈ B

namespace Side
variable (h : Side G A B p)
include h

private theorem retract {H : SimpleGraph V} (hle : H ≤ G) {S L : Finset V}
    (hs : S ⊆ A) (he : ∀ v, v ∈ L ↔ v ∈ B ∧ v ∈ S)
    (hu : u ∈ L) (hv : v ∈ L) (hr : (remaining H S).Reachable u v) :
    (remaining H L).Reachable u v := by
  let f (w : V) := if w ∈ B then w else p
  have hh {w : V} (hw : w ∈ B) : f w = w := ite_eq_left hw
  have hm {w : V} (hw : w ∉ B) : f w = p := ite_eq_right hw
  have hr' : (remaining H L).Reachable (f u) (f v) := by
    refine propagate_reachable hr (fun w => (remaining H L).Reachable (f u) (f w))
      (SimpleGraph.Reachable.refl _) ?_
    intro a b ha hab
    by_cases hea : a ∈ B
    · by_cases heb : b ∈ B
      · rw [hh hea] at ha
        rw [hh heb]
        have hadj : (remaining H L).Adj a b :=
          ⟨hab.1,(he a).mpr ⟨hea,hab.2.1⟩,(he b).mpr ⟨heb,hab.2.2⟩⟩
        exact ha.trans hadj.reachable
      · have hep : a = p := by_contra fun hn =>
          heb (h.closed _ hea hn _ (hs hab.2.2) (hle hab.1))
        rw [hh hea,hep] at ha
        rwa [hm heb]
    · by_cases heb : b ∈ B
      · have hep : b = p := by_contra fun hn =>
          hea (h.closed _ heb hn _ (hs hab.2.1) (hle hab.1.symm))
        rw [hm hea] at ha
        rwa [hh heb,hep]
      · rw [hm hea] at ha
        rwa [hm heb]
  rwa [hh ((he u).mp hu).1,hh ((he v).mp hv).1] at hr'

private theorem connected (hc : connectedOn G A) : connectedOn G B := by
  intro a ha b hb
  exact h.retract le_rfl Subset.rfl (fun _ => ⟨fun hw => ⟨hw,h.sub hw⟩,And.left⟩)
    ha hb (hc _ (h.sub ha) _ (h.sub hb))

private theorem erase (hc : connectedOn G (A.erase u)) : connectedOn G (B.erase u) := by
  intro a ha b hb
  have aux {w : V} (hw : w ∈ B.erase u) : w ∈ A.erase u :=
    mem_erase.mpr ⟨(mem_erase.mp hw).1,h.sub (mem_erase.mp hw).2⟩
  refine h.retract le_rfl (erase_subset _ _) ?_ ha hb (hc _ (aux ha) _ (aux hb))
  exact fun _ => ⟨fun hw => ⟨(mem_erase.mp hw).2,aux hw⟩,
    fun hw => mem_erase.mpr ⟨(mem_erase.mp hw.2).1,hw.1⟩⟩

private theorem bridge {e : Sym2 V} (hu : u ∈ B) (hv : v ∈ B)
    (hbad : ¬((remaining G B).deleteEdges {e}).Reachable u v) :
    ¬((remaining G A).deleteEdges {e}).Reachable u v := by
  have he (S : Finset V) :
      (remaining G S).deleteEdges {e} = remaining (G.deleteEdges {e}) S := by
    ext a b
    simp only [SimpleGraph.deleteEdges_adj,remaining]
    tauto
  rw [he] at hbad ⊢
  exact fun hr => hbad (h.retract (SimpleGraph.deleteEdges_le _) Subset.rfl
    (fun _ => ⟨fun hw => ⟨hw,h.sub hw⟩,And.left⟩) hu hv hr)

private theorem absorb (d : Decomposition G B) (hc : connectedOn G A)
    (hp : ¬connectedOn G (A.erase p)) (hJ : J ∈ d.blocks) (hu : u ∈ J)
    (hna : connectedOn G ((cluster G A u).erase u)) (hv : v ∈ A) (hadj : G.Adj u v) :
    v ∈ J := by
  have hu' := d.sub J hJ hu
  rw [whole hc (h.sub hu')] at hna
  have hne : u ≠ p := fun he => hp (he ▸ hna)
  exact d.absorb _ hJ _ hu (by rw [whole (h.connected hc) hu']; exact h.erase hna)
    v (h.closed _ hu' hne v hv hadj) hadj

end Side

private theorem split (_hc : connectedOn G A) (hp : p ∈ A)
    (hn : ¬connectedOn G (A.erase p)) :
    ∃ B D : Finset V, Side G A B p ∧ Side G A D p ∧ B ⊂ A ∧ D ⊂ A ∧
      B ∪ D = A ∧ B ∩ D = {p} := by
  unfold connectedOn at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hreach⟩ := hn
  let C := cluster G (A.erase p) a
  let B := insert p C
  let D := insert p (A \ B)
  have hsub : B ⊆ A :=
    insert_subset hp (fun _ hw => (mem_erase.mp (mem_cluster.mp hw).1).2)
  have hleft : Side G A B p := by
    refine ⟨mem_insert_self _ _,hsub,?_⟩
    intro u hu hne v hv hadj
    have hu' : u ∈ C := (mem_insert.mp hu).resolve_left hne
    by_cases he : v = p
    · exact mem_insert.mpr (.inl he)
    have hv' := mem_erase.mpr ⟨he,hv⟩
    have hstep : (remaining G (A.erase p)).Adj u v :=
      ⟨hadj,(mem_cluster.mp hu').1,hv'⟩
    exact mem_insert_of_mem (mem_cluster.mpr ⟨hv',(mem_cluster.mp hu').2.trans hstep.reachable⟩)
  have hright : Side G A D p := by
    refine ⟨mem_insert_self _ _,insert_subset hp sdiff_subset,?_⟩
    intro u hu hne v hv hadj
    obtain ⟨hu',hnot⟩ := mem_sdiff.mp ((mem_insert.mp hu).resolve_left hne)
    by_cases he : v = p
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hv,fun h => hnot
      (hleft.closed _ h he _ hu' hadj.symm)⟩)
  refine ⟨B,D,hleft,hright,⟨hsub,?_⟩,⟨hright.sub,?_⟩,?_,?_⟩
  · intro h
    exact hreach (mem_cluster.mp ((mem_insert.mp (h (mem_erase.mp hb).2)).resolve_left
      (mem_erase.mp hb).1)).2
  · intro h
    exact (mem_sdiff.mp ((mem_insert.mp (h (mem_erase.mp ha).2)).resolve_left
      (mem_erase.mp ha).1)).2 (mem_insert_of_mem (cluster_self _ ha))
  · refine Subset.antisymm (union_subset hsub hright.sub) ?_
    intro u hu
    by_cases h : u ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hu,h⟩))
  · ext u
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hu,hv⟩
      exact (mem_insert.mp hv).resolve_right (fun h => (mem_sdiff.mp h).2 hu)
    · rintro rfl
      exact ⟨hleft.pivot,hright.pivot⟩


private theorem pair_bridge (hsize : A.card = 2) (hu : u ∈ A) (hv : v ∈ A)
    (h : G.Adj u v) : ¬((remaining G A).deleteEdges {s(u,v)}).Reachable u v := by
  have hA : A = {u,v} := by
    apply Eq.symm
    exact eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
      (by rw [hsize,card_pair h.ne])
  intro hr
  obtain ⟨a,ha⟩ := hr.nonempty_neighborSet_left h.ne
  have hadj := SimpleGraph.deleteEdges_adj.mp ha
  have hm := hadj.1.2.2
  rw [hA,mem_insert,mem_singleton] at hm
  have he := hm.resolve_left hadj.1.1.ne.symm
  exact hadj.2 (by simp [he])

private theorem one_block (ha : A.Nonempty) (hc : connectedOn G A)
    (hcase : A.card = 2 ∨ Biconnected G A) : Nonempty (Decomposition G A) := by
  refine ⟨{
    blocks := {A}
    sub := fun J hJ => (mem_singleton.mp hJ).subset
    cases := ?_
    rank := ?_
    meet := ?_
    cover := fun _ hu _ hv _ => ⟨A,mem_singleton_self _,hu,hv⟩
    absorb := ?_
    bridge := ?_
  }⟩
  · intro J hJ
    rw [mem_singleton.mp hJ]
    exact hcase.imp_left (fun h => ⟨h,hc⟩)
  · rw [sum_singleton,one ha hc]
    exact Nat.sub_add_cancel (card_pos.mpr ha)
  · intro J hJ K hK hne
    exact (hne ((mem_singleton.mp hJ).trans (mem_singleton.mp hK).symm)).elim
  · intro J hJ _ _ _ _ hv _
    rwa [mem_singleton.mp hJ]
  · intro J hJ
    rw [mem_singleton.mp hJ]
    exact fun h _ hu _ hv => pair_bridge h hu hv

private theorem glue (hc : connectedOn G A) (hp : ¬connectedOn G (A.erase p))
    (l : Side G A B p) (r : Side G A D p) (hu : B ∪ D = A) (hi : B ∩ D = {p})
    (d₁ : Decomposition G B) (d₂ : Decomposition G D) : Nonempty (Decomposition G A) := by
  have cross {J K : Finset V} (hJ : J ∈ d₁.blocks) (hK : K ∈ d₂.blocks) :
      (J ∩ K).card ≤ 1 := by
    have h := card_le_card (inter_subset_inter (d₁.sub J hJ) (d₂.sub K hK))
    rwa [hi,card_singleton] at h
  have hd : Disjoint d₁.blocks d₂.blocks := by
    refine disjoint_left.mpr ?_
    intro J hJ hJ'
    have h := cross hJ hJ'
    rw [inter_self] at h
    rcases d₁.cases _ hJ with ⟨hs,-⟩ | h'
    · omega
    · have := h'.size
      omega
  refine ⟨{
    blocks := d₁.blocks ∪ d₂.blocks
    sub := fun J h => (mem_union.mp h).elim
      (fun h' => (d₁.sub J h').trans l.sub) (fun h' => (d₂.sub J h').trans r.sub)
    cases := fun J h => (mem_union.mp h).elim (d₁.cases J) (d₂.cases J)
    rank := ?_
    meet := ?_
    cover := ?_
    absorb := ?_
    bridge := ?_
  }⟩
  · have hl := d₁.rank
    have hr := d₂.rank
    rw [one ⟨p,l.pivot⟩ (l.connected hc)] at hl
    rw [one ⟨p,r.pivot⟩ (r.connected hc)] at hr
    have h := card_union_add_card_inter B D
    rw [hu,hi,card_singleton] at h
    rw [one ⟨p,l.sub l.pivot⟩ hc,sum_union hd]
    omega
  · intro J hJ K hK hne
    rcases mem_union.mp hJ with hj | hj <;> rcases mem_union.mp hK with hk | hk
    · exact d₁.meet J hj K hk hne
    · exact cross hj hk
    · rw [inter_comm]; exact cross hk hj
    · exact d₂.meet J hj K hk hne
  · intro u huv v hv hadj
    have splitEdge : (u ∈ B ∧ v ∈ B) ∨ (u ∈ D ∧ v ∈ D) := by
      by_cases he : u = p
      · subst u
        rw [← hu] at hv
        exact (mem_union.mp hv).imp (fun h => ⟨l.pivot,h⟩) (fun h => ⟨r.pivot,h⟩)
      rw [← hu] at huv
      exact (mem_union.mp huv).imp (fun h => ⟨h,l.closed _ h he _ hv hadj⟩)
        (fun h => ⟨h,r.closed _ h he _ hv hadj⟩)
    rcases splitEdge with ⟨h,h'⟩ | ⟨h,h'⟩
    · obtain ⟨J,hJ,h₁,h₂⟩ := d₁.cover _ h _ h' hadj
      exact ⟨J,mem_union_left _ hJ,h₁,h₂⟩
    · obtain ⟨J,hJ,h₁,h₂⟩ := d₂.cover _ h _ h' hadj
      exact ⟨J,mem_union_right _ hJ,h₁,h₂⟩
  · intro J hJ u hu hna v hv hadj
    rcases mem_union.mp hJ with h | h
    · exact l.absorb d₁ hc hp h hu hna hv hadj
    · exact r.absorb d₂ hc hp h hu hna hv hadj
  · intro J hJ h₂ u hu v hv hadj
    rcases mem_union.mp hJ with h | h
    · exact l.bridge (d₁.sub J h hu) (d₁.sub J h hv) (d₁.bridge J h h₂ u hu v hv hadj)
    · exact r.bridge (d₂.sub J h hu) (d₂.sub J h hv) (d₂.bridge J h h₂ u hu v hv hadj)

/-- A block decomposition exists for every nonempty connected induced subgraph. -/
theorem decompose_connected (G : SimpleGraph V) (A : Finset V)
    (ha : A.Nonempty) (hc : connectedOn G A) : Nonempty (Decomposition G A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hsmall : A.card ≤ 1
    · refine ⟨{
        blocks := ∅
        sub := by simp
        cases := by simp
        rank := by rw [sum_empty,zero_add,one ha hc]; exact le_antisymm (card_pos.mpr ha) hsmall
        meet := by simp
        cover := ?_
        absorb := by simp
        bridge := by simp
      }⟩
      intro u hu v hv hadj
      exact (hadj.ne (card_le_one.mp hsmall u hu v hv)).elim
    by_cases hpair : A.card = 2
    · exact one_block ha hc (.inl hpair)
    by_cases hb : ∀ p ∈ A, connectedOn G (A.erase p)
    · exact one_block ha hc (.inr ⟨by omega,hc,hb⟩)
    push Not at hb
    obtain ⟨p,hp,hbad⟩ := hb
    obtain ⟨B,D,l,r,hl,hr,hu,hi⟩ := split hc hp hbad
    obtain ⟨d₁⟩ := ih B hl ⟨p,l.pivot⟩ (l.connected hc)
    obtain ⟨d₂⟩ := ih D hr ⟨p,r.pivot⟩ (r.connected hc)
    exact glue hc hbad l r hu hi d₁ d₂

end RecursiveTSP.Price.Exposure
