import RecursiveTSP.Removals
import RecursiveTSP.GridProposals

/-!
# Connectivity on contracted child cells

The interval graph before any removals is connected. A child whose
deletion leaves the contracted graph connected is a nonarticulation in
the uncontracted sense needed for the exterior proposal as well.
-/
noncomputable section

namespace RecursiveTSP.Price
open TSPGap Finset Classical

theorem propagate_reachable {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Reachable a b) (P : V → Prop) (ha : P a)
    (step : ∀ u v, P u → G.Adj u v → P v) : P b := by
  by_contra hn
  obtain ⟨p⟩ := h
  obtain ⟨d,-,hf,ht⟩ := p.exists_boundary_dart {w | P w} ha hn
  exact ht (step _ _ hf d.adj)

namespace Exposure
variable {V : Type*} {G : SimpleGraph V} {A B : Finset V} {u w : V}

def connectedOn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (remaining G A).Reachable a b

def cluster (G : SimpleGraph V) (A : Finset V) (u : V) : Finset V :=
  A.filter fun v => (remaining G A).Reachable u v

def clusters [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) :=
  A.image (cluster G A)

theorem cluster_self (G : SimpleGraph V) (hu : u ∈ A) : u ∈ cluster G A u :=
  mem_filter.mpr ⟨hu,SimpleGraph.Reachable.refl _⟩

theorem mem_cluster : w ∈ cluster G A u ↔
    w ∈ A ∧ (remaining G A).Reachable u w := mem_filter

variable [DecidableEq V]

theorem adjacent_mem (hu : u ∈ A) (hw : w ∈ A) (hadj : G.Adj u w) :
    w ∈ (cluster G A u).erase u := by
  have h : (remaining G A).Adj u w := ⟨hadj,hu,hw⟩
  exact mem_erase.mpr ⟨hadj.ne.symm,mem_filter.mpr ⟨hw,h.reachable⟩⟩

omit [DecidableEq V] in
theorem cluster_connected (G : SimpleGraph V) (hu : u ∈ A) :
    connectedOn G (cluster G A u) := by
  have aux (v : V) (hv : v ∈ cluster G A u) :
      (remaining G (cluster G A u)).Reachable u v := by
    let M := remaining G (cluster G A u)
    refine propagate_reachable (mem_filter.mp hv).2
      (fun w => w ∈ cluster G A u ∧ M.Reachable u w)
      ⟨cluster_self _ hu,SimpleGraph.Reachable.refl _⟩ ?_ |>.2
    intro a b ha hab
    have hb : b ∈ cluster G A u :=
      mem_filter.mpr ⟨hab.2.2,(mem_filter.mp ha.1).2.trans hab.reachable⟩
    have h : M.Adj a b := ⟨hab.1,ha.1,hb⟩
    exact ⟨hb,ha.2.trans h.reachable⟩
  exact fun a ha b hb => (aux a ha).symm.trans (aux b hb)

omit [DecidableEq V] in
theorem cluster_eq (hu : u ∈ cluster G A w) : cluster G A w = cluster G A u := by
  have h := (mem_filter.mp hu).2
  ext b
  simp only [cluster,mem_filter]
  exact and_congr_right fun _ => ⟨fun hb => h.symm.trans hb,fun hb => h.trans hb⟩

theorem erase_connected {C : Finset V} (hC : C ∈ clusters G A)
    (h : connectedOn G ((cluster G A u).erase u)) : connectedOn G (C.erase u) := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hC
  by_cases hu : u ∈ cluster G A w
  · rw [cluster_eq hu]
    exact h
  · rw [erase_eq_of_notMem hu]
    exact cluster_connected G hw

/-- Original articulation gives a neighbor separated from the chosen
surviving component, and that neighbor cannot itself be surviving. -/
theorem articulation_neighbor (hc : connectedOn G A) (hs : B ⊆ A) (hu : u ∈ B)
    (hw : w ∈ (cluster G B u).erase u)
    (h : connectedOn G ((cluster G B u).erase u)) (hbad : ¬connectedOn G (A.erase u)) :
    ∃ v ∈ A \ B, G.Adj u v ∧ ¬(remaining G (A.erase u)).Reachable w v := by
  have hsome : ∃ v ∈ A.erase u, ¬(remaining G (A.erase u)).Reachable w v := by
    by_contra! hh
    exact hbad fun a ha b hb => (hh a ha).symm.trans (hh b hb)
  obtain ⟨v,hv,hv'⟩ := hsome
  obtain ⟨a,ha,hadj,hreach⟩ := neighbor_of_reachable G A hv
    (hc v (mem_erase.mp hv).2 u (hs hu))
  have hn : ¬(remaining G (A.erase u)).Reachable w a :=
    fun hh => hv' (hh.trans hreach.symm)
  refine ⟨a,mem_sdiff.mpr ⟨(mem_erase.mp ha).2,?_⟩,hadj,hn⟩
  intro ha'
  apply hn
  refine (h w hw a (adjacent_mem hu ha' hadj)).mono (remaining_mono _ ?_)
  intro t ht
  exact mem_erase.mpr ⟨(mem_erase.mp ht).1,hs (mem_filter.mp (mem_erase.mp ht).2).1⟩

end Exposure

namespace Grid.Region
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} (R : Region d)
  {A B U : Shore n} {a b : Fin n}

theorem graph_connected : Exposure.connectedOn R.graph R.children := by
  intro A hA B hB
  obtain ⟨ha,hap⟩ := R.mem_children.mp hA
  obtain ⟨hb,hbp⟩ := R.mem_children.mp hB
  obtain ⟨a,hua⟩ := ha.nonempty
  obtain ⟨b,hvb⟩ := hb.nonempty
  let M := Exposure.remaining R.graph R.children
  have hr := R.upper.reach (hap hua) (hbp hvb)
  have hit : ∃ C ∈ R.children, b ∈ C ∧ M.Reachable A C := by
    refine propagate_reachable hr
      (fun v => ∃ C ∈ R.children, v ∈ C ∧ M.Reachable A C)
      ⟨A,hA,hua,SimpleGraph.Reachable.refl _⟩ ?_
    rintro u v ⟨C,hC,hu,hr⟩ huv
    obtain ⟨D,hD,hv⟩ := R.children_cover
      (R.upper.absorb ((R.mem_children.mp hC).2 hu) huv.reachable)
    refine ⟨D,hD,hv,?_⟩
    by_cases he : C = D
    · exact he ▸ hr
    have h : M.Adj C D :=
      ⟨⟨he,s(u,v),mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,u,hu,v,hv,rfl⟩,(edgeGraph_adj.mp huv).1⟩⟩,hC,hD⟩
    exact hr.trans h.reachable
  obtain ⟨C,hC,hb',hr⟩ := hit
  have he := (R.child_of_mem hC).unique (R.child_of_mem hB) hb' hvb
  exact he ▸ hr

theorem internal_reach (hA : A ∈ R.children.erase U) (hU : U ∈ R.children)
    (ha : a ∈ A) (hb : b ∈ A) : (edgeGraph (R.remaining U)).Reachable a b := by
  obtain ⟨hne,hA⟩ := mem_erase.mp hA
  obtain ⟨h,hsub⟩ := R.mem_children.mp hA
  have hd := R.children_disjoint hA hU hne
  have hw {w : Fin n} (h' : w ∈ A) : w ∈ R.P \ U :=
    mem_sdiff.mpr ⟨hsub h',disjoint_left.mp hd h'⟩
  let M := edgeGraph (R.remaining U)
  have hp : b ∈ A ∧ M.Reachable a b := by
    refine propagate_reachable (h.reach ha hb) (fun w => w ∈ A ∧ M.Reachable a w)
      ⟨ha,SimpleGraph.Reachable.refl _⟩ ?_
    rintro u v ⟨hu,hr⟩ huv
    have hv := h.absorb hu huv.reachable
    have he := edgeGraph_adj.mp huv
    have hadj : M.Adj u v := by
      refine edgeGraph_adj.mpr ⟨mem_filter.mpr
        ⟨d.F_mono (show R.level ≤ R.level + 1 by omega) he.1,?_⟩,he.2⟩
      intro w h'
      rcases Sym2.mem_iff.mp h' with rfl | rfl
      · exact hw hu
      · exact hw hv
    exact ⟨hv,hr.trans hadj.reachable⟩
  exact hp.2

theorem lift_nonart (hU : U ∈ R.children)
    (h : Exposure.connectedOn R.graph (R.children.erase U)) : R.nonarticulation U := by
  intro a ha b hb
  obtain ⟨A,hA,hua⟩ := R.children_cover (mem_sdiff.mp ha).1
  obtain ⟨B,hB,hvb⟩ := R.children_cover (mem_sdiff.mp hb).1
  have ha' : A ∈ R.children.erase U :=
    mem_erase.mpr ⟨fun he => (mem_sdiff.mp ha).2 (he ▸ hua),hA⟩
  have hb' : B ∈ R.children.erase U :=
    mem_erase.mpr ⟨fun he => (mem_sdiff.mp hb).2 (he ▸ hvb),hB⟩
  have hw {w : Fin n} {W : Shore n} (hW : W ∈ R.children.erase U) (h' : w ∈ W) :
      w ∈ R.P \ U := by
    obtain ⟨hne,hW⟩ := mem_erase.mp hW
    exact mem_sdiff.mpr ⟨(R.mem_children.mp hW).2 h',
      disjoint_left.mp (R.children_disjoint hW hU hne) h'⟩
  let M := edgeGraph (R.remaining U)
  have all : ∀ w ∈ B, M.Reachable a w := by
    refine propagate_reachable (h A ha' B hb') (fun C => ∀ w ∈ C, M.Reachable a w)
      (fun _ hw => R.internal_reach ha' hU hua hw) ?_
    intro C D hr hadj w hw'
    obtain ⟨e,he⟩ := hadj.1.2
    obtain ⟨he,hF⟩ := mem_inter.mp he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    have hm : M.Adj u v := by
      have hne : u ≠ v := fun he => disjoint_left.mp
        (R.children_disjoint (mem_erase.mp hadj.2.1).2 (mem_erase.mp hadj.2.2).2 hadj.1.ne)
        (he ▸ hu) hv
      refine edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨hF,?_⟩,hne⟩
      intro t ht
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact hw hadj.2.1 hu
      · exact hw hadj.2.2 hv
    exact ((hr _ hu).trans hm.reachable).trans (R.internal_reach hadj.2.2 hU hv hw')
  exact all b hvb

end Grid.Region
end RecursiveTSP.Price
