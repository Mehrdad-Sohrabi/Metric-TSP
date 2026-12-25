import RecursiveTSP.Usable

/-!
# Connectivity after discarding separating pairs

If a second separating pair meets a component of the first deletion,
one of its components is strictly smaller and lies on the same side.
This proves both the cut condition for Hall's theorem and the existence
of a vertex with no separating incident edge away from two adjacent
terminals.
-/
noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {J K L X : Finset V} {u v w a b : V}

omit [DecidableEq V] in
theorem cross_of_connected (hc : connectedOn G J) (hs : X ⊂ J) (hn : X.Nonempty) :
    ∃ u ∈ X, ∃ v ∈ J, G.Adj u v ∧ v ∉ X := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hs.2
  obtain ⟨p⟩ := hc u (hs.1 hu) v hv
  obtain ⟨t,-,hl,hr⟩ := p.exists_boundary_dart {x | x ∈ X} hu hv'
  exact ⟨t.fst,hl,t.snd,t.adj.2.2,t.adj.1,hr⟩

private theorem disjoint_cluster (ha : a ∈ J) (h : a ∉ K) (hk : K ∈ clusters G J) :
    Disjoint (cluster G J a) K := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  exact disjoint_left.mpr fun y hy hy' => h (mem_cluster.mpr
    ⟨ha,(mem_cluster.mp hy').2.trans (mem_cluster.mp hy).2.symm⟩)

private theorem apart_of_disconnected (hc : ¬connectedOn G J)
    (h : ∀ u ∈ J, ∀ v ∈ J, u ∉ K → v ∉ K → (remaining G J).Reachable u v) :
    ∃ C ∈ clusters G J, C ⊆ K := by
  unfold connectedOn at hc
  push Not at hc
  obtain ⟨u,hu,v,hv,hh⟩ := hc
  by_cases h₁ : cluster G J u ⊆ K
  · exact ⟨_,mem_image_of_mem _ hu,h₁⟩
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp h₁
  refine ⟨_,mem_image_of_mem _ hv,?_⟩
  intro b hb
  by_contra hb'
  exact hh ((mem_cluster.mp ha).2.trans
    ((h a (mem_cluster.mp ha).1 b (mem_cluster.mp hb).1 ha' hb').trans
      (mem_cluster.mp hb).2.symm))

namespace Biconnected
variable (H : Biconnected G J)

include H in
private theorem outside_reach (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v)
    (hk : K ∈ clusters G ((J.erase u).erase v))
    (hl : L ⊆ J)
    (huL : u ∈ L) (huv : G.Adj u v)
    (ha : a ∈ L) (ha' : a ∉ K)
    (he : ∀ t ∈ J, t ∉ K → t ≠ u → t ≠ v → t ∈ L) :
    (remaining G L).Reachable a u := by
  by_cases hau : a = u
  · subst a
    exact SimpleGraph.Reachable.refl _
  by_cases hav : a = v
  · subst a
    exact (show (remaining G L).Adj v u from ⟨huv.symm,ha,huL⟩).reachable
  let W := (J.erase u).erase v
  have haw : a ∈ W := mem_erase.mpr ⟨hav,mem_erase.mpr ⟨hau,hl ha⟩⟩
  have hd := disjoint_cluster haw ha' hk
  have hC : cluster G W a ⊆ L := by
    intro t ht
    obtain ⟨htv,ht'⟩ := mem_erase.mp (mem_cluster.mp ht).1
    exact he _ (mem_erase.mp ht').2 (disjoint_left.mp hd ht) (mem_erase.mp ht').1 htv
  obtain ⟨b,hb,hadj,hr⟩ := H.touch hu hv hne haw
  have hbC : b ∈ cluster G W a := mem_cluster.mpr ⟨hb,hr⟩
  have he' : (remaining G L).Adj b u := ⟨hadj.symm,hC hbC,huL⟩
  exact ((cluster_connected G haw a (cluster_self G haw) b hbC).mono
    (remaining_mono _ hC)).trans he'.reachable

include H in
private theorem reduce (hu : u ∈ J) (hv : v ∈ J) (huv : G.Adj u v)
    (hk : K ∈ clusters G ((J.erase u).erase v))
    (ha : a ∈ K) (hb : b ∈ J) (hab : G.Adj a b)
    (hc : ¬ connectedOn G ((J.erase a).erase b)) :
    ∃ C ∈ clusters G ((J.erase a).erase b), C ⊂ K := by
  let L := (J.erase a).erase b
  have hl : L ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have haW : a ∈ (J.erase u).erase v := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hk
    exact (mem_cluster.mp ha).1
  have hbu : b ∈ K ∨ b = u ∨ b = v := by
    by_cases hbu : b = u
    · exact Or.inr (Or.inl hbu)
    by_cases hbv : b = v
    · exact Or.inr (Or.inr hbv)
    have hbW := mem_erase.mpr ⟨hbv,mem_erase.mpr ⟨hbu,hb⟩⟩
    have hadj : (remaining G ((J.erase u).erase v)).Adj a b := ⟨hab,haW,hbW⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp hk
    exact Or.inl (mem_cluster.mpr ⟨hbW,(mem_cluster.mp ha).2.trans hadj.reachable⟩)
  have he (t) (ht : t ∈ J) (hn : t ∉ K) (h₁ : t ≠ u) (h₂ : t ≠ v) : t ∈ L := by
    have hta : t ≠ a := fun h => hn (h ▸ ha)
    have htb : t ≠ b := by
      rintro rfl
      exact hbu.elim hn (fun h => h.elim h₁ h₂)
    exact mem_erase.mpr ⟨htb,mem_erase.mpr ⟨hta,ht⟩⟩
  have hr : ∀ s ∈ L, ∀ t ∈ L, s ∉ K → t ∉ K → (remaining G L).Reachable s t := by
    intro s hs t ht hs' ht'
    by_cases hu' : b = u
    · have hvL : v ∈ L := mem_erase.mpr ⟨by rw [hu']; exact huv.ne.symm,
        mem_erase.mpr ⟨(mem_erase.mp haW).1.symm,hv⟩⟩
      have hk' : K ∈ clusters G ((J.erase v).erase u) := by rwa [erase_right_comm]
      have hf (y) (hy : y ∈ L) (hy' : y ∉ K) :=
        H.outside_reach hv hu huv.ne.symm hk' hl hvL huv.symm hy hy'
          (fun z hz hz' hzv hzu => he z hz hz' hzu hzv)
      exact (hf s hs hs').trans (hf t ht ht').symm
    · have huL : u ∈ L := mem_erase.mpr ⟨Ne.symm hu',
        mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp haW).2).1.symm,hu⟩⟩
      exact (H.outside_reach hu hv huv.ne hk hl huL huv hs hs' he).trans
        (H.outside_reach hu hv huv.ne hk hl huL huv ht ht' he).symm
  obtain ⟨C,hC,hs⟩ := apart_of_disconnected hc hr
  refine ⟨C,hC,hs,?_⟩
  intro h
  obtain ⟨z,_,rfl⟩ := mem_image.mp hC
  exact (mem_erase.mp (mem_erase.mp (mem_cluster.mp (h ha)).1).2).1 rfl

private theorem cluster_sub {C : Finset V} (hC : C ∈ clusters G J) : C ⊆ J := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hC
  exact filter_subset _ _

private theorem cluster_nonempty {C : Finset V} (hC : C ∈ clusters G J) : C.Nonempty := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hC
  exact ⟨z,cluster_self G hz⟩

include H in
theorem usable_cross (hs : X ⊂ J) (hn : X.Nonempty) :
    ∃ u ∈ X, ∃ v ∈ usable G J u, v ∉ X := by
  by_contra h
  have sep (a b : V) (ha : a ∈ X) (hb : b ∈ J) (he : G.Adj a b) (hn : b ∉ X) :
      ¬connectedOn G ((J.erase a).erase b) := by
    intro hc
    exact h ⟨a,ha,b,mem_usable.mpr ⟨hb,he,hc⟩,hn⟩
  let F := J.powerset.filter fun C =>
    ∃ a ∈ X, ∃ b ∈ J, G.Adj a b ∧ b ∉ X ∧ C ∈ clusters G ((J.erase a).erase b)
  have hF : F.Nonempty := by
    obtain ⟨a,ha,b,hb,he,hn⟩ := cross_of_connected H.connected hs hn
    obtain ⟨z,hz⟩ := H.third (hs.1 ha) hb he.ne
    have hC : cluster G ((J.erase a).erase b) z ∈ clusters G ((J.erase a).erase b) :=
      mem_image_of_mem _ hz
    exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr ((cluster_sub hC).trans
      ((erase_subset _ _).trans (erase_subset _ _))),a,ha,b,hb,he,hn,hC⟩⟩
  obtain ⟨K,hk,hmin⟩ := exists_min_image F card hF
  obtain ⟨hK,u,hu,v,hv,huv,hv',hc⟩ := mem_filter.mp hk
  have hsub := mem_powerset.mp hK
  have same (a b : V) (ha : a ∈ K) (hb : b ∈ J) (hab : G.Adj a b) : a ∈ X ↔ b ∈ X := by
    have safe (hh : ¬connectedOn G ((J.erase a).erase b)) :
        ∃ C ∈ clusters G ((J.erase a).erase b), C ⊂ K :=
      H.reduce (hs.1 hu) hv huv hc ha hb hab hh
    constructor
    · intro hx
      by_contra hy
      obtain ⟨C,hC,hlt⟩ := safe (sep a b hx hb hab hy)
      exact not_lt.mpr (hmin C (mem_filter.mpr
        ⟨mem_powerset.mpr (hlt.1.trans hsub),a,hx,b,hb,hab,hy,hC⟩)) (card_lt_card hlt)
    · intro hy
      by_contra hx
      have hh := sep b a hy (hsub ha) hab.symm hx
      rw [erase_right_comm] at hh
      obtain ⟨C,hC,hlt⟩ := safe hh
      rw [erase_right_comm] at hC
      exact not_lt.mpr (hmin C (mem_filter.mpr
        ⟨mem_powerset.mpr (hlt.1.trans hsub),b,hy,a,hsub ha,hab.symm,hx,hC⟩)) (card_lt_card hlt)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨a,ha,hua,hza⟩ := H.touch (hs.1 hu) hv huv.ne hz
  have ha' := mem_cluster.mpr ⟨ha,hza⟩
  rw [erase_right_comm] at hz
  obtain ⟨b,hb,hvb,hzb⟩ := H.touch hv (hs.1 hu) huv.ne.symm hz
  rw [erase_right_comm] at hb hzb hz
  have hb' := mem_cluster.mpr ⟨hb,hzb⟩
  have hy := (same a u ha' (hs.1 hu) hua.symm).mpr hu
  have hxy := propagate_reachable (cluster_connected G hz a ha' b hb') (· ∈ X) hy
    (fun s t hts he => (same s t he.2.1 (hsub he.2.2) he.1).mp hts)
  exact hv' ((same b v hb' hv hvb.symm).mp hxy)

include H in
theorem degree_two (ha : a ∈ J) (hb : b ∈ usable G J a) :
    ∃ u ∈ J, u ≠ a ∧ u ≠ b ∧ ∀ v ∈ J, G.Adj u v → v ∈ usable G J u := by
  obtain ⟨hbJ,hab,-⟩ := mem_usable.mp hb
  let F := J.powerset.filter fun C => a ∉ C ∧ b ∉ C ∧
    ∃ u ∈ J, ∃ v ∈ J, G.Adj u v ∧ C ∈ clusters G ((J.erase u).erase v)
  by_cases hn : F.Nonempty
  · obtain ⟨K,hk,hmin⟩ := exists_min_image F card hn
    obtain ⟨hK,ha',hb',u,hu,v,hv,huv,hc⟩ := mem_filter.mp hk
    obtain ⟨w,hw⟩ := cluster_nonempty hc
    have hsub := mem_powerset.mp hK
    refine ⟨w,hsub hw,fun he => ha' (he ▸ hw),fun he => hb' (he ▸ hw),?_⟩
    intro y hy hwy
    refine mem_usable.mpr ⟨hy,hwy,?_⟩
    by_contra hbad
    obtain ⟨C,hC,hlt⟩ := H.reduce hu hv huv hc hw hy hwy hbad
    exact not_lt.mpr (hmin C (mem_filter.mpr ⟨mem_powerset.mpr (hlt.1.trans hsub),
      fun hh => ha' (hlt.1 hh),fun hh => hb' (hlt.1 hh),w,hsub hw,y,hy,hwy,hC⟩)) (card_lt_card hlt)
  obtain ⟨w,hw⟩ := H.third ha hbJ hab.ne
  obtain ⟨hwb,hw⟩ := mem_erase.mp hw
  obtain ⟨hwa,hwJ⟩ := mem_erase.mp hw
  refine ⟨w,hwJ,hwa,hwb,?_⟩
  intro y hy hwy
  refine mem_usable.mpr ⟨hy,hwy,?_⟩
  by_contra hbad
  let L := (J.erase w).erase y
  have he (s : V) (hs : s ∉ (J.erase a).erase b) (hsJ : s ∈ J) : s = a ∨ s = b := by
    by_cases hsa : s = a
    · exact Or.inl hsa
    exact Or.inr (by_contra fun hsb => hs (mem_erase.mpr ⟨hsb,mem_erase.mpr ⟨hsa,hsJ⟩⟩))
  have hr (s) (hs : s ∈ L) (t) (ht : t ∈ L)
      (hs' : s ∉ (J.erase a).erase b) (ht' : t ∉ (J.erase a).erase b) :
      (remaining G L).Reachable s t := by
    have hl : L ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
    rcases he s hs' (hl hs) with rfl | rfl <;> rcases he t ht' (hl ht) with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact (show (remaining G L).Adj _ _ from ⟨hab,hs,ht⟩).reachable
    · exact (show (remaining G L).Adj _ _ from ⟨hab.symm,hs,ht⟩).reachable
    · exact SimpleGraph.Reachable.refl _
  obtain ⟨C,hC,hsub⟩ := apart_of_disconnected hbad hr
  exact hn ⟨C,mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans
    ((erase_subset _ _).trans (erase_subset _ _))),
    fun hh => (mem_erase.mp (mem_erase.mp (hsub hh)).2).1 rfl,
    fun hh => (mem_erase.mp (hsub hh)).1 rfl,w,hwJ,y,hy,hwy,hC⟩⟩

end Biconnected
end RecursiveTSP.Price.Exposure
