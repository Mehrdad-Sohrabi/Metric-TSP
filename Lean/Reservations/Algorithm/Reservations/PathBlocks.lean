/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
The vertex-block decomposition adapts Contraction, Usable,
Decomposition, ConnectedBlocks, AllBlocks and Nonseparating to the
residual graph of all surviving children.
-/
import Reservations.PairContact

noncomputable section
set_option maxHeartbeats 1300000

namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
variable {V : Type*} {G : SimpleGraph V} {A B : Finset V} {u w : V}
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

end Reservations.Bands.Residual
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {J : Finset V}
  {u v w : V}

structure Biconnected (G : SimpleGraph V) (J : Finset V) : Prop where
  size : 3 ≤ J.card
  connected : connectedOn G J
  erase : ∀ u ∈ J, connectedOn G (J.erase u)

def usable (G : SimpleGraph V) (J : Finset V) (u : V) :=
  J.filter fun v => G.Adj u v ∧ connectedOn G ((J.erase u).erase v)

theorem mem_usable : v ∈ usable G J u ↔
    v ∈ J ∧ G.Adj u v ∧ connectedOn G ((J.erase u).erase v) := mem_filter

theorem usable_symm (hu : u ∈ J) (h : v ∈ usable G J u) : u ∈ usable G J v := by
  obtain ⟨_,he,hc⟩ := mem_usable.mp h
  exact mem_usable.mpr ⟨hu,he.symm,by rw [erase_right_comm]; exact hc⟩

namespace Biconnected
variable (b : Biconnected G J)
include b

theorem third (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v) : ((J.erase u).erase v).Nonempty := by
  have h := card_erase_add_one hu
  have h' := card_erase_add_one (show v ∈ J.erase u from mem_erase.mpr ⟨hne.symm,hv⟩)
  have hs := b.size
  exact card_pos.mp (by omega)

theorem touch (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v)
    (hw : w ∈ (J.erase u).erase v) :
    ∃ a ∈ (J.erase u).erase v, G.Adj u a ∧
      (remaining G ((J.erase u).erase v)).Reachable w a := by
  rw [erase_right_comm] at hw ⊢
  exact neighbor_of_reachable G _ hw
    (b.erase v hv w (mem_erase.mp hw).2 u (mem_erase.mpr ⟨hne,hu⟩))

theorem other (hu : u ∈ J) (hw : w ∈ J.erase u) :
    ∃ v ∈ usable G J u, v ≠ w := by
  let L := J.erase u
  let C := fun a => cluster G (L.erase a) w
  let D := (L.erase w).filter (G.Adj u)
  have hn : D.Nonempty := by
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    obtain ⟨z,hz⟩ := b.third hu hw' hne.symm
    obtain ⟨a,ha,hadj,_⟩ := b.touch hu hw' hne.symm hz
    exact ⟨a,mem_filter.mpr ⟨ha,hadj⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image D (fun a => (C a).card) hn
  obtain ⟨hvw,hvL⟩ := mem_erase.mp (mem_filter.mp hv).1
  obtain ⟨hvu,hvJ⟩ := mem_erase.mp hvL
  have hw' : w ∈ L.erase v := mem_erase.mpr ⟨hvw.symm,hw⟩
  have hwC : w ∈ C v := cluster_self _ hw'
  have hc : connectedOn G (C v) := cluster_connected _ hw'
  refine ⟨v,mem_usable.mpr ⟨hvJ,(mem_filter.mp hv).2,?_⟩,hvw⟩
  suffices he : L.erase v = C v by
    change connectedOn G (L.erase v)
    rwa [he]
  refine Subset.antisymm ?_ (filter_subset _ _)
  intro z hz
  by_contra zmiss
  obtain ⟨t,ht,hadj,hzt⟩ := b.touch hu hvJ hvu.symm hz
  have htC : t ∉ C v := fun h => zmiss
    (mem_cluster.mpr ⟨hz,(mem_cluster.mp h).2.trans hzt.symm⟩)
  have htL : t ∈ L := (mem_erase.mp ht).2
  have htD : t ∈ D := mem_filter.mpr
    ⟨mem_erase.mpr ⟨fun h => htC (h.symm ▸ hwC),htL⟩,hadj⟩
  have hst : C v ⊆ L.erase t := by
    intro a ha
    exact mem_erase.mpr ⟨fun h => htC (h ▸ ha),(mem_erase.mp (mem_cluster.mp ha).1).2⟩
  have hsub : C v ⊆ C t := fun a ha => mem_cluster.mpr
    ⟨hst ha,(hc w hwC a ha).mono (remaining_mono _ hst)⟩
  obtain ⟨a,ha,hva,hwa⟩ := neighbor_of_reachable G L hw' (b.erase u hu w hw v hvL)
  have haC := hsub (mem_cluster.mpr ⟨ha,hwa⟩)
  have hvt : v ∈ L.erase t := mem_erase.mpr ⟨(mem_erase.mp ht).1.symm,hvL⟩
  have hed : (remaining G (L.erase t)).Adj a v := ⟨hva.symm,(mem_cluster.mp haC).1,hvt⟩
  have hvC : v ∈ C t := mem_cluster.mpr ⟨hvt,(mem_cluster.mp haC).2.trans hed.reachable⟩
  exact (not_lt.mpr (hmax t htD)) (card_lt_card (show C v ⊂ C t from
    ⟨hsub,fun h => (mem_erase.mp (mem_cluster.mp (h hvC)).1).1 rfl⟩))

theorem two (hu : u ∈ J) : 2 ≤ (usable G J u).card := by
  have hs := b.size
  have h := card_erase_add_one hu
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (J.erase u).card by omega)
  obtain ⟨v,hv,-⟩ := b.other hu hw
  obtain ⟨hvJ,he,-⟩ := mem_usable.mp hv
  obtain ⟨a,ha,hne⟩ := b.other hu (mem_erase.mpr ⟨he.ne.symm,hvJ⟩)
  exact one_lt_card.mpr ⟨a,ha,v,hv,hne⟩

end Biconnected
end Reservations.Bands.Residual

namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure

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
end Reservations.Bands.Residual

namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure

structure Decomposition {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) where
  blocks : Finset (Finset V)
  sub : ∀ J ∈ blocks, J ⊆ A
  cases : ∀ J ∈ blocks, (J.card = 2 ∧ connectedOn G J) ∨ Biconnected G J
  rank : (∑ J ∈ blocks, (J.card - 1)) + (clusters G A).card = A.card
  meet : ∀ J ∈ blocks, ∀ K ∈ blocks, J ≠ K → (J ∩ K).card ≤ 1
  cover : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → ∃ J ∈ blocks, u ∈ J ∧ v ∈ J
  absorb : ∀ J ∈ blocks, ∀ u ∈ J, connectedOn G ((cluster G A u).erase u) →
    ∀ v ∈ A, G.Adj u v → v ∈ J
  bridge : ∀ J ∈ blocks, J.card = 2 → ∀ u ∈ J, ∀ v ∈ J, G.Adj u v →
    ¬ ((remaining G A).deleteEdges {s(u,v)}).Reachable u v

end Reservations.Bands.Residual

namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure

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

end Reservations.Bands.Residual

namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A J : Finset V}

namespace Decomposition

theorem size_two (D : Decomposition G A) (hj : J ∈ D.blocks) : 2 ≤ J.card := by
  rcases D.cases J hj with h | h
  · exact h.1.ge
  · exact (show 2 ≤ 3 by omega).trans h.size

theorem nonempty (D : Decomposition G A) (hj : J ∈ D.blocks) : J.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (D.size_two hj))

end Decomposition

variable {C K : Finset V} {u v : V}

theorem component_sub (hc : C ∈ clusters G A) : C ⊆ A := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hc
  exact filter_subset _ _

theorem component_connected (hc : C ∈ clusters G A) : connectedOn G C := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  exact cluster_connected G hu

theorem component_nonempty (hc : C ∈ clusters G A) : C.Nonempty := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  exact ⟨_,cluster_self G hu⟩

theorem component_eq (hc : C ∈ clusters G A) (hu : u ∈ C) : C = cluster G A u := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  exact cluster_eq hu

theorem component_adj (hc : C ∈ clusters G A) (hu : u ∈ C)
    (hv : v ∈ A) (hadj : G.Adj u v) : v ∈ C := by
  rw [component_eq hc hu]
  exact (mem_erase.mp (adjacent_mem (component_sub hc hu) hv hadj)).2

theorem component_id (hc : C ∈ clusters G A) (hu : u ∈ C) : cluster G C u = C :=
  Subset.antisymm (filter_subset _ _) fun v hv =>
    mem_cluster.mpr ⟨hv,component_connected hc u hu v hv⟩

theorem component_single (hc : C ∈ clusters G A) : clusters G C = {C} := by
  obtain ⟨u,hu⟩ := component_nonempty hc
  ext K
  rw [clusters,mem_image,mem_singleton]
  exact ⟨fun ⟨v,hv,hv'⟩ => hv'.symm.trans (component_id hc hv),
    fun h => ⟨u,hu,(component_id hc hu).trans h.symm⟩⟩

theorem components_split (G : SimpleGraph V) (A : Finset V) :
    ∑ C : ↥(clusters G A), C.val.card = A.card := by
  have hu : (clusters G A).biUnion id = A := by
    ext u
    rw [mem_biUnion]
    exact ⟨fun ⟨_,hc,hu⟩ => component_sub hc hu,
      fun h => ⟨_,mem_image_of_mem _ h,cluster_self G h⟩⟩
  have hd : (↑(clusters G A) : Set (Finset V)).PairwiseDisjoint id := by
    intro C hC K hK hne
    exact disjoint_left.mpr fun _ hu hv =>
      hne ((component_eq hC hu).trans (component_eq hK hv).symm)
  rw [← sum_subtype (clusters G A) (fun _ => Iff.rfl) card]
  exact (card_biUnion hd).symm.trans (congrArg card hu)

private theorem component_bridge (hc : C ∈ clusters G A) (hu : u ∈ C)
    (h : ¬ ((remaining G C).deleteEdges {s(u,v)}).Reachable u v) :
    ¬ ((remaining G A).deleteEdges {s(u,v)}).Reachable u v := by
  intro hr
  let M := (remaining G C).deleteEdges {s(u,v)}
  refine h (propagate_reachable hr (fun t => t ∈ C ∧ M.Reachable u t)
    ⟨hu,SimpleGraph.Reachable.refl _⟩ ?_).2
  intro s t hs he
  obtain ⟨he,hne⟩ := SimpleGraph.deleteEdges_adj.mp he
  have ht := component_adj hc hs.1 he.2.2 he.1
  have hst : M.Adj s t := SimpleGraph.deleteEdges_adj.mpr ⟨⟨he.1,hs.1,ht⟩,hne⟩
  exact ⟨ht,hs.2.trans hst.reachable⟩

/-- A block decomposition exists for every induced subgraph. -/
theorem decompose (G : SimpleGraph V) (A : Finset V) : Nonempty (Decomposition G A) := by
  let I := ↥(clusters G A)
  let d (i : I) := Classical.choice (decompose_connected G i.val
    (component_nonempty i.property) (component_connected i.property))
  let F (i : I) := (d i).blocks
  have eq (i j : I) {u : V} (hi : u ∈ i.val) (hj : u ∈ j.val) : i = j :=
    Subtype.ext ((component_eq i.property hi).trans (component_eq j.property hj).symm)
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ hne
    refine disjoint_left.mpr fun J hi hj => ?_
    obtain ⟨u,hu⟩ := (d i).nonempty hi
    exact hne (eq i j ((d i).sub J hi hu) ((d j).sub J hj hu))
  refine ⟨⟨univ.biUnion F,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro J hJ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    exact ((d i).sub J hi).trans (component_sub i.property)
  · intro J hJ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    exact (d i).cases J hi
  · rw [sum_biUnion hd,← components_split G A]
    have hcard : (clusters G A).card = ∑ _ : I, (1 : ℕ) := by
      simp [I]
    rw [hcard,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := (d i).rank
    rw [component_single i.property,card_singleton] at h
    exact h
  · intro J hJ K hK hne
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hK
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain rfl := eq i j ((d i).sub J hi (mem_inter.mp hu).1)
      ((d j).sub K hj (mem_inter.mp hu).2)
    exact card_le_one.mp ((d i).meet J hi K hj hne) u hu v hv
  · intro u hu v hv hadj
    let i : I := ⟨_,mem_image_of_mem _ hu⟩
    have hi : u ∈ i.val := cluster_self G hu
    obtain ⟨J,hJ,h₁,h₂⟩ := (d i).cover u hi v (component_adj i.property hi hv hadj) hadj
    exact ⟨J,mem_biUnion.mpr ⟨i,mem_univ _,hJ⟩,h₁,h₂⟩
  · intro J hJ u hu hconn v hv hadj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    have hm := (d i).sub J hi hu
    refine (d i).absorb J hi u hu ?_ v (component_adj i.property hm hv hadj) hadj
    rw [component_id i.property hm,component_eq i.property hm]
    exact hconn
  · intro J hJ h₂ u hu v hv hadj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    exact component_bridge i.property ((d i).sub J hi hu)
      ((d i).bridge J hi h₂ u hu v hv hadj)

end Reservations.Bands.Residual

