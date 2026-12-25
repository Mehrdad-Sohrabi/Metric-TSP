import Reservations.PathTodayClassCount
import Reservations.PathTodayPolesBypass

/-! # Terminal incidence on intact strings

At a terminal incident to just one retained rim, the corresponding
intact string is unique. If this happens at both ends of the same
string, its heavy component has just two terminals. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J K A B : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem whole_rim_held : q.retainedRims H J ⊆ H := by
  intro e he
  obtain ⟨A,ha,hr⟩ := mem_biUnion.mp he
  exact (q.unbroken_mem.mp ha).2 (mem_sdiff.mp hr).1

theorem whole_rim_end (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (ha : A ∈ q.unbroken H J) (hv : V ∈ (q.ends J A).image Prod.snd) :
    ∃ e ∈ q.linksAt (q.retainedRims H J) V, e ∈ q.rimLinks J A := by
  obtain ⟨⟨X,Y⟩,xy,eq⟩ := mem_image.mp hv
  change Y = V at eq
  subst Y
  obtain ⟨xa,vt,adj⟩ := directed_mem.mp xy
  obtain ⟨aa,intact⟩ := q.unbroken_mem.mp ha
  have xv := q.pole_intact_adj hj aa intact xa (q.terminal_sub J vt) adj
  obtain ⟨e,_,rim,label⟩ := q.rim_for_terminal h xa vt xv
  exact ⟨e,mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,ha,rim⟩,by rw [label];simp⟩,rim⟩

theorem whole_rim_unique (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (ha : A ∈ q.unbroken H J) (hv : V ∈ (q.ends J A).image Prod.snd)
    (hb : B ∈ q.unbroken H J) (hv' : V ∈ (q.ends J B).image Prod.snd)
    (one : q.valence (q.retainedRims H J) V ≤ 1) : A = B := by
  obtain ⟨e,he,ea⟩ := q.whole_rim_end hj h ha hv
  obtain ⟨p,hp,pb⟩ := q.whole_rim_end hj h hb hv'
  obtain rfl := card_le_one.mp one _ he _ hp
  by_contra ne
  exact disjoint_left.mp
    (q.stringEdges_disjoint hj (q.unbroken_mem.mp ha).1 (q.unbroken_mem.mp hb).1 ne)
    (mem_sdiff.mp ea).1 (mem_sdiff.mp pb).1

theorem sole_string_pair (hj : q.relevant J) (h : q.First H J)
    (ha : A ∈ q.unbroken H J) (hv : V ∈ (q.ends J A).image Prod.snd)
    (hw : W ∈ (q.ends J A).image Prod.snd) (ne : V ≠ W)
    (oneV : q.valence (q.retainedRims H J) V ≤ 1)
    (oneW : q.valence (q.retainedRims H J) W ≤ 1) :
    A ∉ q.largeStrings H J := by
  intro large
  have aa := (q.unbroken_mem.mp ha).1
  obtain ⟨P,Q,pq,pair⟩ := q.string_ends hj.1 (q.rim_two hj) aa
  let E := (q.ends J A).image Prod.snd
  have card : E.card ≤ 2 := card_image_le.trans
    (by rw [pair,card_pair (fun eq => pq (congrArg Prod.snd eq))])
  have subset : E ⊆ {V,W} := by
    apply subset_of_eq
    symm
    refine eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw)) ?_
    rwa [card_pair ne]
  have one (D) (hd : D ∈ E) : q.valence (q.retainedRims H J) D ≤ 1 := by
    rcases mem_insert.mp (subset hd) with rfl|rfl'
    · exact oneV
    rw [mem_singleton.mp rfl']
    exact oneW
  have term (D) (hd : D ∈ E) : D ∈ q.terminals J := by
    obtain ⟨⟨X,Y⟩,hy,rfl⟩ := mem_image.mp hd
    exact (directed_mem.mp hy).2.1
  let K := cluster (q.indexed H) J V
  have vj := q.terminal_sub J (term V hv)
  have vc : V ∈ K := cluster_self _ vj
  have hc : K ∈ clusters (q.indexed H) J := mem_image_of_mem _ vj
  obtain ⟨⟨U,L⟩,ul,eq⟩ := mem_image.mp hv
  change L = V at eq
  subst L
  obtain ⟨ua,_,uv⟩ := directed_mem.mp ul
  have uo := mem_inter.mp (component_sub aa ua)
  have uc : U ∈ K := component_adj hc vc uo.1
    (q.pole_intact_adj hj.1 aa (q.unbroken_mem.mp ha).2 ua vj uv).symm
  have hk : K ∈ q.heavyClasses H J := mem_selected.mpr ⟨hc,U,mem_sdiff.mpr ⟨uc,
    fun t => (mem_sdiff.mp t).2 uo.2⟩⟩
  have bound : K ∩ q.terminals J ⊆ E := by
    intro Z hz
    obtain ⟨zk,zt⟩ := mem_inter.mp hz
    let Track := fun Y => Y ∈ E ∨ ∃ B ∈ q.strings J, Y ∈ B ∧
        ∃ D ∈ E, ∃ X ∈ B, (q.indexed H).Adj X D
    have path : Track Z := by
      refine propagate_reachable (mem_cluster.mp zk).2 Track (.inl hv) ?_
      intro Y X reach yx
      have xj := yx.2.2
      rcases reach with yd|⟨B,bb,yb,D,de,L,lb,ld⟩
      · have xo := (q.basis_touches h.1 yx.1).resolve_left (mem_sdiff.mp (term Y yd)).2
        have xi := mem_inter.mpr ⟨xj,xo⟩
        exact .inr ⟨_,mem_image_of_mem _ xi,cluster_self _ xi,Y,yd,X,cluster_self _ xi,yx.1.symm⟩
      have ad := (mem_usable.mp (q.basis_core hj.1 h.1 yx.1)).2
      by_cases xo : X ∈ q.ordinary
      · exact .inr ⟨B,bb,component_adj bb yb (mem_inter.mpr ⟨xj,xo⟩) ad,D,de,L,lb,ld⟩
      by_cases dx : D = X
      · exact .inl (dx ▸ de)
      have xt : X ∈ q.terminals J := mem_sdiff.mpr ⟨xj,xo⟩
      have ub := q.unbroken_of_distinct hj h bb lb yb (term D de) xt ld yx.1 dx
      have ds : D ∈ (q.ends J B).image Prod.snd :=
        mem_image.mpr ⟨(L,D),directed_mem.mpr ⟨lb,term D de,
          (mem_usable.mp (q.basis_core hj.1 h.1 ld)).2⟩,rfl⟩
      have beq := q.whole_rim_unique hj.1 h.1 ha de ub ds (one D de)
      subst B
      exact .inl (mem_image.mpr ⟨(Y,X),directed_mem.mpr ⟨yb,xt,ad⟩,rfl⟩)
    exact path.resolve_right fun ⟨B,bb,zb,_⟩ => (mem_sdiff.mp zt).2 (mem_inter.mp (component_sub bb zb)).2
  have eq : (K ∩ q.terminals J).card = 2 :=
    Nat.le_antisymm ((card_le_card bound).trans card) (q.heavy_class_two hj h.1 hk)
  exact (mem_filter.mp large).2 ⟨K,mem_filter.mpr ⟨hk,eq⟩,q.string_in_class hj.1 h.1 aa hk ua uc⟩

theorem whole_rim_sum (hj : q.relevant J) (h : Forest H (q.heavyPool J)) :
    (∑ V ∈ q.terminals J, q.valence (q.retainedRims H J) V) ≤
      2*(q.unbroken H J).card := by
  have sub := (q.whole_rim_held (H:=H) (J:=J)).trans h.sub
  have hd : Disjoint (J ∩ q.ordinary) (q.terminals J) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  have eq : (J ∩ q.ordinary) ∪ q.terminals J = J := by
    ext V
    simp only [mem_union,mem_inter,terminals,mem_sdiff]
    tauto
  have split := sum_union (f:=q.valence (q.retainedRims H J)) hd
  rw [eq,q.valence_sum (sub.trans inter_subset_right),q.pool_incidence sub] at split
  have cap := q.retainedRims_bound hj H
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.sole_string_pair
#print axioms Reservations.Bands.Region.Schedule.whole_rim_sum
