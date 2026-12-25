import RecursiveTSP.GridExposure
import RecursiveTSP.Blocks
import RecursiveTSP.Bridges
import TSPGap.MatchingSetup

/-!
# Bridge deficits of surviving child cells

The numbered graph below is isomorphic to the graph induced by the
surviving child cells. Its pair weights are the original LP masses
between cells. Cutting the union of each proper subfamily supplies the
rank inequalities needed in the bridge deletion argument.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure SimpleGraph

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children)

def verts : Fin q.survive.card ≃ ↥q.survive := q.survive.equivFin.symm
def U (i : Fin q.survive.card) : Shore n := (q.verts i).val

theorem U_inj : Function.Injective q.U :=
  fun _ _ h => q.verts.injective (Subtype.ext h)

theorem U_mem (i : Fin q.survive.card) : q.U i ∈ q.survive := (q.verts i).property

theorem U_onto {V : Shore n} (hv : V ∈ q.survive) : ∃ i, q.U i = V := by
  obtain ⟨i,hi⟩ := q.verts.surjective ⟨V,hv⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem U_image : univ.image q.U = q.survive := by
  ext V
  simp only [mem_image,mem_univ,true_and]
  exact ⟨by rintro ⟨i,rfl⟩; exact q.U_mem i, q.U_onto⟩

def z : Sym2 (Fin q.survive.card) → ℝ :=
  Sym2.lift ⟨fun i j => pairSum x (q.U i) (q.U j),fun _ _ => pairSum_comm x _ _⟩

def F : Finset (Sym2 (Fin q.survive.card)) :=
  univ.filter (Sym2.lift ⟨fun i j => R.graph.Adj (q.U i) (q.U j),
    fun _ _ => propext ⟨Adj.symm, Adj.symm⟩⟩)

def bridges := q.F.filter (fun e => (edgeGraph q.F).IsBridge e ∧ q.z e < 1)
def bridge := ∑ e ∈ q.bridges, (1 - q.z e)

theorem bridge_nonneg : 0 ≤ q.bridge :=
  sum_nonneg fun _ he => sub_nonneg.mpr (mem_filter.mp he).2.2.le

theorem z_pair (i j : Fin q.survive.card) : q.z s(i,j) = pairSum x (q.U i) (q.U j) :=
  rfl

theorem z_nonneg (hx : x ∈ subtourLP n) (e : Sym2 (Fin q.survive.card)) :
    0 ≤ q.z e := by
  induction e using Sym2.ind
  exact pairSum_nonneg hx.1 _ _

theorem mem_F {i j : Fin q.survive.card} :
    s(i,j) ∈ q.F ↔ R.graph.Adj (q.U i) (q.U j) := by
  rw [F,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem F_sub : q.F ⊆ TSPGap.edgeFinset q.survive.card := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have h : i ≠ j := fun h => (q.mem_F.mp he).ne (congrArg q.U h)
    simpa [TSPGap.edgeFinset] using h

theorem F_adj {i j : Fin q.survive.card} :
    (edgeGraph q.F).Adj i j ↔ R.graph.Adj (q.U i) (q.U j) := by
  rw [edgeGraph_adj,q.mem_F]
  exact and_iff_left_of_imp fun h he => h.ne (congrArg q.U he)

private theorem sum_index {k : ℕ} (z : Sym2 (Fin k) → ℝ) (S : Finset (Fin k)) :
    2 * (∑ e ∈ insideEdges S, z e) = ∑ i ∈ S, ∑ j ∈ S.erase i, z s(i,j) := by
  rw [← sum_offDiag_eq_two_mul]
  refine sum_finset_product' S.offDiag S (fun i => S.erase i) ?_ (f := fun i j => z s(i,j))
  intro p
  rw [mem_offDiag,mem_erase]
  tauto

def excess (i : Fin q.survive.card) := cutSum x (q.U i) - 2

theorem cut_bound (hx : x ∈ subtourLP n) (S : Finset (Fin q.survive.card))
    (hs : S.Nonempty) (hn : S ≠ univ) :
    (∑ e ∈ insideEdges S, q.z e) ≤ S.card - 1 + (∑ i ∈ S, q.excess i) / 2 := by
  let A := S.image q.U
  have hsub : A ⊆ R.children := by
    intro V hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact q.survive_sub (q.U_mem i)
  have hsep : (A : Set (Shore n)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => R.children_disjoint (hsub ha) (hsub hb) hne
  have ha : (A.biUnion id).Nonempty := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨v,hv⟩ := (R.mem_children.mp (q.survive_sub (q.U_mem i))).1.nonempty
    exact ⟨v,mem_biUnion.mpr ⟨q.U i,mem_image_of_mem _ hi,hv⟩⟩
  have hp : A.biUnion id ≠ univ := by
    intro heq
    apply hn
    refine univ_subset_iff.mp ?_
    intro i _
    have hi := q.survive_sub (q.U_mem i)
    obtain ⟨v,hv⟩ := (R.mem_children.mp hi).1.nonempty
    obtain ⟨V,hV,hv'⟩ := mem_biUnion.mp (show v ∈ A.biUnion id from heq.symm ▸ mem_univ _)
    have h : q.U i = V := by
      by_contra hn
      exact disjoint_left.mp (R.children_disjoint hi (hsub hV) hn) hv hv'
    obtain ⟨j,hj,he⟩ := mem_image.mp hV
    exact q.U_inj (he.trans h.symm) ▸ hj
  have h := hx.2.2 _ ha hp
  rw [cutSum_biUnion_eq x A hsep] at h
  have hm : internalPairSum x A = 2 * ∑ e ∈ insideEdges S, q.z e := by
    rw [sum_index, internalPairSum, show A = S.image q.U from rfl, sum_image q.U_inj.injOn]
    refine sum_congr rfl fun i _ => ?_
    rw [← image_erase q.U_inj, sum_image q.U_inj.injOn]
    rfl
  rw [hm, show A = S.image q.U from rfl, sum_image q.U_inj.injOn] at h
  rw [show (∑ i ∈ S, q.excess i) = (∑ i ∈ S, cutSum x (q.U i)) - S.card * 2 by
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]; rfl]
  linarith only [h]

theorem F_mass :
    2 * (∑ e ∈ q.F, q.z e) =
      ∑ i, ∑ V ∈ q.neighbors (q.U i), pairSum x (q.U i) V := by
  let z' := fun e => if e ∈ q.F then q.z e else 0
  have hz : (∑ e ∈ insideEdges univ, z' e) = ∑ e ∈ q.F, q.z e := by
    rw [insideEdges_univ]
    unfold z'
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr q.F_sub]
  rw [← hz,sum_index]
  refine sum_congr rfl fun i _ => ?_
  have h : q.neighbors (q.U i) =
      ((univ.erase i).filter fun j => s(i,j) ∈ q.F).image q.U := by
    ext V
    constructor
    · intro hV
      obtain ⟨hs,ha⟩ := q.neighbors_mem hV
      obtain ⟨j,rfl⟩ := q.U_onto hs
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun he => ha.ne (congrArg q.U he.symm), mem_univ _⟩,q.mem_F.mpr ha⟩,rfl⟩
    · intro hV
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hV
      exact mem_filter.mpr ⟨q.U_mem _,q.mem_F.mp (mem_filter.mp hj).2⟩
  rw [h,sum_image q.U_inj.injOn,sum_filter]
  rfl

theorem F_total :
    2 * (q.survive.card : ℝ) + (∑ i, q.excess i) - 2 * (∑ e ∈ q.F, q.z e) =
      ∑ V ∈ q.survive, q.loss V := by
  have hs : (∑ V ∈ q.survive, q.loss V) = ∑ i, q.loss (q.U i) := by
    exact (sum_image (f := q.loss) q.U_inj.injOn (s := univ) |>.symm.trans
      (congrArg (fun S => ∑ V ∈ S, q.loss V) q.U_image)).symm
  rw [hs,q.F_mass]
  simp only [excess,loss,neighbors,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  ring

theorem F_reach {i j : Fin q.survive.card} :
    (edgeGraph q.F).Reachable i j ↔
      (Exposure.remaining R.graph q.survive).Reachable (q.U i) (q.U j) := by
  constructor
  · intro h
    refine propagate_reachable h
      (fun a => (Exposure.remaining R.graph q.survive).Reachable (q.U i) (q.U a))
      (Reachable.refl _) ?_
    intro a b ha hab
    have he : (Exposure.remaining R.graph q.survive).Adj (q.U a) (q.U b) :=
      ⟨q.F_adj.mp hab, q.U_mem _,q.U_mem _⟩
    exact ha.trans he.reachable
  · intro h
    refine propagate_reachable h
      (fun V => ∀ k, q.U k = V → (edgeGraph q.F).Reachable i k)
      (fun k hk => by rw [q.U_inj hk]) ?_ j rfl
    intro V W hV hw k hk
    obtain ⟨l,hl⟩ := q.U_onto hw.2.1
    exact (hV _ hl).trans (q.F_adj.mpr (by rw [hl,hk]; exact hw.1)).reachable

theorem pieces_card : q.pieces.card = numComp q.F := by
  let pick := fun C : (edgeGraph q.F).ConnectedComponent => C.exists_rep.choose
  have h (C : (edgeGraph q.F).ConnectedComponent) :
      (edgeGraph q.F).connectedComponentMk (pick C) = C := C.exists_rep.choose_spec
  symm
  unfold numComp
  rw [← card_univ]
  refine card_bij (fun C _ => cluster R.graph q.survive (q.U (pick C))) ?_ ?_ ?_
  · exact fun C _ => mem_image_of_mem _ (q.U_mem _)
  · intro C _ D _ he
    have he' := cluster_self R.graph (q.U_mem (pick D))
    rw [← he] at he'
    exact (h C).symm.trans ((ConnectedComponent.sound
      (q.F_reach.mpr (mem_cluster.mp he').2)).trans (h D))
  · intro P hp
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hp
    obtain ⟨i,rfl⟩ := q.U_onto hV
    let C := (edgeGraph q.F).connectedComponentMk i
    exact ⟨C,mem_univ _,cluster_eq (mem_cluster.mpr
      ⟨q.U_mem _,q.F_reach.mp (ConnectedComponent.exact (h C))⟩)⟩

theorem parts (hx : x ∈ subtourLP n) :
    max ((q.pieces.card : ℝ) - 1) 0 + q.bridge ≤ q.D / 2 := by
  by_cases hk : 0 < q.survive.card
  · have hh := bridge_deficit hk q.F_sub (show q.bridges ⊆ q.F from filter_subset _ _)
      (fun _ he => (mem_filter.mp he).2.1) q.z q.excess (q.z_nonneg hx) (q.cut_bound hx)
    have hn : 1 ≤ numComp q.F :=
      Fintype.card_pos_iff.mpr ⟨(edgeGraph q.F).connectedComponentMk ⟨0,hk⟩⟩
    rw [q.F_total] at hh
    rw [q.pieces_card, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hn))]
    exact hh
  · have he : q.survive = ∅ := card_eq_zero.mp (by omega)
    have hb : q.bridges = ∅ := by
      refine eq_empty_of_forall_notMem fun e _ => ?_
      induction e using Sym2.ind with
      | _ i j =>
        have hm := q.U_mem i
        rw [he] at hm
        exact notMem_empty _ hm
    have hp : q.pieces = ∅ := by simp [pieces,clusters,he]
    rw [hp,bridge,hb,sum_empty,add_zero]
    norm_num
    exact div_nonneg (le_max_right _ _) (by norm_num)

theorem bridge_of_delete {i j : Fin q.survive.card}
    (hd : ¬ ((Exposure.remaining R.graph q.survive).deleteEdges {s(q.U i,q.U j)}).Reachable
      (q.U i) (q.U j)) : (edgeGraph q.F).IsBridge s(i,j) := by
  rw [isBridge_iff]
  intro h
  let G := (Exposure.remaining R.graph q.survive).deleteEdges {s(q.U i,q.U j)}
  apply hd
  refine propagate_reachable h (fun k => G.Reachable (q.U i) (q.U k)) (Reachable.refl _) ?_
  intro a b ha hab
  rw [deleteEdges_adj] at hab
  have he : G.Adj (q.U a) (q.U b) := by
    refine deleteEdges_adj.mpr ⟨⟨q.F_adj.mp hab.1,q.U_mem _,q.U_mem _⟩,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff] at hab ⊢
    exact fun h' => hab.2 (h'.imp
      (fun hh => ⟨q.U_inj hh.1,q.U_inj hh.2⟩) (fun hh => ⟨q.U_inj hh.1,q.U_inj hh.2⟩))
  exact ha.trans he.reachable

end RecursiveTSP.Price.Grid.Region.Schedule
