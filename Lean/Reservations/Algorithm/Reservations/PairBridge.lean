/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
The final-shore indexing and connected component bijection adapt
GridBridges and Residual, now with no cutoff on final excess.
-/
import Reservations.PairResidual

noncomputable section
set_option maxHeartbeats 1300000
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children)

def verts : Fin q.final.card ≃ ↥q.final := q.final.equivFin.symm
def U (i : Fin q.final.card) : Piece n := (q.verts i).val

theorem U_inj : Function.Injective q.U :=
  fun _ _ h => q.verts.injective (Subtype.ext h)

theorem U_mem (i : Fin q.final.card) : q.U i ∈ q.final := (q.verts i).property

theorem U_onto {V : Piece n} (hv : V ∈ q.final) : ∃ i, q.U i = V := by
  obtain ⟨i,hi⟩ := q.verts.surjective ⟨V,hv⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem U_image : univ.image q.U = q.final := by
  ext V
  simp only [mem_image,mem_univ,true_and]
  exact ⟨by rintro ⟨i,rfl⟩; exact q.U_mem i, q.U_onto⟩

def F : Finset (Sym2 (Fin q.final.card)) :=
  univ.filter (Sym2.lift ⟨fun i j => R.graph.Adj (q.U i) (q.U j),
    fun _ _ => propext ⟨Adj.symm, Adj.symm⟩⟩)

theorem mem_F {i j : Fin q.final.card} :
    s(i,j) ∈ q.F ↔ R.graph.Adj (q.U i) (q.U j) := by
  rw [F,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem F_sub : q.F ⊆ TSPGap.edgeFinset q.final.card := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have h : i ≠ j := fun h => (q.mem_F.mp he).ne (congrArg q.U h)
    simpa [TSPGap.edgeFinset] using h

theorem F_adj {i j : Fin q.final.card} :
    (edgeGraph q.F).Adj i j ↔ R.graph.Adj (q.U i) (q.U j) := by
  rw [edgeGraph_adj,q.mem_F]
  exact and_iff_left_of_imp fun h he => h.ne (congrArg q.U he)

theorem F_reach {i j : Fin q.final.card} :
    (edgeGraph q.F).Reachable i j ↔
      (Exposure.remaining R.graph q.final).Reachable (q.U i) (q.U j) := by
  constructor
  · intro h
    refine propagate_reachable h
      (fun a => (Exposure.remaining R.graph q.final).Reachable (q.U i) (q.U a))
      (Reachable.refl _) ?_
    intro a b ha hab
    have he : (Exposure.remaining R.graph q.final).Adj (q.U a) (q.U b) :=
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
  refine card_bij (fun C _ => cluster R.graph q.final (q.U (pick C))) ?_ ?_ ?_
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

theorem disjoint : (q.steps : Set (Step n)).PairwiseDisjoint Step.ends := by
  intro s hs t ht hne
  rcases q.order _ hs _ ht hne with he | he
  · exact s.disjoint_ends.mono_right ((Step.ends_sub (q.selected t ht).toAvailable).trans he)
  · exact (t.disjoint_ends.mono_right ((Step.ends_sub (q.selected s hs).toAvailable).trans he)).symm

theorem final_disjoint : Disjoint q.final (q.steps.biUnion Step.ends) := by
  refine disjoint_left.mpr (fun U hu hv => ?_)
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp s.disjoint_ends he (q.after s hs hu)

theorem children_split : R.children = q.final ∪ (q.steps.biUnion Step.ends) := by
  ext U
  rw [mem_union,mem_biUnion]
  refine ⟨q.cover U, ?_⟩
  rintro (h | ⟨s,hs,h⟩)
  · exact q.final_sub h
  · exact q.initial s hs (Step.ends_sub (q.selected s hs).toAvailable h)

theorem decompose (f : Piece n → ℝ) :
    (∑ U ∈ R.children, f U) = (∑ U ∈ q.final, f U) +
      ∑ s ∈ q.steps, (f s.U + f s.V) := by
  conv_lhs => rw [q.children_split]
  rw [sum_union q.final_disjoint, sum_biUnion q.disjoint]
  congr 1
  exact sum_congr rfl fun s hs => sum_pair (q.selected s hs).adj.ne


def loss (V : Piece n) := cutSum x V - ∑ W ∈ q.final.filter (R.graph.Adj V), pairSum x V W
def D := max ((∑ V ∈ q.final, q.loss V)-2) 0
def bridge := ∑ e ∈ q.F, if (edgeGraph q.F).IsBridge e then max 0 (1-Incidence.mass x q.U e) else 0

theorem reindex (f : Piece n → ℝ) : (∑ i, f (q.U i)) = ∑ V ∈ q.final, f V :=
  (sum_image (f := f) q.U_inj.injOn (s := univ)).symm.trans
    (congrArg (fun S => ∑ V ∈ S, f V) q.U_image)

theorem missing_eq (i : Fin q.final.card) : Incidence.missing x q.U q.F i = q.loss (q.U i) := by
  unfold Incidence.missing loss
  congr 1
  have he : (∑ j ∈ univ.erase i, if s(i,j) ∈ q.F then Incidence.mass x q.U s(i,j) else 0) =
      ∑ j, if s(i,j) ∈ q.F then Incidence.mass x q.U s(i,j) else 0 := by
    have h : s(i,i) ∉ q.F := fun he => (q.mem_F.mp he).ne rfl
    conv_rhs => rw [← add_sum_erase _ _ (mem_univ i),ite_eq_right h,zero_add]
  rw [he,sum_filter,← q.reindex (fun V => if R.graph.Adj (q.U i) V then pairSum x (q.U i) V else 0)]
  refine sum_congr rfl fun j _ => ?_
  simp only [q.mem_F]
  rfl

theorem bridge_deficit (hx : x ∈ subtourLP n) :
    (∑ s ∈ q.steps, (s.increase R : ℝ)) + q.bridge ≤ q.D / 2 := by
  have h := Incidence.bridge_deficit hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) q.F q.F_sub
  have hh : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  rw [hh,← q.pieces_card,q.piece_count,add_sub_cancel_left] at h
  exact h

theorem components (hx : x ∈ subtourLP n) :
    (∑ s ∈ q.steps, (s.increase R : ℝ)) ≤ q.D / 2 := by
  have hn : 0 ≤ q.bridge := sum_nonneg fun e _ => by
    split
    · exact le_max_left _ _
    · exact le_rfl
  exact (le_add_of_nonneg_right hn).trans (q.bridge_deficit hx)

end Reservations.Bands.Region.Schedule
