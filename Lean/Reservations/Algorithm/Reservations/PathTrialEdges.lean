import Reservations.PathFace

/-! # Counting a tested tree edge once -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {e : Label q.final.card} {B : Labels q.final.card} {i j : Fin q.final.card}

def trialEdges (H : Labels q.final.card) (J : Finset (Piece n)) :=
  H.filter fun e => ∃ U V, V ∈ q.options H J U ∧ Sym2.map q.U e = s(U,V)

def Ready (H : Labels q.final.card) (J : Finset (Piece n)) (U : Piece n) : Prop :=
  U ∈ q.ordinary ∧ FullAt R.graph (q.indexed H) J U

theorem pair_test (hj : J ∈ q.cyclic) (h : Forest H (q.blockEdges J))
    (he : s(i,j) ∈ H) (hi : q.Ready H J (q.U i)) (hk : q.Ready H J (q.U j)) :
    s(i,j) ∈ q.trialEdges H J := by
  have sub := h.sub.trans (q.block_sub J)
  have adj := q.adj_of_mem sub he
  refine mem_filter.mpr ⟨he,?_⟩
  rcases q.local_test hj h hi.2 hk.2 adj with ⟨S,a,t⟩|⟨S,a,t⟩
  · exact ⟨_,_,q.options_mem.mpr ⟨hk.2.1,hi.1,S,a,t⟩,rfl⟩
  exact ⟨_,_,q.options_mem.mpr ⟨hi.2.1,hk.1,S,a,t⟩,Sym2.eq_swap⟩

theorem leaf_test (hj : J ∈ q.cyclic) (h : Forest H (q.blockEdges J))
    (he : s(i,j) ∈ H) (hi : q.Ready H J (q.U i))
    (hk : LeafAt (q.indexed H) J (q.U j) (q.U i)) :
    s(i,j) ∈ q.trialEdges H J := by
  have sub := h.sub.trans (q.block_sub J)
  have adj := q.adj_of_mem sub he
  have hm := (q.block_mem.mp (h.sub he)).2.2
  obtain ⟨S,a,_⟩ := hi.2.has_other (q.indexed_forest h.acyclic) hm adj
  have t := a.leaf (q.block_spanning (mem_filter.mp hj).1 h) hk
  exact mem_filter.mpr ⟨he,_,_,q.options_mem.mpr ⟨hm,hi.1,S,a,t⟩,rfl⟩

theorem tested_le_bill (h : B ⊆ q.trialEdges H J) :
    (∑ e ∈ B, (1-q.cap e)) ≤ ∑ U ∈ J, q.trialBill H J U := by
  have pick : ∀ e ∈ B, ∃ U V, V ∈ q.options H J U ∧ Sym2.map q.U e = s(U,V) :=
    fun _ he => (mem_filter.mp (h he)).2
  choose! u v hv using pick
  let f := fun e => (⟨u e,v e⟩ : Σ _ : Piece n, Piece n)
  have inj : Set.InjOn f B := by
    intro e he g hg eq
    have h₁ : u e = u g := congrArg Sigma.fst eq
    have h₂ : v e = v g := congrArg (fun p : Σ _ : Piece n, Piece n => p.2) eq
    apply Sym2.map.injective q.U_inj
    rw [(hv _ he).2,(hv _ hg).2,h₁,h₂]
  have range : B.image f ⊆ J.sigma (q.options H J) := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,S,i,_⟩ := q.options_mem.mp (hv _ he).1
    exact mem_sigma.mpr ⟨i.inside,(hv _ he).1⟩
  let w := fun a : Σ _ : Piece n, Piece n => face x a.1 a.2
  have le := sum_le_sum_of_subset_of_nonneg range (f := w) (fun a _ _ => face_nn _ _ _)
  rw [sum_image inj,sum_sigma] at le
  refine le_trans (le_of_eq (sum_congr rfl ?_)) le
  intro e he
  rw [cap,q.oriented_mass (hv _ he).2]
  rfl

def blockLosses (J : Finset (Piece n)) := ∑ U ∈ J ∩ q.ordinary, q.loss U

theorem tested_le (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (h : B ⊆ q.trialEdges H J) :
    (∑ e ∈ B, (1-q.cap e)) ≤ q.blockLosses J + ∑ U ∈ J, q.prize H J U := by
  refine (q.tested_le_bill h).trans ((sum_le_sum fun U hu => q.trial_bill hx hj hu).trans_eq ?_)
  rw [sum_add_distrib,← sum_filter,blockLosses]
  congr 2

end Reservations.Bands.Region.Schedule
