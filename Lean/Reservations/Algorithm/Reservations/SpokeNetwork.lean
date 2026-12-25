import Reservations.CloudWallForest
import Reservations.SpokePiece

/-!
# The scheduled spoke network from contact data

At a fixed cutoff `h`, the contacts of the selected sites come with a piece, a
far endpoint (the large member), a weight and a premium. This file builds the
network of `SpokeSchedule` from such data with no further choices:

* the forest is the price-ordered Kruskal forest (`Spokes.grow`) of the
  contacts below `h`, so `Network.Spans` holds (`Kruskal.incident`);
* the switch schedule is the ordered first-price schedule (`Network.arrange`),
  so the network is `Timely`;
* `Bounded` follows piece by piece from the cut identity of `SpokePiece`
  (`bounded_of_settings`): the spoke weight at a piece is at most
  `∑_{v ∈ K} d_v = 2 + D_K ≤ 2 + L_K`, whenever the weight at each child is
  at most its demand `d_v`.
-/
noncomputable section
namespace Reservations.Spokes
open Finset TSPGap
open scoped Classical

/-- Contact data at one cutoff `h`. -/
structure ContactData (ι κ σ : Type*) (h : ℝ) where
  key : ι → ℕ ×ₗ ℕ
  contacts : Finset ι
  pieces : Finset κ
  part : ι → κ
  site : ι → σ
  v : ι → ℝ
  premium : ι → ℝ
  loss : κ → ℝ
  width : 0 ≤ h
  parent : ∀ i ∈ contacts, part i ∈ pieces
  weights : ∀ i ∈ contacts, 0 ≤ v i
  nonnegative : ∀ i ∈ contacts, 0 ≤ premium i
  loss_nn : ∀ K ∈ pieces, 0 ≤ loss K

namespace ContactData
variable {ι κ σ : Type*} {h : ℝ} (Q : ContactData ι κ σ h)

/-- The contacts strictly below the cutoff. -/
def below : Finset ι := Q.contacts.filter fun i => Q.premium i < h

def order (i : ι) : ℝ ×ₗ (ℕ ×ₗ ℕ) := toLex (Q.premium i,Q.key i)

/-- The price-ordered Kruskal forest of the contacts below the cutoff. -/
def forest : Finset ι := (growRanked Q.part Q.site Q.order Q.below).choose

theorem ranked : RankedKruskal Q.part Q.site Q.order Q.below Q.forest :=
  (growRanked Q.part Q.site Q.order Q.below).choose_spec

theorem kruskal : Kruskal Q.part Q.site Q.premium Q.below Q.forest :=
  RankedKruskal.prices Q.ranked

/-- The network before the switch schedule. -/
def base : Network ι κ 0 h where
  contacts := Q.contacts
  pieces := Q.pieces
  forest := Q.forest
  part := Q.part
  v := Q.v
  premium := Q.premium
  loss := Q.loss
  scheduled := Fin.elim0
  time := Fin.elim0
  width := Q.width
  parent := Q.parent
  among := Q.kruskal.sub.trans (filter_subset _ _)
  weights := Q.weights
  nonnegative := Q.nonnegative
  low := fun _ hi => (mem_filter.mp (Q.kruskal.sub hi)).2
  events := fun j => j.elim0
  start := fun j => j.elim0
  stop := fun j => j.elim0
  degree := fun j => j.elim0

/-- Every contact below the cutoff has a forest spoke at its piece that is no
more expensive. -/
theorem spans : Q.base.Spans := by
  intro i hi hp
  obtain ⟨j,hj,eq,le⟩ := Q.kruskal.incident (mem_filter.mpr ⟨hi,hp⟩)
  exact ⟨j,hj,eq,le⟩

/-- The scheduled network: the Kruskal forest and the ordered first-price
switches. -/
def network : Network ι κ Q.base.called.card h := Q.base.arrange Q.spans

theorem network_contacts : Q.network.contacts = Q.contacts := rfl
theorem network_forest : Q.network.forest = Q.forest := rfl
theorem network_v : Q.network.v = Q.v := rfl
theorem network_loss : Q.network.loss = Q.loss := rfl

theorem timely : Q.network.Timely := Q.base.timely Q.spans Q.loss_nn

theorem ordered : Monotone Q.network.time := Q.base.ordered Q.spans

theorem one_per_piece : Function.Injective Q.network.scheduled := Q.base.one_per_piece Q.spans

/-- `Bounded` from a cut budget at each piece. -/
theorem bounded (hb : ∀ K ∈ Q.pieces,
    ∑ i ∈ Q.contacts.filter (fun i => Q.part i = K), Q.v i ≤ 2 + Q.loss K) :
    Q.network.Bounded :=
  hb

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ}

/-- `Bounded` from the cut identity at each piece. Each piece `K` has a piece
setting whose children contain the contact child of every contact at `K`; the
weight of the contacts at a child is at most its demand, and the loss at `K` is
at least `L_K` for the charged children. -/
theorem bounded_of_settings (hx : x ∈ subtourLP n) (S : κ → PieceBudget.Setting n x)
    (child : ι → Finset (Fin n))
    (hK : ∀ K ∈ Q.pieces, (S K).K.Nonempty)
    (hchild : ∀ i ∈ Q.contacts, child i ∈ (S (Q.part i)).K)
    (hW : ∀ K ∈ Q.pieces, ∀ V ∈ (S K).K,
      ∑ i ∈ Q.contacts.filter (fun i => Q.part i = K ∧ child i = V), Q.v i ≤ (S K).demand V)
    (hloss : ∀ K ∈ Q.pieces,
      (S K).loss ((Q.contacts.filter (fun i => Q.part i = K)).image child) ≤ Q.loss K) :
    Q.network.Bounded := by
  refine Q.bounded fun K hKp => ?_
  set C := Q.contacts.filter (fun i => Q.part i = K) with hC
  set Y := C.image child with hY
  have hYK : Y ⊆ (S K).K := by
    intro V hV
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hV
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact e ▸ hchild i hi
  have split : ∑ i ∈ C, Q.v i =
      ∑ V ∈ Y, ∑ i ∈ Q.contacts.filter (fun i => Q.part i = K ∧ child i = V), Q.v i := by
    rw [← sum_fiberwise_of_maps_to (s := C) (t := Y) (g := child)
      (fun i hi => mem_image_of_mem _ hi)]
    refine sum_congr rfl fun V _ => sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [hC,mem_filter,and_assoc]
  have tb := (S K).total_bound hx (hK K hKp) hYK
    (fun V => ∑ i ∈ Q.contacts.filter (fun i => Q.part i = K ∧ child i = V), Q.v i)
    (fun V hV => hW K hKp V (hYK hV))
  rw [split]
  linarith [hloss K hKp]

end ContactData
end Reservations.Spokes
