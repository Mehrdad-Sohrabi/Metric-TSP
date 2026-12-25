import Reservations.PathDirectEdges

/-!
# Orienting direct edges and charging distinct directed incidences
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct
set_option maxHeartbeats 140000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J K : Finset (Piece n)}
  {H : Labels q.final.card} {e : Label q.final.card}

def directBudget (J : Finset (Piece n)) :=
  ∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, markedExtra x U V

structure Orientation (H : Labels q.final.card) (J : Finset (Piece n)) where
  fromMark : Label q.final.card → Piece n
  toward : Label q.final.card → Piece n
  valid : ∀ e ∈ q.directEdges H J, q.Orient J e (fromMark e) (toward e)

theorem orientation (H : Labels q.final.card) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) : Nonempty (q.Orientation H J) := by
  have hh := fun e he => q.orient (H := H) (e := e) hx hq hj he
  choose! a b h using hh
  exact ⟨a,b,h⟩

namespace Orientation
variable {q} (o : q.Orientation H J)

def price (e) := q.height J (o.fromMark e)
def bonus (e) := markedExtra x (o.fromMark e) (o.toward e)
def pair (e : Label q.final.card) : Σ _ : Piece n, Piece n := ⟨o.fromMark e,o.toward e⟩

theorem inj : Set.InjOn o.pair (q.directEdges H J) := by
  intro e he f hf h
  have ho : o.fromMark e = o.fromMark f := congrArg Sigma.fst h
  have hd : o.toward e = o.toward f := congrArg (fun p : Σ _ : Piece n, Piece n => p.2) h
  apply Sym2.map.injective q.U_inj
  rw [(o.valid _ he).2.2.2.1,(o.valid _ hf).2.2.2.1,ho,hd]

theorem bonus_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) : 0 ≤ o.bonus e := by
  obtain ⟨hu,hv,_⟩ := o.valid _ he
  exact q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1

theorem paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 0.832 second Paths.Price.cap (o.price e) ≤
    min 1 (Incidence.mass x q.U e)+o.bonus e := by
  obtain ⟨hu,hv,_,hs,_⟩ := o.valid _ he
  rw [q.oriented_mass hs]
  have hi := (mem_filter.mp hu).1
  have hh := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1 hi))
  exact (le_add_of_nonneg_right (div_nonneg hh (by norm_num : (0:ℝ) ≤ 2))).trans
    (q.direct_price hx hq hj hu hv)

theorem sigma_charge {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (C : β → Finset γ)
    (f : α → Σ _ : β, γ) (c : β → γ → ℝ) (hi : Set.InjOn f A)
    (hf : ∀ a ∈ A, (f a).1 ∈ B ∧ (f a).2 ∈ C (f a).1)
    (hn : ∀ b ∈ B, ∀ d ∈ C b, 0 ≤ c b d) :
    ∑ a ∈ A, c (f a).1 (f a).2 ≤ ∑ b ∈ B, ∑ d ∈ C b, c b d := by
  have hs : A.image f ⊆ B.sigma C := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr (hf a ha)
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f := fun p => c p.1 p.2)
    (fun p hp _ => hn _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hp).2)
  rw [sum_image hi] at h
  rw [sum_sigma' B C c]
  exact h

theorem total (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    ∑ e ∈ q.directEdges H J, o.bonus e ≤ q.directBudget J := by
  have hf : ∀ e ∈ q.directEdges H J, (o.pair e).1 ∈ q.marked J ∧
      (o.pair e).2 ∈ usable R.graph J (o.pair e).1 :=
    fun e he => ⟨(o.valid _ he).1,(o.valid _ he).2.1⟩
  have hn : ∀ U ∈ q.marked J, ∀ V ∈ usable R.graph J U, 0 ≤ markedExtra x U V :=
    fun U hu V hv => q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1
  exact sigma_charge (q.directEdges H J) (q.marked J) (usable R.graph J)
    o.pair (markedExtra x) o.inj hf hn

end Orientation
end Reservations.Bands.Region.Schedule
