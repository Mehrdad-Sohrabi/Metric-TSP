import Reservations.PathDirection

/-!
# No marked incidence is charged in two different blocks
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct
set_option maxHeartbeats 180000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J K : Finset (Piece n)}
  {H : Labels q.final.card} {e : Label q.final.card}

theorem unique_mark (hj : J ∈ q.cyclic) (hk : K ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hu' : U ∈ q.marked K) : J = K :=
  q.only_block (mem_filter.mp hj).1 hk (mem_filter.mp hu).1 (mem_filter.mp hu').1
    (mem_sdiff.mp (mem_filter.mp hu).2.1).1

theorem total_directBudget (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ J ∈ q.cyclic, q.directBudget J) ≤
      Paths.Global.hiRate * ∑ V ∈ q.final, q.directExtra V := by
  let A := q.cyclic.sigma fun J => (q.marked J).sigma (usable R.graph J)
  let B := q.final.sigma fun V => q.sources V \ q.ordinary
  let f : (Σ _ : Finset (Piece n), Σ _ : Piece n, Piece n) → Σ _ : Piece n, Piece n :=
    fun p => ⟨p.2.2,p.2.1⟩
  have hs : A.image f ⊆ B := by
    intro p hp
    obtain ⟨⟨J,U,V⟩,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨hj,h⟩ := mem_sigma.mp ha
    obtain ⟨hu,hv⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨q.blocks.sub J (mem_filter.mp hj).1 (mem_usable.mp hv).1,
      q.marked_source hj hu hv⟩
  have hin : Set.InjOn f A := by
    rintro ⟨J,U,V⟩ hp ⟨K,U',V'⟩ hp' he
    have hu : U = U' := congrArg (fun x : Σ _ : Piece n, Piece n => x.2) he
    have hv : V = V' := congrArg Sigma.fst he
    subst U' V'
    obtain ⟨hj,h⟩ := mem_sigma.mp hp
    obtain ⟨hk,h'⟩ := mem_sigma.mp hp'
    have heq := q.unique_mark hj hk (mem_sigma.mp h).1 (mem_sigma.mp h').1
    change J = K at heq
    subst K
    rfl
  have hin' : ∀ a ∈ A, (f a).1 ∈ q.final ∧ (f a).2 ∈ q.sources (f a).1 \ q.ordinary := by
    intro a ha
    exact mem_sigma.mp (hs (mem_image_of_mem _ ha))
  have h := Orientation.sigma_charge A q.final (fun V => q.sources V \ q.ordinary)
    f (fun V U => markedExtra x U V) hin hin' (fun V hV U hu =>
      q.marked_extra_nn hx hq (mem_sdiff.mp hu).1)
  have hh : (∑ J ∈ q.cyclic, q.directBudget J) =
      ∑ p ∈ A, markedExtra x (f p).2 (f p).1 := by
    unfold A
    rw [sum_sigma]
    refine sum_congr rfl fun J hJ => ?_
    rw [sum_sigma]
    rfl
  rw [hh]
  refine h.trans_eq ?_
  simp only [markedExtra,directExtra,mul_sum]

end Reservations.Bands.Region.Schedule
