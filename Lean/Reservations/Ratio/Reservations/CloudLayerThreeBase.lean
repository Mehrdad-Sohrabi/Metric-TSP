import Reservations.CloudLayerThree

/-!
# Preserving a fractional forest when inactive strings are put back

Capturing the full cycle rank implies that every inactive representative
contributes one unit of rank. Such representatives get weight one in a
fractional basis without changing any active weight.
-/
noncomputable section
namespace Reservations.Paths.Density
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Graphic
set_option maxHeartbeats 3000000
variable {m : ℕ} {H E A : Labels m} {p : Vec m}

def onSupport (A : Labels m) (p : Vec m) : Vec m := fun e => if e ∈ A then p e else 1

theorem support_sum (A S : Labels m) (p : Vec m) :
    (∑ e ∈ S, onSupport A p e) = (∑ e ∈ S ∩ A, p e) + (S ∪ A).card - A.card := by
  have eq : S \ A = (S ∪ A) \ A := by ext; simp
  rw [←sum_inter_add_sum_sdiff S A (onSupport A p),
    sum_congr rfl (show ∀ e ∈ S ∩ A, onSupport A p e = p e from
      fun _ he => ite_eq_left (mem_inter.mp he).2),
    sum_congr rfl (show ∀ e ∈ S \ A, onSupport A p e = 1 from
      fun _ he => ite_eq_right (mem_sdiff.mp he).2),
    sum_const,nsmul_eq_mul,mul_one,eq]
  linarith only [card_decomposition (show A ⊆ S ∪ A from subset_union_right)]

theorem Base.support (hp : Base A (rank H) p)
    (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E) (ha : A ⊆ E)
    (cap : (E.card:ℝ) - rank H E = A.card - rank H A) :
    Base E (rank H) (onSupport A p) := by
  constructor
  · intro e _
    unfold onSupport
    split
    next h => exact hp.range e h
    exact ⟨zero_le_one,le_rfl⟩
  · intro S hs
    rw [support_sum]
    linarith only [hp.rank_le (S ∩ A) inter_subset_right,
      relative_ceiling hf hd (union_subset hs ha),relative_diminishing hf hd hs ha,cap]
  rw [support_sum,inter_eq_right.mpr ha,union_eq_left.mpr ha,hp.full]
  linarith only [cap]

end Reservations.Paths.Density

namespace Reservations.Bands.Region.Schedule.RimSelection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Density
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T S : Labels q.final.card} {e : Label q.final.card}
  (L : q.RimSelection J T)

theorem base_edges : L.base ∪ L.E ⊆ TSPGap.edgeFinset q.final.card := by
  rw [L.base_union]
  exact inter_subset_right.trans ((q.block_sub J).trans q.F_sub)

theorem active_sub : L.active ⊆ L.E := inter_subset_left

theorem active_eq (hj : q.relevant J) (ha : (edgeGraph L.base).IsAcyclic) :
    (L.active.card:ℝ) - rank L.base L.active = q.cycles J := by
  have hf := L.base_edges
  have upper := relative_ceiling hf L.base_disjoint L.active_sub
  refine le_antisymm ?_ ?_
  · linarith only [upper,L.pool_eq hj ha]
  let P := q.circuit J
  have hs := (union_subset_union_right L.active_sub).trans hf
  obtain ⟨B,hB,_⟩ := Paths.Graphic.extend hs (empty_subset _)
    (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  have hF := P.in_region.trans q.F_sub
  have hi := rank_le hF (inter_subset_right (s₁:=B) (s₂:=P.pool))
    (isAcyclic_of_subset inter_subset_left hB.acyclic)
  have hcard : (B ∩ P.pool).card ≤ P.tree.card := Nat.cast_le (α:=ℝ) |>.mp
    (by linarith only [hi,P.basis.count hF])
  have low : q.cycles J + B.card ≤ (L.base ∪ L.active).card := by
    have h₁ := P.captures hj
    have h₂ := card_le_card (sdiff_subset_sdiff L.support_sub (Subset.rfl : B ⊆ B))
    have h₃ := card_sdiff_add_card_eq_card hB.sub
    have h₄ := card_sdiff_add_card_inter P.pool B
    rw [inter_comm] at h₄
    unfold P at *
    omega
  rw [card_union_of_disjoint (L.base_disjoint.mono_right L.active_sub)] at low
  have count := (Nat.cast_le (α:=ℝ)).mpr low
  rw [Nat.cast_add,Nat.cast_add] at count
  have hb : (L.base.card:ℝ) + numComp L.base = q.final.card := by
    exact_mod_cast card_add_numComp_of_isAcyclic (subset_union_left.trans hf) ha
  rw [rank]
  linarith only [hb,count,hB.count hs]

theorem rank_split (hj : q.relevant J) (ha : (edgeGraph L.base).IsAcyclic) :
    rank L.base L.E = rank L.base L.active + (L.E \ L.active).card := by
  linarith only [L.active_eq hj ha,L.pool_eq hj ha,card_decomposition L.active_sub]

theorem active_le (hj : q.relevant J) (ha : (edgeGraph L.base).IsAcyclic)
    (miss : ¬ L.E ⊆ (q.circuit J).pool) :
    rank L.base L.active + 1 ≤ rank L.base L.E := by
  obtain ⟨e,he,no⟩ := not_subset.mp miss
  have low : 1 ≤ (L.E \ L.active).card := card_pos.mpr
    ⟨e,mem_sdiff.mpr ⟨he,fun h => no (mem_inter.mp h).2⟩⟩
  rw [L.rank_split hj ha]
  exact add_le_add le_rfl (by exact_mod_cast low)

end Reservations.Bands.Region.Schedule.RimSelection
#print axioms Reservations.Paths.Density.Base.support
#print axioms Reservations.Bands.Region.Schedule.RimSelection.active_eq
#print axioms Reservations.Bands.Region.Schedule.RimSelection.rank_split
