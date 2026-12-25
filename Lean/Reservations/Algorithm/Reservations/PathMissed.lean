import Reservations.PathValence
import Reservations.PathPriority

/-! # Every missed edge has a chargeable endpoint -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def flags (H T : Labels q.final.card) (U : Piece n) :=
  if 2 ≤ q.valence T U ∧ (U ∉ q.ordinary ∨ q.valence H U < q.valence T U)
  then q.linksAt H U else ∅

theorem ordinary_small (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (hu : U ∈ J) (ho : U ∈ q.ordinary) :
    q.valence H U ≤ 2 := by
  rw [q.neighbor_valence (h.sub.trans inter_subset_right),← q.ordinary_degree
    (mem_filter.mp hj).1 hu ho]
  exact card_le_card fun _ hv => q.basis_core hj h (mem_filter.mp hv).2

theorem flag_alternative (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (he : s(i,j) ∈ H) (hf : s(i,j) ∉ q.flags H T (q.U i)) :
    q.Ready T J (q.U i) ∨ LeafAt (q.indexed T) J (q.U i) (q.U j) := by
  obtain ⟨hu,hv⟩ := (q.block_mem.mp (t.sub (keeps he))).2
  by_cases hd : 2 ≤ q.valence T (q.U i)
  · have hv' : ¬(q.U i ∉ q.ordinary ∨ q.valence H (q.U i) < q.valence T (q.U i)) := by
      intro h'
      exact hf (by rw [flags,ite_eq_left ⟨hd,h'⟩]; exact q.linksAt_pair he)
    push Not at hv'
    obtain ⟨ho,hlt⟩ := hv'
    have eq : q.linksAt H (q.U i) = q.linksAt T (q.U i) :=
      eq_of_subset_of_card_le (q.linksAt_mono keeps _) hlt
    have du := q.ordinary_degree (mem_filter.mp hj).1 hu ho
    left
    refine ⟨ho,hu,du,?_⟩
    have ea : J.filter ((q.indexed T).Adj (q.U i)) = usable R.graph J (q.U i) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro W hw
        obtain ⟨_,hw⟩ := mem_filter.mp hw
        apply q.basis_core hj h
        obtain ⟨a,b,ha,rfl,hab⟩ := hw
        have hh := q.linksAt_pair (edgeGraph_adj.mp hab).1
        rw [ha,← eq] at hh
        exact ha ▸ q.adj_of_mem ((h.sub.trans inter_subset_right).trans
          (q.block_sub _)) (mem_filter.mp hh).1
      rw [du,← q.neighbor_valence t.sub]
      exact hd
    exact fun v hv => by rw [← ea,mem_filter,and_iff_right hv]
  right
  intro v hV ha
  rw [q.neighbor_valence t.sub] at hd
  exact card_le_one.mp (by omega : (J.filter ((q.indexed T).Adj (q.U i))).card ≤ 1)
    _ (mem_filter.mpr ⟨hV,ha⟩) _ (mem_filter.mpr
      ⟨hv,q.adj_of_mem (t.sub.trans (q.block_sub _)) (keeps he)⟩)

theorem not_leaf_pair (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (hu : U ∈ J) (hv : V ∈ J)
    (a : LeafAt (q.indexed T) J U V) (b : LeafAt (q.indexed T) J V U) : False := by
  have sub : J ⊆ {U,V} := by
    intro W hW
    have h := q.block_spanning (mem_filter.mp hj).1 t U hu W hW
    refine propagate_reachable h (fun D => D ∈ ({U,V} : Finset _)) (mem_insert_self ..) ?_
    intro A B ha he
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_insert_of_mem (mem_singleton.mpr (a _ he.2.2 he.1))
    obtain rfl := mem_singleton.mp ha
    exact mem_insert.mpr (.inl (b _ he.2.2 he.1))
  have h := (mem_filter.mp hj).2.size
  have hh := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at hh
  omega

theorem missed_flags (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    H \ q.trialEdges T J ⊆ J.biUnion (q.flags H T) := by
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hi,hj'⟩ := (q.block_mem.mp (t.sub (keeps he))).2
    by_contra hh
    apply hn
    have h₁ := q.flag_alternative hj h t keeps he
      (fun hf => hh (mem_biUnion.mpr ⟨_,hi,hf⟩))
    have h₂ := q.flag_alternative hj h t keeps (show s(j,i) ∈ H by rwa [Sym2.eq_swap])
      (fun hf => hh (mem_biUnion.mpr ⟨_,hj',by rwa [Sym2.eq_swap] at hf⟩))
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact q.pair_test hj t (keeps he) h₁ h₂
    · exact q.leaf_test hj t (keeps he) h₁ h₂
    · rw [Sym2.eq_swap]
      exact q.leaf_test hj t (by rw [Sym2.eq_swap]; exact keeps he) h₂ h₁
    exact (q.not_leaf_pair hj t hi hj' h₁ h₂).elim

end Reservations.Bands.Region.Schedule
