import Reservations.PathShortfall

/-! # Counting incidences of retained links inside a block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def linksAt (H : Labels q.final.card) (U : Piece n) :=
  H.filter fun e => U ∈ Sym2.map q.U e

def valence (H : Labels q.final.card) (U : Piece n) := (q.linksAt H U).card

theorem linksAt_mono (hs : H ⊆ B) (U : Piece n) : q.linksAt H U ⊆ q.linksAt B U :=
  filter_subset_filter _ hs

theorem linksAt_pair (he : s(i,j) ∈ H) : s(i,j) ∈ q.linksAt H (q.U i) :=
  mem_filter.mpr ⟨he,by simp⟩

theorem linksAt_other (hs : H ⊆ q.blockEdges J) (he : e ∈ q.linksAt H U) :
    ∃ V ∈ J, (q.indexed H).Adj U V ∧ Sym2.map q.U e = s(U,V) := by
  obtain ⟨he,hu⟩ := mem_filter.mp he
  induction e using Sym2.ind with
  | _ i j =>
    have h := (q.block_mem.mp (hs he)).2
    have a := q.adj_of_mem (hs.trans (q.block_sub _)) he
    change U ∈ s(q.U i,q.U j) at hu
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact ⟨_,h.2,a,rfl⟩
    exact ⟨_,h.1,a.symm,Sym2.eq_swap⟩

theorem neighbor_valence (hs : H ⊆ q.blockEdges J) (U : Piece n) :
    q.valence H U = (J.filter ((q.indexed H).Adj U)).card := by
  choose! g hg using fun e he => q.linksAt_other hs (U := U) (e := e) he
  refine card_bij (fun e _ => g e) (fun e he => mem_filter.mpr ⟨(hg e he).1,(hg e he).2.1⟩)
    ?_ ?_
  · intro a ha b hb eq
    apply Sym2.map.injective q.U_inj
    rw [(hg _ ha).2.2,(hg _ hb).2.2,show g a = g b from eq]
  intro V hv
  obtain ⟨i,j,rfl,rfl,h⟩ := (mem_filter.mp hv).2
  have he := q.linksAt_pair (edgeGraph_adj.mp h).1
  refine ⟨_,he,?_⟩
  have hh := (hg _ he).2.2
  change s(q.U i,q.U j) = s(q.U i,g s(i,j)) at hh
  rcases Sym2.eq_iff.mp hh with a|a
  · exact a.2.symm
  exact False.elim (h.ne (q.U_inj a.2.symm))

def touchesIn (A : Finset (Piece n)) (e : Label q.final.card) :=
  (A.filter fun U => U ∈ Sym2.map q.U e).card

theorem incidence_count (A : Finset (Piece n)) (H : Labels q.final.card) :
    (∑ U ∈ A, q.valence H U) = ∑ e ∈ H, q.touchesIn A e := by
  simp only [valence,linksAt,touchesIn,card_filter]
  exact sum_comm

theorem touches_pair (ne : q.U i ≠ q.U j) (A) :
    q.touchesIn A s(i,j) = (if q.U i ∈ A then 1 else 0) + (if q.U j ∈ A then 1 else 0) := by
  have he : (A.filter fun U => U ∈ Sym2.map q.U s(i,j)) =
      ({q.U i,q.U j} : Finset _).filter (· ∈ A) := by
    ext v
    simp [and_comm]
  rw [touchesIn,he,card_filter,sum_pair ne]

theorem valence_sum (hs : H ⊆ q.blockEdges J) : (∑ U ∈ J, q.valence H U) = 2*H.card := by
  rw [q.incidence_count]
  have he : ∀ e ∈ H, q.touchesIn J e = 2 := by
    intro e h
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨ha,hi,hj⟩ := q.block_mem.mp (hs h)
      simp [q.touches_pair (q.mem_F.mp ha).ne,hi,hj]
  rw [sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]

end Reservations.Bands.Region.Schedule
