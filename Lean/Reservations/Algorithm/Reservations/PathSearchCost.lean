import Reservations.PathSearch

/-!
# Capped connection prices and integrated search costs
The minimum quotation on each adjacency is capped at the stop. Choosing a
stop-priced edge represents one completion. Edges in the prescribed
forest are free in this search.
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
set_option maxHeartbeats 1400000

variable {m n : ℕ} {F B T : Labels m} {p : Vec m} {x : Vec n}

theorem SearchTree.high (ht : SearchTree F p T) (hf : F ⊆ TSPGap.edgeFinset m) (t : ℝ) :
    ((T.filter fun e => t ≤ p e).card:ℝ) + numComp F = numComp (below F p t) := by
  have hs := card_add_numComp_of_isAcyclic (ht.sub.trans hf) ht.forest
  rw [numComp_eq_of_reachable_eq ht.complete] at hs
  have h' := card_add_numComp_of_isAcyclic (inter_subset_left.trans (ht.sub.trans hf))
    (isAcyclic_of_subset (show T ∩ below F p t ⊆ T from inter_subset_left) ht.forest)
  rw [numComp_eq_of_reachable_eq (ht.rank t)] at h'
  have hq : T.filter (fun e => ¬ t ≤ p e) = T ∩ below F p t := by
    ext e
    rw [mem_filter,not_le,mem_inter,below,mem_filter]
    exact ⟨fun h => ⟨h.1,ht.sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hh := card_filter_add_card_filter_not (s:=T) (fun e => t ≤ p e)
  rw [hq] at hh
  rw [← hh,add_comm _ (T ∩ below F p t).card,add_assoc] at hs
  exact_mod_cast (Nat.add_left_cancel (hs.trans h'.symm))

structure Prices (F : Labels m) (p : Vec m) (stop : ℝ) where
  graph : F ⊆ TSPGap.edgeFinset m
  S : Finset ℝ
  w : ℝ → ℝ
  nonneg : ∀ t ∈ S, 0 ≤ w t
  small : ∀ t ∈ S, t ≤ 0 → w t = 0
  total : ∑ t ∈ S, w t = stop
  all : ∀ e ∈ F, p e ∈ S
  layers : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s

variable {stop : ℝ}

theorem exists_prices (hf : F ⊆ TSPGap.edgeFinset m) (hs : 0 ≤ stop)
    (hp : ∀ e ∈ F, 0 ≤ p e ∧ p e ≤ stop) : Nonempty (Prices F p stop) := by
  let S := insert stop (F.image p)
  have bound (t) (ht : t ∈ S) : 0 ≤ t ∧ t ≤ stop := by
    rcases mem_insert.mp ht with rfl|h
    · exact ⟨hs,le_rfl⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact hp e he
  obtain ⟨w,hw,ht⟩ := finite_layers S (fun t h => (bound t h).1)
  refine ⟨⟨hf,S,w,hw,?_,?_,fun e h => mem_insert_of_mem (mem_image_of_mem _ h),ht⟩⟩
  · intro t h he
    have hh := single_le_sum (s := S) (f := fun b => if b ≤ t then w b else 0)
      (fun b hb => by split; exact hw b hb; exact le_rfl) h
    rw [ite_eq_left le_rfl,ht _ h] at hh
    exact le_antisymm (hh.trans he) (hw t h)
  · exact (sum_congr rfl (fun t h => (ite_eq_left (e := (0:ℝ)) (t := w t)
      (bound t h).2).symm)).trans (ht stop (mem_insert_self _ _))

namespace Prices
variable (g : Prices F p stop)

def connection (e : Label m) :=
  ∑ t ∈ g.S, if joined (below F p t) e then 0 else g.w t

theorem range (e) : 0 ≤ g.connection e ∧ g.connection e ≤ stop := by
  constructor
  · exact sum_nonneg fun t h => by split; exact le_rfl; exact g.nonneg t h
  · exact (sum_le_sum (fun t h => by split; exact g.nonneg t h; exact le_rfl)).trans_eq g.total

theorem bound {e} (he : e ∈ F) : g.connection e ≤ p e := by
  refine (sum_le_sum ?_).trans_eq (g.layers _ (g.all _ he))
  intro t h
  by_cases hh : t ≤ p e
  · rw [ite_eq_left hh]
    split
    · exact g.nonneg _ h
    · exact le_rfl
  have hj := subset_induced g.graph (show below F p t ⊆ F from filter_subset _ _)
    (show e ∈ below F p t from mem_filter.mpr ⟨he,lt_of_not_ge hh⟩)
  rw [ite_eq_right hh,ite_eq_left (mem_filter.mp hj).2]

theorem self (i : Fin m) : g.connection s(i,i) = 0 :=
  sum_eq_zero fun _ _ => ite_eq_left (show joined _ s(i,i) from Reachable.refl _)

theorem symmetric (i j : Fin m) : g.connection s(i,j) = g.connection s(j,i) :=
  congrArg g.connection (Sym2.eq_swap ..)

theorem contracted {i j : Fin m} (he : s(i,j) ∈ F) (h : p s(i,j) = 0) (k : Fin m) :
    g.connection s(i,k) = g.connection s(j,k) := by
  apply sum_congr rfl
  intro t ht
  rcases le_or_gt t 0 with h'|h'
  · simp [g.small t ht h']
  have hin : s(i,j) ∈ below F p t := mem_filter.mpr ⟨he,h.trans_lt h'⟩
  have hr : (edgeGraph (below F p t)).Reachable i j :=
    (mem_filter.mp (subset_induced g.graph (filter_subset _ _) hin)).2
  have heq : joined (below F p t) s(i,k) ↔ joined (below F p t) s(j,k) :=
    ⟨fun hh => hr.symm.trans hh,fun hh => hr.trans hh⟩
  rw [heq]

theorem bill (z : Vec m) :
    (∑ t ∈ g.S, g.w t * ∑ e ∈ F \ induced F (below F p t), z e) =
      ∑ e ∈ F, z e*g.connection e := by
  have hh (t) : F \ induced F (below F p t) = F.filter (fun e => ¬ joined (below F p t) e) := by
    ext e
    simp only [mem_sdiff,induced,mem_filter]
    tauto
  simp only [hh,connection,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun e he => sum_congr rfl (fun t ht => ?_))
  by_cases h : joined (below F p t) e <;> simp [h,mul_comm]

include g in
theorem cost (hx : x ∈ subtourLP n) (hm : 0 < m)
    (U : Fin m → Piece n) (hne : ∀ i, (U i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hb : B ⊆ F) (h0 : ∀ e ∈ B, p e = 0)
    (hbr : ∀ e ∈ B, (edgeGraph F).IsBridge e) (ht : SearchTree F p T) :
    (∑ e ∈ T, p e)+stop*((numComp F:ℝ)-1) ≤
      stop*(max ((∑ i, Incidence.missing x U F i)-2) 0 / 2 - (∑ e ∈ B, (1-Incidence.mass x U e))) +
      ∑ e ∈ F, Incidence.mass x U e * g.connection e := by
  have hp := layer_sum (c:=p) (E:=T) g.layers
    (fun e he => g.all e (ht.sub he)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hp
  have total (r : ℝ) : stop*r = ∑ t ∈ g.S, g.w t*r := by rw [← sum_mul,g.total]
  rw [← hp,← g.bill,total,total,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun t h => ?_)
  rw [← mul_add,← mul_add]
  rcases le_or_gt t 0 with h'|h'
  · simp [g.small t h h']
  apply mul_le_mul_of_nonneg_left _ (g.nonneg _ h)
  rw [← add_sub_assoc,ht.high g.graph]
  exact search_rank hx hm U hne hd g.graph (filter_subset _ _)
    (fun e he => mem_filter.mpr ⟨hb he,(h0 _ he).trans_lt h'⟩) hbr

end Prices
end Reservations.Paths.Search
