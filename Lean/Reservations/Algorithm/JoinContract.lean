import JoinLift

/-!
# Project a matching back to a minimum-cost parity join

Project every matching edge. Delete loops and pairs of equal projected
edges. All prices are nonnegative, so this cannot increase the cost.
The parity at a vertex follows from the cut around its copies.
-/

namespace Reservations.Join
open MetricTSP Finset
variable {n N : ℕ} {π : Fin N → Fin n} {d : Prim.Cost n}

def count (π : Fin N → Fin n) (M : Prim.Links N) (e : Sym2 (Fin n)) :=
  (M.filter (fun f => Sym2.map π f = e)).card

def contract (π : Fin N → Fin n) (M : Prim.Links N) : Prim.Links n :=
  (completeEdges (Fin n)).filter fun e => Odd (count π M e)

def fiber (π : Fin N → Fin n) (v : Fin n) : Prim.Vertices N :=
  univ.filter (fun i => π i = v)

def incident (v : Fin n) : Prim.Links n :=
  (completeEdges (Fin n)).filter (fun e => v ∈ e)

lemma odd_count (s : Prim.Links n) (f : Sym2 (Fin n) → ℕ) :
    (s.filter (fun e => Odd (f e))).card % 2 = (∑ e ∈ s, f e) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [filter_insert, sum_insert he]
    split <;> rename_i h
    · rw [card_insert_of_notMem (fun hm => he (mem_filter.mp hm).1)]
      rw [Nat.odd_iff] at h
      omega
    · rw [Nat.odd_iff] at h
      omega

lemma cross_iff (π : Fin N → Fin n) {M : Prim.Links N} (hM : M ⊆ completeEdges (Fin N))
    (v : Fin n) (e : Sym2 (Fin N)) :
    e ∈ cut (completeEdges (Fin N)) (fiber π v) ∩ M ↔
      e ∈ M ∧ Sym2.map π e ∈ incident v := by
  induction e using Sym2.ind with
  | _ a b =>
    by_cases he : s(a,b) ∈ M
    · simp only [mem_inter, mem_cut, hM he, he, fiber, mem_filter, mem_univ, true_and, and_true,
        Sym2.map_mk, incident, mem_completeEdges_mk, Sym2.mem_iff]
      grind
    · simp [he]

lemma degree_mod (π : Fin N → Fin n) {M : Prim.Links N} (hM : M ⊆ completeEdges (Fin N))
    (v : Fin n) :
    degreeIn (contract π M) v % 2 =
      (cut (completeEdges (Fin N)) (fiber π v) ∩ M).card % 2 := by
  have hmaps : Set.MapsTo (Sym2.map π)
      (↑(cut (completeEdges (Fin N)) (fiber π v) ∩ M)) (↑(incident v)) :=
    fun e he => ((cross_iff π hM v e).mp he).2
  have hd : degreeIn (contract π M) v =
      ((incident v).filter (fun e => Odd (count π M e))).card := by
    unfold degreeIn contract incident
    congr 1
    ext e
    simp [and_right_comm]
  rw [hd,odd_count,card_eq_sum_card_fiberwise hmaps]
  congr 1
  refine sum_congr rfl fun e he => ?_
  unfold count
  congr 1
  ext f
  rw [mem_filter,mem_filter,cross_iff π hM v]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ he⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

lemma odd_vertices_eq {A : Prim.Vertices N} {M : Prim.Links N}
    (hM : IsPerfectMatchingOn A M) : oddVertices M = A := by
  ext v
  simp only [oddVertices, mem_filter, mem_univ, true_and, (Parity.matching_is_join hM).2 v]

theorem contract_join {A : Prim.Vertices N} {M : Prim.Links N}
    (hM : IsPerfectMatchingOn A M) {O : Prim.Vertices n}
    (h : ∀ v, Odd (copies π A v) ↔ v ∈ O) :
    IsOJoin (completeEdges (Fin n)) O (contract π M) := by
  refine ⟨filter_subset _ _,fun v => ?_⟩
  have hsub := (Parity.matching_is_join hM).1
  have heq : (fiber π v ∩ oddVertices M) = A.filter (fun i => π i = v) := by
    rw [odd_vertices_eq hM]
    ext i
    simp [fiber,and_comm]
  rw [← h v,Nat.odd_iff,Nat.odd_iff,degree_mod π hsub,← card_inter_oddVertices_mod_two hsub,heq]
  rfl

theorem contract_cost (π : Fin N → Fin n) (hd : ∀ e, 0 ≤ d e) (M : Prim.Links N) :
    ∑ e ∈ contract π M, d e ≤ ∑ e ∈ M, lifted π d e := by
  rw [← sum_fiberwise M (Sym2.map π) (lifted π d)]
  apply le_trans (b := ∑ e ∈ contract π M, ∑ f ∈ M with Sym2.map π f = e, lifted π d f)
  · apply sum_le_sum
    intro e he
    have hodd := (mem_filter.mp he).2
    have hpos := Nat.pos_of_ne_zero (show count π M e ≠ 0 from by
      intro hz
      rw [hz] at hodd
      exact Nat.not_odd_zero hodd)
    obtain ⟨f,hf⟩ := card_pos.mp hpos
    have hcost : d e = lifted π d f := by rw [lifted,(mem_filter.mp hf).2]
    rw [hcost]
    exact single_le_sum (f := lifted π d) (fun _ _ => hd _) hf
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg (fun _ _ => hd _))

theorem enough_of_capacity {A : Prim.Vertices N} {O : Prim.Vertices n}
    (hpar : ∀ v, Odd (copies π A v) ↔ v ∈ O) (hcap : ∀ v, n ≤ copies π A v)
    {J : Prim.Links n} (hJ : IsOJoin (completeEdges (Fin n)) O J) : Enough π A J := by
  intro v
  constructor
  · have hsub : J.filter (fun e => v ∈ e) ⊆ univ.image (fun i : Fin n => s(v,i)) := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp (mem_filter.mp he).2 with rfl | rfl
        · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
        · exact mem_image.mpr ⟨i,mem_univ _,Sym2.eq_swap⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_univ, Fintype.card_fin] at hle
    exact hle.trans (hcap v)
  · have hp := (hpar v).trans (hJ.2 v).symm
    rw [Nat.odd_iff,Nat.odd_iff] at hp
    omega

theorem even_of_capacity {A : Prim.Vertices N} {O : Prim.Vertices n}
    (hpar : ∀ v, Odd (copies π A v) ↔ v ∈ O) (hcap : ∀ v, n ≤ copies π A v)
    (heven : Even O.card) : Even A.card := by
  obtain ⟨J,hJ⟩ := exists_perfectMatching_of_even heven
  have ho := Parity.matching_is_join hJ
  obtain ⟨M,hM,_⟩ := lift π (d := fun _ => 0) (fun _ => rfl) ho.1
    (enough_of_capacity hpar hcap ho)
  rw [← odd_vertices_eq hM]
  exact even_card_oddVertices (Parity.matching_is_join hM).1

theorem contract_minimum {A : Prim.Vertices N} {O : Prim.Vertices n}
    (hpar : ∀ v, Odd (copies π A v) ↔ v ∈ O) (hcap : ∀ v, n ≤ copies π A v)
    (hd : ∀ e, 0 ≤ d e) (hz : ∀ v, d s(v,v) = 0)
    {M : Prim.Links N} (hc : ∑ e ∈ M, lifted π d e = minMatchingCost (lifted π d) A)
    {J : Prim.Links n} (hJ : IsOJoin (completeEdges (Fin n)) O J) :
    ∑ e ∈ contract π M, d e ≤ ∑ e ∈ J, d e := by
  obtain ⟨M',hm',heq⟩ := lift π hz hJ.1 (enough_of_capacity hpar hcap hJ)
  exact (contract_cost π hd M).trans (hc.le.trans
    ((minMatchingCost_le _ hm').trans heq.le))

end Reservations.Join
