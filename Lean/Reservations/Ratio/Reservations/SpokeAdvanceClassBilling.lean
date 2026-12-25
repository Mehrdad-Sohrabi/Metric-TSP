import Reservations.SpokeAdvanceClassCapacity

/-! Low-link inequalities for the maximizing attachment in a quotient.
The proof compares disjoint sets of original incident labels. Paths
joining classes never participate in the incidence mass calculation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {W : Realized L T} {G : Grouping L i} {D : Slot L i} {Y : Labels n}
  {C E U V : Piece n} {e : Label n} {t : ℝ}

namespace Purchase
variable (P : Purchase W G D Y)
include P

theorem locate (hU : U ∈ (L.step i).ends) (he : e ∈ L.bills t i U) :
    e ∈ ports L i U D.C ∨ ∃ C ∈ sides G D, e ∈ ports L i U C ∧
      ∃ f ∈ Y.filter (fun g => c g < t), f ∈ links L i C := by
  obtain ⟨C,hC,hit⟩ := G.cover U hU e (L.all_bills _ _ _ he)
  by_cases eq : C = D.C
  · exact .inl (eq ▸ hit)
  have side : C ∈ sides G D := mem_erase.mpr ⟨eq,hC⟩
  obtain ⟨f,hf,m,cheap⟩ := P.owns C side
  exact .inr ⟨C,side,hit,f,mem_filter.mpr ⟨hf,(cheap _ (linked hU hit)).trans_lt
    (L.bill_cost he)⟩,m⟩

theorem primary_only (none : (Y.filter fun e => c e < t).card = 0)
    (hU : U ∈ (L.step i).ends) (he : e ∈ L.bills t i U) : e ∈ ports L i U D.C := by
  refine (P.locate hU he).resolve_right ?_
  rintro ⟨_,_,_,f,hf,_⟩
  exact (card_pos.mpr ⟨f,hf⟩).ne' none

theorem no_secondary (none : (Y.filter fun e => c e < t).card = 0) :
    L.sent t i D.U + L.sent t i D.V ≤
      (if c D.swap < t then capacity D D.U else 0) +
      (if c D.link < t then capacity D D.V else 0) := by
  have hu {f} (h : f ∈ L.bills t i D.U) := P.primary_only none D.ends.mem.1 h
  have hv {f} (h : f ∈ L.bills t i D.V) := P.primary_only none D.ends.mem.2 h
  apply add_le_add
  · split
    · exact P.toBest.sent_cap P.piece P.toBest.primary_eligible D.ends.mem.1
        (fun _ h => (mem_inter.mp (hu h)).1)
    next no =>
      exact le_of_eq (L.sent_none fun _ h => no ((P.left _ (hu h)).trans_lt (L.bill_cost h)))
  split
  · exact P.toBest.sent_cap P.piece P.toBest.primary_eligible D.ends.mem.2
      (fun _ h => (mem_inter.mp (hv h)).1)
  next no =>
    exact le_of_eq (L.sent_none fun _ h => no ((P.right _ (hv h)).trans_lt (L.bill_cost h)))

theorem unique_secondary (one : (Y.filter fun e => c e < t).card ≤ 1)
    (side : C ∈ sides G D) (hf : e ∈ Y.filter (fun g => c g < t)) (m : e ∈ links L i C)
    (hU : U ∈ (L.step i).ends) {g : Label n} (hg : g ∈ L.bills t i U) :
    g ∈ ports L i U D.C ∨ g ∈ ports L i U C := by
  rcases P.locate hU hg with primary|⟨K,hK,mem,f,low,link⟩
  · exact .inl primary
  have eq := card_le_one.mp one _ hf _ low
  have same := G.separate C (mem_of_mem_erase side) K (mem_of_mem_erase hK) _ m (eq.symm ▸ link)
  exact .inr (same.symm ▸ mem)

theorem one_secondary (one : (Y.filter fun e => c e < t).card ≤ 1) (exp : t ≤ c D.link) :
    L.sent t i D.U + L.sent t i D.V ≤
      capacity D D.U + capacity D D.V + (if c D.swap < t then outside D else 0) := by
  have hu := D.ends.mem.1
  have hv := D.ends.mem.2
  have left := capacity_global (t:=t) D hu
  have right := capacity_global (t:=t) D hv
  have enough := P.toBest.outside_le
  have lu := P.toBest.capacity_min hu
  have lv := P.toBest.capacity_min hv
  by_cases has : (L.bills t i D.V).Nonempty
  · obtain ⟨e,he⟩ := has
    have no {g : Label n} (hg : g ∈ L.bills t i D.V) (bad : g ∈ ports L i D.V D.C) : False :=
      exp.not_gt ((P.right _ bad).trans_lt (L.bill_cost hg))
    obtain ⟨C,hC,hit,f,hf,link⟩ := (P.locate hv he).resolve_left (no he)
    have vsub : L.bills t i D.V ⊆ betweenEdges D.V C :=
      fun _ h => (mem_inter.mp ((P.unique_secondary one hC hf link hv h).resolve_left (no h))).1
    have touched := mem_of_mem_erase hC
    by_cases side : ∃ g ∈ L.bills t i D.U, g ∈ ports L i D.U C
    · obtain ⟨g,_,port⟩ := side
      have ok := ends_eligible D.ends ⟨_,port⟩ ⟨_,hit⟩
      have paid := P.toBest.sent_cap touched ok hv vsub
      split
      · linarith only [paid,left]
      next high =>
        have usub : L.bills t i D.U ⊆ betweenEdges D.U C := by
          intro a ha
          exact (mem_inter.mp ((P.unique_secondary one hC hf link hu ha).resolve_left fun p =>
            high ((P.left _ p).trans_lt (L.bill_cost ha)))).1
        rw [add_zero]
        exact add_le_add (P.toBest.sent_cap touched ok hu usub) paid
    have onlymain {a : Label n} (ha : a ∈ L.bills t i D.U) : a ∈ ports L i D.U D.C :=
      (P.unique_secondary one hC hf link hu ha).resolve_right fun k => side ⟨a,ha,k⟩
    split
    · have paid := P.toBest.sent_cap (t:=t) P.piece P.toBest.primary_eligible hu
        (fun _ h => (mem_inter.mp (onlymain h)).1)
      linarith only [paid,right]
    next high =>
      rw [L.sent_none (fun _ h => high ((P.left _ (onlymain h)).trans_lt (L.bill_cost h)))]
      linarith only [right,lu,enough]
  rw [L.sent_none (show ∀ f ∈ L.bills t i D.V, False from fun f h => has ⟨f,h⟩)]
  split <;> linarith only [left,lv,enough]

theorem billed : Billed D (bought D Y) := by
  intro t
  have low := W.total_low i t
  rw [← P.mate,← ends_sum D] at low
  have all : L.sent t i D.U + L.sent t i D.V ≤
      capacity D D.U + capacity D D.V + 2 * outside D := by
    linarith only [capacity_global (t:=t) D D.ends.mem.1,capacity_global (t:=t) D D.ends.mem.2]
  have rate_eq : rate D = 1 - (L.trial i).x - outside D := by unfold outside; ring
  refine (low_arithmetic (P.toBest.capacity_min D.ends.mem.1) (P.toBest.capacity_min D.ends.mem.2)
    (outside_nn D) P.toBest.outside_le rate_eq low all (P.no_secondary (t:=t))
    (P.one_secondary (t:=t)) (P.counted t)).trans_eq ?_
  rw [cap_sum]
  unfold charge
  ring

theorem price_bound (hc : IsMetric c) :
    (∑ e ∈ bought D Y, Windows.clipped d e) - D.saving +
      top L i * ((old L T i).card - ((bought D Y).card:ℝ)) +
      unitAt L i * (1-2*Bands.ratio) * (rate D - (L.trial i).z) ≤
      (∑ e ∈ old L T i, Windows.clipped d e) - forfeited W i + W.balance i + W.unspent i :=
  price W D hc (mem_filter.mp (mem_inter.mp P.repair).2).2
    P.mate P.improved P.valid P.billed

end Purchase
end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Purchase.price_bound
