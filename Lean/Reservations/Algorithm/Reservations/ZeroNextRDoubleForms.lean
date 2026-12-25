import Reservations.ZeroNextRBalance
/-! # §13. Geometric restrictions on the correction at a double residual -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {r : HighExact.Form}

theorem alternate (_hh : D.Distinct) (B : RowPair D (row p)) (tw : twice D (row p)) :
    ∃ (w : J) (c : Bool), D.mark B.u = D.value B.t B.b + D.value w c := by
  obtain ⟨k,tw⟩ := tw
  obtain ⟨w,c,lt,u⟩ := tw (!B.a)
  have same := D.inj (D.unique_top (D.repr_top _ _ lt u) (D.repr_top _ _ B.lt B.eq))
  subst k
  exact ⟨w,c,by
    rw [←D.partner B.u B.a,←cancel_left B.eq,←cancel_left u,add_add_add_comm,double_zero,zero_add]⟩

def possible (r : HighExact.Form) : Prop :=
  r = .free ∨ r = .d0101 ∨ r = .d0111 ∨ r = .d1011 ∨ r = .d1110 ∨ r = .d1111

theorem restriction (hh : D.Distinct) (tw : twice D (row p)) (fit : fits B r) : possible r := by
  obtain ⟨w,c,eq⟩ := alternate hh B tw
  cases r <;> try solve | unfold possible; decide
  · have g : D.mark B.u = D.mark p.i + D.value B.t B.b := by
      simpa [fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
    rw [eq,add_comm] at g
    exact (hh.sep _ _ _ (add_right_cancel g.symm)).elim
  · have g : D.mark B.u = D.value p.i p.b + D.mark B.t := by
      simpa [fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
    have h := (cancel_left eq).symm
    rw [g,add_assoc,add_comm (D.mark B.t),D.mark_partner] at h
    exact (slot_add_slot_ne hh _ _ _ _ _ _ h.symm).elim
  have g : D.mark B.u = D.value p.i (!p.b) + D.mark B.t := by
    rw [←D.mark_partner,add_assoc]
    simpa [fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
  have h := (cancel_left eq).symm
  rw [g,add_assoc,add_comm (D.mark B.t),D.mark_partner] at h
  exact (slot_add_slot_ne hh _ _ _ _ _ _ h.symm).elim

theorem lower_tariff (hh : D.Distinct) (tw : twice D (row p)) (fit : fits B r) :
    tariff r true ≤ 1024 ∧ (tariff r false ≤ 1024 ∨ r = .d1011) := by
  rcases restriction hh tw fit with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem paired_iff (hh : D.Distinct) (fit : fits B r) (lt : D.ht p.i < D.ht B.u)
    (ne : B.t ≠ p.i) : paired p ↔ r = .d1110 := by
  have id : combination (OneLow.basis B) HighExact.Form.d1110.bits =
      D.value p.i (!p.b) + D.value B.t B.b := by
    rw [←D.mark_partner,add_assoc]
    simp [OneLow.basis,pairRows,combination,HighExact.Form.bits,Fin.sum_univ_succ]
  have un : D.Fresh (OneLow.basis B) := D.pair_fresh hh ne.symm _ _
  have eq : D.mark B.u = D.value p.i (!p.b) + D.value B.t B.b ↔
      D.mark p.k + D.mark p.i = D.value B.u (!B.a) := by
    have t := (cancel_right (show D.value B.u B.a + D.value B.t B.b =
      D.mark p.k + D.value p.i p.b from B.eq.symm)).symm
    rw [t,←D.mark_partner p.i p.b,←D.mark_partner B.u B.a]
    conv_rhs =>
      lhs
      rw [show D.value B.u B.a + D.value B.t B.b + D.value p.i p.b + D.mark p.i =
        D.value B.u B.a + (D.value p.i p.b + D.mark p.i + D.value B.t B.b) by ac_rfl]
    exact ⟨fun h => by rw [h],fun h => (add_left_cancel h).symm⟩
  constructor
  · rintro ⟨m,c,u⟩
    have e : row p = D.value m c + D.value p.i (!p.b) := (Third.eq_pair p u).trans (add_comm _ _)
    have top : D.Top (D.ht B.u) (D.value m c) := by
      rw [←cancel_right e]
      exact top_add_below (D.repr_top _ _ B.lt B.eq) (value_below_of_lt _ lt)
    have same : m = B.u := D.inj (D.unique_top (D.top _ _) top)
    subst m
    have other : c ≠ B.a := by
      intro h
      rw [h] at e
      exact ne (value_inj hh (add_left_cancel (B.eq.symm.trans e))).1
    rw [bool_neP other] at u
    have rel := (eq.mpr u).trans id.symm
    unfold fits at fit
    split at fit
    · exact (incompatible fit rel).elim
    have bits := un.inj (fit.symm.trans rel)
    cases r <;> first | rfl | exact ((by decide +kernel : _ ≠ HighExact.Form.d1110.bits) bits).elim
  intro e
  subst r
  refine ⟨_,_,eq.mp ?_⟩
  rw [←id]
  simpa only [fits,reduceCtorEq,↓reduceIte] using fit

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.paired_iff
