import Reservations.PrimaryRecords
/-!
# Decoding the primary triples at a represented mark (§13)
Any active triple uses the partner of the upper slot. Its other
two slots form the residual row, so there are at most two ordered
tests. Neither can have the dependent-sign exception in triple_mean.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {Z : D.Family} {j : J} {x : Mask A} {s : J → Bool}

structure RowPair (D : System I J A) (r : A) where
  u : J
  t : J
  a : Bool
  b : Bool
  lt : D.ht t < D.ht u
  eq : r = D.value u a + D.value t b

namespace RowPair
variable {r : A} (B : RowPair D r)

theorem same_top (P : RowPair D r) : B.u = P.u :=
  D.inj (D.unique_top (D.repr_top _ _ B.lt B.eq) (D.repr_top _ _ P.lt P.eq))

theorem unique (hh : D.Distinct) (P : RowPair D r) (same : B.a = P.a) : B = P := by
  have up := B.same_top P
  have h := (cancel_left B.eq).symm
  rw [up,same,cancel_left P.eq] at h
  obtain ⟨k,e⟩ := value_inj hh h
  cases B
  cases P
  simp only at up same k e
  subst_vars
  rfl

theorem unique_single (hh : D.Distinct) (one : ¬twice D r) (P : RowPair D r) : B = P := by
  apply B.unique hh P
  by_contra ne
  apply one
  refine ⟨B.u,fun c => ?_⟩
  by_cases h : c = B.a
  · exact ⟨B.t,B.b,B.lt,h.symm ▸ B.eq⟩
  have ht : c = P.a := by cases c <;> cases ha : B.a <;> cases hb : P.a <;> simp_all
  rw [B.same_top P,ht]
  exact ⟨P.t,P.b,P.lt,P.eq⟩

include B in
theorem ordinary_off (reg : D.Regular) (off : D.Nonslot r) : ¬D.Ordinary r := by
  rintro ⟨i,e⟩
  have t := D.repr_top _ _ B.lt B.eq
  have rawTop : D.Top (D.ht B.u) (D.raw i) := Eq.mp (congrArg (fun a => D.Top (D.ht B.u) a) e.symm) t
  obtain ⟨b,hb⟩ := reg.only _ _ rawTop
  exact off _ _ (e.symm.trans hb)

end RowPair

variable (q : D.SinglePair j)
def openTriple (Z : D.Family) (q : D.SinglePair j) (u t : J) (a b : Bool)
    (x : Mask A) (s : J → Bool) : Prop :=
  x (D.mark q.k) = 0 ∧ x (D.mark u) = 0 ∧ x (D.mark t) = 0 ∧
  evenSigns q.k u t (!q.c) a b s ∧
  ¬funded Z q.k (!q.c) x s ∧ ¬funded Z u a x s ∧ ¬funded Z t b x s

theorem decode_triple (hh : D.Distinct) (h : outstanding Z j x s) :
    ∃ B : RowPair D (row q), openTriple Z q B.u B.t B.a B.b x s := by
  have ordered {u t : J} {a b : Bool} (ne : u ≠ t)
      (eq : D.mark j = D.value q.k (!q.c) + (D.value u a + D.value t b))
      (event : openTriple Z q u t a b x s) :
      ∃ B : RowPair D (row q), openTriple Z q B.u B.t B.a B.b x s := by
    have e := (row_identity q).trans (cancel_left eq)
    rcases lt_or_gt_of_ne (show D.ht t ≠ D.ht u from fun h => ne (D.inj h.symm)) with lt|lt
    · exact ⟨⟨u,t,a,b,lt,e⟩,event⟩
    refine ⟨⟨t,u,b,a,lt,e.trans (add_comm _ _)⟩,?_⟩
    obtain ⟨hi,hu,ht,ev,ni,nu,nt⟩ := event
    refine ⟨hi,ht,hu,?_,ni,nt,nu⟩
    unfold evenSigns at ev ⊢
    rwa [add_right_comm] at ev
  obtain ⟨_,i,k,l,b,c,e,ik,il,kl,eq,hi,hk,hl,ev,ni,nk,nl⟩ := h
  rcases single_triple_slot hh q ik il kl eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ordered kl eq ⟨hi,hk,hl,ev,ni,nk,nl⟩
  · refine ordered (a:=b) (b:=e) il (by rw [eq];abel) ⟨hk,hi,hl,?_,nk,ni,nl⟩
    unfold evenSigns
    rwa [add_comm (pop _) (pop _)] at ev
  · refine ordered (a:=b) (b:=c) ik (by rw [eq];abel) ⟨hl,hi,hk,?_,nl,ni,nk⟩
    unfold evenSigns
    rw [add_assoc,add_comm]
    exact ev

namespace RowPair
variable {q} (B : RowPair D (row q))
theorem below : D.ht B.u < D.ht q.k :=
  D.lower_top (D.repr_top _ _ B.lt B.eq)
    (D.below_add (D.mark_lower q.k) (value_below_of_lt q.b q.earlier))

theorem no_dependence (hh : D.Distinct) : D.mark q.k ≠ D.mark B.u + D.mark B.t := by
  intro h
  apply slot_add_slot_ne hh B.u B.t q.i (!B.a) (!B.b) q.b
  rw [← D.mark_partner,← D.mark_partner,add_add_add_comm,← B.eq,← h]
  exact cancel_right (show row q = D.value q.i q.b + D.mark q.k from add_comm _ _)

theorem cost (reg : D.Regular) (hh : D.Distinct) :
    D.chargeMean j (D.tripleCharge q.k B.u B.t (!q.c) B.a B.b) = 1/16 := by
  rw [D.triple_mean hh reg _ _ _ _ _ _ _ B.below (B.lt.trans B.below)
    (fun e => B.lt.ne (congrArg D.ht e.symm))
    (D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))),
    ite_eq_right (B.no_dependence hh)]
end RowPair
#print axioms RowPair.cost
#print axioms decode_triple
end Reservations.Selection.System.Transfer
