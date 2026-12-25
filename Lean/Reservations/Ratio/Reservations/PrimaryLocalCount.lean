import Reservations.PrimaryLocalPair
/-!
# Local event list for positive residual multiplicity (§13)
A residual representation precludes an ordinary singleton.
Only an actual owner of that row can contribute a strict cut.
In the absence of an owner the complete primary test consists of
one or two triples, with a count of at most 1024 for each.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {Z : D.Family} {j : J} {x : Mask A} {s : J → Bool}
  (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
  (hz : Z j = .single q) (hp : ¬ D.pairedChild j)

def cutOwner (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  D.PositiveC x s q.k (!q.c) ∧ ∃ y, row q = D.mark y ∧ ¬ (Z y).protectedAt x s

include reg hh hz hp in
theorem primary_local (rep : D.Represented (row q)) (h : primary Z j x s) :
    cutOwner Z q x s ∨ ∃ B : RowPair D (row q), openTriple Z q B.u B.t B.a B.b x s := by
  rcases h.2 with (up|one|three)|⟨k,i,b,lt,hk,off,_⟩
  · have h := up.1
    rw [hz,code_single q hp] at h
    contradiction
  · obtain ⟨_,i,b,a,oa,ns,eq,_⟩ := one
    obtain ⟨rfl,rfl⟩ := single_event_slot reg hh q oa ns eq
    have he := (row_identity q).trans (cancel_left eq)
    obtain ⟨u,t,c,d,lt,hr⟩ := rep
    exact ((RowPair.mk u t c d lt hr).ordinary_off reg (row_off q) (he.symm ▸ oa)).elim
  · exact .inr (decode_triple q hh three)
  obtain ⟨rfl,rfl⟩ := strict_slot reg hh q hk.2.2.1 lt
  exact .inl ⟨hk.2.2.2,k,(row_identity q).trans (cancel_right hk.2.2.1),off⟩

namespace ResidualPair
variable {r : A} (P : ResidualPair D r)
def first : RowPair D r := ⟨P.k,P.t,P.d,P.e,P.tk,P.left⟩
def second : RowPair D r := ⟨P.k,P.z,!P.d,P.f,P.zk,P.right⟩
theorem cases_pair (hh : D.Distinct) (B : RowPair D r) :
    B = P.first ∨ B = P.second := by
  by_cases h : B.a = P.d
  · exact .inl (B.unique hh P.first h)
  refine .inr (B.unique hh P.second ?_)
  change B.a = !P.d
  cases ha : B.a <;> cases hb : P.d <;> simp_all
end ResidualPair

namespace RowPair
variable {q} (B : RowPair D (row q))
def bill := D.tripleCharge q.k B.u B.t (!q.c) B.a B.b

theorem bill_nn (x : Mask A) (s : J → Bool) : 0 ≤ B.bill x s :=
  mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) (ind_nonneg _)

theorem unit (h : openTriple Z q B.u B.t B.a B.b x s) : B.bill x s = 1 := by
  obtain ⟨a,b,c,d,_⟩ := h
  simp [bill,tripleCharge,miss,ind,a,b,c,d]
end RowPair

variable (unowned : ∀ k, row q ≠ D.mark k)
include reg hh hz hp

theorem single_local (one : ¬twice D (row q)) (B : RowPair D (row q)) (h : primary Z j x s) :
    cutOwner Z q x s ∨ openTriple Z q B.u B.t B.a B.b x s := by
  rcases primary_local reg hh q hz hp ⟨_,_,_,_,B.lt,B.eq⟩ h with hit | ⟨P,w⟩
  · exact .inl hit
  rw [P.unique_single hh one B] at w
  exact .inr w

theorem double_local (P : ResidualPair D (row q)) (h : primary Z j x s) :
    cutOwner Z q x s ∨ openTriple Z q P.k P.t P.d P.e x s ∨
      openTriple Z q P.k P.z (!P.d) P.f x s := by
  rcases primary_local reg hh q hz hp ⟨_,_,_,_,P.tk,P.left⟩ h with hit | ⟨B,w⟩
  · exact .inl hit
  rcases P.cases_pair hh B with rfl|rfl
  · exact .inr (.inl w)
  exact .inr (.inr w)

include unowned in
theorem one_unowned (one : ¬twice D (row q)) (B : RowPair D (row q)) :
    primaryCount Z j ≤ 1024 := by
  have h : D.chargeMean j (fun x s => ind (primary Z j x s)) ≤ D.chargeMean j B.bill := by
    apply D.charge_mono
    intro x s
    by_cases he : primary Z j x s
    · rcases single_local reg hh q hz hp one B he with ⟨_,k,hk,_⟩|h
      · exact (unowned k hk).elim
      rw [B.unit h]
      exact ind_le_one _
    rw [ind,ite_eq_right he]
    exact B.bill_nn _ _
  have h' : D.chargeMean j B.bill = 1/16 := B.cost reg hh
  unfold primaryCount
  linarith only [h,h']

include unowned in
theorem two_unowned (P : ResidualPair D (row q)) : primaryCount Z j ≤ 2048 := by
  have h : D.chargeMean j (fun x s => ind (primary Z j x s)) ≤
      D.chargeMean j (fun x s => P.first.bill x s + P.second.bill x s) := by
    apply D.charge_mono
    intro x s
    by_cases he : primary Z j x s
    · refine (ind_le_one _).trans ?_
      rcases double_local reg hh q hz hp P he with ⟨_,k,hk,_⟩|h|h
      · exact (unowned k hk).elim
      · rw [P.first.unit h]
        exact le_add_of_nonneg_right (P.second.bill_nn _ _)
      rw [P.second.unit h]
      exact le_add_of_nonneg_left (P.first.bill_nn _ _)
    rw [ind,ite_eq_right he]
    exact add_nonneg (P.first.bill_nn _ _) (P.second.bill_nn _ _)
  rw [D.charge_add] at h
  have h₁ : D.chargeMean j P.first.bill = 1/16 := P.first.cost reg hh
  have h₂ : D.chargeMean j P.second.bill = 1/16 := P.second.cost reg hh
  unfold primaryCount
  linarith only [h,h₁,h₂]

#print axioms one_unowned
#print axioms two_unowned
end Reservations.Selection.System.Transfer
