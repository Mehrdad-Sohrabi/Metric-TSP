import Reservations.PaperShortSource
import Reservations.PaperFourSlot

/-!
# The shared-owner repair to the 352,88 entry of §13

When w is the other slot of c or f, the four-slot independence
argument would count one bit twice. In this subcase the C payment
is stronger because the zero bit of c or f is automatic. The entry
368,80 retains exactly the same α+2β. For different owners the
original bound follows from the actual four-slot law.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}

namespace ResidualPair
variable (P : ResidualPair D (row q))

def firstShort (lt : D.ht p.i < D.ht P.k) : ShortPanel q p :=
  ⟨P.k,P.t,P.d,P.e,P.tk,lt,P.left⟩
def secondShort (lt : D.ht p.i < D.ht P.k) : ShortPanel q p :=
  ⟨P.k,P.z,!P.d,P.f,P.zk,lt,P.right⟩

theorem distinct_four (hh : D.Distinct) (pk : p.k = q.i) (lt : D.ht p.i < D.ht P.k)
    (nt : p.i ≠ P.t) (nz : p.i ≠ P.z) :
    D.Fresh ![D.value p.i p.b,D.value p.i (!p.b),D.value P.t P.e,D.value P.z P.f] := by
  have two : D.value p.i p.b ≠ D.value p.i (!p.b) :=
    fun h => hh.nz p.i (by rw [←D.partner p.i p.b,←h,double_zero])
  have end₁ : D.value p.i (!p.b) ≠ D.value P.t P.e := fun h => nt (D.slot_unique hh h).1
  have end₂ : D.value p.i (!p.b) ≠ D.value P.z P.f := fun h => nz (D.slot_unique hh h).1
  have last : D.value P.t P.e ≠ D.value P.z P.f := fun h => P.distinct hh (D.slot_unique hh h).1
  apply four_slot_fresh hh ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ two
    ((P.firstShort lt).slots_ne hh pk) ((P.secondShort lt).slots_ne hh pk) end₁ end₂ last
  simp only [firstShort,secondShort]
  rw [D.partner,add_assoc,←P.owner]
  exact fun e => D.ht_ne lt (hh.inj (add_right_cancel (e.trans (double_zero _).symm))).symm

theorem overlap_exact (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i)
    (lt : D.ht p.i < D.ht P.k) (nt : p.i ≠ P.t) (nz : p.i ≠ P.z) :
    (P.firstShort lt).overlap = 1/32 := by
  let S := P.firstShort lt
  let F₀ := fun x : Mask A => miss (D.mark P.k) x *
    ((1 - miss (D.value P.t P.e) x) * (1 - miss (D.value p.i p.b) x)) * miss (D.mark p.i) x
  have early : D.Earlier (D.ht P.k) F₀ := by
    intro l hl x
    have lo : D.Below (D.ht P.k) (D.mark p.i) := fun i hi => D.mark_lower _ i (lt.le.trans hi)
    simp only [F₀,D.earlier_miss (D.mark_lower P.k) l hl x,D.earlier_miss lo l hl x,
      D.earlier_miss (below_of_top_lt (D.top _ _) P.tk) l hl x,
      D.earlier_miss (below_of_top_lt (D.top _ _) lt) l hl x]
  have exp (x : Mask A) : F₀ x =
      ind (x (D.value p.i p.b) = 1 ∧ x (D.value p.i (!p.b)) = 1 ∧
        x (D.value P.t P.e) = 1 ∧ x (D.value P.z P.f) = 1) := by
    simp only [F₀,marked_complement]
    simp only [miss,ind_mul_ind]
    apply ind_iff
    constructor
    · rintro ⟨⟨u,a,w⟩,wm⟩
      rw [P.owner,map_add,a] at u
      exact ⟨w,(active_bit _ p.b wm).trans w,a,add_left_cancel (u.trans (double_zero _).symm)⟩
    rintro ⟨w,y,a,g⟩
    exact ⟨⟨by rw [P.owner,map_add,a,g,double_zero],a,w⟩,
      by rw [←D.partner p.i p.b,map_add,w,y,double_zero]⟩
  have eq (x : Mask A) : (1 - miss (row q) x) * (miss (D.mark q.i) x *
      (ind (S.cover x) * miss (D.mark p.i) x)) = miss (D.value P.k P.d) x * F₀ x := by
    rw [←mul_assoc (miss (D.mark q.i) x),←mul_assoc,S.B_mask pk, mul_assoc]
    rfl
  change D.E 0 (fun x => (1 - miss (row q) x) * (miss (D.mark q.i) x *
      (ind (S.cover x) * miss (D.mark p.i) x))) = 1/32
  rw [funext eq,D.fair_draw (D.top _ _) (D.bound P.k) early,funext exp,
    fresh_atom_four reg (P.distinct_four hh pk lt nt nz)]
  norm_num

variable [Fintype J]
theorem separate_B (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i))
    (lt : D.ht p.i < D.ht P.k) (nt : p.i ≠ P.t) (nz : p.i ≠ P.z)
    (hβ : (w.numbers j).β ≤ 88) (b C : Bool) : bSide w q b C := by
  have h := (P.firstShort lt).plain_B_estimate reg hh Z w hw hfr hpc top pk hp no b C
  rw [P.overlap_exact reg hh pk lt nt nz] at h
  unfold bSide Totals.takeB
  linarith only [h,hβ]

end ResidualPair

theorem same_index_short (hh : D.Distinct) (_pk : p.k = q.i) (same : oppositeLow q) :
    ∃ S : ShortPanel q p, p.i = S.t := by
  obtain ⟨r,k,t,d,e,rk,lt,eq,rt⟩ := same
  have he := D.one_unique hh p.single p.earlier r.earlier
    (p.pair.trans (add_comm _ _)) (r.pair.trans (add_comm _ _))
  have pt := he.2.2.1.trans rt
  exact ⟨⟨k,t,d,e,lt,pt.symm ▸ lt,eq⟩,pt⟩

variable [Fintype J]
theorem repaired_short (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i)) (same : oppositeLow q)
    (hα : (w.numbers j).α ≤ 368) (hβ : (w.numbers j).β ≤ 80)
    (b C : Bool) : cSide w q b C ∧ bSide w q b C := by
  obtain ⟨S,e⟩ := same_index_short hh pk same
  exact ⟨S.plain_C reg hh Z w hw hfr hpc top pk hp no (.inr ⟨by linarith,e⟩) b C,
    S.plain_B reg hh Z w hw hfr hpc top pk hp no hβ b C⟩

theorem separate_short (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p) (no : ¬D.Represented (D.mark q.i))
    (P : ResidualPair D (row q)) (lt : D.ht p.i < D.ht P.k) (diff : ¬oppositeLow q)
    (hα : (w.numbers j).α ≤ 352) (hβ : (w.numbers j).β ≤ 88)
    (b C : Bool) : cSide w q b C ∧ bSide w q b C := by
  have nt : p.i ≠ P.t := fun h => diff ⟨p,P.k,P.t,P.d,P.e,pk,P.tk,P.left,h⟩
  have nz : p.i ≠ P.z := fun h => diff ⟨p,P.k,P.z,!P.d,P.f,pk,P.zk,P.right,h⟩
  exact ⟨(P.firstShort lt).plain_C reg hh Z w hw hfr hpc top pk hp no (.inl hα) b C,
    P.separate_B reg hh Z w hw hfr hpc top pk hp no lt nt nz hβ b C⟩

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.repaired_short
#print axioms Reservations.Selection.System.Transfer.separate_short
