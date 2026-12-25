import Reservations.IsoTodayDirect
/-!
# §13, inconsistent zero tests at a partner singleton

A single cographic argument handles both signs at the residual pivot.
If r = u + c, the singleton mark h_s cannot be u + z for a lower
slot z. Pin a′, u, z and display the other seven rows. Taking either
residual pair and choosing z among c′, f, f′ excludes all five
inconsistent shifts from the manuscript.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
  (hh : D.Distinct) (B : LowerPair q) (bd : Boundary q y i b)
  [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)

theorem mark_lower_slot (hh : D.Distinct)
    (w : W q = D.value i (!b)) (h : D.mark i = tailRow q) : False := by
  rw [W,← h] at w
  have e := cancelR w.symm
  rw [D.mark_partner,Bool.not_not] at e
  exact hh.sep _ _ _ e.symm

include hh bd hg
theorem excludes_pair (top : D.Top (D.ht q.i) (D.mark q.k))
    (w : W q = D.value i (!b)) {m : J} (f : Bool) (ml : D.ht m < D.ht B.u)
    (bad : D.mark i = D.value B.u B.a + D.value m f) : False := by
  let d : J → Bool := fun _ => false
  let a := D.value q.i q.b
  let u := D.value B.u B.a
  let c := D.value B.t B.b
  let p := D.value q.k q.c
  let s := D.value i b
  let z := D.value m f
  let t := D.value q.i (!q.b)
  let T : Finset A := {u,t,z}
  let U := Submodule.span F (T : Set A)
  have um : D.ht B.u < D.ht i :=
    D.lower_top (D.repr_top _ _ ml bad) (D.mark_lower i)
  have ia : D.ht i < D.ht q.i := by
    have low : D.Below (D.ht q.i) (W q) := D.below_add (D.mark_lower q.i) (D.translate _ top q.b)
    exact D.lower_top (D.top i (!b)) (w ▸ low)
  have ua := um.trans ia
  have ha : D.IsoLowSlot (D.ht q.k) a := ⟨_,_,q.earlier,rfl⟩
  have ht : D.IsoLowSlot (D.ht q.k) t := ⟨_,_,q.earlier,rfl⟩
  have hu : D.IsoLowSlot (D.ht q.k) u := ⟨_,_,pivot_low B,rfl⟩
  have hc : D.IsoLowSlot (D.ht q.k) c := ⟨_,_,B.lt.trans (pivot_low B),rfl⟩
  have hs : D.IsoLowSlot (D.ht q.k) s := ⟨_,_,bd.earlier,rfl⟩
  have hz : D.IsoLowSlot (D.ht q.k) z := ⟨_,_,ml.trans (pivot_low B),rfl⟩
  have occ (x) (hx : x ∈ T) :
      x ≠ 0 ∧ D.IsoPresentAt d (D.ht q.k) x ∧ D.test (D.ht q.k) x = 0 := by
    have h : D.IsoLowSlot (D.ht q.k) x := by
      simp only [T, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu
      · exact ht
      exact hz
    exact ⟨h.nz,h.present d,h.off⟩
  have skip {x} (slot : D.IsoLowSlot (D.ht q.k) x) (nu : x ≠ u)
      (nt : x ≠ t) (nz : x ≠ z) (sum : x ≠ u+t+z) : x ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    exact avoids hh slot hu ht hz nu nt nz sum
  have sum : u+t+z = D.mark i + t := by
    rw [add_right_comm,bad]
  have na : a ∉ U := by
    apply skip ha (fun e => index_ne ua (D.slot_unique hh e).1) (separate hh _ _)
      (fun e => index_ne (ml.trans ua) (D.slot_unique hh e).1)
    intro h
    rw [sum] at h
    have eq := cancelR h
    change D.value q.i q.b + D.value q.i (!q.b) = _ at eq
    exact index_ne ia (hh.inj ((D.partner q.i q.b).symm.trans eq))
  have nc : c ∉ U := by
    apply skip hc (fun e => index_ne B.lt (D.slot_unique hh e).1.symm)
      (fun e => index_ne (B.lt.trans ua) (D.slot_unique hh e).1.symm)
    · intro h
      apply mark_lower_slot hh w
      change D.value B.t B.b = D.value m f at h
      rw [B.eq,bad,h]
    intro h
    have ht' : D.Top (D.ht q.i) c := by
      rw [h,sum,add_comm]
      exact D.iso_top_add_belowP (D.top q.i (!q.b)) (fun x hx => D.mark_lower _ _ (ia.le.trans hx))
    exact (B.lt.trans ua).ne (D.unique_top (D.top _ _) ht')
  have ns : s ∉ U := by
    apply skip hs (fun e => index_ne um (D.slot_unique hh e).1)
      (fun e => index_ne ia (D.slot_unique hh e).1.symm)
      (fun e => index_ne (ml.trans um) (D.slot_unique hh e).1)
    intro h
    rw [sum] at h
    have eq := cancelL h
    change D.value i b + D.mark i = D.value q.i (!q.b) at eq
    rw [D.mark_partner] at eq
    exact index_ne ia (D.slot_unique hh eq).1.symm
  have rel : s = a+c+(t+z) := by
    have eq : s = W q + D.mark i := by rw [w,D.mark_partner,Bool.not_not]
    rw [eq,W,B.eq,bad,← D.partner q.i q.b]
    unfold a c t z
    calc
      _ = (D.value q.i q.b + D.value B.t B.b + (D.value q.i (!q.b) + D.value m f)) + (D.value B.u B.a + D.value B.u B.a) := by ac_rfl
      _ = _ := by rw [double_zero,add_zero]
  have wt : t ∈ U := Submodule.subset_span (by simp [T])
  have wu : u ∈ U := Submodule.subset_span (by simp [T])
  have wz : z ∈ U := Submodule.subset_span (by simp [T])
  have nac : a+c ∉ U := fun h => ns (rel.symm ▸ U.add_mem h (U.add_mem wt wz))
  have trans : U.mkQ s = U.mkQ (a+c) := by
    have eq : U.mkQ (t+z) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (U.add_mem wt wz)
    rw [rel,map_add,eq,add_zero]
  apply D.iso_no_seven hg (D.top q.k q.c).2 ha.off hc.off T occ na nc nac
  · exact D.iso_actual_mod (ha.present d)
  · exact D.iso_actual_mod (hc.present d)
  · exact D.iso_actual_mod (D.iso_slot_present d le_rfl q.c)
  · exact ⟨s,hs.present d,trans⟩
  · exact ⟨_,D.iso_mark_present d q.below (top_owner q).1,by rw [q.pair]⟩
  · refine ⟨_,D.iso_mark_present d (D.lower_top bd.sameTop (D.mark_lower y)) bd.sameTop.1,?_⟩
    change U.mkQ (D.mark y) = U.mkQ (c+p)
    have adj : D.mark y = a + p + s := by rw [← cancelR bd.link,q.pair]
    rw [adj,map_add,trans,← map_add]
    congr 1
    rw [add_comm a p,add_assoc,← add_assoc a a,double_zero,zero_add,add_comm]
  refine D.iso_plus_mod ?_ wu
  change D.IsoPresentAt d (D.ht q.k) (a+c+p+u)
  have r : D.value q.k (!q.c) = a+c+p+u := by
    calc
      _ = D.mark j + tailRow q := by rw [identity, ← add_assoc,double_zero,zero_add]
      _ = _ := by rw [q.pair,B.eq]; unfold a c p u; ac_rfl
  rw [← r]
  exact D.iso_slot_present d le_rfl _

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.excludes_pair
