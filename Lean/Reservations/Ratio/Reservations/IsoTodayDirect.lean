import Reservations.IsoToday640

/-!
# §13, the direct singleton is impossible in the high 720 cases

In the exceptional plane W is a slot w, so the manuscript retains both
s = w and s = w′. In the first case pin a′ and u. Then a, c, s, p,
the two adjacent marks, and v give all seven points of the Fano plane.
This leaves only the partner singleton to charge.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    (hh : D.Distinct) (B : LowerPair q) (bd : Boundary q y i b)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)

include hh bd hg in
theorem not_direct (lo : D.ht B.u < D.ht q.i) (ne : q.i ≠ i) :
    W q ≠ D.value i b := by
  intro direct
  let d : J → Bool := fun _ => false
  let t := D.value q.i (!q.b)
  let u := D.value B.u B.a
  let a := D.value q.i q.b
  let c := D.value B.t B.b
  let s := D.value i b
  let p := D.value q.k q.c
  let T : Finset A := {t,u}
  let U := Submodule.span F (T : Set A)
  have ha : D.IsoLowSlot (D.ht q.k) a := ⟨_,_,q.earlier,rfl⟩
  have ht : D.IsoLowSlot (D.ht q.k) t := ⟨_,_,q.earlier,rfl⟩
  have hu : D.IsoLowSlot (D.ht q.k) u := ⟨_,_,pivot_low B,rfl⟩
  have hc : D.IsoLowSlot (D.ht q.k) c := ⟨_,_,B.lt.trans (pivot_low B),rfl⟩
  have hs : D.IsoLowSlot (D.ht q.k) s := ⟨_,_,bd.earlier,rfl⟩
  have occ (z) (hz : z ∈ T) : z ≠ 0 ∧ D.IsoPresentAt d (D.ht q.k) z ∧ D.test (D.ht q.k) z = 0 := by
    have h : D.IsoLowSlot (D.ht q.k) z := by
      simp only [T, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ht
      exact hu
    exact ⟨h.nz,h.present d,h.off⟩
  have skip {z} (slot : D.IsoLowSlot (D.ht q.k) z) (nt : z ≠ t) (nu : z ≠ u) :
      z ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    exact iso_skip_pair slot.nz nt nu (slot.no_sum hh ht hu)
  have na := skip ha (separate hh _ _) (fun e => index_ne lo (D.slot_unique hh e).1)
  have nc := skip hc (fun e => index_ne (B.lt.trans lo) (D.slot_unique hh e).1.symm)
    (fun e => index_ne B.lt (D.slot_unique hh e).1.symm)
  have ns := skip hs (fun e => ne (D.slot_unique hh e).1.symm) (avoids_pair B bd).1
  have wt : t ∈ U := Submodule.subset_span (by simp [T])
  have wu : u ∈ U := Submodule.subset_span (by simp [T])
  have eq : s = a + c + (t + u) := by
    unfold s
    rw [← direct,W,B.eq,← D.partner q.i q.b]
    unfold a c t u
    ac_rfl
  have nac : a + c ∉ U := fun h => ns (eq.symm ▸ U.add_mem h (U.add_mem wt wu))
  have trans : U.mkQ s = U.mkQ (a + c) := by
    have z : U.mkQ (t+u) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (U.add_mem wt wu)
    rw [eq,map_add,z,add_zero]
  apply D.iso_no_seven hg (D.top q.k q.c).2 ha.off hc.off T occ na nc nac
  · exact D.iso_actual_mod (ha.present d)
  · exact D.iso_actual_mod (hc.present d)
  · exact D.iso_actual_mod (D.iso_slot_present d le_rfl q.c)
  · exact ⟨s,hs.present d,trans⟩
  · exact ⟨_,D.iso_mark_present d q.below (top_owner q).1,by rw [q.pair]⟩
  · refine ⟨_,D.iso_mark_present d (D.lower_top bd.sameTop (D.mark_lower y)) bd.sameTop.1,?_⟩
    change U.mkQ (D.mark y) = U.mkQ (c+p)
    have rel : D.mark y = a + p + s := by
      rw [← cancelR bd.link,q.pair]
    rw [rel,map_add,trans,← map_add]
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

theorem represented_slot (top : D.Top (D.ht q.i) (D.mark q.k))
    (no : D.Nonslot (tailRow q)) (yes : D.Represented (D.mark q.k)) :
    ∃ z v, W q = D.value z v := by
  obtain ⟨m,t,c,d,lt,e⟩ := yes
  have h := D.inj (D.unique_top (D.repr_top c d lt e) top)
  subst m
  have bit : c ≠ q.b := by
    intro eq
    rw [eq] at e
    exact no _ _ (cancelL e)
  have opp : c = !q.b := by cases c <;> cases h : q.b <;> simp_all
  rw [opp] at e
  exact ⟨t,d,by rw [W_eq,cancelL e]⟩

include hh bd hg in
theorem off_partner (complete : D.Coordinates) (rep : D.Represented (tailRow q))
    (top : D.Top (D.ht q.i) (D.mark q.k)) (yes : D.Represented (D.mark q.k))
    (off : W q ≠ D.value i (!b)) : 16384 * charge q i b ≤ 2 * (640:ℝ) := by
  by_cases ne : q.i = i
  · subst i
    exact same_slot complete hh q b
  obtain ⟨z,v,w⟩ := represented_slot top (D.represented_nonslot hh rep) yes
  obtain ⟨m,t,c,d,lt,he⟩ := rep
  let P : LowerPair q := ⟨m,t,c,d,lt,he⟩
  have low : D.ht m < D.ht q.i :=
    D.lower_top (D.repr_top _ _ lt he) (D.translate _ top q.b)
  apply ordinary complete hh bd.earlier ne
  intro u u' eq
  rcases D.plane_values i b u u' with h|h|⟨x,h⟩
  · exact W_ne hh q (eq.trans h)
  · exact hh.sep i z v ((eq.trans h).symm.trans w)
  by_cases same : x = b
  · subst x
    exact not_direct hh P bd hg low ne (eq.trans h)
  have opp : x = !b := by cases x <;> cases b <;> first | rfl | contradiction
  exact off (eq.trans (h.trans (congrArg (D.value i) opp)))

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.off_partner
