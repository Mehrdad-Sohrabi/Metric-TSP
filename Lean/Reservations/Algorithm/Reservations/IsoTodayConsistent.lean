import Reservations.IsoTodayPartner

/-!
# The two consistent zero tests at a partner singleton (§13)

For a representation u+c, the target on the observed rows is
[p,a,r,s,h_s,h_u,h_c] = [1,1,1,0,0,0,0]. It suffices to check that
every linear dependence annihilates the target. The two leading
coefficients vanish by the height order. The third vanishes by the
paired-slot obstruction.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
  (hh : D.Distinct) (B C : LowerPair q) (bd : Boundary q y i b)
  [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
  (top : D.Top (D.ht q.i) (D.mark q.k)) (w : W q = D.value i (!b))
  (u : C.u = B.u) (bit : C.a = !B.a)

theorem slot_lower (q : D.SinglePair j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (w : W q = D.value i (!b)) : D.ht i < D.ht q.i := by
  have low : D.Below (D.ht q.i) (W q) := D.below_add (D.mark_lower q.i) (D.translate _ top q.b)
  exact D.lower_top (D.top i (!b)) (w ▸ low)

include hh bd u bit in
theorem separate_index : i ≠ B.u := by
  intro he
  have first := (avoids_pair B bd).1
  have second := (avoids_pair C bd).1
  rw [he] at first second
  rw [u,bit] at second
  by_cases same : b = B.a
  · exact first (congrArg _ same)
  have neq : b = !B.a := by cases b <;> cases a : B.a <;> simp_all
  exact second (congrArg _ neq)

def convertBit (d : F) (a : Bool) := if d = 0 then a else !a
theorem translate_slot (i : J) (b : Bool) (d : F) :
    D.value i b + d • D.mark i = D.value i (convertBit d b) := by
  rcases binary d with rfl|rfl <;> simp [convertBit,D.mark_partner]

include hh bd u bit top w hg in
theorem all_shifts (d e : F) (g h : F) :
    tailRow q + (d • D.mark B.u + e • D.mark B.t) ≠ D.plane i b g h := by
  have lt := B.lt
  have simplify : tailRow q + (d • D.mark B.u + e • D.mark B.t) =
      D.value B.u (convertBit d B.a) + D.value B.t (convertBit e B.b) := by
    rw [B.eq,add_add_add_comm,translate_slot,translate_slot]
  rw [simplify]
  intro eq
  rcases D.plane_values i b g h with z|m|⟨c,p⟩
  · have r := D.repr_top _ _ lt (eq.trans z).symm
    exact zero_ne_one ((map_zero (D.test _)).symm.trans r.2)
  · have bad := (eq.trans m).symm
    by_cases h : d = 0
    · rw [convertBit,ite_eq_left h] at bad
      exact excludes_pair hh B bd hg top w _ B.lt bad
    have low : D.ht B.t < D.ht C.u := u.symm ▸ lt
    apply excludes_pair hh C bd hg top w (convertBit e B.b) low
    rw [u,bit]
    simpa [convertBit,h] using bad
  have row := D.repr_top _ _ lt (eq.trans p).symm
  exact separate_index hh B C bd u bit (D.inj (D.unique_top (D.top _ _) row))

abbrev MaskWord := Fin 7 → F

def displayed (B : LowerPair q) (i : J) (b : Bool) : Fin 7 → A :=
  ![D.value q.k q.c, D.value q.i q.b, tailRow q, D.value i b, D.mark i, D.mark B.u, D.mark B.t]

def aim : MaskWord := ![1,1,1,0,0,0,0]

theorem displayed_low (i : J) (b : Bool) (n) : D.Below D.n (displayed B i b n) := by
  have r : D.Below D.n (tailRow q) := D.below_add (D.mark_below _) (D.value_below _ _)
  fin_cases n <;> simp only [displayed,Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    first | exact D.value_below _ _ | exact D.mark_below _ | exact r

theorem peel {k : ℕ} {p z : A} {m : F} (hi : D.Top k p) (lo : D.Below k z)
    (eq : m • p + z = 0) : m = 0 ∧ z = 0 := by
  have zero := congrArg (D.test k) eq
  simp [hi.2, lo k le_rfl] at zero
  exact ⟨zero,by simpa [zero] using eq⟩

theorem below_smul {n : ℕ} {a : A} (u : F) (h : D.Below n a) : D.Below n (u • a) := by
  intro k hk
  simp [map_smul,h k hk]

include hh bd u bit top w hg in
theorem consistent (v : MaskWord) (h : combination (displayed B i b) v = 0) :
    form v aim = 0 := by
  have li := slot_lower q top w
  have low := D.translate _ top q.b
  have kl := D.lower_top (D.repr_top _ _ B.lt B.eq) low
  let z := v 5 • D.mark B.u + v 6 • D.mark B.t
  have lz : D.Below (D.ht q.i) z := D.below_add
      (below_smul _ (fun _ t => D.mark_lower _ _ (kl.le.trans t)))
      (below_smul _ (fun _ t => D.mark_lower _ _ ((B.lt.trans kl).le.trans t)))
  have lp : D.Below (D.ht q.i) (D.plane i b (v 3) (v 4)) := D.below_add
      (below_smul _ (fun _ t => (D.top i b).1 _ (li.trans_le t)))
      (below_smul _ (fun _ t => D.mark_lower _ _ (li.le.trans t)))
  let rest := v 2 • tailRow q + (D.plane i b (v 3) (v 4) + z)
  have lr : D.Below (D.ht q.i) rest := D.below_add (below_smul _ low) (D.below_add lp lz)
  have full : v 0 • D.value q.k q.c + (v 1 • D.value q.i q.b + rest) = 0 := by
    simpa [combination,displayed,rest,z,plane,Fin.sum_univ_succ,add_assoc] using h
  have l : D.Below (D.ht q.k) (v 1 • D.value q.i q.b + rest) :=
    D.below_add (below_smul _ (fun _ t => (D.top q.i q.b).1 _ (q.earlier.trans_le t)))
      (fun _ t => lr _ (q.earlier.le.trans t))
  obtain ⟨p,f⟩ := peel (D.top _ _) l full
  obtain ⟨a,g⟩ := peel (D.top _ _) lr f
  have hv : v 2 = 0 := by
    rcases binary (v 2) with e|e
    · exact e
    unfold rest at g
    rw [e,one_smul,add_comm (D.plane _ _ _ _),←add_assoc] at g
    exact (all_shifts hh B C bd hg top w u bit (v 5) (v 6) (v 3) (v 4)
      (add_right_cancel (g.trans (double_zero _).symm))).elim
  simp [form,aim,Fin.sum_univ_succ,p,a,hv]

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.consistent
