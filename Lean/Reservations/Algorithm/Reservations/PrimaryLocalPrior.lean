import Reservations.PrimaryLocalRule
/-!
# Reading coverage on both endpoints of the strict test
The double residual can be stored in either order. Both panel keys
are checked, with opposite orientations at the common upper index.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits Signed Signed.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {r : A}

def ownCover (z d : F) (p a : Bool) : Bool :=
  (decide (z=0) || decide (d=0)) && (p == (a || decide (d≠0)))

def priorCover (u c h f k : F) (w b g : Bool) : Bool :=
  decide (c+f=0) && (decide (u=0) || decide (h=0) || decide (k=0)) &&
    (decide (h≠0) || (w == b)) && (decide (k≠0) || (w != g))

theorem own_cover_bits : ∀ z d : F, ∀ p a : Bool, ownCover z d p a = true →
    protectedPair 100 (10*digit z d a + digit z 0 p) := by
  unfold protectedPair
  decide +kernel

def fourKey (u c h f k : F) (w b g : Bool) :=
  1000*digit u (c+f) w + 100*digit c h b + 10*digit (u+(c+f)) (c+f) (!w) + digit f k g

theorem prior_bits : ∀ u c h f k : F, ∀ w b g : Bool, priorCover u c h f k w b g = true →
    doubleCovered (fourKey u c h f k w b g) = true ∧
    doubleCovered (fourKey (u+(c+f)) f k c h (!w) g b) = true := by
  decide +kernel

theorem owner_paid (q : D.SinglePair j) (x : Mask A) (s : J → Bool) {z : F}
    (hp : x (D.value q.k q.c) = z) (ha : x (D.value q.i q.b) = z)
    (hk : x (D.mark q.k) = 0)
    (h : ownCover z (x (D.mark q.i)) (decide (s q.k = q.c)) (decide (s q.i = q.b)) = true) :
    (Profile.single q).protectedAt x s := by
  rw [Profile.protectedAt,cover_as_hundred,single_key]
  unfold symbol
  rw [hp,ha,hk]
  exact own_cover_bits _ _ _ _ h

def prior (P : ResidualPair D r) (x : Mask A) (s : J → Bool) :=
  priorCover (x (D.value P.k P.d)) (x (D.value P.t P.e)) (x (D.mark P.t))
    (x (D.value P.z P.f)) (x (D.mark P.z))
    (decide (s P.k = P.d)) (decide (s P.t = P.e)) (decide (s P.z = P.f))

def key (P : ResidualPair D r) (x : Mask A) (s : J → Bool) :=
  1000*D.symbol x s P.k P.d + 100*D.symbol x s P.t P.e +
    10*D.symbol x s P.k (!P.d) + D.symbol x s P.z P.f

theorem flip_flag (s d : Bool) : decide (s = !d) = !decide (s = d) := by
  cases s <;> cases d <;> rfl

theorem key_eq (P : ResidualPair D r) (x : Mask A) (s : J → Bool) :
    key P x s = fourKey (x (D.value P.k P.d)) (x (D.value P.t P.e)) (x (D.mark P.t))
      (x (D.value P.z P.f)) (x (D.mark P.z))
      (decide (s P.k = P.d)) (decide (s P.t = P.e)) (decide (s P.z = P.f)) := by
  unfold key symbol
  rw [←D.mark_partner P.k P.d,flip_flag,P.owner]
  simp only [map_add]
  rfl

theorem prior_paid (P : ResidualPair D r) (x : Mask A) (s : J → Bool) (h : prior P x s = true) :
    doubleCovered (key P x s) = true ∧ doubleCovered (key P.swap x s) = true := by
  unfold prior at h
  rw [key_eq,key_eq]
  have e := prior_bits _ _ _ _ _ _ _ _ h
  refine ⟨e.1,?_⟩
  simp only [ResidualPair.swap,← D.mark_partner P.k P.d,map_add,P.owner]
  have opp := e.2
  rw [← flip_flag] at opp
  exact opp

theorem key_match (hh : D.Distinct) (P : ResidualPair D (D.mark j)) (p : D.Doubled j)
    (x : Mask A) (s : J → Bool) :
    ((Profile.double p).item x s).key = key P x s ∨
    ((Profile.double p).item x s).key = key P.swap x s := by
  rw [p.labels]
  have eq : p.i = P.k := D.inj (D.unique_top (D.repr_top _ _ p.lt p.left) P.top)
  have he := p.left
  have he' := p.right
  rw [eq] at he he' ⊢
  by_cases same : p.d = P.d
  · rw [same] at he he' ⊢
    obtain ⟨a,b⟩ := D.slot_unique hh (add_left_cancel (he.symm.trans P.left))
    obtain ⟨c,d⟩ := D.slot_unique hh (add_left_cancel (he'.symm.trans P.right))
    rw [a,b,c,d]
    exact .inl rfl
  have opp : p.d = !P.d := by cases a : p.d <;> cases b : P.d <;> simp_all
  rw [opp,Bool.not_not] at he' ⊢
  rw [opp] at he
  obtain ⟨a,b⟩ := D.slot_unique hh (add_left_cancel (he.symm.trans P.right))
  obtain ⟨c,d⟩ := D.slot_unique hh (add_left_cancel (he'.symm.trans P.left))
  rw [a,b,c,d]
  right
  simp only [key,ResidualPair.swap,Bool.not_not]

theorem double_paid (hh : D.Distinct) (Z : D.Family) (P : ResidualPair D r) (mark : D.mark j = r)
    (x : Mask A) (s : J → Bool) (h : prior P x s = true) :
    (Z j).protectedAt x s := by
  subst r
  cases Z j with
  | empty no => exact (no ⟨_,_,_,_,P.tk,P.left⟩).elim
  | single v => exact (v.single ⟨_,_,_,_,_,_,P.tk,P.zk,P.left,P.right⟩).elim
  | double p =>
    refine .inr ⟨code_double p,?_⟩
    rcases key_match hh P p x s with eq|eq
    · rw [eq];exact (prior_paid P x s h).1
    rw [eq];exact (prior_paid P x s h).2

#print axioms double_paid
end Reservations.Selection.System.Transfer.UpperPanel
