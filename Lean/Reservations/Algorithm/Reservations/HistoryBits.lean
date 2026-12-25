import Reservations.PanelLaw

/-!
# Independence along a chain of nested double representations

An unused lower slot contributes its invisible mark bit and orientation
to the history. Passing from a selected pair to its child exchanges one
bit for the sum of two bits. This change of coordinates retains all the
independent history bits, even for consecutive type-three owners.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits
open scoped Classical
set_option maxHeartbeats 1100000

variable {I J A R : Type} [AddCommGroup A] [Module F A]
    (D : System I J A) [Fintype R]

def trackRows (i j : J) (b c : Bool) (past : R → J) : Fin 4 ⊕ R → A :=
  Sum.elim (D.pairRows i j b c) (fun t => D.mark (past t))

structure Track (i j : J) (b c : Bool) (past : R → J) : Prop where
  ne : i ≠ j
  fresh : D.Fresh (D.trackRows i j b c past)
  inj : Function.Injective past
  skip : ∀ t, past t ≠ i ∧ past t ≠ j
  low : ∀ t, D.ht (past t) ≤ max (D.ht i) (D.ht j)

theorem base_track (h : D.Distinct) {i j : J} (ne : i ≠ j) (b c : Bool) :
    D.Track i j b c (fun x : Empty => x.elim) := by
  refine ⟨ne,⟨?_,?_⟩,fun t => t.elim,fun t => t.elim,fun t => t.elim⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh : combination (D.pairRows i j b c) (fun t => x (.inl t)) = 0 := by
      simpa only [combination,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sum_type,
        trackRows,Sum.elim_inl,Fintype.sum_empty,add_zero] using hx
    have he : (fun t => x (.inl t)) = 0 := (D.pair_fresh h ne b c).inj
      (hh.trans (map_zero _).symm)
    funext t
    cases t with
    | inl t => exact congrFun he t
    | inr t => exact t.elim
  · rintro (t|t)
    · exact (D.pair_fresh h ne b c).bounded t
    · exact t.elim

theorem combine_track (i j : J) (b c : Bool) (past : R → J) (x : Fin 4 ⊕ R → F) :
    combination (D.trackRows i j b c past) x =
      x (.inl 0) • D.value i b + x (.inl 1) • D.mark i +
      x (.inl 2) • D.value j c + x (.inl 3) • D.mark j +
      ∑ t, x (.inr t) • D.mark (past t) := by
  simp [combination,trackRows,pairRows,Fintype.sum_sum_type,Fin.sum_univ_succ,add_assoc]

namespace Track
variable {D} {i j : J} {b c : Bool} {past : R → J}
    (h : D.Track i j b c past)
include h

theorem lower {k : J} (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k)
    (t : Fin 4 ⊕ R) : D.Below (D.ht k) (D.trackRows i j b c past t) := by
  cases t with
  | inl a => exact D.pair_lower b c hi hj a
  | inr t =>
    exact fun m hm => D.mark_lower _ _ ((h.low t).trans ((max_lt hi hj).le.trans hm))

theorem hidden_below {k : J} (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k) (t : R) :
    D.ht (past t) < D.ht k := (h.low t).trans_lt (max_lt hi hj)

theorem extend {k : J} (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k)
    (eq : D.mark k = D.value i b + D.value j c) (d : Bool) :
    D.Track k i d b (adjoin j past) := by
  have nk : i ≠ k := fun h => hi.ne (congrArg D.ht h)
  have nj : j ≠ k := fun h => hj.ne (congrArg D.ht h)
  have fresh := D.adjoin_fresh h.fresh (D.top k d) (D.bound k) (h.lower hi hj)
  refine ⟨nk.symm,⟨?_,?_⟩,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let y : Option (Fin 4 ⊕ R) → F :=
      adjoin (x (.inl 0)) (Sum.elim ![x (.inl 1)+x (.inl 2),x (.inl 3),x (.inl 1),x (.inr none)]
        (fun t => x (.inr (some t))))
    have hy : combination (adjoin (D.value k d) (D.trackRows i j b c past)) y = 0 := by
      rw [D.combine_track,Fintype.sum_option] at hx
      change (∑ t,y t • adjoin (D.value k d) (D.trackRows i j b c past) t) = 0
      rw [Fintype.sum_option]
      change x (.inl 0) • D.value k d +
        combination (D.trackRows i j b c past) (fun a => y (some a)) = 0
      rw [D.combine_track]
      have hnone : adjoin j past none = j := rfl
      have hsome (t : R) : adjoin j past (some t) = past t := rfl
      rw [eq,smul_add,hnone] at hx
      simp only [hsome] at hx
      simpa [y,adjoin,add_smul,add_comm,add_left_comm,add_assoc] using hx
    have yz : y = 0 := fresh.inj (hy.trans (map_zero _).symm)
    have h0 : x (.inl 0) = 0 := congrFun yz none
    have h1 : x (.inl 1) = 0 := congrFun yz (some (.inl 2))
    have h2 : x (.inl 1) + x (.inl 2) = 0 := congrFun yz (some (.inl 0))
    have h3 : x (.inl 3) = 0 := congrFun yz (some (.inl 1))
    rw [h1,zero_add] at h2
    funext t
    rcases t with t|(_|t)
    · fin_cases t
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · exact congrFun yz (some (.inl 3))
    · exact congrFun yz (some (.inr t))
  · rintro (t|t)
    · fin_cases t
      · exact D.value_below _ _
      · exact D.mark_below _
      · exact D.value_below _ _
      · exact D.mark_below _
    · exact D.mark_below _
  · rintro (_|t) (_|v) he
    · rfl
    · exact False.elim ((h.skip v).2 he.symm)
    · exact False.elim ((h.skip t).2 he)
    · exact congrArg some (h.inj he)
  · rintro (_|t)
    · exact ⟨nj,h.ne.symm⟩
    · exact ⟨fun e => (h.hidden_below hi hj t).ne (congrArg D.ht e),(h.skip t).1⟩
  · rintro (_|t)
    · exact le_max_of_le_left hj.le
    · exact le_max_of_le_left (h.hidden_below hi hj t).le


theorem swap : D.Track j i c b past := by
  refine ⟨h.ne.symm,⟨?_,?_⟩,h.inj,fun t => (h.skip t).symm,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let y : Fin 4 ⊕ R → F := Sum.elim ![x (.inl 2),x (.inl 3),x (.inl 0),x (.inl 1)]
      (fun t => x (.inr t))
    have hy : combination (D.trackRows i j b c past) y = 0 := by
      rw [D.combine_track] at hx ⊢
      simpa [y,add_assoc,add_comm,add_left_comm] using hx
    have hz : y = 0 := h.fresh.inj (hy.trans (map_zero _).symm)
    funext t
    rcases t with t|t
    · fin_cases t
      · exact congrFun hz (.inl 2)
      · exact congrFun hz (.inl 3)
      · exact congrFun hz (.inl 0)
      · exact congrFun hz (.inl 1)
    · exact congrFun hz (.inr t)
  · rintro (t|t)
    · fin_cases t
      · exact D.value_below _ _
      · exact D.mark_below _
      · exact D.value_below _ _
      · exact D.mark_below _
    · exact D.mark_below _
  · exact fun t => by rw [max_comm]; exact h.low t

theorem panel_fresh {k l : J} (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k)
    (hk : D.ht k < D.ht l) (e d : Bool) :
    D.Fresh (adjoin (D.value l e) (adjoin (D.value k d) (D.trackRows i j b c past))) := by
  apply D.adjoin_fresh
    (D.adjoin_fresh h.fresh (D.top k d) (D.bound k) (h.lower hi hj))
    (D.top l e) (D.bound l)
  rintro (_|t)
  · exact fun m hm => (D.top k d).1 _ (hk.trans_le hm)
  · exact h.lower (hi.trans hk) (hj.trans hk) t

theorem panel_orientation {k l : J} (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k)
    (hk : D.ht k < D.ht l) :
    Function.Injective (Sum.elim ![l,k,i,j] past) := by
  have disjoint (u : Fin 4) (t : R) : ![l,k,i,j] u ≠ past t := by
    have ht := h.hidden_below hi hj t
    fin_cases u
    · exact fun he => (ht.trans hk).ne (congrArg D.ht he.symm)
    · exact fun he => ht.ne (congrArg D.ht he.symm)
    · exact (h.skip t).1.symm
    · exact (h.skip t).2.symm
  rintro (u|t) (v|w) he
  · exact congrArg Sum.inl (D.classify4 h.ne hi hj hk he)
  · exact False.elim (disjoint u w he)
  · exact False.elim (disjoint v t he.symm)
  · exact congrArg Sum.inr (h.inj he)

end Track
end Reservations.Selection.System
#print axioms Reservations.Selection.System.Track.extend
#print axioms Reservations.Selection.System.Track.panel_fresh
