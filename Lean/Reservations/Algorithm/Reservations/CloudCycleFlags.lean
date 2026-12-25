import Reservations.CloudCyclePolicy
import Reservations.WallCommon
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Admissible-cut and gate comparisons for the retention sweep -/
noncomputable section
namespace Reservations.Laminar.WallAudit
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadTripod
open HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem flags {off removed : Prop} [Decidable (¬removed)] (hr : off)
    {e t : ℝ} (he : 0 < e) (k : ℕ) (incoming : ℝ) (ht : t = 0) :
    let a := enabled off e k (decide (¬removed)) incoming t
    let b := e ≤ 2 ∧ (2 ≤ k ∨ 0.4 ≤ e) ∧ (removed → e < 0.24 ∧ 3 * e ≤ incoming)
    (a.1 ↔ b) ∧
    (a.2.1 ↔ off ∧ ¬removed ∧ (Column.y:ℝ) < e ∧ e < 2 ∧ (0.4 ≤ e ∨ k = 3)) ∧
    (a.2.2 ↔ b ∧ k = 2 ∧ ((removed ∨ e < 0.093) ∨ ((Column.y:ℝ) < e ∧ e < 0.4))) := by
  subst t
  have hy : (Column.y:ℝ) < 2/5 := by norm_num [Column.y]
  have gate :
      ((¬removed ∧ (e < 2/5 ∧ 2 ≤ k ∨ 2/5 ≤ e ∧ e ≤ 2)) ∨
       removed ∧ e < 6/25 ∧ 2 ≤ k ∧ 3 * e ≤ incoming) ↔
      (e ≤ 2 ∧ (2 ≤ k ∨ 2/5 ≤ e) ∧ (removed → e < 6/25 ∧ 3 * e ≤ incoming)) := by
    constructor
    · rintro (⟨nr,h|h⟩|⟨s,low,g,h⟩)
      · exact ⟨by linarith only [h.1],.inl h.2,fun r => (nr r).elim⟩
      · exact ⟨h.2,.inr h.1,fun r => (nr r).elim⟩
      exact ⟨by linarith only [low],.inl g,fun _ => ⟨low,h⟩⟩
    rintro ⟨bound,h,pay⟩
    by_cases rem : removed
    · obtain ⟨low,hp⟩ := pay rem
      exact .inr ⟨rem,low,h.resolve_right (by linarith only [low]),hp⟩
    refine .inl ⟨rem,?_⟩
    rcases lt_or_ge e (2/5) with lo|hi
    · exact .inl ⟨lo,h.resolve_right (not_le_of_gt lo)⟩
    exact .inr ⟨hi,bound⟩
  simp only [enabled,hr,Retention.threshold,zero_div,he,decide_eq_true_eq,not_not,
    true_and,show (0.4:ℝ) = 2/5 by norm_num,show (0.24:ℝ) = 6/25 by norm_num,
    show (0.093:ℝ) = 93/1000 by norm_num,gate,or_assoc,and_true]
  constructor
  · rintro ⟨_,nr,h|h⟩
    · exact ⟨nr,hy.trans_le h.1,h.2,.inl h.1⟩
    exact ⟨nr,h.1.1,by linarith only [h.1.2],.inr h.2⟩
  rintro ⟨nr,h₁,h₂,h⟩
  have bound : 2 ≤ k ∨ 2/5 ≤ e :=
    h.elim Or.inr fun eq => .inl (by omega)
  refine ⟨⟨h₂.le,bound,fun r => (nr r).elim⟩,nr,?_⟩
  rcases lt_or_ge e (2/5) with lo|hi
  · exact .inr ⟨⟨h₁,lo⟩,h.resolve_left (not_le_of_gt lo)⟩
  exact .inl ⟨hi,h₂⟩

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))}
    (hn : 0 < n+1) (C : ChildTrees d) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (P : d.Region) (K : Piece (n+1) → Prop)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx

theorem second_iff :
    second (T:=T) hn C 𝔼 hc ht 𝕣 K P.P ↔ commonAt (T:=T) (hx:=hx) hn C hc ht P K := by
  have price (i : Rows C) (eq : destination C i = P.P) :
      ((C.fullPrescription T).links 𝔼 hc ht).s (Fin.castAdd _ i.1) = arrival hc d.u P.P := by
    have mem := Access.destination_mem C i
    rw [eq] at mem
    exact (paid_price C 𝔼 hc ht (T:=T) i.1).trans (child_info hc _ mem).2.symm
  constructor
  · intro h I hi
    obtain ⟨⟨R,eq,p,q,e,ne⟩,i,j,ij,fi,fj⟩ := h I hi
    have rp := Bands.Region.P_injective eq
    subst R
    exact ⟨p,q,edgeGraph_adj.mpr ⟨e,ne⟩,i,fi.1,j,fj.1,ij,fi.2.2,fj.2.2,
      fi.2.1,fj.2.1,price i fi.2.1,price j fj.2.1⟩
  intro h I hi
  obtain ⟨p,q,adj,i,fi,j,fj,ij,si,sj,di,dj,_⟩ := h I hi
  exact ⟨⟨P,rfl,p,q,(edgeGraph_adj.mp adj).1,adj.ne⟩,i,j,ij,⟨fi,di,si⟩,fj,dj,sj⟩

end Reservations.Laminar.WallAudit
#print axioms Reservations.Laminar.WallAudit.second_iff
