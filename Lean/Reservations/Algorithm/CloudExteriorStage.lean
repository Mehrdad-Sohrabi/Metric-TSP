import CloudExteriorReplay
import CloudExteriorDecision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Install one bundle, preserving the wire instructions of all
previously processed rows and the two extra position credits. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8700

variable {n : ℕ} {D S : Finset (Shore (n+1))} {C : Shore (n+1) → Finset (Shore (n+1))}
    {T : Sample n} {i j : RootLabel n} {cs xs : List ℚ} {book : List Pair}
    {B : List Bundle} {P U : Shore (n+1)} {nine : Bool}
local notation "G" => sampled T i j
local notation "W" => firstAttachment T i
local notation "c" => edgeVec (n+1) cs
local notation "x" => edgeVec (n+1) xs

theorem prepend {α β : Type} [DecidableEq α] {S : Finset α} {p : α}
    {h : α → β} {b : β} {L : List β} (past : Paint.Lists S h L) (new : p ∉ S) :
    Paint.Lists (insert p S) (fun Q => if Q = p then b else h Q) (b::L) := by
  obtain ⟨w,nd,rfl,rfl⟩ := past
  refine ⟨p::w,List.nodup_cons.mpr ⟨fun h => new (List.mem_toFinset.mpr h),nd⟩,by simp,?_⟩
  rw [List.map_cons,ite_eq_left rfl]
  exact congrArg (b :: ·) (List.map_congr_left fun y hy =>
    ite_eq_right (fun e : y = p => new (List.mem_toFinset.mpr (e ▸ hy))))

namespace Snapshot
variable (h : Snapshot T i j S C cs book B)

theorem put (site : Sites G W D C) (sub : S ⊆ D)
    (hp : P ∈ D) (newP : P ∉ S) (hu : U ∈ C P) (order : ∀ Q ∈ S, ¬Q ⊂ P)
    (off : j.val ∉ internalEdges P)
    (b : Bundle) (e : Label (n+1)) (m : Position → Move (n+1)) (F : Position → Edges (n+1))
    (z : ℝ) (J : Edges (n+1)) (data : Ordered J (freshEdges b.2.1)) (ht : Traffic G P U m F)
    (ho : ∀ p, (m p).hold → available G S h.run.m (outer P U) p)
    (hg : ∀ p, ∀ Q ⊆ P, (Q ⊆ U ∨ Disjoint Q U) → InducesTreeOn Q W →
      ∀ f ∈ (m p).add, f ∉ internalEdges Q)
    (hz : z ≤ (∑ p, (m p).gain c x P U) +
      if nine then (if singleAt book b then c e * Panel.weight x P U else 0) else 0)
    (hf : (∑ p, F p) = J)
    (write : ∀ p, RendersMove (emit n cs book p b) P U (m p))
    (base : singleAt book b = true →
      low n cs (oldAt book b) = code e ∧ (unitMove e).Sound G P U) :
    ∃ h' : Snapshot T i j (insert P S) C cs book (b::B),
      h'.run.extras = h.run.extras + J ∧ h.paid xs nine + z ≤ h'.paid xs nine := by
  obtain ⟨next,more,uP,mP,kept,earned⟩ :=
    h.run.explicit_extend site sub hp newP hu order («c»:=c) («x»:=x) ht ho hg le_rfl hf
  let label := fun Q => if Q = P then e else h.label Q
  let t := fun Q => if Q = P then b else h.f Q
  have extra : Ordered next.extras (freshList (b::B)) := by
    rw [more,add_comm h.run.extras J]
    exact data.append h.past
  have safe (Q) (hq : Q ∈ insert P S) : j.val ∉ internalEdges Q := by
    rcases mem_insert.mp hq with rfl|hq
    · exact off
    exact h.off Q hq
  have reads (Q) (hq : Q ∈ insert P S) (p) :
      RendersMove (emit n cs book p (t Q)) Q (next.u Q) (next.m Q p) := by
    rcases mem_insert.mp hq with rfl|hq
    · simp only [t,ite_true,uP,mP]
      exact write p
    have ne : Q ≠ P := fun e => newP (e ▸ hq)
    simp only [t,ne,ite_false,(kept Q hq).1,(kept Q hq).2]
    exact h.plays Q hq p
  have good (Q) (hq : Q ∈ insert P S) : singleAt book (t Q) = true →
      low n cs (oldAt book (t Q)) = code (label Q) ∧
      (unitMove (label Q)).Sound G Q (next.u Q) := by
    rcases mem_insert.mp hq with rfl|hq
    · simp only [t,label,ite_true,uP]
      exact base
    have ne : Q ≠ P := fun e => newP (e ▸ hq)
    simp only [t,label,ne,ite_false,(kept Q hq).1]
    exact h.unitOk Q hq
  let h' : Snapshot T i j (insert P S) C cs book (b::B) :=
    ⟨next,label,t,prepend h.listing newP,extra,safe,reads,good⟩
  refine ⟨h',more,?_⟩
  have pair : h'.pairGain xs =
      (if singleAt book b then c e * Panel.weight x P U else 0) + h.pairGain xs := by
    rw [pairGain,pairGain,singles,singles,sum_filter,sum_insert newP,sum_filter]
    change (if singleAt book (t P) then c (label P) * Panel.weight x P (next.u P) else 0) +
      (∑ Q ∈ S, if singleAt book (t Q) then c (label Q) * Panel.weight x Q (next.u Q) else 0) = _
    simp only [show t P = b by simp [t],show label P = e by simp [label],uP]
    refine congrArg₂ (· + ·) rfl ?_
    exact sum_congr rfl fun Q hq => by
      have ne : Q ≠ P := fun eq => newP (eq ▸ hq)
      simp only [t,label,ne,ite_false,(kept Q hq).1]
  rw [paid,paid,pair]
  change h.run.earnings c x + _ + z ≤ next.earnings c x + _
  cases nine <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hz ⊢ <;>
    linarith only [hz,earned]

end Snapshot
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Snapshot.put
