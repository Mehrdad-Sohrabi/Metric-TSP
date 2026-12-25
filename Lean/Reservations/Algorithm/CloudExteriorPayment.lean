import CloudExteriorSettle
import CloudExteriorChooseTwo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The seven main scripts and optional two extra scripts yield
a tour paid by the appropriate arithmetic mean. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1690000
set_option maxRecDepth 9400

def firstScripts (n : ℕ) (cs : List ℚ) (book : List Pair) (A : List Bundle) :=
  (Finset.univ : Finset Position).toList.map fun p => script n cs book p A

def scripts (n : ℕ) (cs : List ℚ) (book : List Pair) (A : List Bundle) (nine : Bool) :=
  let t := twins n cs book A
  (firstScripts n cs book A) ++ if nine then [t.1,t.2] else []

variable {n : ℕ} {D S : Finset (Shore (n+1))} {C : Shore (n+1) → Finset (Shore (n+1))}
    {T : Sample n} {i j : RootLabel n} {cs xs : List ℚ} {book : List Pair}
    {A : List Bundle} {d : Reservations.Prices (n+1)} {pay : Demand → List ℕ}
local notation "G" => sampled T i j
local notation "W" => firstAttachment T i
local notation "c" => edgeVec (n+1) cs
local notation "x" => edgeVec (n+1) xs
namespace Snapshot
variable (h : Snapshot T i j S C cs book A)
    (data : Ordered (sampled T i j) book)
    (site : Sites (sampled T i j) (firstAttachment T i) D C)
    (sub : S ⊆ D)
    (hd : Pays d (edgeVec (n+1) xs) pay)
    (costs : edgeVec (n+1) cs = realCost d)
    (conn : (RecursiveTSP.Pricing.support (sampled T i j)).Connected)
    (loop : ∀ e ∈ sampled T i j, ¬e.IsDiag)

include data site sub hd costs conn loop

theorem firstBound :
    ∃ A' ∈ firstScripts n cs book A, ∃ ht : MetricTSP.IsTour (n+1) (pay (charge n book A')),
      cycleCost d ht ≤ cost c G + lpCost c x / 2 - h.run.earnings c x / 7 := by
  let f (p : Position) := ∑ P ∈ S, (h.run.m P p).gain c x P (h.run.u P)
  obtain ⟨p,_,hmax⟩ := exists_max_image univ f ⟨.a,mem_univ _⟩
  have hi := sum_le_sum hmax
  rw [sum_const,nsmul_eq_mul,card_univ,pos_card] at hi
  have eq : h.run.earnings c x = ∑ p, f p := sum_comm
  have lo : h.run.earnings c x / 7 ≤ f p := by
    rw [eq]; norm_num at hi; linarith only [hi]
  have hier := site.hier sub h.run.chosen
  have shield : Shielded S id (fun P => h.run.m P p) := by
    intro Q hq P hp lt
    have ht := site.tree Q (sub hq) _ (h.run.chosen Q hq)
    have hne : Q.Nonempty := card_pos.mp (by
      have := (inducesTreeOn_iff_card ht.1 Q).mp ht
      omega)
    exact h.run.guard P hp p Q lt.1 (hier.side hp hq lt hne) ht
  obtain ⟨ht,price⟩ := settle hd costs data conn loop (h.emitted p)
    (fun Q hq => h.plays Q hq p) h.off hier
    (fun Q hq => (h.run.history Q hq).valid p) shield (fun Q hq => h.run.odd Q hq p)
  exact ⟨_,List.mem_map.mpr ⟨p,by simp,rfl⟩,ht,price.trans (sub_le_sub_left lo _)⟩

theorem secondBound {K : Finset (Shore (n+1))} {rows : List ActionRow}
    (group : h.TwinClass K rows) :
    ∃ ht : MetricTSP.IsTour (n+1) (pay (charge n book rows)), cycleCost d ht ≤
      cost c G + lpCost c x / 2 - ∑ P ∈ K, c (h.label P) * Panel.weight x P (h.run.u P) := by
  have small : K ⊆ S := group.1.trans (filter_subset _ _)
  have hier := hierarchy_restrict (site.hier sub h.run.chosen) small
  let m := fun P => unitMove (h.label P)
  have valid (P) (hp : P ∈ K) : (m P).Sound G P (h.run.u P) :=
    (h.unitOk P (small hp) (mem_filter.mp (group.1 hp)).2).2
  have odd (P) (hp : P ∈ K) (_ : (m P).hold) :
      Odd (Exchange.count (result G K m) (outer P (h.run.u P))) := by
    let E := outer P (h.run.u P)
    have ho := result_count (m:=m) hier valid E
    have z (Q) (hq : Q ∈ K) : Exchange.count (m Q).del E = 0 := by
      refine count_zero fun f hf hf' => ?_
      exact group.2.2 P hp Q hq
        ⟨f,Multiset.mem_of_le (valid Q hq).sub hf,(valid Q hq).rem _ hf,hf'⟩
    have eq : Exchange.count G E = 1 := site.sole _ (sub (small hp)) _ (h.run.chosen _ (small hp))
    rw [sum_eq_zero z,eq,sum_eq_zero (fun Q _ => show Exchange.count (m Q).add E = 0 from rfl),
      add_zero,add_zero] at ho
    rw [show Exchange.count (result G K m) (outer P (h.run.u P)) = 1 from ho]
    exact odd_one
  have wire (P) (hp : P ∈ K) :
      RendersMove ((twinRow n cs ∘ h.rows) P) P (h.run.u P) (m P) := by
    have e := (h.unitOk P (small hp) (mem_filter.mp (group.1 hp)).2).1
    have a := h.plays P (small hp) .a
    exact ⟨a.parent,a.child,fun _ => e,rfl,⟨[h.label P],rfl,by simp [e,twinRow,
      Function.comp_apply,Snapshot.rows,removeAt]⟩,⟨[],rfl,rfl⟩⟩
  obtain ⟨ht,price⟩ := settle hd costs data conn loop group.2.1 wire
    (fun P hp => h.off P (small hp)) hier valid (by simp [Shielded,m,unitMove]) odd
  exact ⟨ht,by simpa [m,unitMove,Move.gain,Move.held,Panel.weight] using price⟩

theorem allBound (nine : Bool) :
    ∃ A' ∈ scripts n cs book A nine, ∃ ht : MetricTSP.IsTour (n+1) (pay (charge n book A')),
      cycleCost d ht ≤ cost c G + lpCost c x / 2 - h.paid xs nine / (if nine then 9 else 7) := by
  obtain ⟨L,hL,t₇,first⟩ := h.firstBound data site sub hd costs conn loop
  cases nine
  · exact ⟨_,List.mem_append.mpr (.inl hL),t₇,by simpa [paid] using first⟩
  obtain ⟨X,Y,union,dis,a,b⟩ := h.twinClasses data site sub
  obtain ⟨t₁,left⟩ := h.secondBound data site sub hd costs conn loop a
  obtain ⟨t₂,right⟩ := h.secondBound data site sub hd costs conn loop b
  have sum := sum_union dis (f:=fun P => c (h.label P) * Panel.weight x P (h.run.u P))
  rw [union] at sum
  let target := cost c G + lpCost c x / 2 - h.paid xs true / 9
  by_cases ok : cycleCost d t₇ ≤ target
  · exact ⟨_,List.mem_append.mpr (.inl hL),t₇,ok⟩
  by_cases ok' : cycleCost d t₁ ≤ target
  · exact ⟨_,List.mem_append.mpr (.inr (List.mem_cons_self ..)),t₁,ok'⟩
  refine ⟨_,List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons_self ..)))),t₂,?_⟩
  change cycleCost d t₂ ≤ target
  simp only [target,paid,pairGain,ite_true] at ok ok' ⊢
  linarith only [sum,first,left,right,ok,ok']

end Snapshot
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Snapshot.allBound
