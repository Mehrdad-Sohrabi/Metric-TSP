import CloudExteriorReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Two colors for all accepted rows with a unique internal crossing.
Use the same synchronous coloring program as for proposal tours. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

theorem Paint.Lists.map {ι α β : Type} [DecidableEq ι] {S : Finset ι}
    {f : ι → α} {L : List α} (h : Paint.Lists S f L) (g : α → β) :
    Paint.Lists S (g ∘ f) (L.map g) := by
  obtain ⟨w,nd,rfl,rfl⟩ := h
  exact ⟨w,nd,rfl,List.map_map.symm⟩

abbrev TaggedRow := List Pair × Bundle
def interacts (u v : TaggedRow) : Bool :=
  u.1.any fun e => inward v.2.1.2.1 v.2.2.1.2.1 e && outward u.2.1.2.1 u.2.2.1.2.1 e

def twinBoard (n : ℕ) (book : List Pair) (A : List Bundle) :=
  Paint.paint interacts ((A.filter (singleAt book)).map (Prod.mk book)) ((n+1)+1)

def twinRow (n : ℕ) (cs : List ℚ) (b : TaggedRow) : ActionRow :=
  let e := low n cs (oldAt b.1 b.2)
  (b.2.1.2.1,b.2.2.1.2.1,e,true,[e],[])

def twins (n : ℕ) (cs : List ℚ) (book : List Pair) (A : List Bundle) :=
  let t := twinBoard n book A
  (t.1.map (twinRow n cs),t.2.1.map (twinRow n cs))

variable {n : ℕ} {D S : Finset (Shore (n+1))} {C : Shore (n+1) → Finset (Shore (n+1))}
    {T : Sample n} {i j : RootLabel n} {cs : List ℚ} {book : List Pair}
    {A : List Bundle}
local notation "G" => sampled T i j
local notation "W" => firstAttachment T i
local notation "M" => members (n+1)
namespace Snapshot
variable (h : Snapshot T i j S C cs book A)

def rows := fun P => (book,h.f P)
def bad := fun P Q => Touch G Q (h.run.u Q) (outer P (h.run.u P))

theorem interacts_iff (data : Ordered G book) {P Q : Shore (n+1)} (hp : P ∈ S) (hq : Q ∈ S) :
    interacts (h.rows P) (h.rows Q) = true ↔ h.bad P Q := by
  have a : M (h.f P).1.2.1 = P := (h.plays P hp .a).parent
  have b : M (h.f P).2.1.2.1 = h.run.u P := (h.plays P hp .a).child
  have d : M (h.f Q).1.2.1 = Q := (h.plays Q hq .a).parent
  have e : M (h.f Q).2.1.2.1 = h.run.u Q := (h.plays Q hq .a).child
  simp only [interacts,rows,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨t,ht,hin,hout⟩
    obtain ⟨v,hv,rfl⟩ := (data.member t).mp ht
    rw [inward_renders (n+1) _ _ v,d,e] at hin
    rw [outward_renders (n+1) _ _ v,a,b] at hout
    exact ⟨v,hv,hin,hout⟩
  rintro ⟨v,hv,hin,hout⟩
  exact ⟨code v,(data.member _).mpr ⟨v,hv,rfl⟩,
    by rw [inward_renders (n+1) _ _ v,d,e]; exact hin,
    by rw [outward_renders (n+1) _ _ v,a,b]; exact hout⟩

def TwinClass (K : Finset (Shore (n+1))) (rows : List ActionRow) :=
  K ⊆ h.singles ∧ Paint.Lists K (twinRow n cs ∘ h.rows) rows ∧
  ∀ P ∈ K, ∀ Q ∈ K, ¬ h.bad P Q

theorem twinClasses (data : Ordered G book) (site : Sites G W D C) (sub : S ⊆ D) :
    ∃ X Y, X ∪ Y = h.singles ∧ Disjoint X Y ∧
      h.TwinClass X (twins n cs book A).1 ∧ h.TwinClass Y (twins n cs book A).2 := by
  have small : h.singles ⊆ S := filter_subset _ _
  have hier := site.hier sub h.run.chosen
  have one (P) (hp : P ∈ h.singles) : Exchange.count G (outer P (h.run.u P)) = 1 :=
    site.sole P (sub (small hp)) _ (h.run.chosen P (small hp))
  have unique (P) (hp : P ∈ h.singles) (Q) (hq : Q ∈ h.singles) (V)
      (hv : V ∈ h.singles) (a : h.bad P Q) (b : h.bad P V) : Q = V :=
    Classical.byContradiction fun ne => unique_touch hier (small hq) (small hv) ne (one P hp) a b
  have higher (P) (hp : P ∈ h.singles) (Q) (hq : Q ∈ h.singles) (touch : h.bad P Q) :
      P.card < Q.card := by
    obtain ⟨f,_,hin,hout⟩ := touch
    apply card_lt_card
    exact Classical.byContradiction fun hn =>
      nonancestor hier (small hp) (small hq) hn (mem_inter.mp hin).2 hout
  have bound (P) (_ : P ∈ h.singles) : P.card ≤ n+1 := by
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have deg (P) (hp : P ∈ h.singles) : (h.singles.filter (h.bad P)).card ≤ 2 :=
    (card_le_one.mpr fun _ hq _ hv =>
      unique P hp _ (mem_filter.mp hq).1 _ (mem_filter.mp hv).1
        (mem_filter.mp hq).2 (mem_filter.mp hv).2).trans (by decide)
  let color := Paint.color h.singles h.bad ((n+1)+1)
  have distinct := Paint.distinct bound higher deg
  have binary (P) (hp : P ∈ h.singles) : color P = 0 ∨ color P = 1 := by
    change Paint.next h.singles h.bad (Paint.color h.singles h.bad (n+1)) P = 0 ∨
      Paint.next h.singles h.bad (Paint.color h.singles h.bad (n+1)) P = 1
    unfold Paint.next
    split
    · exact .inl rfl
    split
    · exact .inr rfl
    rename_i h₀ h₁
    unfold Paint.openAt at h₀ h₁
    push Not at h₀ h₁
    obtain ⟨Q,hq,tq,cq⟩ := h₀
    obtain ⟨V,hv,tv,cv⟩ := h₁
    rw [unique P hp Q hq V hv tq tv,cv] at cq
    contradiction
  have listing : Paint.Lists h.singles h.rows
      ((A.filter (singleAt book)).map (Prod.mk book)) :=
    (h.listing.filter (singleAt book) _ (fun _ _ => Iff.rfl)).map _
  have read : Paint.Describes h.singles h.rows (twinBoard n book A) color :=
    Paint.describes (fun _ hp _ hq => h.interacts_iff data (small hp) (small hq))
      listing ((n+1)+1)
  let group := fun a => h.singles.filter fun P => color P = a
  have independent (a : Fin 3) (P) (hp : P ∈ group a) (Q) (hq : Q ∈ group a) : ¬h.bad P Q :=
    fun touch => distinct _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1 touch
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  refine ⟨group 0,group 1,?_,?_,⟨filter_subset _ _,read.1.map _,independent 0⟩,
    filter_subset _ _,read.2.1.map _,independent 1⟩
  · ext P
    simp only [group,mem_union,mem_filter,←and_or_left]
    exact and_iff_left_of_imp (binary P)
  apply disjoint_left.mpr
  intro P hp hq
  exact (by decide : (0:Fin 3) ≠ 1) ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

end Snapshot
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Snapshot.twinClasses
