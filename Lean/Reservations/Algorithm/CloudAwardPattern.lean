import CloudAwardLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A distribution-independent witness configuration for each double

We use the case split of ManuscriptGains, retaining the event that
activates the third witness before averaging it. -/
noncomputable section
namespace Reservations.Selection.System.Descending
open Finset Parity Classical
set_option maxHeartbeats 2100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    (δ : D.Descending) (hh : D.Distinct) [Fintype J] {j : J}

def WitnessPattern (i : J) (ds : Bool) : Prop :=
  ∃ (k₁ k₂ : J) (c₁ c₂ : Bool), D.ht k₁ ≤ D.ht i ∧ D.ht k₂ ≤ D.ht i ∧
    (∀ ω, D.value k₁ c₁ ∈ (δ.tests hh ω).wit j ds ∧
      D.value k₂ c₂ ∈ (δ.tests hh ω).wit j ds) ∧
    (δ.Separate hh (D.value k₁ c₁) (D.value k₂ c₂) ∨
    (D.ht k₂ < D.ht k₁ ∧ ∃ (k₃ : J) (c₃ : Bool), D.ht k₃ ≤ D.ht i ∧
      δ.Separate hh (D.value k₃ c₃) (D.value k₁ c₁) ∧
      δ.Separate hh (D.value k₃ c₃) (D.value k₂ c₂) ∧
      ∀ ω, TrialWords.includeExtra ω j ds → D.value k₃ c₃ ∈ (δ.tests hh ω).wit j ds))

theorem chosen_pattern (ds : Bool) (h : D.Doubled j)
    (hw : ∀ ω, (δ.tests hh ω).wit j ds =
      h.witnesses (D.forcedW (δ.red j ds) j) ω ds) :
    δ.WitnessPattern hh (j:=j) h.i ds := by
  let S := D.forcedW (δ.red j ds) j
  have hd : D.Double j := ⟨_,_,_,_,_,_,h.lt,h.lt',h.left,h.right⟩
  have first := δ.pair hh hd h.lt h.left
  have other := δ.pair hh hd h.lt' h.right
  have two {a b : A} (he : S = {a,b}) (ω) :
      a ∈ (δ.tests hh ω).wit j ds ∧ b ∈ (δ.tests hh ω).wit j ds := by
    rw [hw]
    have hsub := h.includes_forced S ω ds
    exact ⟨hsub (by rw [he];exact mem_insert_self ..),
      hsub (by rw [he];exact mem_insert_of_mem (mem_singleton_self _))⟩
  by_cases l : S ⊆ h.firstPair
  · refine ⟨h.i,h.k,h.d,h.b,le_rfl,h.lt.le,?_,.inl first⟩
    intro ω
    rw [hw,Doubled.witnesses,ite_eq_left l]
    exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _)⟩
  by_cases r : S ⊆ h.otherPair
  · refine ⟨h.i,h.l,!h.d,h.c,le_rfl,h.lt'.le,?_,.inl other⟩
    intro ω
    rw [hw,Doubled.witnesses,ite_eq_right l,ite_eq_left r]
    exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _)⟩
  have opt {k : J} {c : Bool} (le : D.ht k ≤ D.ht h.i)
      (hs : h.supplement S = some (k,c)) :=
    (show ∀ ω, TrialWords.includeExtra ω j ds → D.value k c ∈ (δ.tests hh ω).wit j ds from by
      intro ω extra
      rw [hw,Doubled.witnesses,ite_eq_right l,ite_eq_right r]
      change h.supplement (D.forcedW (δ.red j ds) j) = _ at hs
      simp only [hs,extra,↓reduceIte,mem_insert_self])
  have both (d : D.Double h.i) :
      δ.Separate hh (D.value h.k h.b) (D.value h.l h.c) := by
    have lt := h.order
    rw [ite_eq_left d] at lt
    exact δ.pair hh d lt h.parent
  rcases h.cross hh _ (δ.red_two _ _) (δ.slots _ _) l r with hp|hp|hp|hp
  · exact ⟨h.i,h.i,h.d,!h.d,le_rfl,le_rfl,two hp,.inl (δ.partners hh h.i h.d)⟩
  · by_cases d : D.Double h.i
    · exact ⟨h.k,h.l,h.b,h.c,h.lt.le,h.lt'.le,two hp,.inl (both d)⟩
    have lt := h.order
    rw [ite_eq_right d] at lt
    have sep := δ.lower_veto hh h d h.d
    have pay := opt le_rfl (k := h.i) (c := h.d) (by unfold S; rw [hp]; exact h.extra_lower d)
    exact ⟨h.l,h.k,h.c,h.b,h.lt'.le,h.lt.le,fun ω => (two hp ω).symm,
      .inr ⟨lt,h.i,h.d,le_rfl,sep.2,sep.1,pay⟩⟩
  · refine ⟨h.i,h.l,h.d,h.c,le_rfl,h.lt'.le,two hp,?_⟩
    by_cases d : D.Double h.i
    · have pay := opt h.lt.le (c := h.b) (by unfold S; rw [hp]; exact h.extra_right d)
      exact .inr ⟨h.lt',h.k,h.b,h.lt.le,δ.swap hh first,both d,pay⟩
    exact .inl (δ.lower_veto hh h d h.d).2
  · refine ⟨h.i,h.k,!h.d,h.b,le_rfl,h.lt.le,two hp,?_⟩
    by_cases d : D.Double h.i
    · have pay := opt h.lt'.le (c := h.c) (by unfold S; rw [hp]; exact h.extra_left d)
      exact .inr ⟨h.lt,h.l,h.c,h.lt'.le,δ.swap hh other,δ.swap hh (both d),
        pay⟩
    exact .inl (δ.lower_veto hh h d (!h.d)).1

theorem witness_pattern (h : D.Doubled j) (ds : Bool) : δ.WitnessPattern hh (j:=j) h.i ds := by
  have hd : D.Double j := ⟨_,_,_,_,_,_,h.lt,h.lt',h.left,h.right⟩
  let p := (D.doubled hh hd).some
  have he : p.i = h.i :=
    D.inj (D.unique_top (D.repr_top _ _ p.lt p.left) (D.repr_top _ _ h.lt h.left))
  have hg := δ.chosen_pattern hh ds p (fun ω => by simp [tests,hd,p])
  rw [he] at hg
  exact hg

end Reservations.Selection.System.Descending
#print axioms Reservations.Selection.System.Descending.witness_pattern
