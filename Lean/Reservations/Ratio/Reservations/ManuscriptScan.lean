import Reservations.ManuscriptTable

/-!
# Increasing pass of §13
Given the output of the descending pass, build the selective scan and
prove its soundness and acceptance bounds for both designations.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A]

structure Descending (D : System I J A) extends D.DescentM where
  lone : ∀ (j m k : J) (u a : Bool), D.ht k < D.ht m →
    D.mark j = D.value m u + D.value k a → ¬D.Double j →
    ∀ b, D.value m (!u) ∈ red j b →
    D.Represented (D.mark m + D.value k a) → D.mark m + D.value k a ∈ H
  empty : ∀ j, ¬D.Represented (D.mark j) → ∀ m, D.Top (D.ht m) (D.mark j) →
    ∃ e, D.Represented (D.mark j + D.value m e) → D.mark j + D.value m e ∈ H

namespace Descending
variable {D : System I J A} (δ : D.Descending) (hh : D.Distinct)
theorem single_of_repr {j : J} (hn : ¬D.Double j) (hr : D.Represented (D.mark j)) :
    Nonempty (D.SinglePair j) := by
  obtain ⟨k,i,c,b,lt,e⟩ := hr
  exact ⟨⟨i,k,b,c,lt,D.lower_top (D.repr_top _ _ lt e) (D.mark_lower j),
    e.trans (add_comm _ _),hn⟩⟩

theorem slots (j : J) (b : Bool) (c : A) (hc : c ∈ δ.red j b) :
    ∃ i e, D.ht i < D.ht j ∧ c = D.value i e := (δ.red_opp j b c hc).1

variable [Fintype J]
def tests (ω : TrialWords J) : PaperTests J A where
  excl := D.commonTests
  opp := δ.red
  opp_two := δ.red_two
  wit j b := if hd : D.Double j then
      (D.doubled hh hd).some.witnesses (D.forcedW (δ.red j b) j) ω b
    else ∅

def pass (ω : TrialWords J) : D.DescentA (δ.tests hh ω) where
  toDescentM := δ.toDescentM
  hopp _ _ := Subset.rfl
  hadj := δ.lone
  hR _ m hm := D.mem_common.mpr (.inl ⟨m,hm,rfl⟩)

def scan : D.SelectiveScan (TrialWords J) where
  w := TrialWords.weight
  nonnegative ω := (TrialWords.weight_pos ω).le
  unit := TrialWords.weight_sum
  tests := δ.tests hh
  descent := δ.pass hh
  agreements _ _ _ hu _ _ := D.mem_common.mpr (.inr (.inl ⟨hu,_,_,by assumption,rfl⟩))
  sound ω := by
    apply D.soundRule_paper _ D.common_sound
    · intro j b w hw
      simp only [tests] at hw
      split at hw
      next hd => exact (D.doubled hh hd).some.witness_sound hh (δ.slots j b) hw
      exact (notMem_empty w hw).elim
    · intro j b c hc
      obtain ⟨i,e,_,he⟩ := δ.slots j b c hc
      exact ⟨D.slot i e,he⟩

theorem singles (j : J) (b : Bool) (hn : ¬D.Double j) (hr : D.Represented (D.mark j)) :
    ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (δ.tests hh ω) q b := by
  obtain ⟨q⟩ := single_of_repr hn hr
  exact ⟨q,fun _ => ⟨by simp [tests,hn],fun _ h => D.common_single hh q h,δ.slots j b⟩⟩

theorem doubles (j : J) (b : Bool) (hd : D.Double j) :
    ∃ h : D.Doubled j, D.DoubleTableP h TrialWords.weight (δ.tests hh) b := by
  let h := (D.doubled hh hd).some
  refine ⟨h,h.witness_table hh (δ.red j b) (δ.red_two _ _) (δ.slots j b) _ _
    (fun _ => rfl) ?_ ?_⟩
  · intro ω S hS
    rw [D.common_double hd (D.repr_top _ _ h.lt h.left) hS]
    exact mem_insert_self ..
  · intro ω
    simp [tests,hd,h]

theorem unrep (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) (ω : TrialWords J) :
    D.UnrepShapesP (δ.pass hh ω) j b := by
  have hn : ¬D.Double j := by
    rintro ⟨i,k,_,d,e,_,lt,_,he,_⟩
    exact hu ⟨i,k,d,e,lt,he⟩
  exact ⟨by simp [tests,hn],fun _ h => D.common_empty hu h,δ.slots j b,δ.empty j hu⟩

theorem acceptance (coord : D.Coordinates) : D.AcceptAllP TrialWords.weight (δ.tests hh) :=
  D.acceptAll_ofP hh coord _ _ (fun _ => (TrialWords.weight_pos _).le) TrialWords.weight_sum
    (δ.pass hh) (δ.singles hh) (δ.doubles hh) (δ.unrep hh)

def WitnessGains : Prop :=
  ∀ j (h : D.Doubled j) b, D.DoubleGainCfgPE h b TrialWords.weight (δ.tests hh)

theorem shapes (gain : δ.WitnessGains hh) : (δ.scan hh).Shapes where
  singles := δ.singles hh
  doubles := δ.doubles hh
  unrep := δ.unrep hh
  upper _ q _ := D.mem_common.mpr (.inr (.inr ⟨q,.inr rfl⟩))
  lower _ q _ := D.mem_common.mpr (.inr (.inr ⟨q,.inl rfl⟩))
  witness := gain

end Descending
end Reservations.Selection.System
