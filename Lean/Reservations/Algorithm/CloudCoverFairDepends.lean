import CloudCoverFairRead
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Local donor expressions are certified by bounding the sets of
ordinary evaluations and designation bits that determine them.
Repeated use of a form costs one entry in each witness set. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 8300

variable {I J A α β γ : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Depends (k : ℕ) (f : Mask A → (J → Bool) → α) : Prop :=
  ∃ P : Finset I, ∃ Q : Finset J, P.card + Q.card ≤ k ∧
    ∀ (x : Mask A) (s : J → Bool) (y : Mask A) (t : J → Bool), (∀ i ∈ P, x (D.raw i) = y (D.raw i)) →
      (∀ j ∈ Q, s j = t j) → f x s = f y t

variable {D} {k l : ℕ}
    {f : Mask A → (J → Bool) → α} {g : Mask A → (J → Bool) → β}

theorem Depends.const (D : System I J A) (a : α) : Depends D 0 (fun _ _ => a) :=
  ⟨∅,∅,by simp,fun _ _ _ _ _ _ => rfl⟩

theorem Depends.row (D : System I J A) (i : I) :
    Depends D 1 (fun x _ => x (D.raw i)) :=
  ⟨{i},∅,by simp,fun _ _ _ _ h _ => h i (mem_singleton_self _)⟩

theorem Depends.coin (D : System I J A) (j : J) :
    Depends D 1 (fun _ s => s j) :=
  ⟨∅,{j},by simp,fun _ _ _ _ _ h => h j (mem_singleton_self _)⟩

theorem Depends.mono (h : Depends D k f) (le : k ≤ l) : Depends D l f := by
  obtain ⟨P,Q,sz,val⟩ := h
  exact ⟨P,Q,sz.trans le,val⟩

theorem Depends.map (h : Depends D k f) (b : α → β) :
    Depends D k (fun x s => b (f x s)) := by
  obtain ⟨P,Q,sz,val⟩ := h
  exact ⟨P,Q,sz,fun x s y t hp hq => congrArg b (val x s y t hp hq)⟩

theorem Depends.pair (h : Depends D k f) (h' : Depends D l g) (b : α → β → γ) :
    Depends D (k+l) (fun x s => b (f x s) (g x s)) := by
  obtain ⟨P,Q,sz,val⟩ := h
  obtain ⟨P',Q',sz',val'⟩ := h'
  refine ⟨P ∪ P',Q ∪ Q',?_,?_⟩
  · have h₁ := card_union_le P P'
    have h₂ := card_union_le Q Q'
    omega
  intro x s y t hp hq
  exact congrArg₂ b (val x s y t (fun _ h => hp _ (mem_union.mpr (.inl h)))
    (fun _ h => hq _ (mem_union.mpr (.inl h))))
    (val' x s y t (fun _ h => hp _ (mem_union.mpr (.inr h)))
      (fun _ h => hq _ (mem_union.mpr (.inr h))))

theorem Depends.mark (D : System I J A) (j : J) :
    Depends D 2 (fun x _ => x (D.mark j)) := by
  simp only [System.mark,marked,map_add]
  exact (Depends.row D (D.p j)).pair (Depends.row D (D.v j)) (· + ·)

variable {m : ℕ} {L : Rows} (e : J ≃ Fin m)
def ListsQueries (D : System I J A) (e : J ≃ Fin m) (L : Rows) : Prop :=
  (∀ i, query D i ∈ L) ∧ (∀ j, [D.n+(e j).val] ∈ L)

theorem answer_eq {n : ℕ} {U : Rows} {x y : Bits} (h : answer n U x = answer n U y)
    (a : Bits) (ha : a ∈ U) : eval n x a = eval n y a := by
  exact (List.map_inj_left.mp h) a ha

theorem Depends.read {f : Draw J A} (h : Depends D k f) (q : ListsQueries D e L) :
    Local (D.n+m) L k (decode D e f) := by
  obtain ⟨P,Q,sz,val⟩ := h
  let U := (P.toList.map (query D)) ++ (Q.toList.map fun j => [D.n+(e j).val])
  refine ⟨U,?_,by simpa [U] using sz,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact q.1 i
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact q.2 j
  intro x y he
  apply val
  · intro i hi
    have eq := answer_eq he (query D i)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)))
    rw [eval_query D (m:=m),eval_query D (m:=m),eq]
  intro j hj
  rw [eval_coin,eval_coin]
  exact answer_eq he _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩)))

theorem Depends.mean [Fintype J] {f : Draw J A} (h : Depends D k f)
    (q : ListsQueries D e L) :
    D.mean f = average (sample (D.n+m) L k) (decode D e f) :=
  local_mean D e f (h.read e q)

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.Depends.mean
