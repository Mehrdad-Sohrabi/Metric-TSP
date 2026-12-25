import Reservations.PaperDescending

/-!
# Choosing a descending deletion order in §13

At a single mark choose the opposite of an available partner row
when such a row occurs. This decision uses only already chosen
higher deletions. A simultaneous row realization at the row's own
top then suffices for each subsequent use.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Asked (d : J → Bool) (j : J) (b : Bool) : Prop :=
  ∃ m a u v, D.ht a < D.ht m ∧ D.mark j = D.value m u + D.value a v ∧ ¬D.Double j ∧
    D.PresentAt d (D.ht j) (D.value j (!b) + D.value m (!u))

def Follows (d : J → Bool) : Prop := ∀ j, (∃ b, D.Asked d j b) → D.Asked d j (d j)

theorem asked_congr {d d' : J → Bool} {j : J}
    (e : ∀ t, D.ht j < D.ht t → d t = d' t) (b : Bool) :
    D.Asked d j b ↔ D.Asked d' j b := by
  unfold Asked PresentAt
  rw [D.project_same e]

theorem follows_exists : ∃ d, D.Follows d := by
  suffices ∀ k : ℕ, ∃ d, ∀ j, D.n ≤ D.ht j + k →
      (∃ b, D.Asked d j b) → D.Asked d j (d j) by
    obtain ⟨d,h⟩ := this D.n
    exact ⟨d,fun j => h j (by omega)⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => false,?_⟩
    intro j h
    have := D.bound j
    omega
  | succ k ih =>
    obtain ⟨d,good⟩ := ih
    let d' : J → Bool := fun j =>
      if D.n ≤ D.ht j + k then d j
      else if h : ∃ b, D.Asked d j b then h.choose else false
    refine ⟨d',?_⟩
    intro j hj asked
    have e (b) : D.Asked d' j b ↔ D.Asked d j b :=
      D.asked_congr (fun t ht => by simp only [d',ite_eq_left (show D.n ≤ D.ht t + k by omega)]) b
    obtain ⟨b,hb⟩ := asked
    have any : ∃ b, D.Asked d j b := ⟨b,(e b).mp hb⟩
    apply (e _).mpr
    by_cases high : D.n ≤ D.ht j + k
    · simp only [d',ite_eq_left high]
      exact good j high any
    simp only [d',ite_eq_right high,dite_eq_left any]
    exact any.choose_spec

def BaseRows (d : J → Bool) : Set A := {x |
  (∃ j, x = D.mark j) ∨ ∃ i, D.Top (D.ht i) x ∧ D.PresentAt d (D.ht i) x}

theorem base_at {d : J → Bool} {j : J} {x : A} (top : D.Top (D.ht j) x)
    (h : x ∈ D.BaseRows d) : D.PresentAt d (D.ht j) x := by
  rcases h with ⟨k,rfl⟩|⟨k,hk,he⟩
  · exact D.mark_present d (D.lower_top top (D.mark_lower k)) top.1
  rw [D.unique_top top hk]
  exact he

theorem empty_present (d : J → Bool) {j m : J} (top : D.Top (D.ht m) (D.mark j))
    (rep : D.Represented (D.mark j + D.value m (d m))) :
    D.mark j + D.value m (d m) ∈ D.BaseRows d := by
  obtain ⟨i,k,u,v,lt,he⟩ := rep
  have lowtop := D.repr_top u v lt he
  have im : D.ht i < D.ht m := D.lower_top lowtop (D.translate m top (d m))
  have mj := D.lower_top top (D.mark_lower j)
  refine Or.inr ⟨i,lowtop,?_⟩
  have current := D.present_lower d im.le (D.mark_present d mj top.1)
  have fixed := D.project_fix d lowtop.1
  rw [map_add,D.project_kill d im,add_zero] at fixed
  exact fixed ▸ current

theorem lone_present (hh : D.Distinct) {d : J → Bool} (good : D.Follows d)
    {j m a : J} {u v b : Bool} (am : D.ht a < D.ht m)
    (rep : D.mark j = D.value m u + D.value a v) (one : ¬D.Double j)
    (adj : D.value j (!b) + D.value m (!u) ∈ D.BaseRows d)
    (has : D.Represented (D.mark m + D.value a v)) :
    D.mark m + D.value a v ∈ D.BaseRows d := by
  have mj := D.lower_top (D.repr_top u v am rep) (D.mark_lower j)
  have ask : D.Asked d j b :=
    ⟨m,a,u,v,am,rep,one,D.base_at (D.repr_top (!b) (!u) mj rfl) adj⟩
  obtain ⟨m',a',u',v',am',rep',_,chosen⟩ := good j ⟨_,ask⟩
  obtain ⟨hm,hu,_,_⟩ := D.one_unique hh one am' am rep' rep
  rw [hm,hu] at chosen
  obtain ⟨i,k,c,e,ki,h⟩ := has
  have top := D.repr_top c e ki h
  have low : D.Below (D.ht m) (D.mark m + D.value a v) :=
    D.below_add (D.mark_lower m) (fun l hl => (D.top a v).1 _ (by omega))
  have ij := (D.lower_top top low).trans mj
  have current := D.present_lower d ij.le chosen
  have eq : D.mark j + D.value m (!u) = D.mark m + D.value a v := by
    rw [rep,add_right_comm,D.partner]
  rw [map_add,D.project_mark d ij,←map_add,eq,D.project_fix d top.1] at current
  exact Or.inr ⟨i,top,current⟩

theorem switch_effect {d d' : J → Bool} {i : J} (same : ∀ t, t ≠ i → d t = d' t)
    {l : ℕ} (lt : l < D.ht i) (low : D.Below (l+1) (D.mark i))
    {a : A} (alow : D.Below (l+1) a) (present : D.PresentAt d l a) :
    D.PresentAt d' l a ∨ D.PresentAt d' l (a + D.mark i) := by
  let W := Submodule.span F ({D.mark i} : Set A)
  let f := W.mkQ.comp (D.project d' l)
  have kill (t) (ht : l < D.ht t) : f (D.value t (d t)) = 0 := by
    unfold f
    rw [LinearMap.comp_apply]
    by_cases e : d t = d' t
    · rw [e,D.project_kill d' ht,map_zero]
    have ti : t = i := by_contra fun he => e (same t he)
    subst t
    rw [bool_neP e,D.project_mark d' lt,D.project_fix d' low]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span rfl)
  obtain ⟨z,hz⟩ := present
  have eq := D.project_factor d l f kill (D.raw z)
  unfold f at eq
  rw [hz,LinearMap.comp_apply,LinearMap.comp_apply,D.project_fix d' alow] at eq
  have sum : D.project d' l (D.raw z) + a ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (D.project d' l (D.raw z) + a) = 0
    rw [map_add,eq,double_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp sum
  rcases binary c with e|e
  · rw [e,zero_smul] at hc
    exact Or.inl ⟨z,add_right_cancel (hc.symm.trans (double_zero a).symm)⟩
  rw [e,one_smul] at hc
  exact Or.inr ⟨z,by rw [hc,add_comm a,add_assoc,double_zero,add_zero]⟩

end Reservations.Selection.System
