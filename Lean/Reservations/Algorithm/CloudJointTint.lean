import CloudJointColors

/-! # Recovering a separating cut from earlier hyperedges

Each earlier group is the list of early-component names encountered on
its traced paths. After deleting a proposed articulation name, a pass
adds every group that meets the current list. The state is a sublist of
a fixed reference list on every pass. -/
namespace Reservations.Paper.Cable.Coloring
open Finset
set_option maxHeartbeats 840000

abbrev Nets := List (List Key)

def near (a : Key) (l h : List Key) :=
  h.contains a && !(h.filter fun t => l.contains t).isEmpty

def touched (g : Nets) (l : List Key) (a : Key) :=
  l.contains a || !(g.filter (near a l)).isEmpty

def symbols (p : Key) (g : Nets) := p :: g.flatten

def delta (p : Key) (g : Nets) (l : List Key) :=
  (symbols p g).filter (touched g l)

def layer (p : Key) (g : Nets) (k : ℕ) :=
  (delta p g)^[k] [p]

def connected (p : Key) (g : Nets) := layer p g (symbols p g).length

variable {p a b : Key} {g : Nets} {l h : List Key} {k : ℕ}

theorem near_iff : near a l h = true ↔ a ∈ h ∧ ∃ b ∈ h, b ∈ l := by
  simp [near,List.filter_eq_nil_iff]

theorem touched_iff :
    touched g l a = true ↔ a ∈ l ∨ ∃ h ∈ g, a ∈ h ∧ ∃ b ∈ h, b ∈ l := by
  simp [touched,List.filter_eq_nil_iff,← Bool.not_eq_true,near_iff]

theorem layer_sub : layer p g k ⊆ symbols p g := by
  intro a ha
  cases k with
  | zero =>
    have eq := List.mem_singleton.mp ha
    exact List.mem_cons.mpr (.inl eq)
  | succ k =>
    rw [layer,Function.iterate_succ_apply',delta,List.mem_filter] at ha
    exact ha.1

theorem layer_iff : a ∈ layer p g (k+1) ↔
    a ∈ layer p g k ∨ ∃ h ∈ g, a ∈ h ∧ ∃ b ∈ h, b ∈ layer p g k := by
  rw [layer,Function.iterate_succ_apply',delta,List.mem_filter,touched_iff]
  apply and_iff_right_of_imp
  rintro (ha|⟨h,hg,ha,_⟩)
  · exact layer_sub ha
  exact List.mem_cons.mpr (.inr (List.mem_flatten.mpr ⟨h,hg,ha⟩))

theorem stable (p : Key) (g : Nets) (k : ℕ) :
    (∀ a ∈ layer p g (k+1), a ∈ layer p g k) ∨ k+2 ≤ (layer p g (k+1)).toFinset.card := by
  have more (k : ℕ) (bad : ¬∀ a ∈ layer p g (k+1), a ∈ layer p g k) :
      (layer p g k).toFinset.card < (layer p g (k+1)).toFinset.card := by
    apply card_lt_card
    constructor
    · intro a ha
      exact List.mem_toFinset.mpr (layer_iff.mpr (.inl (List.mem_toFinset.mp ha)))
    exact fun h => bad fun _ ha => List.mem_toFinset.mp (h (List.mem_toFinset.mpr ha))
  induction k with
  | zero =>
    by_cases h : ∀ a ∈ layer p g 1, a ∈ layer p g 0
    · exact .inl h
    have le := more 0 h
    rw [show layer p g 0 = [p] by rfl,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq,card_singleton] at le
    exact .inr le
  | succ k ih =>
    rcases ih with h|h
    · left
      intro a ha
      rcases layer_iff.mp ha with m|⟨u,hu,m,b,hb,hb'⟩
      · exact m
      exact layer_iff.mpr (.inr ⟨u,hu,m,b,hb,h b hb'⟩)
    by_cases done : ∀ a ∈ layer p g (k+1+1), a ∈ layer p g (k+1)
    · exact .inl done
    exact .inr (Nat.succ_le_of_lt (h.trans_lt (more _ done)))

theorem transfer (hg : h ∈ g) (ha : a ∈ h) (hb : b ∈ h) (on : a ∈ connected p g) :
    b ∈ connected p g := by
  let k := (symbols p g).length
  rcases stable p g k with ok|large
  · exact ok b (layer_iff.mpr (.inr ⟨h,hg,hb,a,ha,on⟩))
  have sub : (layer p g (k+1)).toFinset ⊆ (symbols p g).toFinset :=
    fun _ hx => List.mem_toFinset.mpr (layer_sub (List.mem_toFinset.mp hx))
  have le : (layer p g (k+1)).toFinset.card ≤ k :=
    (card_le_card sub).trans (List.toFinset_card_le _)
  omega

theorem origin (p : Key) (g : Nets) : p ∈ connected p g := by
  suffices s : ∀ k, p ∈ layer p g k from s _
  intro k
  induction k with
  | zero => exact List.mem_singleton.mpr rfl
  | succ k ih => exact layer_iff.mpr (.inl ih)

theorem preserve {f : Key → Prop} (hp : f p)
    (mono : ∀ h ∈ g, ∀ a ∈ h, ∀ b ∈ h, f a → f b) (ha : a ∈ connected p g) : f a := by
  suffices s : ∀ k, ∀ a ∈ layer p g k, f a from s _ _ ha
  intro k
  induction k with
  | zero =>
    intro b hb
    rwa [List.mem_singleton.mp hb]
  | succ k ih =>
    intro b hb
    rcases layer_iff.mp hb with m|⟨u,hu,m,c,hc,hc'⟩
    · exact ih b m
    exact mono u hu c hc b m (ih c hc')

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.transfer
#print axioms Reservations.Paper.Cable.Coloring.preserve
