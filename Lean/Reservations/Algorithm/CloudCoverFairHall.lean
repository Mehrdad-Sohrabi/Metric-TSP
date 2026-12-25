import Reservations.TransferBilateral
import Mathlib.Combinatorics.Hall.Finite

/-! Integer two-endpoint allocation. The proof replaces one demand
of size d by d distinct tickets. All intermediate capacities and
the final assignment counts are integral. -/
noncomputable section
namespace Reservations.Paper.Fair.Grid
open Finset Selection Selection.System Transfer.Routing
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8400

variable {V E : Type} [Fintype E] [Fintype V]

abbrev Tokens {α : Type} (w : α → ℕ) := Σ i, Fin (w i)

def block {α : Type} (w : α → ℕ) (U : Finset α) : Finset (Tokens w) :=
  U.sigma (fun _ => univ)

theorem block_card {α : Type} (w : α → ℕ) (U : Finset α) :
    (block w U).card = ∑ i ∈ U, w i := by simp [block,card_sigma]

theorem in_block {α : Type} (w : α → ℕ) (U : Finset α) (z : Tokens w) :
    z ∈ block w U ↔ z.1 ∈ U := by simp [block]

def Enough (a b : E → V) (w : E → ℕ) (c : V → ℕ) :=
  ∀ S : Finset V, (∑ e, if a e ∈ S ∧ b e ∈ S then w e else 0) ≤ ∑ v ∈ S, c v

variable {a b : E → V} {w : E → ℕ} {c : V → ℕ}

theorem Enough.assign (h : Enough a b w c) :
    ∃ f : Tokens w → Tokens c, Function.Injective f ∧
      ∀ z, (f z).1 = a z.1 ∨ (f z).1 = b z.1 := by
  let t : Tokens w → Finset (Tokens c) := fun z => block c {a z.1,b z.1}
  have hall (U : Finset (Tokens w)) : U.card ≤ (U.biUnion t).card := by
    let S := U.biUnion (fun z => ({a z.1,b z.1} : Finset V))
    let K := univ.filter fun e => a e ∈ S ∧ b e ∈ S
    have sub : U ⊆ block w K := by
      intro z hz
      rw [in_block]
      exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨z,hz,by simp⟩,
        mem_biUnion.mpr ⟨z,hz,by simp⟩⟩
    have sub' : block c S ⊆ U.biUnion t := by
      intro z hz
      obtain ⟨y,hy,he⟩ := mem_biUnion.mp ((in_block c S z).mp hz)
      exact mem_biUnion.mpr ⟨y,hy,(in_block _ _ _).mpr he⟩
    refine (card_le_card sub).trans (le_trans ?_ (card_le_card sub'))
    rw [block_card,block_card]
    unfold K
    rw [sum_filter]
    exact h S
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,inj,fun z => by simpa only [t,in_block,mem_insert,mem_singleton] using mem z⟩

theorem Enough.split (h : Enough a b w c) :
    ∃ m : E → ℕ, (∀ e, m e ≤ w e) ∧
      ∀ v, (∑ e, ((if a e = v then m e else 0) +
        (if b e = v then w e - m e else 0))) ≤ c v := by
  obtain ⟨f,inj,moves⟩ := h.assign
  let m (e : E) := (univ.filter fun i : Fin (w e) => (f ⟨e,i⟩).1 = a e).card
  refine ⟨m,fun e => (card_filter_le _ _).trans (by simp),?_⟩
  intro v
  let P (z : Tokens w) := (f z).1 = v
  have sub : (univ.filter P).image f ⊆ block c {v} := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (in_block _ _ _).mpr (mem_singleton.mpr (mem_filter.mp hy).2)
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj,block_card,sum_singleton,card_filter,Fintype.sum_sigma] at bound
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro e _
  let L (i : Fin (w e)) := (f ⟨e,i⟩).1 = a e
  have dif : w e - m e = (univ.filter fun i => ¬L i).card := by
    have eq := card_filter_add_card_filter_not (s:=univ) L
    rw [card_univ,Fintype.card_fin] at eq
    change w e - (univ.filter L).card = _
    omega
  rw [dif,show m e = (univ.filter L).card from rfl,card_filter,card_filter]
  have aux (Q : Prop) [Decidable Q] (g : Fin (w e) → ℕ) :
      (if Q then ∑ i, g i else 0) = ∑ i, if Q then g i else 0 := by
    by_cases hq : Q <;> simp [hq]
  rw [aux,aux (b e = v),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : L i
  · have left : (f ⟨e,i⟩).1 = a e := ha
    simp [P,ha,left,L]
  have right : (f ⟨e,i⟩).1 = b e := (moves ⟨e,i⟩).resolve_left ha
  have ne : b e ≠ a e := fun eq => ha (right.trans eq)
  simp [ha,P,right,ne]

end Reservations.Paper.Fair.Grid
#print axioms Reservations.Paper.Fair.Grid.Enough.split
