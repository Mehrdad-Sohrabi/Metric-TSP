import CloudCoverNumber
import CloudCoverFair
import CloudCoverSignedData
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A directed reachability computation on vertex names. It is
used both to recover fundamental cuts and to determine a chord
order from the displayed transversal. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset Relation Fair
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

abbrev Digraph := Bits × Edges

def near (E : Edges) (L : Bits) (x : ℕ) :=
  L.contains x || L.any (fun y => E.contains (y,x))

def advance (q : Digraph) (L : Bits) := q.1.filter (near q.2 L)

def flood (q : Digraph) (x : ℕ) := (advance q)^[q.1.length] [x]

noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {q : Digraph} {R : V → V → Prop} {name : V → ℕ}

structure Describes (q : Digraph) (name : V → ℕ) (R : V → V → Prop) : Prop where
  vertices : Lists q.1 name
  inj : Function.Injective name
  links : ∀ i j, (name i,name j) ∈ q.2 ↔ R i j

namespace Describes
variable (h : Describes q name R)
include h

theorem present (z : ℕ) : z ∈ q.1 ↔ ∃ i, name i = z := by
  simp only [h.vertices.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]

theorem length : q.1.length = Fintype.card V := by
  rw [h.vertices.length_eq,List.length_map,length_toList,card_univ]

theorem valid (a : V) (k : ℕ) :
    ∀ z ∈ (advance q)^[k] [name a], ∃ i, name i = z := by
  cases k with
  | zero =>
    intro z hz
    obtain rfl : z = name a := List.mem_singleton.mp hz
    exact ⟨a,rfl⟩
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact fun z hz => (h.present z).mp (List.mem_filter.mp hz).1

theorem step (a b : V) (k : ℕ) :
    name b ∈ (advance q)^[k+1] [name a] ↔
    name b ∈ (advance q)^[k] [name a] ∨
      ∃ i, name i ∈ (advance q)^[k] [name a] ∧ R i b := by
  have hb := (h.present _).mpr ⟨b,rfl⟩
  rw [Function.iterate_succ_apply',advance,List.mem_filter,and_iff_right hb]
  simp only [near,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true]
  apply or_congr_right
  constructor
  · rintro ⟨z,hz,link⟩
    obtain ⟨i,rfl⟩ := h.valid a k z hz
    exact ⟨i,hz,(h.links i b).mp link⟩
  rintro ⟨i,hi,l⟩
  exact ⟨_,hi,(h.links i b).mpr l⟩

theorem seen (a b : V) : name b ∈ flood q (name a) ↔ ReflTransGen R a b := by
  let S := fun j : ℕ => univ.filter (fun x => name x ∈ (advance q)^[j] [name a])
  have init : S 0 = {a} := by ext; simp [S,h.inj.eq_iff]
  have step (j : ℕ) (z : V) :
      z ∈ S (j+1) ↔ z ∈ S j ∨ ∃ x ∈ S j, R x z := by
    simpa only [S,mem_filter,mem_univ,true_and] using h.step a z j
  have mono : Monotone S := monotone_nat_of_le_succ fun j x hx =>
    (step j x).mpr (.inl hx)
  have sound (j) (z) (hz : z ∈ S j) : ReflTransGen R a z := by
    induction j generalizing z with
    | zero =>
      rw [init,mem_singleton] at hz
      subst z
      exact .refl
    | succ j ih =>
      rcases (step j z).mp hz with hz|⟨x,hx,he⟩
      · exact ih z hz
      exact (ih x hx).tail he
  have stable : ∃ j < q.1.length, S (j+1) ⊆ S j := by
    by_contra bad
    have grow (j : ℕ) (hj : j ≤ q.1.length) : j < (S j).card := by
      induction j with
      | zero => rw [init,card_singleton]; omega
      | succ j ih =>
        have hlt := card_lt_card (show S j ⊂ S (j+1) from
          ⟨mono (Nat.le_succ _),fun hs => bad ⟨j,hj,hs⟩⟩)
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hj)) hlt
    exact (not_lt_of_ge ((card_le_univ _).trans_eq h.length.symm)) (grow _ le_rfl)
  have eq : name b ∈ flood q (name a) ↔ b ∈ S q.1.length := by simp [flood,S]
  rw [eq]
  refine ⟨sound _ _,?_⟩
  intro r
  obtain ⟨j,hj,hst⟩ := stable
  apply mono hj.le
  clear eq
  induction r with
  | refl => exact mono (Nat.zero_le j) (by rw [init]; exact mem_singleton_self _)
  | tail _ e ih => exact hst ((step j _).mpr (.inr ⟨_,ih,e⟩))

theorem count (a : V) : (flood q (name a)).length =
    (univ.filter fun b => ReflTransGen R a b).card := by
  have nd : q.1.Nodup :=
    h.vertices.nodup_iff.mpr ((nodup_toList _).map h.inj)
  have nf : (flood q (name a)).Nodup := by
    unfold flood
    cases q.1.length with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact nd.filter _
  have eq : (flood q (name a)).toFinset =
      (univ.filter fun b => ReflTransGen R a b).image name := by
    ext z
    simp only [List.mem_toFinset,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · intro hz
      obtain ⟨b,rfl⟩ := h.valid a q.1.length z hz
      exact ⟨b,(h.seen a b).mp hz,rfl⟩
    rintro ⟨b,hb,rfl⟩
    exact (h.seen a b).mpr hb
  rw [← List.toFinset_card_of_nodup nf,eq,card_image_of_injective _ h.inj]

end Describes
end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Describes.count
