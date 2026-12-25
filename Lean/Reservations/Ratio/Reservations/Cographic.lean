import Reservations.CycleTree
import Reservations.Parity

/-!
# The cographic occurrence representation

The ground set contains one object for each tree edge and one for
each chord. Dependencies of the fundamental cycle rows are precisely
cuts, including the cases of loops and parallel occurrences.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 1200000

variable {V T J : Type}

def labels (t : T → V × V) (q : J → V × V) := Sum.elim t q

def raw (s : T → V → F) (q : J → V × V) : T ⊕ J → J → F :=
  Sum.elim (fun i j => diff (s i) (q j)) (fun k j => if j = k then 1 else 0)

abbrev Live (a : T → V × V) := {e // (a e).1 ≠ (a e).2}

def embed (a : T → V × V) : Live a ↪ T :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩

def graph (a : T → V × V) : MGraph V (Live a) where
  ends e := s((a e.val).1,(a e.val).2)
  loopless e := by simpa only [Sym2.mk_isDiag_iff] using e.property

def chi (K : Finset T) (e : T) : F := if e ∈ K then 1 else 0

theorem characteristic [Fintype V] (f : V → F) : ∃ S, chi S = f := by
  refine ⟨univ.filter fun v => f v = 1,?_⟩
  funext v
  rcases Parity.binary (f v) with h|h <;> simp [chi,h]

theorem cut_iff [Fintype T] [Fintype V] (a : T → V × V) (S : Finset V) (e : T) :
    e ∈ ((graph a).cut S).map (embed a) ↔ (a e).1 ∈ S ∧ (a e).2 ∉ S ∨
      (a e).2 ∈ S ∧ (a e).1 ∉ S := by
  rw [mem_map]
  constructor
  · rintro ⟨⟨k,hk⟩,h,rfl⟩
    change (a k).1 ∈ S ∧ (a k).2 ∉ S ∨ (a k).2 ∈ S ∧ (a k).1 ∉ S
    rw [MGraph.mem_cut] at h
    simp only [graph,Sym2.mem_iff] at h
    grind
  · intro h
    have ne : (a e).1 ≠ (a e).2 := by grind
    refine ⟨⟨e,ne⟩,?_,rfl⟩
    rw [MGraph.mem_cut]
    simp only [graph,Sym2.mem_iff]
    rcases h with ⟨h1,h2⟩|⟨h2,h1⟩
    · exact ⟨⟨_,.inl rfl,h1⟩,⟨_,.inr rfl,h2⟩⟩
    · exact ⟨⟨_,.inr rfl,h2⟩,⟨_,.inl rfl,h1⟩⟩

theorem cut_value [Fintype T] [Fintype V] (a : T → V × V) (S : Finset V) (e : T) :
    chi (((graph a).cut S).map (embed a)) e = diff (chi S) (a e) := by
  have h : (0:F)-1 = 1 := by decide
  simp only [chi,cut_iff]
  by_cases ha : (a e).1 ∈ S <;> by_cases hb : (a e).2 ∈ S <;>
    simp [diff,chi,ha,hb,h]

theorem chi_injective : Function.Injective (chi (T := T)) := by
  intro A B h
  ext e
  have hh := congrFun h e
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp_all [chi]

variable [Fintype T] [Fintype J]

theorem dependent_iff (s : T → V → F) (q : J → V × V) (K : Finset (T ⊕ J)) :
    (∑ i ∈ K, raw s q i) = 0 ↔
    ∀ j, ∑ i, chi K (.inl i) * diff (s i) (q j) = chi K (.inr j) := by
  have he (j : J) : (∑ i ∈ K, raw s q i) j =
      (∑ i, chi K (.inl i) * diff (s i) (q j)) + chi K (.inr j) := by
    simp only [Finset.sum_apply]
    have hh : ∑ i ∈ K, raw s q i j = ∑ i, chi K i * raw s q i j := by
      simp [chi, ite_mul]
    rw [hh,Fintype.sum_sum_type]
    simp [raw,mul_ite]
  rw [funext_iff]
  have h : ∀ x y : F, x+y=0 ↔ x=y := by decide
  simp only [he,Pi.zero_apply,h]

theorem cographic [Fintype V] (t : T → V × V) (q : J → V × V)
    (hc : Connected t) (s : T → V → F)
    (hs : ∀ i k, diff (s i) (t k) = if k = i then 1 else 0) :
    Parity.Cographic (graph (labels t q)) (embed (labels t q)) (raw s q) := by
  intro K
  rw [dependent_iff]
  constructor
  · intro hk
    let f := fun v => ∑ i, chi K (.inl i) * s i v
    have hf (e : V × V) : diff f e = ∑ i, chi K (.inl i) * diff (s i) e := by
      simp only [diff,f,mul_sub,sum_sub_distrib]
    obtain ⟨S,hS⟩ := characteristic f
    refine ⟨S,chi_injective ?_⟩
    funext e
    rw [cut_value,hS,hf]
    cases e with
    | inl i => simp [labels,hs,mul_ite]
    | inr j => exact (hk j).symm
  · rintro ⟨S,rfl⟩ j
    simp only [cut_value]
    exact expand hc hs (chi S) (q j)

end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.cographic
