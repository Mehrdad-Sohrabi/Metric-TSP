import CloudSideObjective

/-!
# An explicit list program for wall-side candidates

Enumerate all ordered triples of cities. For each triple solve a cut LP,
then include all n threshold sets, including harmless extra candidates.
The list has n⁴ entries, each of length at most n, independently of any
arithmetic assumptions on the input or success of the optimization.
-/
namespace Reservations.Paper.SmallCut
open Finset TSPGap Admissible
set_option maxHeartbeats 1400000

abbrev LPJob := (ℕ × List Record) × List ℤ
abbrev Solver := LPJob → List ℚ

def triples (n : ℕ) : List Tags :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      (List.range n).map fun c => (a,b,c)

def selectCities (n : ℕ) (D : List ℕ) (z : List ℚ) (u : ℕ) :=
  (List.range n).filter fun i =>
    !(D.contains i) && decide (z.getD u 0 ≤ z.getD i 0)

def target (n r : ℕ) (cost : List ℤ) (p : Tags) : LPJob :=
  ((dim n,system n r p),cost)

def sweepCities (n : ℕ) (D : List ℕ) (z : List ℚ) :=
  (List.range n).map (selectCities n D z)

def search (solver : Solver) (n r : ℕ) (D : List ℕ) (cost : List ℤ) :=
  (triples n).flatMap fun p => sweepCities n D (solver (target n r cost p))

theorem search_length (solver : Solver) (n r : ℕ) (D : List ℕ) (cost : List ℤ) :
    (search solver n r D cost).length = n^4 := by
  have h {α β : Type} (L : List α) (f : α → List β) (k : ℕ)
      (hl : ∀ x, (f x).length = k) : (L.flatMap f).length = L.length * k := by
    induction L with
    | nil => simp
    | cons a l ih => simp [ih,hl,add_mul,add_comm]
  have ht : (triples n).length = n*(n*n) := by
    unfold triples
    rw [h _ _ (n*n),List.length_range]
    intro a
    rw [h _ _ n,List.length_range]
    intro b
    simp
  unfold search
  rw [h _ _ n,ht]
  · ring
  · intro p
    simp [sweepCities]

theorem search_width (solver : Solver) (n r : ℕ) (D : List ℕ) (cost : List ℤ)
    {L : List ℕ} (h : L ∈ search solver n r D cost) : L.length ≤ n := by
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  unfold selectCities
  exact (List.length_filter_le ..).trans_eq List.length_range

def members (n : ℕ) (D : List ℕ) := univ.filter fun i : Fin n => i.val ∈ D

theorem mem_members {n : ℕ} {D : List ℕ} {i : Fin n} :
    i ∈ members n D ↔ i.val ∈ D := by simp [members]

noncomputable section
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : Fin n}
  {D : List ℕ} {cost : List ℤ} {w : ℝ}

def result (n : ℕ) (z : List ℚ) : Fin (dim n) → ℝ := fun k => z.getD k.val 0

theorem select_spec (D : List ℕ) (z : List ℚ) (u : Fin n) :
    members n (selectCities n D z u.val) =
      shore (members n D) (potentials (result n z)) (potentials (result n z) u) := by
  ext i
  simp only [mem_members,selectCities,List.mem_filter,List.mem_range,i.isLt,true_and,
    Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,decide_eq_true_eq,shore,
    mem_filter,mem_compl,potentials,result,city_val,Rat.cast_le]

theorem mem_triples (p : Pins n) : tags p ∈ triples n :=
  List.mem_flatMap.mpr ⟨p.1.val,List.mem_range.mpr p.1.isLt,
    List.mem_flatMap.mpr ⟨p.2.1.val,List.mem_range.mpr p.2.1.isLt,
      List.mem_map.mpr ⟨p.2.2.val,List.mem_range.mpr p.2.2.isLt,rfl⟩⟩⟩

theorem search_covers (solver : Solver)
    (hx : x ∈ subtourLP n) (hr : r ∉ members n D)
    (hD : cutSum x (members n D) ≤ 4) (hc : Represents x (members n D) cost w)
    (hs : ∀ p : Pins n, (∃ y, legal r p y) →
      optimal r p cost (result n (solver (target n r.val cost (tags p))))) :
    ∀ I, Side x (members n D) r I →
      ∃ L ∈ search solver n r.val D cost, members n L = I := by
  intro I hi
  obtain ⟨p,feas,cover⟩ := optimization_covers hx hr hD hc hi
  obtain ⟨u,hu⟩ := cover _ (hs p feas)
  let z := solver (target n r.val cost (tags p))
  refine ⟨selectCities n D z u.val,?_,(select_spec D z u).trans hu⟩
  exact List.mem_flatMap.mpr ⟨tags p,mem_triples p,
    List.mem_map.mpr ⟨u.val,List.mem_range.mpr u.isLt,rfl⟩⟩

end
end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.search_length
#print axioms Reservations.Paper.SmallCut.search_covers

