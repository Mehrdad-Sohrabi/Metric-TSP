import CloudSideShore

/-!
# Integer constraint rows for the pinned cut linear program

Coordinates 0 through n−1 store the potentials. The next n² positions
store the directed slacks in row-major order, including the diagonal.
All constraint coefficients lie in {-1,0,1}. Each row is a list of
integers and an integer upper bound.
-/
namespace Reservations.Paper.SmallCut
open Finset TSPGap
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

abbrev Record := List ℤ × ℤ
abbrev Tags := ℕ × ℕ × ℕ
def dim (n : ℕ) := n + n*n
def slot (n i j : ℕ) := n + (j + n*i)
def oneAt (i k : ℕ) : ℤ := if i == k then 1 else 0
def vec (n : ℕ) (g : ℕ → ℤ) := (List.range n).map g
def unitRow (n i : ℕ) (a b : ℤ) : Record :=
  (vec (dim n) (fun k => a * oneAt i k),b)
def arcRow (n i j : ℕ) : Record :=
  (vec (dim n) (fun k => oneAt i k - oneAt j k - oneAt (slot n i j) k),0)

def system (n r : ℕ) (p : Tags) : List Record :=
  (List.range (dim n)).map (fun k => unitRow n k (-1) 0) ++
  (List.range n).map (fun k => unitRow n k 1 1) ++
  [unitRow n p.1 (-1) (-1), unitRow n p.2.1 (-1) (-1),
    unitRow n p.2.2 1 0, unitRow n r 1 0] ++
  (List.range n).flatMap (fun i => (List.range n).map (arcRow n i))

variable {n : ℕ}

def tags (p : Pins n) : Tags := (p.1.val,p.2.1.val,p.2.2.val)
def city (i : Fin n) : Fin (dim n) := Fin.castAdd (n*n) i
def arc (i j : Fin n) : Fin (dim n) := Fin.natAdd n (finProdFinEquiv (i,j))

theorem city_val (i : Fin n) : (city i).val = i.val := rfl
theorem arc_val (i j : Fin n) : (arc i j).val = slot n i j := rfl

noncomputable section
def evaluate {m : ℕ} (v : Fin m → ℝ) (L : List ℤ) : ℝ :=
  ∑ k, (L.getD k.val 0 : ℝ) * v k

def satisfies {m : ℕ} (v : Fin m → ℝ) (q : Record) : Prop :=
  evaluate v q.1 ≤ (q.2 : ℝ)

def legal (r : Fin n) (p : Pins n) (v : Fin (dim n) → ℝ) :=
  ∀ q ∈ system n r.val (tags p), satisfies v q

def potentials (v : Fin (dim n) → ℝ) (i : Fin n) := v (city i)
def slacks (v : Fin (dim n) → ℝ) (i j : Fin n) := v (arc i j)

def encode (z : Fin n → ℝ) (f : Fin n → Fin n → ℝ) : Fin (dim n) → ℝ :=
  Fin.addCases (motive := fun _ => ℝ) z (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

theorem potentials_encode (z : Fin n → ℝ) (f : Fin n → Fin n → ℝ) :
    potentials (encode z f) = z := by
  funext i
  simp [potentials,encode,city]

theorem slacks_encode (z : Fin n → ℝ) (f : Fin n → Fin n → ℝ) :
    slacks (encode z f) = f := by
  funext i j
  simp only [slacks,encode,arc,Fin.addCases_right,Equiv.symm_apply_apply]

theorem evaluate_vec {m : ℕ} (v : Fin m → ℝ) (g : ℕ → ℤ) :
    evaluate v (vec m g) = ∑ k, (g k.val : ℝ) * v k := by
  refine sum_congr rfl fun k _ => ?_
  simp only [vec,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range k.isLt]
  rfl

theorem coordinate {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    (∑ k, (oneAt i.val k.val : ℝ) * v k) = v i := by
  rw [sum_eq_single i]
  · simp [oneAt]
  · intro j _ ne
    have diff : i.val ≠ j.val := fun h => ne (Fin.ext h.symm)
    simp [oneAt,diff]
  · simp

variable {v : Fin (dim n) → ℝ} {r : Fin n} {p : Pins n}

theorem unit_iff (v : Fin (dim n) → ℝ) (i : Fin (dim n)) (a b : ℤ) :
    satisfies v (unitRow n i.val a b) ↔ (a : ℝ) * v i ≤ (b : ℝ) := by
  change evaluate v (vec _ _) ≤ (b:ℝ) ↔ _
  rw [evaluate_vec]
  simp only [Int.cast_mul,mul_assoc,← mul_sum,coordinate]

theorem arc_iff (v : Fin (dim n) → ℝ) (i j : Fin n) :
    satisfies v (arcRow n i.val j.val) ↔
      potentials v i - potentials v j ≤ slacks v i j := by
  change evaluate v (vec _ _) ≤ ((0:ℤ):ℝ) ↔ _
  rw [evaluate_vec]
  simp only [Int.cast_sub,Int.cast_zero,sub_mul,sum_sub_distrib]
  rw [← city_val i,← city_val j]
  change (∑ k, (oneAt (city i).val k.val : ℝ) * v k) -
    (∑ k, (oneAt (city j).val k.val : ℝ) * v k) -
    (∑ k, (oneAt (arc i j).val k.val : ℝ) * v k) ≤ 0 ↔ _
  rw [coordinate,coordinate,coordinate,sub_nonpos]
  rfl

theorem legal_iff :
    legal r p v ↔ Fractional r p (potentials v) (slacks v) := by
  unfold legal system tags
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_range,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  have neg (k : Fin (dim n)) :
      satisfies v (unitRow n k.val (-1) 0) ↔ 0 ≤ v k := by
    simpa using unit_iff v k (-1) 0
  have up (i : Fin n) :
      satisfies v (unitRow n i.val 1 1) ↔ potentials v i ≤ 1 := by
    simpa [city_val,potentials] using unit_iff v (city i) 1 1
  have one (i : Fin n) :
      satisfies v (unitRow n i.val (-1) (-1)) ↔ 1 ≤ potentials v i := by
    simpa [city_val,potentials] using unit_iff v (city i) (-1) (-1)
  have zero (i : Fin n) :
      satisfies v (unitRow n i.val 1 0) ↔ potentials v i ≤ 0 := by
    simpa [city_val,potentials] using unit_iff v (city i) 1 0
  constructor
  · rintro ⟨⟨⟨nonneg,hi⟩,a,b,c,d⟩,diff⟩
    have lo (k : Fin (dim n)) := (neg k).mp (nonneg _ k.isLt)
    have top (i : Fin n) := (up i).mp (hi _ i.isLt)
    exact ⟨fun i => lo (city i),top,le_antisymm (top _) ((one _).mp a),
      le_antisymm (top _) ((one _).mp b),le_antisymm ((zero _).mp c) (lo (city _)),
      le_antisymm ((zero _).mp d) (lo (city _)),fun i j => lo (arc i j),
      fun i j => (arc_iff v i j).mp (diff _ i.isLt _ j.isLt)⟩
  · intro h
    refine ⟨⟨⟨?_,fun i hi => (up ⟨i,hi⟩).mpr (h.upper _)⟩,
        (one _).mpr h.source.ge,(one _).mpr h.second.ge,
        (zero _).mpr h.sink.le,(zero _).mpr h.root.le⟩,
      fun i hi j hj => (arc_iff v ⟨i,hi⟩ ⟨j,hj⟩).mpr (h.diff _ _)⟩
    intro k hk
    apply (neg ⟨k,hk⟩).mpr
    generalize (⟨k,hk⟩ : Fin (dim n)) = l
    apply Fin.addCases (motive := fun i : Fin (n+n*n) => 0 ≤ v i) _ _ l
    · exact fun i => h.lower i
    · intro w
      obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=n)).surjective w
      exact h.slack i j

end
end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.legal_iff

