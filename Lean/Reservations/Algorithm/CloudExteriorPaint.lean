import CloudExteriorLoop

/-! Three colors for a bounded-height dependency order. Every pass
computes a color from the colors of larger, conflicting rows. A color
is permanent as soon as all colors at greater heights are permanent. -/
namespace Reservations.Exterior.Code.Paint
open Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

variable {α ι : Type}
abbrev Board (α : Type) := List α × List α × List α

def free (bad : α → α → Bool) (L : List α) (x : α) := (L.filter (bad x)).isEmpty

def pass (bad : α → α → Bool) (L : List α) (B : Board α) : Board α :=
  (L.filter (free bad B.1),
   L.filter (fun x => !free bad B.1 x && free bad B.2.1 x),
   L.filter (fun x => !free bad B.1 x && !free bad B.2.1 x))

def paint (bad : α → α → Bool) (L : List α) (k : ℕ) :=
  (pass bad L)^[k] (L,[],[])

def groups (B : Board α) := [B.1,B.2.1,B.2.2]

variable [DecidableEq ι] {D : Finset ι} {f : ι → α} {L : List α} {bad : α → α → Bool}

def Lists (D : Finset ι) (f : ι → α) (L : List α) : Prop :=
  ∃ z : List ι, z.Nodup ∧ z.toFinset = D ∧ z.map f = L

theorem Lists.filter (h : Lists D f L) (test : α → Bool) (p : ι → Prop)
    [DecidablePred p] (ok : ∀ i ∈ D, test (f i) = true ↔ p i) :
    Lists (D.filter p) f (L.filter test) := by
  obtain ⟨z,nd,eq,rfl⟩ := h
  refine ⟨z.filter (test ∘ f),nd.filter _,?_,List.filter_map.symm⟩
  ext i
  rw [List.mem_toFinset,List.mem_filter,Function.comp_apply,mem_filter,
    ← List.mem_toFinset,eq]
  exact and_congr_right (ok i)

theorem Lists.free_iff (h : Lists D f L) (bad : α → α → Bool) (x : α) :
    free bad L x = true ↔ ∀ j ∈ D, bad x (f j) ≠ true := by
  obtain ⟨z,nd,rfl,rfl⟩ := h
  simp only [free,List.isEmpty_iff,List.filter_eq_nil_iff,List.mem_map,List.mem_toFinset]
  constructor
  · intro ok j hj
    exact ok _ ⟨j,hj,rfl⟩
  rintro ok _ ⟨j,hj,rfl⟩
  exact ok j hj

noncomputable section
open scoped Classical
variable {R : ι → ι → Prop}

def openAt (D : Finset ι) (R : ι → ι → Prop) (c : ι → Fin 3) (i : ι) (a : Fin 3) :=
  ∀ j ∈ D, R i j → c j ≠ a

def next (D : Finset ι) (R : ι → ι → Prop) (c : ι → Fin 3) (i : ι) : Fin 3 :=
  if openAt D R c i 0 then 0 else if openAt D R c i 1 then 1 else 2

def color (D : Finset ι) (R : ι → ι → Prop) : ℕ → ι → Fin 3
  | 0 => fun _ => 0
  | k+1 => next D R (color D R k)

variable (matchR : ∀ i ∈ D, ∀ j ∈ D, bad (f i) (f j) = true ↔ R i j)
    (h : Lists D f L)
include matchR in
theorem available {c : ι → Fin 3} {a : Fin 3} (B : List α)
    (g : Lists (D.filter fun i => c i = a) f B) {i : ι} (hi : i ∈ D) :
    free bad B (f i) = true ↔ openAt D R c i a := by
  rw [g.free_iff]
  constructor
  · intro ok j hj hij ha
    exact ok j (mem_filter.mpr ⟨hj,ha⟩) ((matchR i hi j hj).mpr hij)
  intro ok j hj hb
  obtain ⟨hj,eq⟩ := mem_filter.mp hj
  exact ok j hj ((matchR i hi j hj).mp hb) eq

def Describes (D : Finset ι) (f : ι → α) (B : Board α) (c : ι → Fin 3) :=
  Lists (D.filter fun i => c i = 0) f B.1 ∧
  Lists (D.filter fun i => c i = 1) f B.2.1 ∧
  Lists (D.filter fun i => c i = 2) f B.2.2

include h matchR in
theorem describes (k : ℕ) : Describes D f (paint bad L k) (color D R k) := by
  induction k with
  | zero =>
    have empty : Lists ∅ f [] := ⟨[],by simp⟩
    simpa [paint,Describes,color] using And.intro h (And.intro empty empty)
  | succ k ih =>
    rw [paint,Function.iterate_succ_apply']
    change Describes D f (pass bad L (paint bad L k)) (next D R (color D R k))
    have ha := fun i hi => available matchR _ ih.1 (i:=i) hi
    have hb := fun i hi => available matchR _ ih.2.1 (i:=i) hi
    refine ⟨h.filter _ _ ?_,h.filter _ _ ?_,h.filter _ _ ?_⟩
    all_goals
      intro i hi
      simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,ha i hi,hb i hi,next]
      split_ifs <;> simp_all only [not_false_eq_true,not_true_eq_false,false_and,true_and] <;> grind

theorem changes (c : ι → Fin 3) {i : ι} (degree : (D.filter (R i)).card ≤ 2)
    {j : ι} (hj : j ∈ D) (conflict : R i j) : next D R c i ≠ c j := by
  unfold next
  split
  · rename_i h
    exact (h j hj conflict).symm
  split
  · rename_i h
    exact (h j hj conflict).symm
  rename_i h0 h1
  unfold openAt at h0 h1
  push Not at h0 h1
  obtain ⟨u,hu,hiu,eq0⟩ := h0
  obtain ⟨v,hv,hiv,eq1⟩ := h1
  intro h2
  have eq : (D.filter (R i)).image c = univ := by
    refine eq_univ_of_forall fun a => ?_
    fin_cases a
    · exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hiu⟩,eq0⟩
    · exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,hiv⟩,eq1⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,conflict⟩,h2.symm⟩
  have h := (card_image_le (s:=D.filter (R i)) (f:=c)).trans degree
  rw [eq,card_univ,Fintype.card_fin] at h
  omega

variable {s : ι → ℕ} {n : ℕ} (lim : ∀ i ∈ D, s i ≤ n)
  (higher : ∀ i ∈ D, ∀ j ∈ D, R i j → s i < s j)
include lim higher in
theorem stable (k : ℕ) (i : ι) (hi : i ∈ D) (t : n < k + s i) :
    color D R (k+1) i = color D R k i := by
  induction k generalizing i with
  | zero => have := lim i hi; omega
  | succ k ih =>
    have eq (a : Fin 3) :
        openAt D R (color D R (k+1)) i a ↔ openAt D R (color D R k) i a := by
      unfold openAt
      exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hR =>
        by rw [ih j hj (by have := higher i hi j hj hR; omega)]
    change next D R (color D R (k+1)) i = next D R (color D R k) i
    simp only [next,eq]

include lim higher in
theorem distinct (degree : ∀ i ∈ D, (D.filter (R i)).card ≤ 2)
    (i : ι) (hi : i ∈ D) (j : ι) (hj : j ∈ D) (hit : R i j) :
    color D R (n+1) i ≠ color D R (n+1) j := by
  rw [←stable lim higher (n+1) i hi (by omega)]
  exact changes _ (degree i hi) hj hit

theorem Describes.group {B : Board α} {c : ι → Fin 3} (h : Describes D f B c) (a : Fin 3) :
    ∃ W ∈ groups B, Lists (D.filter fun i => c i = a) f W := by
  fin_cases a
  · exact ⟨B.1,by simp [groups],h.1⟩
  · exact ⟨B.2.1,by simp [groups],h.2.1⟩
  exact ⟨B.2.2,by simp [groups],h.2.2⟩

end
end Reservations.Exterior.Code.Paint
#print axioms Reservations.Exterior.Code.Paint.describes
#print axioms Reservations.Exterior.Code.Paint.distinct
