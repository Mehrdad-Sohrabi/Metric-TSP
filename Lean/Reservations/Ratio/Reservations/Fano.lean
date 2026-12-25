import Reservations.CoverPotential

/-!
# Excluding the binary rank-three plane from a cographic system

Use four independent cut potentials to color vertices. The endpoints
of each one of four chosen occurrences have a unit coordinate difference.
Thus the active colors affinely span a four-dimensional space. Every
active color has degree at least three, impossible with seven occurrences.
The argument also works after a linear quotient by specified rows.
-/

noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 700000

variable {V E A M : Type} [AddCommGroup A] [Module F A]
    {a : E → V × V} {r : E → A} {S K : Finset E}

theorem three {D : Finset E} (inj : Set.InjOn r (K : Set E)) (nz : ∀ i ∈ K, r i ≠ 0)
    (sub : D ⊆ K) (dep : ∑ i ∈ D, r i = 0) (ne : D.Nonempty) : 3 ≤ D.card := by
  have ho := card_pos.mpr ne
  by_contra! lt
  have : D.card = 1 ∨ D.card = 2 := by omega
  rcases this with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton] at dep
    exact nz i (sub (mem_singleton_self _)) dep
  · obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rw [sum_pair hn] at dep
    exact hn (inj (sub (by simp)) (sub (by simp))
      (add_right_cancel (dep.trans (Parity.double_zero (r j)).symm)))

variable [DecidableEq M]

def active (a : E → V × V) (K : Finset E) (f : V → M) :=
  K.filter fun e => f (a e).1 ≠ f (a e).2

def colors (a : E → V × V) (K : Finset E) (f : V → M) :=
  (active a K f).image (fun e => f (a e).1) ∪ (active a K f).image (fun e => f (a e).2)

def incidentTo (a : E → V × V) (K : Finset E) (f : V → M) (z : M) :=
  (active a K f).filter fun e => f (a e).1 = z ∨ f (a e).2 = z

omit [Module F A] in
theorem incident_dependency (hg : Represents a r S) (sub : K ⊆ S) (f : V → M)
    (quiet : ∀ i ∈ S, i ∉ K → f (a i).1 = f (a i).2) (z : M) :
    ∑ i ∈ incidentTo a K f z, r i = 0 := by
  have hi : incidentTo a K f z ⊆ S :=
    (filter_subset _ _).trans ((filter_subset _ _).trans sub)
  refine (hg _ hi).mpr ⟨fun u => if f u = z then 1 else 0,?_⟩
  intro e he
  by_cases eq : f (a e).1 = f (a e).2
  · simp [incidentTo,active,chi,diff,eq]
  have hk : e ∈ K := by_contra fun h => eq (quiet e he h)
  have neg : (0:F)-1 = 1 := by decide
  by_cases h1 : f (a e).1 = z
  · have h2 : f (a e).2 ≠ z := fun h => eq (h1.trans h.symm)
    simp [chi,incidentTo,active,diff,hk,h1,Ne.symm h2,h2]
  by_cases h2 : f (a e).2 = z <;>
    simp [chi,incidentTo,active,diff,hk,eq,h1,h2,neg]

theorem color_bound (hg : Represents a r S) (sub : K ⊆ S)
    (inj : Set.InjOn r (K : Set E)) (nz : ∀ i ∈ K, r i ≠ 0)
    (f : V → M) (quiet : ∀ i ∈ S, i ∉ K → f (a i).1 = f (a i).2) :
    (colors a K f).card * 3 ≤ K.card * 2 := by
  let T := active a K f
  let Z := colors a K f
  have h3 : ∀ z ∈ Z, 3 ≤ (incidentTo a K f z).card := by
    intro z hz
    apply three inj nz ((filter_subset _ _).trans (filter_subset _ _))
      (incident_dependency hg sub f quiet z)
    rcases mem_union.mp hz with hl|hr
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hl
      exact ⟨e,mem_filter.mpr ⟨he,.inl rfl⟩⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hr
      exact ⟨e,mem_filter.mpr ⟨he,.inr rfl⟩⟩
  have hh (e : E) : ∑ z ∈ Z, (if f (a e).1 = z ∨ f (a e).2 = z then 1 else 0) ≤ 2 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have hs : Z.filter (fun z => f (a e).1 = z ∨ f (a e).2 = z) ⊆ {f (a e).1,f (a e).2} :=
      fun _ h => by simpa [eq_comm] using (mem_filter.mp h).2
    exact (card_le_card hs).trans (card_le_two)
  have h := sum_le_sum h3
  simp only [incidentTo,Finset.card_filter] at h
  rw [sum_const,smul_eq_mul,sum_comm] at h
  have he := sum_le_sum (s := T) (fun e _ => hh e)
  rw [sum_const,smul_eq_mul] at he
  exact h.trans (he.trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))))

abbrev Color := Fin 4 → F

def plane (p : Color × F) (z : Color) := (∑ i, p.1 i * z i) + p.2

theorem colors_many (f : V → Color) (e : Fin 4 → E) (he : ∀ j, e j ∈ K)
    (pivot : ∀ i j, f (a (e j)).1 i - f (a (e j)).2 i = if i = j then 1 else 0) :
    5 ≤ (colors a K f).card := by
  let Z := colors a K f
  have ha (j) : e j ∈ active a K f := by
    refine mem_filter.mpr ⟨he j,fun h => ?_⟩
    have hh := pivot j j
    rw [h,sub_self,ite_eq_left rfl] at hh
    exact zero_ne_one hh
  let u := fun j => f (a (e j)).1
  let v := fun j => f (a (e j)).2
  have hu (j) : u j ∈ Z := mem_union.mpr (.inl (mem_image.mpr ⟨e j,ha j,rfl⟩))
  have hv (j) : v j ∈ Z := mem_union.mpr (.inr (mem_image.mpr ⟨e j,ha j,rfl⟩))
  have hd (p : Color × F) (j : Fin 4) : plane p (u j) - plane p (v j) = p.1 j := by
    simp only [plane,add_sub_add_right_eq_sub,← sum_sub_distrib,← mul_sub,u,v,pivot]
    simp [mul_ite]
  let m := fun p : Color × F => fun z : ↥Z => plane p z
  have inj : Function.Injective m := by
    intro p q hpq
    have eq : p.1 = q.1 := by
      funext j
      rw [← hd p j,← hd q j]
      exact congrArg₂ (· - ·) (congrFun hpq ⟨_,hu j⟩) (congrFun hpq ⟨_,hv j⟩)
    have c : plane p (u 0) = plane q (u 0) := congrFun hpq ⟨_,hu 0⟩
    simp only [plane,eq] at c
    exact Prod.ext eq (add_left_cancel c)
  have hh := Fintype.card_le_of_injective m inj
  simp only [Color,F,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,ZMod.card] at hh
  by_contra! small
  have hsmall : Z.card ≤ 4 := Nat.le_of_lt_succ small
  have ho := Nat.pow_le_pow_right (show 0 < 2 by decide) hsmall
  omega

/-- Four zero-sum relations with independent pivot columns cannot be
supported on seven distinct nonzero rows. -/
theorem no_four (hg : Represents a r S) (sub : K ⊆ S)
    (inj : Set.InjOn r (K : Set E)) (nz : ∀ i ∈ K, r i ≠ 0) (size : K.card ≤ 7)
    (e : Fin 4 → E) (he : ∀ j, e j ∈ K) (D : Fin 4 → Finset E)
    (inside : ∀ i, D i ⊆ K) (dep : ∀ i, ∑ x ∈ D i, r x = 0)
    (pivot : ∀ i j, e j ∈ D i ↔ i = j) : False := by
  choose f hf using fun i => (hg (D i) ((inside i).trans sub)).mp (dep i)
  let tag : V → Color := fun v i => f i v
  have quiet (k) (hk : k ∈ S) (h : k ∉ K) : tag (a k).1 = tag (a k).2 := by
    funext i
    exact sub_eq_zero.mp ((hf i k hk).symm.trans (ite_eq_right (fun h' => h (inside i h'))))
  have small := color_bound hg sub inj nz tag quiet
  have large : 5 ≤ (colors a K tag).card := by
    apply colors_many tag e he
    intro i j
    change diff (f i) _ = _
    rw [← hf _ _ (sub (he j))]
    simp only [chi,pivot]
  omega

abbrev Seven := Fin 3 ⊕ Fin 4

/-- Four non-unit coordinates, corresponding respectively to
110, 101, 011 and 111 in a three-element basis. -/
def pattern (i : Fin 4) : Finset (Fin 3) :=
  if i = 0 then {0,1} else if i = 1 then {0,2} else if i = 2 then {1,2} else {0,1,2}

/-- The seven distinct nonzero sums of three independent rows cannot all
occur among rows of a cographic system. -/
theorem no_fano (hg : Represents a r S) (z : Seven → E) (hs : ∀ j, z j ∈ S)
    (inj : Function.Injective (r ∘ z)) (nz : ∀ j, r (z j) ≠ 0)
    (dep : ∀ i, r (z (.inr i)) = ∑ j ∈ pattern i, r (z (.inl j))) : False := by
  have iz : Function.Injective z := fun _ _ h => inj (congrArg r h)
  let K := univ.image z
  let b : Fin 3 → E := fun j => z (.inl j)
  let e : Fin 4 → E := fun j => z (.inr j)
  let D := fun i => insert (e i) ((pattern i).image b)
  have mem (j : Seven) : z j ∈ K := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have ni (i j : Fin 4) : e j ∉ (pattern i).image b := by
    intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact Sum.inl_ne_inr (iz hk)
  refine no_four (K := K) hg ?_ ?_ ?_ ?_ e (fun j => mem (.inr j)) D ?_ ?_ ?_
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact hs j
  · intro u hu v hv eq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact congrArg z (inj eq)
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact nz j
  · exact card_image_le.trans (by simp [Seven])
  · intro i t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem _
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem _
  · intro i
    have ib : Function.Injective b := fun _ _ h => Sum.inl.inj (iz h)
    unfold D
    rw [sum_insert (ni i i),sum_image ib.injOn]
    change r (z (.inr i)) + (∑ j ∈ pattern i,r (z (.inl j))) = 0
    rw [← dep,Parity.double_zero]
  · intro i j
    unfold D
    rw [mem_insert]
    exact ⟨fun h => (Sum.inr.inj (iz (h.resolve_right (ni i j)))).symm,
      fun h => .inl (congrArg e h.symm)⟩

end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.no_fano
