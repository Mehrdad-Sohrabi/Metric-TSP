import Reservations.OriginalGeometry

/-!
# Joining parts along a connected set of adjacencies

If finitely many joined parts are connected by adjacencies whose first
primaries run between the parts they connect, their union is joined. The
proof grows a joined union of parts one part at a time across an edge
leaving it. Only connectivity is used, not acyclicity. This is the step
behind `Diagram.internal` and `Diagram.original`: an original cell is the
union of its children merged along its child tree, and a free cell the
union of its cities merged along its free tree.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset
open scoped Classical

variable {n : ℕ} {I P C : Type} {F : Offer n I P C}

theorem Joined.congr {X Y : Set (Cities n)} (h : F.Joined X) (e : X = Y) : F.Joined Y := e ▸ h

/-- An adjacency whose first primaries run between two sets, in either order. -/
def Links (F : Offer n I P C) (i : I) (X Y : Set (Cities n)) : Prop :=
  ∀ j e, F.buy j = .primary (i,false) e →
    ((F.edge j).1 ∈ X ∧ (F.edge j).2 ∈ Y) ∨ ((F.edge j).2 ∈ X ∧ (F.edge j).1 ∈ Y)

theorem Links.mono {i : I} {X Y X' Y' : Set (Cities n)} (h : F.Links i X Y)
    (hX : X ⊆ X') (hY : Y ⊆ Y') : F.Links i X' Y' := by
  intro j e he
  rcases h j e he with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨hX a,hY b⟩
  · exact .inr ⟨hX a,hY b⟩

theorem Links.symm {i : I} {X Y : Set (Cities n)} (h : F.Links i X Y) : F.Links i Y X := by
  intro j e he
  rcases h j e he with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact .inl ⟨b,a⟩

/-- The union of joined parts connected by linking adjacencies is joined. -/
theorem joined_iUnion {κ : Type} [Fintype κ] (A : κ → Set (Cities n))
    (hA : ∀ a, F.Joined (A a)) (E : κ → κ → Prop)
    (hE : ∀ a b, E a b → ∃ i, F.Links i (A a) (A b))
    (a₀ : κ) (conn : ∀ b, Relation.ReflTransGen (fun a b => E a b ∨ E b a) a₀ b) :
    F.Joined (⋃ a, A a) := by
  let good : Finset (Finset κ) :=
    univ.filter fun S => a₀ ∈ S ∧ F.Joined (⋃ a ∈ S, A a)
  have hne : good.Nonempty := by
    refine ⟨{a₀},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩⟩
    exact (hA a₀).congr (by ext x; simp)
  obtain ⟨S,hS,hmax⟩ := good.exists_max_image card hne
  obtain ⟨_,h₀,hJ⟩ := mem_filter.mp hS
  have all : ∀ b, b ∈ S := by
    by_contra! hb
    obtain ⟨b,hb⟩ := hb
    -- an edge leaves `S`
    have cross : ∀ y, Relation.ReflTransGen (fun a b => E a b ∨ E b a) a₀ y →
        y ∈ S ∨ ∃ x ∈ S, ∃ z, z ∉ S ∧ (E x z ∨ E z x) := by
      intro y p
      induction p with
      | refl => exact .inl h₀
      | @tail u w _ step ih =>
        rcases ih with h|h
        · by_cases hw : w ∈ S
          · exact .inl hw
          · exact .inr ⟨u,h,w,hw,step⟩
        · exact .inr h
    obtain hb'|⟨x,hx,z,hz,hxz⟩ := cross b (conn b)
    · exact hb hb'
    obtain ⟨i,hi⟩ : ∃ i, F.Links i (A x) (A z) := by
      rcases hxz with h|h
      · exact hE x z h
      · obtain ⟨i,hi⟩ := hE z x h
        exact ⟨i,hi.symm⟩
    have link : F.Links i (⋃ a ∈ S, A a) (A z) :=
      hi.mono (fun v hv => Set.mem_iUnion₂.mpr ⟨x,hx,hv⟩) le_rfl
    have merged := Joined.merge i hJ (hA z) link
    have mem : insert z S ∈ good := by
      refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem h₀,merged.congr ?_⟩
      ext v
      simp only [Set.mem_union,Set.mem_iUnion,mem_insert,exists_prop]
      constructor
      · rintro (⟨a,ha,hv⟩|hv)
        · exact ⟨a,.inr ha,hv⟩
        · exact ⟨z,.inl rfl,hv⟩
      · rintro ⟨a,rfl|ha,hv⟩
        · exact .inr hv
        · exact .inl ⟨a,ha,hv⟩
    have := hmax _ mem
    rw [card_insert_of_notMem hz] at this
    omega
  refine hJ.congr ?_
  ext v
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨a,_,hv⟩
    exact ⟨a,hv⟩
  · rintro ⟨a,hv⟩
    exact ⟨a,all a,hv⟩

end Reservations.Purchase.Offer
