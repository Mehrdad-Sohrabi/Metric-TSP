import CloudFlexFirst
import CloudFlexAtlas
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Realizing the least-city tie rule by scanning cells in city order

Children appear in order of their first city. Repeated cells do not
change the first maximizing entry, so the list need not be deduplicated.
A losing child may precede every winner.
-/
namespace Reservations.Paper.Flex
open Finset Laminar SmallCut
set_option maxHeartbeats 620000

def bucket (X : Cells) (i : ℕ) := X.filter fun U => U.contains i

def byCity (n : ℕ) (X : Cells) := (List.range n).flatMap (bucket X)

theorem mem_bucket {V : Cell} {X : Cells} {i : ℕ} :
    V ∈ bucket X i ↔ V ∈ X ∧ i ∈ V := by
  simp only [bucket,List.mem_filter,List.contains_iff_mem]

theorem mem_byCity {V : Cell} {X : Cells} {m : ℕ} :
    V ∈ byCity m X ↔ ∃ i < m, V ∈ X ∧ i ∈ V := by
  simp only [byCity,List.mem_flatMap,List.mem_range,mem_bucket]

variable {n : ℕ} {L : Laminar.Family n} {X : Cells}

theorem byCity_lists (hx : ListsFamily L X) : ListsFamily L (byCity n X) := by
  intro A
  constructor
  · intro ha
    obtain ⟨U,hu,eu⟩ := (hx A).mp ha
    obtain ⟨v,hv⟩ := L.ne A ha
    rw [← eu] at hv
    exact ⟨U,mem_byCity.mpr ⟨v.val,v.isLt,hu,mem_members.mp hv⟩,eu⟩
  · rintro ⟨U,hu,eu⟩
    obtain ⟨_,_,h',_⟩ := mem_byCity.mp hu
    exact (hx A).mpr ⟨U,h',eu⟩

theorem byCity_split (X : Cells) (u : Fin n) :
    ∃ T, byCity n X = byCity u.val X ++ bucket X u.val ++ T := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le u.isLt
  unfold byCity
  rw [congrArg List.range hk,List.range_add,List.range_succ,List.flatMap_append,List.flatMap_append]
  simp

def FirstRule (L : Laminar.Family n) : Prop :=
  ∀ w q, ∀ hc : (L.children q).Nonempty, L.freeNext w q = L.firstMax w hc

theorem first_order (hx : ListsFamily L X) (hr : FirstRule L)
    (w : Finset (Fin n) → ℝ) (p : L.Node) :
    HonorsTies L p w (atlas n (byCity n X)) := by
  intro q _ a ha eq tie
  obtain ⟨i,hi,_,_⟩ := tie
  have hc : (L.children q).Nonempty := ⟨i,hi⟩
  have hwin : L.FirstAt w q (L.freeNext w q) := by
    rw [hr w q hc]
    exact L.firstMax_first w hc
  obtain ⟨best,u,hu,least⟩ := hwin
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp ha
  change members n U = q.val at eq
  let ok := immediate n (byCity n X) U
  obtain ⟨T,split⟩ := byCity_split X u
  have hy := byCity_lists hx
  have full : (bucket X u.val).filter ok ≠ [] := by
    obtain ⟨V,hv,ev⟩ := (hx _).mp (L.freeNext w q).property
    have hu' : u ∈ members n V := ev.symm ▸ hu
    exact List.ne_nil_of_mem (a:=V) (List.mem_filter.mpr
      ⟨mem_bucket.mpr ⟨hv,mem_members.mp hu'⟩,(immediate_iff hy eq ev).mpr best.1⟩)
  cases hb : (bucket X u.val).filter ok with
  | nil => exact (full hb).elim
  | cons V S =>
    refine ⟨(byCity u.val X).filter ok,V,S ++ T.filter ok,?_,?_,?_⟩
    · have hh := congrArg (List.filter ok) split
      rw [List.filter_append,List.filter_append,hb,List.append_assoc,List.cons_append] at hh
      exact hh
    · have hv : V ∈ (bucket X u.val).filter ok := by rw [hb]; exact List.mem_cons_self ..
      obtain ⟨hv,ht⟩ := List.mem_filter.mp hv
      obtain ⟨hv,huv⟩ := mem_bucket.mp hv
      let j : L.Node := ⟨members n V,(hx _).mpr ⟨V,hv,rfl⟩⟩
      have hj := (immediate_iff (i:=j) hy eq rfl).mp ht
      have he : j = L.freeNext w q := by
        by_contra hn
        exact disjoint_left.mp (L.children_disjoint hj best.1 hn)
          (mem_members.mpr huv) hu
      exact congrArg Subtype.val he
    · intro V hv
      obtain ⟨hv,ht⟩ := List.mem_filter.mp hv
      obtain ⟨v,hv,hv',hmem⟩ := mem_byCity.mp hv
      let j : L.Node := ⟨members n V,(hx _).mpr ⟨V,hv',rfl⟩⟩
      have hj := (immediate_iff (i:=j) hy eq rfl).mp ht
      by_contra! ge
      have maxj : L.BestAt w q j := ⟨hj,fun k hk => (best.2 k hk).trans ge⟩
      let v' : Fin n := ⟨v,hv.trans u.isLt⟩
      have hle : u ≤ v' := least j maxj v' (mem_members.mpr hmem)
      exact hv.not_ge hle

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.first_order
