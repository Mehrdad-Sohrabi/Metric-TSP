import Shift.Graph

/-! # Principal components after removing a proposed ordered pair -/

namespace Reservations.ShiftMachine
open Finset SimpleGraph RecursiveTSP.Price.Exposure

def touch (q : Cells.Query) (A : Node) (L : Nodes) := existsHit L (link q A)
def visit (q : Cells.Query) (S : Nodes) (A : Node) :=
  S.contains A || touch q A S
def extend (q : Cells.Query) (L S : Nodes) := L.filter (visit q S)
def reach (q : Cells.Query) (L : Nodes) (A : Node) (k : ℕ) :=
  (extend q L)^[k] [A]
def gather (q : Cells.Query) (L : Nodes) (A : Node) := reach q L A L.length

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {q : Cells.Query} {R : Bands.Region d} {U V A : Node} {L : Nodes}

lemma touch_iff (hq : Context q R) (hA : Valid n A) (hL : ValidNodes n L) :
    touch q A L = true ↔ ∃ B ∈ family n L, R.graph.Adj (decode n A) B := by
  rw [touch,existsHit_iff]
  constructor
  · rintro ⟨B,hb,hadj⟩
    exact ⟨_,decode_mem n hb,(link_iff hq hA (hL _ hb)).mp hadj⟩
  · rintro ⟨B,hb,hadj⟩
    obtain ⟨W,hw,rfl⟩ := mem_family.mp hb
    exact ⟨W,hw,(link_iff hq hA (hL _ hw)).mpr hadj⟩

lemma reach_subset (q : Cells.Query) (hA : A ∈ L) (k : ℕ) : reach q L A k ⊆ L := by
  cases k with
  | zero => exact fun _ h => (List.mem_singleton.mp h).symm ▸ hA
  | succ k =>
    rw [reach,Function.iterate_succ_apply',extend]
    exact List.filter_sublist.subset

lemma valid_reach (q : Cells.Query) (hL : ValidNodes n L) (hA : A ∈ L) (k : ℕ) :
    ValidNodes n (reach q L A k) :=
  fun V hv => hL V (reach_subset q hA k hv)

lemma advance_iff (hq : Context q R) (hL : ValidNodes n L) (hA : A ∈ L)
    (k : ℕ) (v : Reservations.Piece n) :
    v ∈ family n (reach q L A (k+1)) ↔ v ∈ family n L ∧
      (v ∈ family n (reach q L A k) ∨
       ∃ w ∈ family n (reach q L A k), R.graph.Adj v w) := by
  have hS := valid_reach q hL hA k
  have aux (V : Node) (hv : V ∈ L) :
      visit q (reach q L A k) V = true ↔
        decode n V ∈ family n (reach q L A k) ∨
        ∃ w ∈ family n (reach q L A k), R.graph.Adj (decode n V) w := by
    rw [visit,Bool.or_eq_true,List.contains_iff_mem,touch_iff hq (hL _ hv) hS,
      decoded_mem_iff hS (hL _ hv)]
  have hr : reach q L A (k+1) = L.filter (visit q (reach q L A k)) :=
    Function.iterate_succ_apply' _ _ _
  rw [hr,mem_family]
  constructor
  · rintro ⟨V,hv,rfl⟩
    obtain ⟨hm,h⟩ := List.mem_filter.mp hv
    exact ⟨decode_mem n hm,(aux _ hm).mp h⟩
  · rintro ⟨hm,h⟩
    obtain ⟨V,hv,rfl⟩ := mem_family.mp hm
    exact ⟨V,List.mem_filter.mpr ⟨hv,(aux _ hv).mpr h⟩,rfl⟩

lemma reach_walk (hq : Context q R) (hL : ValidNodes n L) (hA : A ∈ L)
    (k : ℕ) (v : Reservations.Piece n) :
    v ∈ family n (reach q L A k) ↔ v ∈ family n L ∧
      ∃ w : (remaining R.graph (family n L)).Walk v (decode n A), w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_family.mp h
      have he : B = A := List.mem_singleton.mp hb
      subst B
      exact ⟨decode_mem n hA,Walk.nil,le_rfl⟩
    · rintro ⟨_,w,hw⟩
      cases w with
      | nil => exact decode_mem n (List.mem_singleton.mpr rfl)
      | cons _ _ => simp at hw
  | succ k ih =>
    rw [advance_iff hq hL hA]
    constructor
    · rintro ⟨hv,hm|⟨u,hu,hvu⟩⟩
      · obtain ⟨_,w,hw⟩ := (ih v).mp hm
        exact ⟨hv,w,by omega⟩
      obtain ⟨hu,w,hw⟩ := (ih u).mp hu
      exact ⟨hv,Walk.cons ⟨hvu,hv,hu⟩ w,Nat.succ_le_succ hw⟩
    · rintro ⟨hv,w,hw⟩
      refine ⟨hv,?_⟩
      cases w with
      | nil => exact .inl ((ih _).mpr ⟨hv,Walk.nil,Nat.zero_le _⟩)
      | @cons _ u _ hadj w =>
        exact .inr ⟨u,(ih u).mpr ⟨hadj.2.2,w,Nat.le_of_succ_le_succ hw⟩,hadj.1⟩

lemma support_sub {G : SimpleGraph (Reservations.Piece n)} {u v : Reservations.Piece n}
    {S : Finset (Reservations.Piece n)} (hu : u ∈ S)
    (w : (remaining G S).Walk v u) : w.support.toFinset ⊆ S := by
  intro z hz
  rw [List.mem_toFinset] at hz
  induction w with
  | nil =>
    rw [Walk.support_nil,List.mem_singleton] at hz
    exact hz.symm ▸ hu
  | cons hadj w ih =>
    rw [Walk.support_cons,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact hadj.2.1
    · exact ih hu hz

lemma path_bound {G : SimpleGraph (Reservations.Piece n)} {v : Reservations.Piece n}
    (hA : A ∈ L) {w : (remaining G (family n L)).Walk v (decode n A)} (hw : w.IsPath) :
    w.length ≤ L.length := by
  have hsub := support_sub (decode_mem n hA) w
  have hle := (card_le_card hsub).trans (List.toFinset_card_le (l := L.map (decode n)))
  rw [List.toFinset_card_of_nodup hw.support_nodup,Walk.length_support,List.length_map] at hle
  omega

theorem gather_spec (hq : Context q R) (hL : ValidNodes n L) (hA : A ∈ L)
    (v : Reservations.Piece n) :
    v ∈ family n (gather q L A) ↔ v ∈ family n L ∧
      (remaining R.graph (family n L)).Reachable (decode n A) v := by
  rw [gather,reach_walk hq hL hA]
  apply and_congr_right
  intro _
  constructor
  · exact fun ⟨w,_⟩ => w.reachable.symm
  intro h
  obtain ⟨w,hw⟩ := h.symm.exists_isPath
  exact ⟨w,path_bound hA hw⟩

end Reservations.ShiftMachine
