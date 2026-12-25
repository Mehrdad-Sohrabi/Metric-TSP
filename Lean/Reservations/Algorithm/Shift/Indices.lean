import Shift.Construct

/-!
# Enumerating the test sites exactly once

The tree mate identifies a unique reservation site, as it has one
global stage. Use its undirected label as an identifier. This avoids
assuming that a list encoding of a set is free of repetitions.
-/
namespace Reservations.ShiftMachine
open MetricTSP Finset Bands

def anchor (r : LabelsRow) := Join.label r.2.1
def addSite (ls : Table) (r : LabelsRow) :=
  if Price.uses (ls.map fun q => q.2.1) r.2.1 then ls else r :: ls
def indexed (ls : Table) := ls.foldl addSite []

lemma addSite_eq (ls : Table) (r : LabelsRow) :
    addSite ls r = if anchor r ∈ ls.map anchor then ls else r :: ls := by
  classical
  simp only [addSite,Price.uses_iff,List.map_map,anchor,Function.comp_def]
  rfl

lemma indexed_spec (ls : Table) :
    ((indexed ls).map anchor).Nodup ∧ indexed ls ⊆ ls ∧
      ∀ a, a ∈ (indexed ls).map anchor ↔ a ∈ ls.map anchor := by
  have gen (l acc : Table) (ha : (acc.map anchor).Nodup) :
      ((l.foldl addSite acc).map anchor).Nodup ∧ l.foldl addSite acc ⊆ l ++ acc ∧
      ∀ a, a ∈ (l.foldl addSite acc).map anchor ↔ a ∈ l.map anchor ∨ a ∈ acc.map anchor := by
    induction l generalizing acc with
    | nil => simp [ha]
    | cons r l ih =>
      have hd : ((addSite acc r).map anchor).Nodup := by
        rw [addSite_eq]
        split
        · exact ha
        · rw [List.map_cons,List.nodup_cons]
          exact ⟨by assumption,ha⟩
      obtain ⟨hd',hs,hq⟩ := ih _ hd
      rw [List.foldl_cons]
      refine ⟨hd',?_,?_⟩
      · intro a h
        have hm := hs h
        rw [addSite_eq] at hm
        split at hm <;> simp only [List.mem_append,List.mem_cons] at hm ⊢ <;> tauto
      · intro a
        rw [hq,addSite_eq,List.map_cons,List.mem_cons]
        split <;> grind
  simpa only [indexed,List.append_nil,List.map_nil,List.not_mem_nil,or_false]
    using gen ls [] List.nodup_nil

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {T : Prim.Links n}
  {Q : P.Realized T} {i j : Fin P.m} {r r' : LabelsRow} {ls : Table}

lemma actual_anchor (hr : Actual Q r i) (hr' : Actual Q r' j) :
    anchor r = anchor r' ↔ i = j := by
  change Join.label r.2.1 = Join.label r'.2.1 ↔ _
  rw [show Join.label r.2.1 = Sym2.map Fin.val (Q.plan.a i) from hr.2.1,
    show Join.label r'.2.1 = Sym2.map Fin.val (Q.plan.a j) from hr'.2.1,
    (Sym2.map.injective Fin.val_injective).eq_iff]
  refine ⟨fun he => ?_,fun he => congrArg _ he⟩
  have hh := congrArg P.stage he
  rw [(Q.mate i).1,(Q.mate j).1] at hh
  exact Fin.ext (Nat.succ.inj hh)

lemma indexed_complete (hls : ListsPlan Q ls) : ListsPlan Q (indexed ls) := by
  obtain ⟨_,hs,he⟩ := indexed_spec ls
  refine ⟨fun r h => hls.1 r (hs h),?_⟩
  intro i
  obtain ⟨r,hr,hi⟩ := hls.2 i
  obtain ⟨q,hq,hq'⟩ := List.mem_map.mp ((he (anchor r)).mpr (List.mem_map.mpr ⟨r,hr,rfl⟩))
  obtain ⟨j,hj⟩ := hls.1 q (hs hq)
  exact ⟨q,hq,(actual_anchor hj hi).mp hq' ▸ hj⟩

theorem enumerate_sites (hls : ListsPlan Q ls) :
    ∃ f : Fin (indexed ls).length ≃ Fin P.m,
      ∀ i, Actual Q ((indexed ls).get i) (f i) := by
  let l := indexed ls
  have ha : ListsPlan Q l := indexed_complete hls
  choose f hf using (fun i : Fin l.length => ha.1 (l.get i) (List.get_mem _ _))
  have hinj : Function.Injective f := by
    intro i j h
    have hn : (l.map anchor).Nodup := (indexed_spec ls).1
    have hi : (l.map anchor).get ⟨i.val,by simp⟩ = (l.map anchor).get ⟨j.val,by simp⟩ := by
      simpa using (actual_anchor (hf i) (hf j)).mpr h
    exact Fin.ext (congrArg (fun z : Fin (l.map anchor).length => z.val) (List.nodup_iff_injective_get.mp hn hi))
  have hsur : Function.Surjective f := by
    intro i
    obtain ⟨r,hr,hi⟩ := ha.2 i
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨j,(actual_anchor (hf j) hi).mp rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩,hf⟩

end Reservations.ShiftMachine
