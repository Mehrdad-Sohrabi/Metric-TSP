import Shift.Events

/-! # Recover the local stage and the attachment class for each label -/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands

abbrev Mark := ℕ × ℕ
def liveSize (n : ℕ) (a : Event) :=
  ((List.range n).filter fun v => a.2.1.flatten.contains v).length

def cross (A : Node) (e : Prim.Pair) :=
  (A.contains e.1 && !(A.contains e.2)) || (A.contains e.2 && !(A.contains e.1))

def detects (t : ℚ) (e : Prim.Pair) (a : Event) :=
  (t == a.1) && (cross a.2.2.1.1 e || cross a.2.2.1.2 e)

def classOf (e : Prim.Pair) (p : Proposal) :=
  if between p.1.1 p.1.2 e then 0 else if between p.1.2 p.2.flatten e then 1 else 2

def mark (n : ℕ) (t : ℚ) (e : Prim.Pair) (a : Event) : Mark :=
  if detects t e a then (liveSize n a + 1,classOf e a.2.2) else (0,0)

def highest (l : List Mark) :=
  (l.insertionSort (fun a b => b.1 ≤ a.1)).headD (0,0)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {t : ℚ}
  {hx : x ∈ TSPGap.subtourLP n}
  {P : Schedules d hx} {i : Fin P.m} {a : Event} {u v : Fin n}

lemma liveSize_eq (ha : Match P a i) : liveSize n a = (P.live i).card := by
  let l := (List.finRange n).filter (fun v => a.2.1.flatten.contains v.val)
  have h : l.toFinset = decode n a.2.1.flatten := by
    ext v
    simp [l,mem_decode]
  rw [decode_flatten] at h
  have he : family n a.2.1 = (P.step i).live := congrArg Bands.Region.Step.live ha.2
  rw [he] at h
  rw [liveSize,← List.map_coe_finRange_eq_range,List.filter_map,List.length_map]
  change l.length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),h]
  rfl

lemma cross_iff (A : Node) (u v : Fin n) :
    cross A (u.val,v.val) = true ↔ s(u,v) ∈ cutEdges (decode n A) := by
  simp only [cross,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem,mem_cutEdges_pair,mem_decode]

lemma detects_iff (ha : Match P a i) (ht : (t:ℝ) = d.band s(u,v)) :
    detects t (u.val,v.val) a = true ↔ i ∈ P.hits s(u,v) := by
  have hu : decode n a.2.2.1.1 = P.U i := congrArg Bands.Region.Step.U ha.2
  have hv : decode n a.2.2.1.2 = P.V i := congrArg Bands.Region.Step.V ha.2
  simp only [detects,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,cross_iff,hu,hv,
    Schedules.hits,mem_filter,mem_univ,true_and,Schedules.touches,mem_union,← ht,← ha.1,
    Rat.cast_inj]

lemma classOf_eq (ha : Match P a i) (u v : Fin n) :
    classOf (u.val,v.val) a.2.2 = P.kindAt i s(u,v) := by
  have hu : decode n a.2.2.1.1 = P.U i := congrArg Bands.Region.Step.U ha.2
  have hv : decode n a.2.2.1.2 = P.V i := congrArg Bands.Region.Step.V ha.2
  have hc : decode n a.2.2.2.flatten = P.C i := by
    rw [decode_flatten]
    exact congrArg (fun z : Bands.Region.Step n => z.C.biUnion id) ha.2
  simp only [classOf,between_iff,hu,hv,hc,Schedules.kindAt]

lemma mark_eq (ha : Match P a i) (ht : (t:ℝ) = d.band s(u,v)) :
    mark n t (u.val,v.val) a = if i ∈ P.hits s(u,v)
      then ((P.live i).card+1,P.kindAt i s(u,v)) else (0,0) := by
  simp only [mark,detects_iff ha ht,liveSize_eq ha,classOf_eq ha]

lemma highest_spec (l : List Mark) :
    (highest l = (0,0) ∨ highest l ∈ l) ∧ ∀ z ∈ l, z.1 ≤ (highest l).1 := by
  let rel := fun a b : Mark => b.1 ≤ a.1
  let _ : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans Mark rel := ⟨fun _ _ _ huv hvw => le_trans hvw huv⟩
  have hp := List.perm_insertionSort rel l
  have hs := List.pairwise_insertionSort rel l
  change ((l.insertionSort rel).headD (0,0) = (0,0) ∨ (l.insertionSort rel).headD (0,0) ∈ l)
    ∧ ∀ z ∈ l, z.1 ≤ ((l.insertionSort rel).headD (0,0)).1
  cases he : l.insertionSort rel with
  | nil =>
    rw [he] at hp
    rw [hp.symm.eq_nil]
    simp
  | cons m ms =>
    rw [he] at hp hs
    refine ⟨.inr (hp.mem_iff.mp (List.mem_cons_self ..)),fun a ha => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mpr ha) with rfl | h
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 a h

end Reservations.ShiftMachine
