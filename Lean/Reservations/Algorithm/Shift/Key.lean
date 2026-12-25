import Shift.Mark

/-! # Exact keys, including zero-price labels and absent stages -/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands

def stageMark (n : ℕ) (t : ℚ) (e : Prim.Pair) (A : List Event) :=
  highest (A.map (mark n t e))

def bandValue (s q : ℚ) := if 0 < q then scaleAt s q else 0

abbrev Job := Cells.Query × List Event
def programKey (p : Job) (e : Prim.Pair) : Key :=
  let q := value p.1.1 e
  let t := bandValue p.1.2 q
  let m := stageMark (Cells.count p.1) t e p.2
  (t,m.1,m.2,q)

section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ TSPGap.subtourLP n}
  {P : Schedules d hx} {data : Layout} {t : ℚ} {u v : Fin n}

lemma hit_offdiag {i : Fin P.m} (hi : i ∈ P.hits s(u,v)) : u ≠ v := by
  apply mem_completeEdges_mk.mp
  rcases mem_union.mp (mem_filter.mp hi).2.2 with h|h <;>
    exact cutEdges_subset_edgeFinset'' _ h

lemma stageMark_eq (hr : Coverage P data) (ht : (t:ℝ) = d.band s(u,v)) :
    stageMark n t (u.val,v.val) (historyRows data) = (pace P s(u,v),P.kind s(u,v)) := by
  let A := (historyRows data).map (mark n t (u.val,v.val))
  change highest A = _
  obtain ⟨hmem,hmax⟩ := highest_spec A
  by_cases h : (P.hits s(u,v)).Nonempty
  · let j := (P.hits s(u,v)).max' h
    have hj : j ∈ P.hits s(u,v) := (P.hits s(u,v)).max'_mem h
    obtain ⟨b,hb,hb'⟩ := hr.complete j
    have hm := hmax _ (List.mem_map.mpr ⟨_,hb,rfl⟩)
    rw [mark_eq hb' ht,ite_eq_left hj] at hm
    have hp : (P.live j).card+1 ≤ (highest A).1 := hm
    rcases hmem with he|he
    · rw [he] at hp
      exact (Nat.not_succ_le_zero _ hp).elim
    obtain ⟨a,ha,he⟩ := List.mem_map.mp he
    obtain ⟨i,hi⟩ := hr.sound a ha
    rw [mark_eq hi ht] at he
    split at he <;> rename_i hh
    · have hij : i ≤ j := (P.hits s(u,v)).le_max' i hh
      have eq : i = j := by
        rcases hij.eq_or_lt with heq|hlt
        · exact heq
        have hlt' := live_strict P hlt (equal_region P (hit_offdiag hj) hh hj)
        rw [← he] at hp
        dsimp only at hp
        omega
      rw [← he,eq,pace,Schedules.kind,dite_eq_left h,dite_eq_left h]
    · rw [← he] at hp
      exact (Nat.not_succ_le_zero _ hp).elim
  · rw [pace,Schedules.kind,dite_eq_right h,dite_eq_right h]
    rcases hmem with he|he
    · exact he
    obtain ⟨a,ha,he⟩ := List.mem_map.mp he
    obtain ⟨i,hi⟩ := hr.sound a ha
    rw [mark_eq hi ht,ite_eq_right (fun hh => h ⟨i,hh⟩)] at he
    exact he.symm

end

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {s : ℚ} {data : Layout}

lemma bandValue_eq (hs : (s:ℝ) = d.u) (e : Sym2 (Fin n)) :
    (bandValue s (c e) : ℝ) = d.band e := by
  by_cases h : 0 < c e
  · obtain ⟨i,hi,hlo,hhi⟩ := scale_predecessor hs h
    rw [bandValue,ite_eq_left h,hi]
    exact (d.band_eq.mpr ⟨hlo,hhi⟩).symm
  · have he : ¬ 0 < realCost c e := fun h' => h (Rat.cast_pos.mp h')
    rw [bandValue,ite_eq_right h,band,ite_eq_right he,Rat.cast_zero]

theorem programKey_eq (hc : Metric c) (hs : (s:ℝ) = d.u) (hr : Coverage P data) :
    Evaluates (programKey ((input c,s),historyRows data)) (localKey P) := by
  intro i j
  dsimp only [programKey]
  rw [Cells.count_input,value_correct hc,stageMark_eq hr (bandValue_eq hs s(i,j))]
  dsimp only [readKey,localKey]
  rw [bandValue_eq hs]
  rfl

end Reservations.ShiftMachine
