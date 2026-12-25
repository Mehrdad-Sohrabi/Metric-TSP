import Shift.Refresh
import Shift.Reorient

/-! # The computed replay of each retained record -/
namespace Reservations.ShiftMachine
open MetricTSP Bands Region Finset Classical

def reapply (p : Raw) (L : List Event) (a : Event) : Record :=
  let live := expanded p.1 L a
  let q := ((p.1,Column.mu*a.1),p.2)
  (live,refit q live (ends (countCities p.1) a))

def replayRow (p : Raw) (L : List Event) (row : Block × State) : Block × State :=
  let left := row.1.2.2.filter (survives (countCities p.1) row.1.1 0 L)
  let active := row.2.2.filter fun r => L.contains (row.1.1,r)
  (row.1,left,active.map fun r => reapply p L (row.1.1,r))

def replayLayout (p : Raw) (data : Layout) (L : List Event) :=
  data.map (replayRow p L)

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {R : Bands.Region d}
  {hw : edgeVec n xs ∈ TSPGap.subtourLP n} {P : Schedules d hw}
  {s t : Step n} {a b : Event} {L : List Event} {S : Selection d} {data : Layout}

lemma replay_events (p : Raw) (hL : L ⊆ historyRows data) :
    b ∈ historyRows (replayLayout p data L) ↔
      ∃ a ∈ L, (a.1,reapply p L a) = b := by
  constructor
  · intro h
    obtain ⟨row,hr,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hr
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr'
    exact ⟨_,List.contains_iff_mem.mp (List.mem_filter.mp hz).2,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨row,hr,h⟩ := List.mem_flatMap.mp (hL ha)
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,hr,rfl⟩,
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨r,List.mem_filter.mpr
        ⟨hr',List.contains_iff_mem.mpr ha⟩,rfl⟩,rfl⟩⟩

structure ReplayInput (c : Prices n) (xs : List ℚ) : Prop where
  pos : 0 < n
  metric : Metric c
  len : xs.length = (edgePairs n).length
  feasible : IsHeldKarpFeasible (edgeVec n xs)

lemma ReplayInput.ready (h : ReplayInput c xs) (ha : Carries R s a) :
    Ready (input c,Column.mu*a.1) R :=
  ⟨⟨h.metric,rfl,upper_eq ha.1⟩,h.pos,h.len,h.feasible⟩

lemma reapply_eq (L : List Event) (ha : Carries R s a) (hb : Carries R s b) :
    reapply (input c,xs) L a = reapply (input c,xs) L b := by
  have hp : a.1 = b.1 := Rat.cast_injective (ha.1.trans hb.1.symm)
  dsimp only [reapply,expanded,group,origin]
  rw [count_eq c,hp,ha.ends_eq hb,ha.volume_eq,hb.volume_eq]

def readRecord (n : ℕ) (r : Record) := interpret n r.1 r.2

def Replayed (R : Bands.Region d) (S : Finset (Step n)) (s t : Step n) :=
  t.live = Schedule.liveAt (R := R) S s ∧ t.Choice R ∧
    t.ends = s.ends ∧ (s.trial (edgeVec n xs)).z ≤ (t.trial (edgeVec n xs)).z

lemma reapply_spec (h : ReplayInput c xs) (hr : Retained P S L) (ha : Carries R s a)
    (hs : s ∈ S R) :
    Replayed R (S R) s (readRecord n (reapply (input c,xs) L a)) := by
  have ht := (P.localPlan R).selected _ (hr.sub R hs)
  obtain ⟨hv,he⟩ := expanded_spec h.metric hr ha hs
  have hsub := (P.localPlan R).enlarge_live (S R) (hr.sub _ hs)
  have hlt : s.live ⊆ family n (expanded (input c) L a) := by rw [he]; exact hsub
  have hrt : family n (expanded (input c) L a) ⊆ R.children := by
    rw [he]; exact filter_subset _ _
  have hq := refit_spec (h.ready ha) ha ht hv hlt hrt
  dsimp only [reapply]
  rw [count_eq]
  exact ⟨he,hq⟩

end Reservations.ShiftMachine
