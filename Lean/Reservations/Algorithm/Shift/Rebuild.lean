import Shift.Replay
import Shift.MoveTime
import Shift.PositiveTime

/-!
# Rebuild the entire priority tree and reservation forest after skipping

The generic routine accepts any subset of the retained records. The
positive part is computed with no external choice of a subset.
-/
namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM Bands

def rerun (q : Cells.Query) (data : Layout) : Bundle :=
  let es := priorityTree (q,historyRows data)
  let tab := labelRows q.1 es data
  (data,es,tab,reserve (es,tab))

def shortened (p : Environment) (data : Layout) (L : List Event) :=
  rerun p.1 (replayLayout (p.1.1,p.2) data L)

def positiveBundle (p : Environment) (data : Layout) :=
  shortened p data (positiveRows (p.1.1,p.2) data)

abbrev trimEnc := encPair envEnc layoutEnc
abbrev changeEnc := encPair trimEnc eventListEnc

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair priorityTree
  labelRows reserve historyRows replayLayout positiveRows

theorem rerun_poly :
    ComputableInPolyTime (fun p : Cells.Query × Layout => rerun p.1 p.2)
      (encPair Cells.queryEnc layoutEnc) bundleEnc := by
  have hq := fst Cells.queryEnc layoutEnc
  have hd := snd Cells.queryEnc layoutEnc
  have ht := priorityTree_poly.comp (hq.prod (historyRows_poly.comp hd))
  have hl := labelRows_poly.comp ((hq.fst'.prod ht).prod hd)
  have hr := reserve_poly.comp (ht.prod hl)
  exact hd.prod (ht.prod (hl.prod hr))

theorem shortened_poly :
    ComputableInPolyTime (fun p : (Environment × Layout) × List Event =>
      shortened p.1.1 p.1.2 p.2) changeEnc bundleEnc := by
  have hp := fst trimEnc eventListEnc
  have hl := snd trimEnc eventListEnc
  have hi := hp.fst'.fst'.fst'.prod hp.fst'.snd'
  have hnew := replayLayout_poly.comp ((hi.prod hl).prod hp.snd')
  exact rerun_poly.comp (hp.fst'.fst'.prod hnew)

theorem positiveBundle_poly :
    ComputableInPolyTime (fun p : Environment × Layout => positiveBundle p.1 p.2)
      trimEnc bundleEnc := by
  have hp := fst envEnc layoutEnc
  have hd := snd envEnc layoutEnc
  have h := positiveRows_poly.comp ((hp.fst'.fst'.prod hp.snd').prod hd)
  exact shortened_poly.comp (id'.prod h)

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {hw : edgeVec n xs ∈ TSPGap.subtourLP n}
  {P : Schedules d hw} {data : Layout} {L : List Event} {S : Selection d}

attribute [local irreducible] priorityTree labelRows reserve historyRows replayLayout

lemma rerun_spec (h : ReplayInput c xs) (hs : (s:ℝ) = d.u) (hr : Coverage P data) :
    ∃ v : Built d h.feasible (rerun (input c,s) data), v.P = P := by
  obtain ⟨T,ht,hg,_⟩ := tree_spec h.pos h.metric hs hr
  obtain ⟨Q,hQ⟩ := make_plan h.metric ht hg hr
  obtain ⟨o,hf,ho⟩ := reserve_spec ht hQ
  exact ⟨⟨P,T,Q,o,hr,ht,hg,hQ,hf,ho⟩,rfl⟩

theorem shortened_spec (h : ReplayInput c xs) (hs : (s:ℝ) = d.u)
    (hr : Retained P S L) (hL : L ⊆ historyRows data) :
    ∃ v : Built d h.feasible (shortened ((input c,s),xs) data L), Replays P S v.P := by
  obtain ⟨P',hrep,hcov⟩ := replay_coverage h hr hL
  obtain ⟨v,hv⟩ := rerun_spec h hs hcov
  exact ⟨v,hv.symm ▸ hrep⟩

theorem positiveBundle_spec (h : ReplayInput c xs) (hs : (s:ℝ) = d.u) (hr : Coverage P data) :
    ∃ v : Built d h.feasible (positiveBundle ((input c,s),xs) data),
      Replays P (positives P) v.P :=
  shortened_spec h hs (positives_spec h hr) (fun _ he => (List.mem_filter.mp he).1)

theorem shortened_machine :
    Machine changeEnc bundleEnc (fun p => shortened p.1.1 p.1.2 p.2) ∧
    ∀ {k : ℕ} (b : Prices k) (ys : List ℚ) (h : ReplayInput b ys)
      (g : Bands (realCost b) (edgeVec k ys)) (a : ℚ), (a:ℝ) = g.u →
      ∀ (Q : Schedules g (Near.feasible_gap h.feasible)) (A : Selection g) (l : List Event),
        Retained Q A l → ∀ u, l ⊆ historyRows u →
          ∃ v : Built g h.feasible (shortened ((input b,a),ys) u l), Replays Q A v.P :=
  ⟨compile shortened_poly,fun _ _ h _ _ hs _ _ _ hr _ hl => shortened_spec h hs hr hl⟩

end Reservations.ShiftMachine
