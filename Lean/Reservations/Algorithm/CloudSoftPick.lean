import CloudSoftOrder
import CloudSoftRoute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering a common anchor for each component -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut Flex Flex.Measure
set_option maxHeartbeats 2100000
set_option maxRecDepth 9100

def endpoint (t : Trail) (C : Cells) (a b : Cell) :=
  !(listedIn t.1.1 C b) && (!(equalCity t.1.1 a b) && !(sees C (path t a b)))
def anchor (t : Trail) (C : Cells) (a : Cell) :=
  !(listedIn t.1.1 C a) && sees t.2 (endpoint t C a)
def start (t : Trail) (C : Cells) := (t.2.filter (anchor t C)).getD 0 []
def rank (t : Trail) (C : Cells) (a u : Cell) :=
  (C.filter fun z => path t a z u).length

noncomputable section
open scoped Classical
variable {n : ℕ} {K C : Cells} {a b u : Cell} {G H : SimpleGraph (Piece n)}
    {E : List Arc} {J D : Finset (Piece n)}
local notation "t₀" => ((n,E),K)

structure Lines (n : ℕ) (E : List Arc) (K : Cells) (H : SimpleGraph (Piece n))
    (J : Finset (Piece n)) : Prop where
  presents : Presents n E H
  read : reads n K = J
  connected : connectedOn H J
  forest : H.IsAcyclic

theorem inside {U : Cell} {L : Cells} (h : U ∈ L) : members n U ∈ reads n L :=
  reads_iff.mpr ⟨U,h,rfl⟩

theorem Lines.included (m : Lines n E K H J) (ha : a ∈ K) : members n a ∈ J :=
  m.read ▸ inside ha

theorem Lines.endpoint_iff (m : Lines n E K H J) (ha : a ∈ K) (hb : b ∈ K)
    (off : members n a ∉ reads n C) :
    endpoint t₀ C a b = true ↔ members n b ∉ reads n C ∧ members n a ≠ members n b ∧
      ∀ i ∈ reads n C, ¬Soft.Avoid H i (members n a) (members n b) := by
  simp only [endpoint,Bool.and_eq_true,sees_iff,not_exists,not_and,Bool.not_eq_true',← Bool.not_eq_true,
    listedIn_iff,← reads_iff,equalCity_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have reach (z) (hz : z ∈ C) : path t₀ a b z = true ↔
      Soft.Avoid H (members n z) (members n a) (members n b) :=
    path_iff m.presents m.read m.connected m.forest (m.included ha) (m.included hb)
      (fun eq => off (eq.symm ▸ inside hz))
  constructor
  · intro no i hi p
    obtain ⟨z,hz,rfl⟩ := reads_iff.mp hi
    exact no z hz ((reach _ hz).mpr p)
  exact fun no z hz p => no _ (inside hz) ((reach _ hz).mp p)

theorem Lines.anchor_iff (m : Lines n E K H J) (ha : a ∈ K) :
    anchor t₀ C a = true ↔ Soft.Anchor H J (reads n C) (members n a) := by
  simp only [anchor,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    listedIn_iff,← reads_iff,sees_iff,Soft.Anchor,and_iff_right (m.included ha)]
  apply and_congr_right
  intro off
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨_,m.included hb,(m.endpoint_iff ha hb off).mp h⟩
  rintro ⟨B,hB,e⟩
  obtain ⟨b,hb,rfl⟩ := reads_iff.mp (m.read.symm ▸ hB)
  exact ⟨b,hb,(m.endpoint_iff ha hb off).mpr e⟩

theorem get_mem {α : Type} {L : List α} {x y : α} (h : x ∈ L) : L.getD 0 y ∈ L := by
  cases L with
  | nil => contradiction
  | cons a L => simp [List.getD_eq_getElem?_getD]

theorem Lines.start_spec (m : Lines n E K H J)
    (existsA : ∃ x, Soft.Anchor H J (reads n C) x) :
    Soft.Anchor H J (reads n C) (members n (start t₀ C)) := by
  obtain ⟨x,hx⟩ := existsA
  obtain ⟨a,ha,rfl⟩ := reads_iff.mp (m.read.symm ▸ hx.1)
  have good := List.mem_filter.mpr ⟨ha,(m.anchor_iff ha).mpr hx⟩
  have hit := List.mem_filter.mp (get_mem (y:=[]) good)
  exact (m.anchor_iff hit.1).mp hit.2

theorem reads_length {L : Cells} (h : (L.map (members n)).Nodup) :
    (reads n L).card = L.length := (List.toFinset_card_of_nodup h).trans (List.length_map _)

theorem Lines.rank_eq (m : Lines n E K H J) (sub : reads n C ⊆ J)
    (nd : (C.map (members n)).Nodup) (ha : Soft.Anchor H J (reads n C) (members n a))
    (hu : members n u ∈ reads n C) :
    rank t₀ C a u = Soft.place H (reads n C) (members n a) (members n u) := by
  let L := C.filter fun z => path t₀ a z u
  have eq : reads n L = Soft.priorSet H (reads n C) (members n a) (members n u) := by
    have r (z) (hz : z ∈ C) : path t₀ a z u = true ↔
        Soft.Avoid H (members n u) (members n a) (members n z) :=
      path_iff m.presents m.read m.connected m.forest ha.1 (sub (inside hz))
        (fun e => ha.2.1 (e.symm ▸ hu))
    ext x
    rw [Soft.priorSet,mem_filter]
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := reads_iff.mp h
      obtain ⟨member,test⟩ := List.mem_filter.mp hz
      exact ⟨inside member,(r _ member).mp test⟩
    rintro ⟨h,p⟩
    obtain ⟨z,hz,rfl⟩ := reads_iff.mp h
    exact inside (List.mem_filter.mpr ⟨hz,(r _ hz).mpr p⟩)
  have no : (L.map (members n)).Nodup :=
    nd.sublist (List.filter_sublist.map _)
  exact (reads_length no).symm.trans (congrArg Finset.card eq)

end
end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.Lines.rank_eq
#print axioms Reservations.Paper.Ribbon.Lines.start_spec
