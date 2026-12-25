import CloudKeepLabels
import Reservations.SiteAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Incoming support from original link volumes

Every entry is counted before clearing links at the root. The marks
are the removed cells eligible as sources and the positive recipients
of the original site schedule. Only membership of a removed cell is
inspected in the latter two lists. -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite HeadSite.Access
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

abbrev FaceValue := (Cell × Cell) × ℚ
abbrev Volumes := List FaceValue
abbrev Marks := Cells × Cells × Cells

def listedIn (n : ℕ) (K : Cells) (D : Cell) :=
  !((K.filter (equalCity n D)).isEmpty)

def usable (n r : ℕ) (P : Marks) (D : Cell) :=
  !(listedIn n P.1 D && (D.contains r || !(listedIn n P.2.1 D)))

def portion (n r : ℕ) (P : Marks) (D : Cell) (q : FaceValue) : ℚ :=
  if equalCity n q.1.1 D && usable n r P q.1.2 then q.2 else 0

def supplement (n r : ℕ) (P : Marks) (D : Cell) (V : Volumes) : ℚ :=
  (V.map (portion n r P D)).sum

def gateAmount (n r : ℕ) (P : Marks) (D : Cell) (V : Volumes) : ℚ :=
  if listedIn n P.1 D && listedIn n P.2.2 D then min 2 (supplement n r P D V) else 0

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {C : ChildTrees d} {M : d.Schedules hx}
    {r : Fin n} {en : Piece n → Prop} {m : Piece n → ℝ}
    {P : Marks} {V : Volumes}

def ListsVolumes (C : ChildTrees d) (V : Volumes) : Prop :=
  ∃ (I : List (Rows C)) (f : Rows C → FaceValue),
    I.Nodup ∧ I.toFinset = univ ∧ V = I.map f ∧
    ∀ i, members n (f i).1.1 = destination C i ∧ members n (f i).1.2 = source C i ∧
      ((f i).2 : ℝ) = HeadSite.volume (adjOf C i.1)

structure Marked (M : d.Schedules hx) (en : Piece n → Prop) (m : Piece n → ℝ)
    (P : Marks) : Prop where
  removed : ∀ D, (∃ E ∈ P.1, members n E = D) ↔ D ∈ M.removals
  sources : ∀ D ∈ M.removals, (∃ E ∈ P.2.1, members n E = D) ↔ en D
  targets : ∀ D ∈ M.removals, (∃ E ∈ P.2.2, members n E = D) ↔ 0 < m D

def offered (C : ChildTrees d) (M : d.Schedules hx) (r : Fin n)
    (en : Piece n → Prop) (m : Piece n → ℝ) (D : Piece n) :=
  if D ∈ M.removals ∧ 0 < m D then min 2 (support C M r en D) else 0

theorem listedIn_iff (n : ℕ) (K : Cells) (D : Cell) :
    listedIn n K D = true ↔ ∃ E ∈ K, members n E = members n D := by
  simp only [listedIn,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff,equalCity_iff,eq_comm (a:=members n D)]
  simp

theorem Marked.usable_iff (h : Marked M en m P) (r : Fin n) (D : Cell) :
    usable n r.val P D = true ↔ ¬withoutPair M r en (members n D) := by
  simp only [usable,withoutPair,Bool.not_eq_true',← Bool.not_eq_true,
    Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,← mem_members (i:=r),
    listedIn_iff,h.removed]
  exact not_congr (and_congr_right fun t => or_congr Iff.rfl (not_congr (h.sources _ t)))

theorem supplement_eq (h : Marked M en m P) (hv : ListsVolumes C V) (r : Fin n) (D : Cell) :
    (supplement n r.val P D V : ℝ) = support C M r en (members n D) := by
  obtain ⟨I,f,nd,all,rfl,good⟩ := hv
  have cast (a : List ℚ) : (a.sum:ℝ) = (a.map ((↑) : ℚ → ℝ)).sum := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih]
  rw [supplement,cast,List.map_map,List.map_map,support_rows,← all,List.sum_toFinset _ nd]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  obtain ⟨u,v,w⟩ := good i
  simp only [Function.comp_apply,portion,Bool.and_eq_true,equalCity_iff,h.usable_iff,u,v,
    apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,w]

theorem gateAmount_eq (h : Marked M en m P) (hv : ListsVolumes C V) (r : Fin n) (D : Cell) :
    (gateAmount n r.val P D V : ℝ) = offered C M r en m (members n D) := by
  have eq : (listedIn n P.1 D && listedIn n P.2.2 D) = true ↔
      members n D ∈ M.removals ∧ 0 < m (members n D) := by
    simp only [Bool.and_eq_true,listedIn_iff,h.removed]
    exact and_congr_right fun t => h.targets _ t
  rw [gateAmount,offered,apply_ite ((↑) : ℚ → ℝ),Rat.cast_min,Rat.cast_ofNat,
    Rat.cast_zero,supplement_eq h hv]
  exact if_congr eq rfl rfl
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.gateAmount_eq
