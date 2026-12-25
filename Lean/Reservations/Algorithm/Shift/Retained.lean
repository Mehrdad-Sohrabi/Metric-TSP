import Shift.Mark
import Reservations.PairPositive

/-!
# Records of retained pairs

A subset of steps can be represented by a list of records in any order.
The lift to all schedules is independent of arbitrary numbering of sites.
For a retained pair the new live set is its whole child group, except
the ends of retained steps with strictly larger live sets.
-/
namespace Reservations.ShiftMachine
open TSPGap Bands Region Finset

def citySet (n : ℕ) (A : Node) := (List.range n).filter (fun v => A.contains v)
def ends (n : ℕ) (a : Event) := (citySet n a.2.2.1.1,citySet n a.2.2.1.2)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hw : x ∈ subtourLP n}
  {R R' : Bands.Region d} {s t : Step n} {a a' : Event} {P : Schedules d hw}
  {data : Layout} {L : List Event}

def Carries (R : Bands.Region d) (s : Step n) (a : Event) :=
  (a.1:ℝ) = d.s R.level ∧ interpret n a.2.1 a.2.2 = s

abbrev Selection (d : Bands c x) := (R : Bands.Region d) → Finset (Step n)

structure Retained (P : Schedules d hw) (S : Selection d) (L : List Event) : Prop where
  sub : ∀ R, S R ⊆ (P.localPlan R).steps
  sound : ∀ a ∈ L, ∃ R, ∃ s ∈ S R, Carries R s a
  complete : ∀ R, ∀ s ∈ S R, ∃ a ∈ L, Carries R s a

lemma Coverage.all (h : Coverage P data) :
    Retained P (fun R => (P.localPlan R).steps) (historyRows data) := by
  refine ⟨fun _ => Subset.rfl,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := h.sound _ ha
    exact ⟨P.site i,P.step i,P.in_plan i,hi⟩
  · intro R s hs
    let z : P.Site := ⟨R,s,hs⟩
    obtain ⟨a,ha,hz⟩ := h.complete (P.enum.symm z)
    unfold Match Schedules.site Schedules.step at hz
    rw [P.enum.apply_symm_apply z] at hz
    exact ⟨a,ha,hz⟩

lemma Coverage.of_all (h : Retained P (fun R => (P.localPlan R).steps) (historyRows data)) :
    Coverage P data := by
  refine ⟨?_,fun i => h.complete _ _ (P.in_plan i)⟩
  intro a ha
  obtain ⟨R,s,hs,hz⟩ := h.sound a ha
  let z : P.Site := ⟨R,s,hs⟩
  refine ⟨P.enum.symm z,?_⟩
  unfold Match Schedules.site Schedules.step
  rw [P.enum.apply_symm_apply z]
  exact hz

lemma city_valid (n : ℕ) (A : Node) : Valid n (citySet n A) := List.filter_sublist

lemma city_eq (n : ℕ) (A : Node) : decode n (citySet n A) = decode n A := by
  ext v
  simp [citySet,mem_decode,v.isLt]

lemma Carries.left (h : Carries R s a) : decode n (ends n a).1 = s.U :=
  (city_eq ..).trans (congrArg Step.U h.2)

lemma Carries.right (h : Carries R s a) : decode n (ends n a).2 = s.V :=
  (city_eq ..).trans (congrArg Step.V h.2)

lemma Carries.ends_eq (h : Carries R s a) (h' : Carries R s a') : ends n a = ends n a' :=
  Prod.ext (decode_inj (city_valid ..) (city_valid ..) (h.left.trans h'.left.symm))
    (decode_inj (city_valid ..) (city_valid ..) (h.right.trans h'.right.symm))

def volume (s : Step n) := (s.live.biUnion id).card

lemma Carries.volume_eq (h : Carries R s a) : liveSize n a = volume s := by
  let l := (List.finRange n).filter (fun v => a.2.1.flatten.contains v.val)
  have he : l.toFinset = decode n a.2.1.flatten := by
    ext v
    simp [l,mem_decode]
  rw [decode_flatten] at he
  have he' : family n a.2.1 = s.live := congrArg Step.live h.2
  rw [he'] at he
  rw [liveSize,← List.map_coe_finRange_eq_range,List.filter_map,List.length_map]
  change l.length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),he]
  rfl

lemma volume_lt (hs : s.Available R) (ht : t.Available R)
    (h : s.live ⊆ t.rest) : volume s < volume t := by
  refine card_lt_card ⟨?_,?_⟩
  · intro u hu
    obtain ⟨A,hA,hu⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨A,t.rest_sub (h hA),hu⟩
  · intro hsub
    obtain ⟨u,hu⟩ := (R.mem_children.mp (ht.sub ht.left)).1.nonempty
    obtain ⟨A,hA,hu'⟩ := mem_biUnion.mp (hsub (mem_biUnion.mpr ⟨_,ht.left,hu⟩))
    have hne : A ≠ t.U := (mem_erase.mp (mem_erase.mp (h hA)).2).1
    exact disjoint_left.mp (R.children_disjoint (hs.sub hA) (ht.sub ht.left) hne) hu' hu

lemma ordered_iff {q : Schedule R R.children} (hs : s ∈ q.steps) (ht : t ∈ q.steps) :
    volume s < volume t ↔ s.live ⊆ t.rest := by
  have ha := (q.selected s hs).toAvailable
  have hb := (q.selected t ht).toAvailable
  refine ⟨fun h => ?_,volume_lt ha hb⟩
  exact (q.order _ hs _ ht (fun he => h.ne (congrArg volume he))).resolve_left
    (fun h' => h.not_ge (volume_lt hb ha h').le)

end Reservations.ShiftMachine
