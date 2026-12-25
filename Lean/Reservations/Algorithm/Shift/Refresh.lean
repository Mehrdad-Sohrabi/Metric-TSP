import Shift.Retained

/-! # Recover exactly the new live cells of a retained removal -/
namespace Reservations.ShiftMachine
open TSPGap Bands Region Finset Classical

def countCities (m : MatrixInput) := Prim.cities (normalize m)
def origin (m : MatrixInput) (a : Event) :=
  Cells.search (m,Column.mu*a.1) ((ends (countCities m) a).1.headD 0)
def group (m : MatrixInput) (a : Event) :=
  children (Cells.partition (m,a.1)) (origin m a)
def dropped (n : ℕ) (t : ℚ) (k : ℕ) (U : Node) (b : Event) :=
  (t == b.1) && decide (k < liveSize n b) &&
    (U == (ends n b).1 || U == (ends n b).2)
def survives (n : ℕ) (t : ℚ) (k : ℕ) (L : List Event) (U : Node) :=
  !(existsHit L (dropped n t k U))
def expanded (m : MatrixInput) (L : List Event) (a : Event) :=
  (group m a).filter (survives (countCities m) a.1 (liveSize (countCities m) a) L)

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hw : x ∈ subtourLP n} {P : Schedules d hw} {R R' : Bands.Region d}
  {s t : Step n} {a b : Event} {L : List Event} {S : Selection d} {U : Node}

lemma count_eq (c : Prices n) : countCities (input c) = n := by
  rw [countCities,normalize_input,Prim.cities_correct]

lemma origin_eq (hc : Metric c) (ha : Carries R s a) (hs : s.Available R) :
    decode n (origin (input c) a) = R.P := by
  have hu := R.mem_children.mp (hs.sub hs.left)
  obtain ⟨v,hv⟩ := hu.1.nonempty
  have hm : v.val ∈ (ends n a).1 := mem_decode.mp (ha.left.symm ▸ hv)
  have hh : (ends n a).1.headD 0 ∈ (ends n a).1 := by
    cases he : (ends n a).1 with
    | nil => exact (List.ne_nil_of_mem hm he).elim
    | cons r rs => exact List.mem_cons_self ..
  let r : Fin n := ⟨_,valid_bound (city_valid n a.2.2.1.1) hh⟩
  have hr : r ∈ R.P := hu.2 (ha.left ▸ (mem_decode.mpr hh : r ∈ decode n (ends n a).1))
  rw [origin,count_eq]
  ext w
  rw [mem_decode,Cells.search_iff hc _ r w,upper_eq ha.1]
  exact ⟨R.upper.absorb hr,R.upper.reach hr⟩

lemma group_spec (hc : Metric c) (ha : Carries R s a) (hs : s.Available R) :
    ValidNodes n (group (input c) a) ∧ family n (group (input c) a) = R.children := by
  have h := make_block hc ha.1 (origin_eq hc ha hs)
  exact ⟨h.nodes,h.child⟩

lemma dropped_iff (ha : Carries R s a) (hb : Carries R' t b) (hU : Valid n U) :
    dropped n a.1 (liveSize n a) U b = true ↔ R.level = R'.level ∧
      volume s < volume t ∧ decode n U ∈ t.ends := by
  have hp : a.1 = b.1 ↔ R.level = R'.level := by
    rw [← Rat.cast_inj (α := ℝ),ha.1,hb.1,d.strict_price.injective.eq_iff]
  have eq (A : Node) (hA : Valid n A) : U = A ↔ decode n U = decode n A :=
    ⟨fun h => congrArg _ h,decode_inj hU hA⟩
  rw [dropped,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,beq_iff_eq,beq_iff_eq,hp,ha.volume_eq,hb.volume_eq,
    eq (ends n b).1 (city_valid ..),eq (ends n b).2 (city_valid ..),hb.left,hb.right]
  simp only [Step.ends,mem_insert,mem_singleton,and_assoc]

lemma same_child {A : Reservations.Piece n} (hA : A ∈ R.children)
    (hB : A ∈ R'.children) (hl : R.level = R'.level) : R = R' := by
  obtain ⟨v,hv⟩ := (R.mem_children.mp hA).1.nonempty
  by_contra h
  exact disjoint_left.mp (Region.disjoint hl h)
    ((R.mem_children.mp hA).2 hv) ((R'.mem_children.mp hB).2 hv)

lemma survives_iff (hr : Retained P S L) (ha : Carries R s a) (hs : s ∈ S R)
    (hU : Valid n U) (hu : decode n U ∈ R.children) :
    survives n a.1 (liveSize n a) L U = true ↔
      decode n U ∈ Schedule.liveAt (R := R) (S R) s := by
  rw [survives,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,existsHit_iff,
    Schedule.liveAt,mem_filter,and_iff_right hu]
  constructor
  · intro h t ht hlt he
    obtain ⟨b,hb,hb'⟩ := hr.complete R t ht
    have hv := (ordered_iff (hr.sub _ hs) (hr.sub _ ht)).mpr hlt
    exact h ⟨b,hb,(dropped_iff ha hb' hU).mpr ⟨rfl,hv,he⟩⟩
  · rintro h ⟨b,hb,hd⟩
    obtain ⟨R',t,ht,hb'⟩ := hr.sound b hb
    obtain ⟨hl,hv,he⟩ := (dropped_iff ha hb' hU).mp hd
    have ht' := ((P.localPlan R').selected t (hr.sub _ ht)).toAvailable
    have eq := same_child hu (ht'.sub (Step.ends_sub ht' he)) hl
    subst R'
    exact h t ht ((ordered_iff (hr.sub _ hs) (hr.sub _ ht)).mp hv) he

theorem expanded_spec (hc : Metric c) (hr : Retained P S L)
    (ha : Carries R s a) (hs : s ∈ S R) :
    ValidNodes n (expanded (input c) L a) ∧
      family n (expanded (input c) L a) = Schedule.liveAt (R := R) (S R) s := by
  obtain ⟨hv,hc'⟩ := group_spec hc ha ((P.localPlan R).selected s (hr.sub _ hs)).toAvailable
  refine ⟨fun _ h => hv _ (List.mem_filter.mp h).1,?_⟩
  rw [expanded,count_eq]
  ext W
  rw [mem_family]
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨hm,h⟩ := List.mem_filter.mp hA
    exact (survives_iff hr ha hs (hv _ hm) (hc' ▸ decode_mem n hm)).mp h
  · intro h
    have hm : W ∈ family n (group (input c) a) := hc'.symm ▸ (mem_filter.mp h).1
    obtain ⟨A,hA,rfl⟩ := mem_family.mp hm
    exact ⟨A,List.mem_filter.mpr ⟨hA,(survives_iff hr ha hs (hv _ hA)
      (mem_filter.mp h).1).mpr h⟩,rfl⟩

end Reservations.ShiftMachine
