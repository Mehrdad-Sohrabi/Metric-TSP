import Shift.RegionData

/-! # The generated records represent exactly the mathematical regions -/

namespace Reservations.ShiftMachine
open TSPGap Finset
variable {n : ℕ} {c : Prices n} {x : Vec n}
  {d : Bands (realCost c) x} {s t : ℚ}

structure Describes (b : Block) (R : Bands.Region d) : Prop where
  price : (b.1 : ℝ) = d.s R.level
  parent : decode n b.2.1 = R.P
  nodes : ValidNodes n b.2.2
  child : family n b.2.2 = R.children

lemma upper_eq {i : ℤ} (ht : (t:ℝ) = d.s i) : ((Column.mu * t : ℚ) : ℝ) = d.s (i+1) := by
  rw [Rat.cast_mul,ht,d.succ,Bands.factor]

lemma scale_predecessor (hs : (s:ℝ) = d.u) {q : ℚ} (hq : 0 < q) :
    ∃ i : ℤ, (scaleAt s q : ℝ) = d.s i ∧ d.s i ≤ (q:ℝ) ∧ (q:ℝ) < d.s (i+1) := by
  have hw : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ) := by rw [hs,← Bands.factor]; exact d.hu
  obtain ⟨i,he,hl,hh⟩ := Grid.predecessor (Rat.cast_pos.mpr hq) hw
  have hz (j : ℤ) : d.s j = (s:ℝ) * (Column.mu:ℝ)^j := by
    rw [Bands.s,Bands.factor,hs,mul_comm]
  refine ⟨i,?_,by rw [hz]; exact hl,by rw [hz]; exact hh⟩
  rw [scaleAt,Rat.cast_mul,phase_cast,reduce_correct,hz]
  exact he

lemma scale_sound (hs : (s:ℝ) = d.u) (h : t ∈ scales (input c,s)) :
    ∃ i : ℤ, (t:ℝ) = d.s i := by
  rw [scales,(unique_spec _).2,List.mem_map] at h
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨i,he,_⟩ := scale_predecessor hs (of_decide_eq_true (List.mem_filter.mp hq).2)
  exact ⟨i,he⟩

lemma scale_complete (hc : Metric c) (hs : (s:ℝ) = d.u) (R : Bands.Region d) :
    ∃ t ∈ scales (input c,s), (t:ℝ) = d.s R.level := by
  have hg : ¬ d.F (R.level+1) ⊆ d.F R.level := by
    intro h
    have he := Subset.antisymm h (d.F_mono (show R.level ≤ R.level + 1 by omega))
    have hup := R.upper
    unfold Bands.Cell at hup
    rw [he] at hup
    exact R.not_lower le_rfl hup
  obtain ⟨e,he,he'⟩ := Set.not_subset.mp hg
  obtain ⟨hm,hlt⟩ := mem_filter.mp he
  have hle : d.s R.level ≤ realCost c e := le_of_not_gt (fun h => he' (mem_filter.mpr ⟨hm,h⟩))
  have hp : 0 < c e := Rat.cast_pos.mp ((d.positive _).trans_le hle)
  have hmem : realCost c e ∈ Grid.levels (realCost c) := mem_image_of_mem _ hm
  rw [← levels_eq hc] at hmem
  obtain ⟨q,hq,hq'⟩ := mem_image.mp hmem
  have heq : q = c e := Rat.cast_injective hq'
  subst q
  obtain ⟨i,hval,hlo,hhi⟩ := scale_predecessor hs hp
  have hidx : i = R.level :=
    (d.index_unique (e := e) hlo hhi).symm.trans (d.index_unique hle hlt)
  refine ⟨scaleAt s (c e),?_,hidx ▸ hval⟩
  rw [scales,(unique_spec _).2]
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr
    ⟨List.mem_toFinset.mp hq,decide_eq_true hp⟩,rfl⟩

lemma make_block (hc : Metric c) {R : Bands.Region d} (ht : (t:ℝ) = d.s R.level)
    {P : Node} (hP : decode n P = R.P) :
    Describes (t,P,children (Cells.partition (input c,t)) P) R := by
  have hv := valid_partition hc t
  refine ⟨ht,hP,fun A hA => hv A (List.mem_filter.mp hA).1,?_⟩
  change family n (children (Cells.partition (input c,t)) P) = R.children
  ext U
  rw [children_mem hv,partition_cell hc ht,hP,R.mem_children]

theorem region_sound (hc : Metric c) (hs : (s:ℝ) = d.u)
    {b : Block} (hb : b ∈ regions (input c,s)) :
    ∃ R : Bands.Region d, Describes b R := by
  obtain ⟨t,ht,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨i,hi⟩ := scale_sound hs ht
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hu,hl⟩ := List.mem_filter.mp hP
  have hv := valid_partition hc _ P hu
  have hup : d.Cell (i+1) (decode n P) :=
    (partition_cell hc (upper_eq hi)).mp (decode_mem n hu)
  have hnot : ¬ d.Cell i (decode n P) := by
    rw [← partition_cell hc hi,decoded_mem_iff (valid_partition hc _) hv]
    simpa using hl
  obtain ⟨v,hv⟩ := hup.nonempty
  let C := (edgeGraph (d.F i)).connectedComponentMk v
  have hc' : d.Cell i (compVerts C) := ⟨C,rfl⟩
  have hsub := hc'.mono hup (by omega) (mem_compVerts.mpr rfl) hv
  have hstrict : compVerts C ⊂ decode n P :=
    ⟨hsub,fun h => hnot ((Subset.antisymm hsub h) ▸ hc')⟩
  let R : Bands.Region d := ⟨i,decode n P,hup,compVerts C,hc',hstrict⟩
  exact ⟨R,make_block hc hi rfl⟩

theorem region_complete (hc : Metric c) (hs : (s:ℝ) = d.u) (R : Bands.Region d) :
    ∃ b ∈ regions (input c,s), Describes b R := by
  obtain ⟨t,ht,hi⟩ := scale_complete hc hs R
  have hm := (partition_cell hc (upper_eq hi)).mpr R.upper
  obtain ⟨P,hP,he⟩ := mem_family.mp hm
  have hnot : P ∉ Cells.partition (input c,t) := by
    intro h
    have hcell := (partition_cell hc hi).mp (decode_mem n h)
    exact R.not_lower le_rfl (he ▸ hcell)
  refine ⟨_,List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨P,List.mem_filter.mpr
    ⟨hP,?_⟩,rfl⟩⟩,make_block hc hi he⟩
  simpa using hnot

theorem regions_machine :
    Machine Cells.queryEnc blocksEnc regions ∧
    ∀ {k : ℕ} (b : Prices k), Metric b → ∀ y : Vec k, ∀ g : Bands (realCost b) y,
      ∀ a : ℚ, (a:ℝ) = g.u →
      (∀ block ∈ regions (input b,a), ∃ R : Bands.Region g, Describes block R) ∧
      (∀ R : Bands.Region g, ∃ block ∈ regions (input b,a), Describes block R) :=
  ⟨compile regions_poly,fun _ hb _ _ _ ha =>
    ⟨fun _ h => region_sound hb ha h,region_complete hb ha⟩⟩

end Reservations.ShiftMachine
