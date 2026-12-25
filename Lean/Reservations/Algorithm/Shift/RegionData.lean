import Shift.RegionProgram

/-! # Canonical representations of cells and lists of cells -/

namespace Reservations.ShiftMachine
open TSPGap Finset

def decode (n : ℕ) (s : Node) := Join.terminals n s
def family (n : ℕ) (L : Nodes) := (L.map (decode n)).toFinset
def Valid (n : ℕ) (A : Node) := A.Sublist (List.range n)
def ValidNodes (n : ℕ) (L : Nodes) := ∀ A ∈ L, Valid n A

variable {n : ℕ} {L : Nodes} {A B : Node} {c : Prices n} {x : Vec n}

lemma mem_decode {v : Fin n} : v ∈ decode n A ↔ v.val ∈ A := by
  simp [decode,Join.terminals]

lemma mem_family {U : Reservations.Piece n} :
    U ∈ family n L ↔ ∃ A ∈ L, decode n A = U := by
  rw [family,List.mem_toFinset,List.mem_map]

lemma decode_mem (n : ℕ) (h : A ∈ L) : decode n A ∈ family n L :=
  mem_family.mpr ⟨_,h,rfl⟩

lemma valid_bound (hA : Valid n A) {v : ℕ} (hv : v ∈ A) : v < n :=
  List.mem_range.mp (List.Sublist.subset hA hv)

lemma subset_iff (hA : Valid n A) :
    subset A B = true ↔ decode n A ⊆ decode n B := by
  have he (l : Node) : l.isEmpty = true ↔ l = [] := by cases l <;> simp
  rw [subset,he,List.filter_eq_nil_iff]
  simp only [Bool.not_eq_true',Bool.not_eq_false,List.contains_iff_mem]
  constructor
  · exact fun h _ hv => mem_decode.mpr (h _ (mem_decode.mp hv))
  · intro h v hv
    let i : Fin n := ⟨v,valid_bound hA hv⟩
    exact mem_decode.mp (h (show i ∈ decode n A from mem_decode.mpr hv))

lemma decode_inj (hA : Valid n A) (hB : Valid n B) (h : decode n A = decode n B) : A = B := by
  have ha := (subset_iff (B := B) hA).mpr h.le
  have hb := (subset_iff (B := A) hB).mpr h.ge
  have hsub {U V : Node} (he : subset U V = true) : U ⊆ V := by
    have he' (l : Node) : l.isEmpty = true ↔ l = [] := by cases l <;> simp
    rw [subset,he',List.filter_eq_nil_iff] at he
    exact fun i hi => List.contains_iff_mem.mp (by simpa using he i hi)
  have hperm := (List.perm_ext_iff_of_nodup (List.nodup_range.sublist hA)
    (List.nodup_range.sublist hB)).mpr (fun _ => ⟨fun h => hsub ha h,fun h => hsub hb h⟩)
  have hp : (List.range n).Pairwise (· ≤ ·) := List.pairwise_lt_range.imp (fun h => le_of_lt h)
  exact hperm.eq_of_pairwise' (hp.sublist hA) (hp.sublist hB)

lemma decoded_mem_iff (hL : ValidNodes n L) (hA : Valid n A) :
    decode n A ∈ family n L ↔ A ∈ L := by
  refine ⟨fun h => ?_,decode_mem n⟩
  obtain ⟨B,hb,he⟩ := mem_family.mp h
  exact decode_inj (hL B hb) hA he ▸ hb

lemma valid_partition (hc : Metric c) (t : ℚ) :
    ValidNodes n (Cells.partition (input c,t)) := by
  intro A hA
  obtain ⟨_,h⟩ := (Cells.partition_spec hc t).2.2 A hA
  exact h.1

lemma partition_mem (hc : Metric c) (t : ℚ) {U : Reservations.Piece n} :
    U ∈ family n (Cells.partition (input c,t)) ↔
      ∃ C : (edgeGraph (RecursiveTSP.Price.low (realCost c) t)).ConnectedComponent, U = compVerts C := by
  rw [mem_family]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨C,hC⟩ := (Cells.partition_spec hc t).2.2 s hs
    exact ⟨C,Finset.ext fun v => mem_decode.trans (hC.2 v)⟩
  · rintro ⟨C,rfl⟩
    obtain ⟨s,hs,hC⟩ := (Cells.partition_spec hc t).2.1 C
    exact ⟨s,hs,Finset.ext fun v => mem_decode.trans (hC.2 v)⟩

lemma partition_cell (hc : Metric c) {d : Bands (realCost c) x} {i : ℤ} {t : ℚ}
    (ht : (t:ℝ) = d.s i) {U : Reservations.Piece n} :
    U ∈ family n (Cells.partition (input c,t)) ↔ d.Cell i U := by
  rw [partition_mem hc,ht]
  rfl

lemma children_mem (hL : ValidNodes n L) {U : Reservations.Piece n} :
    U ∈ family n (children L A) ↔ U ∈ family n L ∧ U ⊆ decode n A := by
  rw [mem_family,mem_family]
  constructor
  · rintro ⟨B,hb,rfl⟩
    obtain ⟨hm,hsub⟩ := List.mem_filter.mp hb
    exact ⟨⟨B,hm,rfl⟩,(subset_iff (hL _ hm)).mp hsub⟩
  · rintro ⟨⟨B,hm,rfl⟩,hsub⟩
    exact ⟨B,List.mem_filter.mpr ⟨hm,(subset_iff (hL _ hm)).mpr hsub⟩,rfl⟩

end Reservations.ShiftMachine
