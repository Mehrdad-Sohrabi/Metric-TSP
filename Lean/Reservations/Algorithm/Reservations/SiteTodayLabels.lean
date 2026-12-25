import Reservations.CloudWallKeys
import Reservations.SiteTodayNetwork
/-!
# Implementing spokes by cheapest actual labels (§11)

Two distinct incidences at a level cannot name the same physical
label. The final endpoint identifies the charged child and the
removed endpoint identifies the unique site. We use one representative
per band cell as the contact identifier, even for nonsingleton cells.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Board
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget
set_option maxHeartbeats 2900000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} (A : Board L j)
  {K U V : Piece n} {t h : ℝ} {i k : Fin L.m} {e f : Edge L}

theorem cell (he : e ∈ A.P.contacts) : d.Cell j e.2 := by
  rw [← A.level e.1 (A.P.mem_contacts.mp he).1]
  exact ((L.site e.1).mem_children.mp ((L.localPlan _).final_sub (A.stays _ he))).1

theorem end_cell (hi : i ∈ A.P.sites) : d.Cell j (A.P.B i) := by
  have h := ((L.site i).mem_children.mp (L.removal_parent i (A.P.ends i hi).mem.2)).1
  rwa [A.level _ hi] at h

theorem separate (he : e ∈ A.P.contacts) (hi : i ∈ A.P.sites) :
    Disjoint e.2 (A.P.B i) := by
  apply (A.cell he).separate (A.end_cell hi)
  intro eq
  exact final_away (A.stays e he) i (by rw [eq];exact (A.P.ends _ hi).mem.2)

theorem away (w : Band d j t) (z : Located L j t K) (hi : i ∈ A.P.sites) :
    Disjoint (A.P.B i) K := by
  apply (z.free w (w.active (A.level i hi))).mono_left
  rcases A.P.ends i hi with ⟨_,e⟩|⟨_,e⟩
  · rw [e];exact subset_union_right
  rw [e];exact subset_union_left

theorem endpoints (he : e ∈ A.P.contacts) :
    ∃ p : Fin n × Fin n, p.1 ∈ e.2 ∧ p.2 ∈ A.P.B e.1 ∧
      c s(p.1,p.2) = L.contactCost e.1 (A.P.B e.1) e.2 ∧
      d.s j ≤ c s(p.1,p.2) ∧ c s(p.1,p.2) < d.s (j+1) := by
  obtain ⟨hi,hv⟩ := A.P.mem_contacts.mp he
  obtain ⟨a,ha,eq,_,lo,up⟩ := contact_min (A.P.ends _ hi).mem.2
    (A.P.sub _ hi hv) (A.P.adjacent _ hi _ hv)
  obtain ⟨p,hp,q,hq,rfl⟩ := (mem_filter.mp (mem_inter.mp ha).1).2
  unfold Bands.Schedules.price at lo
  rw [A.level _ hi] at lo up
  exact ⟨(q,p),hq,hp,by dsimp;rw [Sym2.eq_swap];exact eq.symm,
    by dsimp; rw [Sym2.eq_swap]; exact lo,by dsimp; rw [Sym2.eq_swap]; exact up⟩

variable [NeZero n]

def targets (e : Edge L) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ∈ e.2 ∧ p.2 ∈ A.P.B e.1 ∧
      c s(p.1,p.2) = L.contactCost e.1 (A.P.B e.1) e.2 ∧
      d.s j ≤ c s(p.1,p.2) ∧ c s(p.1,p.2) < d.s (j+1)

theorem targets_nonempty (he : e ∈ A.P.contacts) : (A.targets e).Nonempty := by
  obtain ⟨p,hp⟩ := A.endpoints he
  exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩

def point (e : Edge L) : Fin n × Fin n :=
  if he : e ∈ A.P.contacts then
    (exists_min_image _ (fun p : Fin n × Fin n => toLex p) (A.targets_nonempty he)).choose
  else (0,0)

theorem point_choice (he : e ∈ A.P.contacts) : A.point e ∈ A.targets e ∧
    ∀ p ∈ A.targets e, toLex (A.point e) ≤ toLex p := by
  rw [point,dite_eq_left he]
  exact (exists_min_image _ (fun p : Fin n × Fin n => toLex p) (A.targets_nonempty he)).choose_spec

theorem point_eq (he : e ∈ A.P.contacts) {p : Fin n × Fin n} (hp : p ∈ A.targets e)
    (first : ∀ y ∈ A.targets e, toLex p ≤ toLex y) : A.point e = p :=
  congrArg ofLex (le_antisymm ((A.point_choice he).2 p hp) (first _ (A.point_choice he).1))

def label (e : Edge L) := s((A.point e).1,(A.point e).2)

theorem point_spec (he : e ∈ A.P.contacts) :
    (A.point e).1 ∈ e.2 ∧ (A.point e).2 ∈ A.P.B e.1 ∧
      c (A.label e) = L.contactCost e.1 (A.P.B e.1) e.2 ∧
      d.s j ≤ c (A.label e) ∧ c (A.label e) < d.s (j+1) := by
  exact (mem_filter.mp (A.point_choice he).1).2

theorem exact_price (he : e ∈ A.P.contacts) :
    Windows.clipped d (A.label e) = Windows.floorPrice d j * (1 + A.premium e) := by
  obtain ⟨_,_,eq,lo,up⟩ := A.point_spec he
  rw [Windows.clipped,d.adjusted_edge lo up,premium,contactPremium,Bands.Schedules.price,
    A.level _ (A.P.mem_contacts.mp he).1,eq]
  rfl

theorem identified (he : e ∈ A.P.contacts) (hf : f ∈ A.P.contacts)
    (eq : A.label e = A.label f) : e = f := by
  obtain ⟨p,q,_⟩ := A.point_spec he
  obtain ⟨r,s,_⟩ := A.point_spec hf
  have hi := (A.P.mem_contacts.mp he).1
  have hk := (A.P.mem_contacts.mp hf).1
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,_⟩
  · have same : A.P.B e.1 = A.P.B f.1 := by
      by_contra ne
      exact disjoint_left.mp ((A.end_cell hi).separate (A.end_cell hk) ne) q (by rw [b];exact s)
    refine Prod.ext (L.no_repeat (A.P.ends _ hi).mem.2 ?_) ?_
    · rw [same];exact (A.P.ends _ hk).mem.2
    by_contra ne
    exact disjoint_left.mp ((A.cell he).separate (A.cell hf) ne) p (by rw [a];exact r)
  exact (disjoint_left.mp (A.separate he hk) p (by rw [a];exact s)).elim

/-- Evaluation at an actual label is independent of which proof of
membership was used to recover its incidence. -/
def read {α : Type} [Inhabited α] (g : Edge L → α) (a : Label n) : α :=
  if h : a ∈ A.P.contacts.image A.label then g (mem_image.mp h).choose else default

theorem read_label {α : Type} [Inhabited α] (g : Edge L → α) (he : e ∈ A.P.contacts) :
    A.read g (A.label e) = g e := by
  have H := mem_image_of_mem A.label he
  rw [read,dite_eq_left H]
  exact congrArg g (A.identified (mem_image.mp H).choose_spec.1 he (mem_image.mp H).choose_spec.2)

def name (V : Piece n) : Fin n := if h : V.Nonempty then V.min' h else 0

theorem name_mem (hv : V.Nonempty) : name V ∈ V := by
  rw [name,dite_eq_left hv]
  exact V.min'_mem hv

theorem named (he : e ∈ A.P.contacts) : vertex d j (name e.2) = e.2 :=
  vertex_eq (A.cell he) (name_mem (A.cell he).nonempty)

def mark := A.read (fun e => name e.2)

theorem mark_label (he : e ∈ A.P.contacts) :
    vertex d j (A.mark (A.label e)) = e.2 := by rw [mark,A.read_label _ he,A.named he]

theorem mark_eq (he : e ∈ A.P.contacts) (hf : f ∈ A.P.contacts) :
    A.mark (A.label e) = A.mark (A.label f) ↔ e.2 = f.2 := by
  refine ⟨fun h => by rw [← A.mark_label he,← A.mark_label hf,h],fun h => ?_⟩
  rw [mark,A.read_label _ he,A.read_label _ hf,h]

theorem crosses (he : e ∈ A.P.contacts) (hf : f ∈ A.P.contacts) :
    A.label e ∈ cutEdges f.2 ↔ A.mark (A.label e) = A.mark (A.label f) := by
  rw [A.mark_eq he hf,label,mem_cutEdges_pair]
  have hp := (A.point_spec he).1
  have hq := (A.point_spec he).2.1
  have off := disjoint_left.mp (A.separate hf (A.P.mem_contacts.mp he).1).symm hq
  constructor
  · rintro (⟨h,_⟩|⟨h,h'⟩)
    · by_contra ne
      exact disjoint_left.mp ((A.cell he).separate (A.cell hf) ne) hp h
    · exact (off (by assumption)).elim
  intro h
  exact Or.inl ⟨h ▸ hp,off⟩

end Reservations.Assembly.Discount.Cutoff.Board
#print axioms Reservations.Assembly.Discount.Cutoff.Board.identified
#print axioms Reservations.Assembly.Discount.Cutoff.Board.crosses

#print axioms Reservations.Assembly.Discount.Cutoff.Board.point_eq
