import CloudExteriorListing
import CloudExteriorPaint
import Reservations.CloudExteriorProposal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Separate the physical part of a proposal bid from its fields.
The only listed bids needed in the three-color comparison are those
with strictly positive realized reward. -/
namespace Reservations.Exterior.Code
open TSPGap RecursiveTSP.Pricing Finset Exchange Trees Proposals Paper.Proposals Paint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

theorem lift_list {α β ι : Type} [Inhabited α] [DecidableEq ι] {z : List ι}
    {g : α → β} {f : ι → β} {L : List α} (nd : z.Nodup) (eq : L.map g = z.map f) :
    ∃ t : ι → α, z.map t = L ∧ ∀ i ∈ z, g (t i) = f i := by
  induction z generalizing L with
  | nil => exact ⟨fun _ => default,by simpa using eq.symm,by simp⟩
  | cons i z ih =>
    cases L with
    | nil => simp at eq
    | cons x L =>
      obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨hx,eq⟩ := List.cons.inj eq
      obtain ⟨t,ht,ok⟩ := ih nd eq
      let u := Function.update t i x
      have good (j) (hj : j ∈ z) : u j = t j :=
        Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
      refine ⟨u,?_,?_⟩
      · rw [List.map_cons,List.map_congr_left good,ht]
        simp [u]
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · simp [u,hx]
      rw [good j hj,ok j hj]

variable {n : ℕ} {ι : Type} [DecidableEq ι] {c x : Vec n} {r : Fin n}
    {D : Finset ι} {P U V I C : ι → Shore n} {s : ι → ℝ}
    {G : Edges n} {p : ι → Label n}

def weightAt (x : Vec n) (G : Edges n) (P I C U V : ι → Shore n) (s : ι → ℝ) (i : ι) :=
  s i * realizedScore x G (P i) (I i) (C i) (U i) (V i)

def proposalCharge (c x : Vec n) (P U I C : ι → Shore n) (p : ι → Label n) (i : ι) :=
  c (p i) * (1 - (pairSum x (U i) (P i)ᶜ - pairSum x (U i) (I i ∩ C i)))

theorem actual (h : Plan c x r D P U V I C s)
    (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hl : ∀ e ∈ G, ¬e.IsDiag) (ht : ForestAway G r) :
    let w := weightAt x G P I C U V s
    let E := D.filter fun i => 0 < w i
    let A := fun i => pole G (P i) (I i) (U i) (V i)
    ∃ p, Batch x r G E P A I C p ∧ ∀ i ∈ E, w i ≤ proposalCharge c x P A I C p i := by
  intro w E A
  let B : ι → Shore n := fun i => if Occurs G (P i) (I i) (U i) (V i) then V i else U i
  have existsAt (i) (hi : i ∈ E) : proposed G (P i) (I i) (U i) (V i) := by
    by_contra miss
    have hpos := (mem_filter.mp hi).2
    simp [w,weightAt,realizedScore,miss] at hpos
  have sub : E ⊆ D := filter_subset _ _
  have side (i : ι) : A i = U i ∨ A i = V i := flipped .. 
  have hA (i : ι) (hi : i ∈ E) : A i ⊆ P i :=
    (side i).elim (fun h' => h'.symm ▸ h.left i (sub hi)) (fun h' => h'.symm ▸ h.right i (sub hi))
  have hB (i : ι) (hi : i ∈ E) : B i ⊆ P i := by
    unfold B; split; exacts [h.right _ (sub hi),h.left _ (sub hi)]
  have hsep (i : ι) (hi : i ∈ E) : Disjoint (B i) (A i) := by
    unfold B A pole
    split; exacts [(h.sep _ (sub hi)).symm,h.sep _ (sub hi)]
  have ho (i : ι) (hi : i ∈ E) : Occurs G (P i) (I i) (A i) (B i) := by
    unfold B A pole
    split
    · assumption
    exact (existsAt i hi).resolve_left (by assumption)
  have hw : Witnesses x r E P I :=
    ⟨fun i hi => h.witness.region i (sub hi),
      fun i hi j hj => h.witness.nested i (sub hi) j (sub hj),
      fun i hi => h.witness.side i (sub hi),
      fun i hi j hj => h.witness.decideCell i (sub hi) j (sub hj)⟩
  have hh : Hierarchy E P A := by
    refine ⟨hA,fun i hi j hj hne => ?_⟩
    rcases hw.nested i hi j hj hne with apart|lt|gt
    · exact .inl apart
    · exact .inr (.inl ⟨lt,h.laminar j (sub hj) i (sub hi) lt _ (side i)⟩)
    exact .inr (.inr ⟨gt,h.laminar i (sub hi) j (sub hj) gt _ (side j)⟩)
  have hp (i : ι) : ∃ e : Label n, i ∈ E → e ∈ G ∧ e ∈ inner (P i) (A i) ∧
      ∀ f ∈ G, f ∈ inner (P i ∪ I i) (A i) → f = e := by
    by_cases hi : i ∈ E
    swap
    · exact ⟨s(r,r), fun h' => (hi h').elim⟩
    have hi' := hw.side i hi
    obtain ⟨e,he⟩ := (ho i hi).propose ht hi'.off (h.free _ (sub hi)) hi'.root (hA i hi)
      (hB i hi) (hsep i hi)
    exact ⟨e,fun _ => he⟩
  choose p hp' using hp
  have batch : Batch x r G E P A I C p := by
    refine ⟨hg,hl,hh,hw,fun i hi => h.free i (sub hi),fun i hi => (ho i hi).inside,
      fun i hi => (ho i hi).join (hB i hi) (hw.side i hi).off,
      fun i hi => (hp' i hi).1,fun i hi => (hp' i hi).2.1,
      fun i hi => (ho i hi).one,fun i hi => (ho i hi).outerOne,
      fun i hi => (hp' i hi).2.2,?_,?_⟩
    · exact fun i hi => ht _ (hp' i hi).1 (free_inside (h.free _ (sub hi))
        (mem_inter.mp (hp' i hi).2.1).2)
    exact fun i hi j hj lt meet hne => h.above i (sub hi) j (sub hj) lt meet hne _ (side j)
  refine ⟨p,batch,fun i hi => ?_⟩
  let z := 1 - (pairSum x (A i) (P i)ᶜ - pairSum x (A i) (I i ∩ C i))
  have eq : w i = s i * max 0 z := by
    simp only [w,weightAt,realizedScore,existsAt i hi,ite_true,reward,z,A]
  have hz : 0 < z := by
    by_contra! lo
    have pos := (mem_filter.mp hi).2
    rw [eq,max_eq_left lo,mul_zero] at pos
    exact (lt_irrefl _ pos)
  rw [eq,max_eq_right hz.le]
  exact mul_le_mul_of_nonneg_right (h.floor _ (sub hi) _ (side i) _ (hp' i hi).2.1) hz.le

theorem degree (b : Batch x r G D P U I C p) :
    ∀ i ∈ D, (D.filter (Clash P U C p i)).card ≤ 2 := by
  have h := b.hierarchy
  have ne := b.witness.region
  have hp := b.edge
  have hi := b.link
  have hout := b.exit
  intro i hid
  let B := D.filter (fun j => P j = C i)
  let H := D.filter (fun j => p j ∈ outer (P i) (U i))
  have hB : B.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have he := hj'.trans hk'.symm
    by_contra hne
    rcases h.apart j hj k hk hne with ha | ⟨ha,_⟩ | ⟨ha,_⟩
    · obtain ⟨v,hv⟩ := ne j hj
      exact disjoint_left.mp ha hv (he ▸ hv)
    · exact ha.2 (le_of_eq he)
    exact ha.2 (le_of_eq he.symm)
  have hH : H.card ≤ 1 := by
    have ho := hout i hid
    unfold count at ho
    obtain ⟨e,he⟩ := Multiset.card_eq_one.mp ho
    have hf : ∀ j ∈ H, p j = e := by
      intro j hj
      obtain ⟨hj,hf⟩ := mem_filter.mp hj
      have h' := Multiset.mem_filter.mpr ⟨hp j hj,hf⟩
      rw [he] at h'
      exact Multiset.mem_singleton.mp h'
    exact card_le_one.mpr fun j hj k hk => marked_injective h hi (mem_filter.mp hj).1
      (mem_filter.mp hk).1 ((hf j hj).trans (hf k hk).symm)
  have hs : D.filter (Clash P U C p i) ⊆ B ∪ H := by
    intro j hj
    obtain ⟨hj,_,hj'⟩ := mem_filter.mp hj
    exact mem_union.mpr (hj'.imp (fun hh => mem_filter.mpr ⟨hj,hh⟩)
      (fun hh => mem_filter.mpr ⟨hj,hh⟩))
  exact (card_le_card hs).trans ((card_union_le B H).trans (by omega))

theorem best (D : Finset ι) (w : ι → ℝ) (col : ι → Fin 3) :
    ∃ a : Fin 3, (∑ i ∈ D, w i) / 3 ≤ ∑ i ∈ D.filter (fun i => col i = a), w i := by
  let t := fun a => ∑ i ∈ D.filter (fun i => col i = a), w i
  have total : ∑ a, t a = ∑ i ∈ D, w i := by
    simp only [t,sum_filter]
    rw [sum_comm]
    simp
  obtain ⟨a,_,hi⟩ := univ.exists_max_image t univ_nonempty
  have le := sum_le_sum hi
  rw [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  norm_num only [Nat.cast_ofNat] at le
  exact ⟨a,(div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (le.trans_eq (mul_comm _ _))⟩

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.actual
#print axioms Reservations.Exterior.Code.degree
