import Reservations.SpokeAdvanceRotationRoute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Simultaneous reverse choices, one per level and top piece. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
open Route
variable {Z A : Piece (n+1)} {h : ℝ} {e : Label (n+1)}
  {S : Finset (Fin L.m)} {F' : Fin L.m → Piece (n+1)}

theorem shores (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
    (j : Fin B.sites.card) {X Y : Piece (n+1)}
    (hu : Joined ((B.family full).previous j) (L.U (B.pick j)))
    (hv : Joined ((B.family full).previous j) (L.V (B.pick j)))
    (hx : Joined ((B.family full).previous j) X)
    (hy : Joined ((B.family full).previous j) Y)
    (contacts : ∀ A ∈ L.finalContactsAt (B.pick j) (L.V (B.pick j)), A ⊆ Y)
    (mate : (B.first full j).A ⊆ X)
    (between : Links X Y (B.edge (B.pick j))) :
    (family B full).Crossing j := by
  let N := (family B full).frame j
  have sub : ∀ f ∈ (B.family full).previous j, f ∈ N :=
    fun _ h => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))
  have pair : W.plan.a (B.pick j) ∈ N :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))))
  have fixed : B.leftLink full j ∈ N := Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
  have pp := W.plan.pair (B.pick j)
  rw [W.left,W.right] at pp
  have partners := joined_union_link (joined_mono hu sub) (joined_mono hv sub) pair pp
  have tube : Joined N ((L.U (B.pick j) ∪ L.V (B.pick j)) ∪ X) := by
    apply joined_union_link partners (joined_mono hx sub) fixed
    obtain ⟨u,hu,x,hx,h⟩ := anchor_to (B.first full j) mate
    exact ⟨u,mem_union_left _ hu,x,hx,h⟩
  refine ⟨_,_,tube,joined_mono hy sub,?_,?_,?_⟩
  · obtain ⟨v,hv,y,hy,h⟩ := anchor_to (B.second full j) (contacts _ (B.second full j).final)
    exact ⟨v,mem_union_left _ (mem_union_right _ hv),y,hy,h⟩
  · obtain ⟨x,hx,y,hy,h⟩ := between
    exact ⟨x,mem_union_right _ hx,y,hy,h⟩
  intro f hf
  change f ∈ L.finalLabels (B.pick j) (L.V (B.pick j)) at hf
  obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
  obtain ⟨v,hv,y,hy,h⟩ := (mem_filter.mp (mem_inter.mp hf).1).2
  exact ⟨v,mem_union_left _ (mem_union_right _ hv),y,contacts _ hA hy,h⟩

structure RightBatch (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ)
    (F : Fin L.m → Piece (n+1)) : Prop where
  band : h ∈ Set.Ioc 0 0.07204
  ready : ∀ i ∈ S, RightReady L i h (F i)
  good : ∀ i ∈ S, farClass L i
  separate : ∀ i ∈ S, ∀ j ∈ S, i < j → (L.site i).level = (L.site j).level → F i ≠ F j

namespace RightBatch
variable (R : RightBatch W S h F') (hT : Bands.Greedy L.priorityKey T)
  (full : ∀ R, (L.localPlan R).Full)

def edge (i : Fin L.m) : Label (n+1) :=
  if hi : i ∈ S then ((R.ready i hi).pick W hT (R.good _ hi) (full _) R.band).choose
  else W.plan.a i

theorem chosen (hi : i ∈ S) :
    R.edge hT full i ∈ eligible W i h (F' i) ∧ FitsRight W i h (F' i) (R.edge hT full i) := by
  rw [edge,dite_eq_left hi]
  exact ((R.ready i hi).pick W hT (R.good _ hi) (full _) R.band).choose_spec

theorem separate_edge {i j : Fin L.m} (hi : i ∈ S) (hj : j ∈ S) (lt : i < j)
    {f : Label (n+1)} (hf : f ∈ Route.retained W i h ∪ eligible W i h (F' i)) :
    f ≠ R.edge hT full j :=
  fun eq => disjoint_left.mp (RightReady.order lt R.band (R.ready i hi) (R.ready j hj)
    (R.separate i hi j hj lt)) hf (eq.symm ▸ (R.chosen hT full hj).1)

def select : Selection W where
  sites := S
  edge := R.edge hT full
  inc := R.good
  present := fun _ hi => Route.allowed (mem_union_right _ (R.chosen hT full hi).1)
  final := fun i hi => (R.ready i hi).endpoints (R.chosen hT full hi).1
  distinct := by
    intro i hi j hj e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (R.separate_edge hT full hi hj lt (mem_union_right _ (R.chosen hT full hi).1) e).elim
    · exact eq
    exact (R.separate_edge hT full hj hi gt (mem_union_right _ (R.chosen hT full hj).1) e.symm).elim

theorem prior (j : Fin S.card) :
    let i := (R.select hT full).pick j
    ∀ e ∈ Route.retained W i h ∪ (eligible W i h (F' i)).erase (R.edge hT full i),
      e ∈ ((R.select hT full).family full).previous j := by
  intro i e he
  have hi : i ∈ S := (R.select hT full).mem j
  have hm : e ∈ Route.retained W i h ∪ eligible W i h (F' i) :=
    union_subset_union (Subset.refl _) (erase_subset ..) he
  apply (R.select hT full).before_edge full j (Route.allowed hm)
  intro k hk lt
  rcases lt.eq_or_lt with eq|lt
  · subst k
    change e ≠ R.edge hT full i
    rcases mem_union.mp he with h₁|h₁
    · exact fun eq => disjoint_left.mp (Route.apart W i h (F' i)) h₁
        (eq.symm ▸ (R.chosen hT full hi).1)
    exact (mem_erase.mp h₁).1
  exact R.separate_edge hT full hi hk lt hm

theorem passes : Passes (R.select hT full) full := by
  intro j
  let i := (R.select hT full).pick j
  have hi : i ∈ S := (R.select hT full).mem j
  have sub := R.prior hT full j
  have sub' : ∀ e ∈ (Route.retained W i h).val, e ∈ ((R.select hT full).family full).previous j :=
    fun e he => sub e (mem_union_left _ he)
  have hu := end_joined W hT (R.ready i hi).plain R.band
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  have hv := end_joined W hT (R.ready i hi).plain R.band
    (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨X,Y,x,y,p,k,l⟩ := (R.chosen hT full hi).2
  exact shores (R.select hT full) full j (joined_mono hu sub')
    (joined_mono hv sub') (joined_mono x sub) (joined_mono y sub)
    p (k _) l

end RightBatch
end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.RightBatch.passes
