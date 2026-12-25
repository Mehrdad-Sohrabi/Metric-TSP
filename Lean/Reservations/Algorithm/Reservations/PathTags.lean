import Reservations.PathRoles

/-!
# Deriving the triangle prices from original labels
Prescribed edges have one price per path position. Connection prices are
constant on contracted classes. The minimum premium at a witness is
computed over all incident soft edges and the stop price ρ.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1600000

variable {P : Problem} {L : Layout P} {i j k : P.Vertex}

def incident (e : P.Soft) (i : P.Vertex) := e.val.1 = i.val ∨ e.val.2 = i.val

def quotes (price : P.Soft → ℝ) (i : P.Vertex) :=
  insert ρ ((univ.filter fun e => incident e i).image price)

def minimum (price : P.Soft → ℝ) (i : P.Vertex) :=
  (quotes price i).min' (insert_nonempty _ _)

def bonusRate (L : Layout P) (tag : ℕ → ℝ) (price : P.Soft → ℝ) (i : P.Vertex) :=
  max 0 (tag (L.slot i.val) - minimum price i)

theorem minimum_le {price : P.Soft → ℝ} {e : P.Soft} (hi : incident e i) :
    minimum price i ≤ price e :=
  Finset.min'_le (quotes price i) (price e) (mem_insert_of_mem (mem_image_of_mem price (show e ∈ univ.filter (fun e : P.Soft => incident e i) from mem_filter.mpr ⟨mem_univ _,hi⟩)))

theorem owner_incident (L : Layout P) (e : P.Soft) : incident e (L.owner e) := by
  unfold incident Layout.owner
  split <;> simp

structure Tags (L : Layout P) where
  w : P.Vertex → ℝ
  tag : ℕ → ℝ
  price : P.Soft → ℝ
  mass : P.Soft → ℝ
  connect : ℕ → ℕ → ℝ
  w_range : ∀ i, 0 ≤ w i ∧ w i ≤ fh
  tag_range : ∀ j, 0 ≤ tag j ∧ tag j ≤ ρ
  price_range : ∀ e, 0 ≤ price e ∧ price e ≤ ρ
  connect_range : ∀ i j, 0 ≤ connect i j ∧ connect i j ≤ ρ
  symmetric : ∀ i j, connect i j = connect j i
  self : ∀ i, connect i i = 0
  contracted : ∀ i j, P.hard i j → ∀ k, connect i k = connect j k
  weight : ∀ i : P.Vertex,
    P.weight i.val = test (w i) (tag (L.slot i.val)) (bonusRate L tag price i)
  penalty : ∀ e : P.Soft,
    P.fee e = μ*mass e + (if price e = minimum price (L.owner e) then
      bonus (w (L.owner e)) (bonusRate L tag price (L.owner e)) else 0)

namespace Tags
variable (g : Tags L)

def gain (i) := bonusRate L g.tag g.price i
def conn (e : P.Soft) := g.connect e.val.1 e.val.2

theorem minimum_range (i : P.Vertex) : 0 ≤ minimum g.price i ∧ minimum g.price i ≤ ρ := by
  refine ⟨?_,min'_le _ _ (mem_insert_self _ _)⟩
  unfold minimum
  refine Finset.le_min' _ _ 0 (fun b hb => ?_)
  rcases mem_insert.mp hb with rfl|hb
  · exact rho_nn
  obtain ⟨e,_,rfl⟩ := mem_image.mp hb
  exact (g.price_range e).1

theorem gain_range (i) : 0 ≤ g.gain i ∧ g.gain i ≤ ρ := by
  refine ⟨le_max_left _ _,max_le rho_nn ?_⟩
  exact (sub_le_self _ (g.minimum_range i).1).trans (g.tag_range _).2

theorem minimum_plus (i) : minimum g.price i ≤ ρ-g.gain i := by
  unfold gain bonusRate
  have h := g.minimum_range i
  have h' := g.tag_range (L.slot i.val)
  rcases le_total 0 (g.tag (L.slot i.val)-minimum g.price i) with hh|hh
  · rw [max_eq_right hh]; linarith
  · rw [max_eq_left hh]; linarith

theorem E_nn (i) : 0 ≤ bonus (g.w i) (g.gain i) :=
  mul_nonneg (sub_nonneg.mpr ((g.w_range i).2.trans fh_lt.le)) (g.gain_range i).1

theorem penalty_bound (e : P.Soft) :
    P.fee e ≤ μ*g.mass e + (if g.price e ≤ ρ-g.gain (L.owner e) then
      bonus (g.w (L.owner e)) (g.gain (L.owner e)) else 0) := by
  rw [g.penalty]
  refine add_le_add (le_refl _) ?_
  split
  · rename_i h
    rw [ite_eq_left (h.trans_le (g.minimum_plus _))]
    exact le_rfl
  split
  · exact g.E_nn _
  · exact le_rfl

theorem conn_ordered {e : P.Soft} {i j : ℕ} (he : e.val = ordered i j) :
    g.conn e = g.connect i j := by
  unfold conn
  rw [he,ordered]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact g.symmetric _ _

theorem triangle {t : P.Tri} (r : L.Role t) :
    ∃ e : P.Soft, P.uses t (.inr e) ∧ g.tag (L.slot r.same.val) - g.gain r.same ≤ g.price e ∧
    (g.conn e = 0 ∨ ∃ e' : P.Soft, P.uses t (.inr e') ∧ e ≠ e' ∧ g.conn e' = g.conn e) := by
  let i := r.same
  let j := r.middle
  let k := r.other
  have ho : (i.val < j.val ∧ j.val < k.val) ∨ (k.val < j.val ∧ j.val < i.val) := r.ordered
  have hlen : 2 ≤ length i.val k.val := by unfold length; omega
  have hh : P.hard i.val j.val := by
    have h := L.step i.property
    have h' : L.next i.val = j.val := r.immediate
    apply (L.hard _ i.property _ j.property).mpr
    unfold length
    omega
  have hm := (L.soft _ i.property _ k.property hlen).mp (member_edge r.hi r.hk (by omega))
  let e : P.Soft := ⟨_,L.soft_edge i.property k.property hm hlen⟩
  have he : e.val = ordered i.val k.val := rfl
  have hi : incident e i := by
    rw [incident,he,ordered]
    rcases le_total i.val k.val with h|h
    · exact .inl (min_eq_left h)
    · exact .inr (max_eq_left h)
  refine ⟨e,member_soft (i := i) (j := k) r.hi r.hk (by omega) he,?_,?_⟩
  · have h : g.tag (L.slot i.val) - minimum g.price i ≤ g.gain i := le_max_right _ _
    exact le_trans (sub_le_comm.mp h) (minimum_le hi)
  have hc := (g.conn_ordered he).trans (g.contracted _ _ hh k.val)
  by_cases h : P.hard j.val k.val
  · exact .inl (hc.trans ((g.contracted _ _ h k.val).trans (g.self k.val)))
  have hl' : 2 ≤ length j.val k.val := by
    have hn : length j.val k.val ≠ 1 := fun h' => h ((L.hard _ j.property _ k.property).mpr h')
    unfold length at *
    omega
  have hm' := (L.soft _ j.property _ k.property hl').mp (member_edge r.hj r.hk (by omega))
  let e' : P.Soft := ⟨_,L.soft_edge j.property k.property hm' hl'⟩
  have he' : e'.val = ordered j.val k.val := rfl
  refine .inr ⟨e',member_soft (i := j) (j := k) r.hj r.hk (by omega) he',?_,(g.conn_ordered he').trans hc.symm⟩
  intro heq
  have h' := Layout.order_eq (he.symm.trans ((congrArg Subtype.val heq).trans he'))
  omega

def geometry : Geometry P where
  w := g.w
  pre := fun i => g.tag (L.prev i.val)
  post := fun i => g.tag (L.slot i.val)
  gain := g.gain
  owner := L.owner
  mass := g.mass
  price := g.price
  connection := g.conn
  middle := fun t => (L.role t).middle
  same := fun t => (L.role t).same
  weight := g.weight
  w_range := g.w_range
  pre_range := fun _ => g.tag_range _
  post_range := fun _ => g.tag_range _
  gain_range := g.gain_range
  distinct := L.injective
  price_range := g.price_range
  connection_range := fun _ => g.connect_range _ _
  penalty := g.penalty_bound
  usedM := fun t => (L.role t).hj
  usedS := fun t => (L.role t).hi
  apart := by
    intro t he
    have h := (L.role t).ordered
    rw [he] at h
    omega
  shared := fun t => congrArg g.tag (L.role t).slot.symm
  outer := fun t => g.triangle (L.role t)

end Tags
end Reservations.Paths.Polygon.Problem
