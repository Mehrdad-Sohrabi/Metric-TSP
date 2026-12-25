import Reservations.PathNextHull

/-!
# §6.7. Counting shared charges by boundary incidences
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

variable {K L : Finset (Piece n)}

def Exposed (q : Schedule R R.children) (J L : Finset (Piece n)) (U : Piece n) : Prop :=
  ∃ Z ∈ q.isolates J, Z ∈ q.neighbors U ∧
    ∀ V ∈ L.erase U, ∀ W ∈ L.erase U,
      (remaining R.graph ((J.erase U).erase Z)).Reachable V W

namespace OrdinaryHull
variable (k : q.OrdinaryHull J L K)
include k

theorem exits (hj : J ∈ q.cyclic) (hu : U ∈ L) (h : q.Exposed J L U) :
    ∃ V, (U,V) ∈ directed (core R.graph J) K (J \ K) := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp (k.sub (k.inside hu))
  obtain ⟨hb,hJ⟩ := mem_filter.mp hj
  obtain ⟨X,Y,_,pair⟩ := card_eq_two.mp (q.ordinary_degree hb h₁ h₂)
  obtain ⟨Z,hz,hn,hr⟩ := h
  obtain ⟨hzJ,hzo⟩ := mem_sdiff.mp (mem_filter.mp hz).1
  have h₃ : Z ∉ usable R.graph J U :=
    fun hy => disjoint_left.mp (mem_filter.mp hz).2 (usable_symm h₁ hy) h₂
  have he := chord_separates hJ h₁ pair hzJ (q.neighbors_mem hn).2 h₃
  by_contra! hh
  have step (V) (hv : V ∈ usable R.graph J U) : V ∈ K := by
    obtain ⟨hv',had⟩ := mem_usable.mp hv
    by_contra hno
    exact hh V (directed_mem.mpr ⟨k.inside hu,mem_sdiff.mpr ⟨hv',hno⟩,had⟩)
  have hx := step X (by rw [pair]; simp)
  have hy := step Y (by rw [pair]; simp)
  have sub : K.erase U ⊆ (J.erase U).erase Z := by
    intro V hv
    obtain ⟨hvu,hv⟩ := mem_erase.mp hv
    obtain ⟨hV,hO⟩ := mem_inter.mp (k.sub hv)
    exact mem_erase.mpr ⟨fun e => hzo (e ▸ hO),mem_erase.mpr ⟨hvu,hV⟩⟩
  have le : remaining (core R.graph J) (K.erase U) ≤
      remaining R.graph ((J.erase U).erase Z) :=
    (Residual.remaining_le core_le _).trans (remaining_mono _ sub)
  obtain ⟨V,hv,r₁⟩ := k.side (k.inside hu) pair hx hy (fun r => he (r.mono le))
  obtain ⟨W,hw,r₂⟩ := k.side (k.inside hu) (pair.trans (pair_comm _ _)) hy hx
    (fun r => he (r.symm.mono le))
  exact he ((r₂.mono le).trans ((hr W hw V hv).trans (r₁.symm.mono le)))

end OrdinaryHull

theorem Straight.exposed_le (b : q.Straight H T J) (hs : L ⊆ J ∩ q.ordinary)
    (he : ∀ U ∈ L, q.Exposed J L U) : L.card ≤ 2 := by
  rcases L.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨K,k⟩ := b.has_hull hs
  have ht : q.terminals J ⊆ J \ K := sdiff_subset_sdiff Subset.rfl (k.sub.trans inter_subset_right)
  have hj := b.g.rel.1
  obtain ⟨p,r,hpr,h⟩ := boundary_exact (mem_filter.mp hj).2.core_biconnected
    (k.sub.trans inter_subset_left) (hn.mono k.inside)
    ((q.relevant_two b.g.rel).trans (card_le_card ht)) k.conn
    (fun V hv => by
      obtain ⟨hv₁,hv₂⟩ := mem_inter.mp (k.sub hv)
      rw [core_neighbors]; exact q.ordinary_degree (mem_filter.mp hj).1 hv₁ hv₂)
  have sub : L ⊆ (directed (core R.graph J) K (J \ K)).image Prod.fst := by
    intro U hu
    obtain ⟨V,hv⟩ := k.exits hj hu (he U hu)
    exact mem_image.mpr ⟨(U,V),hv,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by
    rw [h,card_pair (fun eq => hpr (congrArg Prod.snd eq))]))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.exposed_le
