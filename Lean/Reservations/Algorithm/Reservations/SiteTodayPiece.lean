import Reservations.SpokePiece
import Reservations.SpokeReached

/-!
# From actual price prefixes to pieces of children (§11)

At every cutoff, group the final children by connected component of
the prefix before the ordinary purchases.  No geometric hypothesis
on these groups is required.  In particular, the high internal mass
uses all labels at and above the physical cutoff, including ties.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes.PieceBudget
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {a b : Fin n} {U V K : Piece n} {t : ℝ}

def vertex (d : Bands c x) (j : ℤ) (a : Fin n) := spanAt (d.F j) a
def shores (d : Bands c x) (j : ℤ) (K : Piece n) := K.image (vertex d j)
def link (c : Vec n) (t : ℝ) (U V : Piece n) :=
  U ≠ V ∧ (betweenEdges U V ∩ low c t).Nonempty
def high (c x : Vec n) (t : ℝ) (U V : Piece n) :=
  ∑ e ∈ betweenEdges U V \ low c t, x e

theorem link_symm (h : link c t U V) : link c t V U :=
  ⟨h.1.symm, by rw [Bands.Region.swap_between]; exact h.2⟩

theorem vertex_cell (d : Bands c x) (j : ℤ) (a : Fin n) :
    d.Cell j (vertex d j a) := ⟨_,rfl⟩

theorem own_vertex (d : Bands c x) (j : ℤ) (a : Fin n) :
    a ∈ vertex d j a := spanAt_mem.mpr (SimpleGraph.Reachable.refl _)

theorem vertex_eq (h : d.Cell j U) (ha : a ∈ U) : vertex d j a = U :=
  Subset.antisymm ((vertex_cell d j a).mono h le_rfl (own_vertex _ _ _) ha)
    (h.mono (vertex_cell d j a) le_rfl ha (own_vertex _ _ _))

theorem shore_cell (h : U ∈ shores d j K) : d.Cell j U := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact vertex_cell d j a

theorem shore_disjoint (d : Bands c x) (j : ℤ) (K : Piece n) :
    Disjointed (shores d j K) :=
  fun _ h _ k ne => (shore_cell h).separate (shore_cell k) ne

theorem shore_sub (cl : PrefixClosed (d.F j) K) (h : U ∈ shores d j K) : U ⊆ K := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact fun b hb => cl a ha b (spanAt_mem.mp hb)

theorem unite (cl : PrefixClosed (d.F j) K) : cities (shores d j K) = K := by
  refine Subset.antisymm ?_ (fun a ha => mem_cities.mpr
    ⟨vertex d j a,mem_image_of_mem _ ha,own_vertex _ _ _⟩)
  intro b hb
  obtain ⟨U,hU,hu⟩ := mem_cities.mp hb
  exact shore_sub cl hU hu

def setting (hx : x ∈ subtourLP n) (d : Bands c x) (j : ℤ) (t : ℝ)
    (K : Piece n) (cl : PrefixClosed (d.F j) K) (out : K ≠ univ) :
    Setting n x where
  K := shores d j K
  low := link c t
  high := high c x t
  disjoint := shore_disjoint _ _ _
  nonempty := fun _ h => (shore_cell h).nonempty
  proper := by rw [unite cl];exact out
  low_symm := fun _ _ => link_symm
  high_nn := fun _ _ => sum_nonneg fun _ _ => hx.1 _
  high_symm := by
    intro U V
    unfold high
    rw [Bands.Region.swap_between U V]
  only_high := by
    intro U hu V hv ne off
    have dis := shore_disjoint d j K U hu V hv ne
    have eq : betweenEdges U V \ low c t = betweenEdges U V := by
      refine Subset.antisymm sdiff_subset fun e he => mem_sdiff.mpr ⟨he,fun z => ?_⟩
      exact off ⟨ne,e,mem_inter.mpr ⟨he,z⟩⟩
    rw [high,eq,sum_betweenEdges x dis]

theorem projected (G : Labels n) (le : G ⊆ low c t) (cl : PrefixClosed G K)
    (ha : a ∈ K) (walk : (edgeGraph G).Reachable a b) :
    Reach (link c t) (shores d j K) (vertex d j a) (vertex d j b) := by
  obtain ⟨p⟩ := walk
  induction p with
  | nil => exact .refl
  | @cons u v w h p ih =>
    have hv := cl _ ha _ h.reachable
    have tail := ih hv
    by_cases same : vertex d j u = vertex d j v
    · rw [same]; exact tail
    have e : s(u,v) ∈ betweenEdges (vertex d j u) (vertex d j v) :=
      mem_betweenEdges_pair.mpr (.inl ⟨own_vertex _ _ _,own_vertex _ _ _⟩)
    have l : link c t (vertex d j u) (vertex d j v) :=
      ⟨same,_,mem_inter.mpr ⟨e,le (edgeGraph_adj.mp h).1⟩⟩
    exact (Reach.step (mem_image_of_mem _ ha) (mem_image_of_mem _ hv) l).trans tail

theorem connected (d : Bands c x) (j : ℤ) (G : Labels n) (le : G ⊆ low c t)
    (a : Fin n) : Connected (link c t) (shores d j (spanAt G a)) := by
  intro U hu V hv
  obtain ⟨u,hu0,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv0,rfl⟩ := mem_image.mp hv
  exact projected G le (spanAt_closed _ _) hu0 ((spanAt_mem.mp hu0).symm.trans (spanAt_mem.mp hv0))

/-- Lift a low walk of cells back to actual edges inside their union. -/
theorem lift_reach (lt : d.s j < t) (S : Finset (Piece n))
    (cells : ∀ U ∈ S, d.Cell j U) (conn : Connected (link c t) S) :
    ∀ a ∈ cities S, ∀ b ∈ cities S, (edgeGraph (insideLow c t (cities S))).Reachable a b := by
  let F := insideLow c t (cities S)
  have same {u v : Fin n} {A : Piece n} (hA : A ∈ S) (hu : u ∈ A) (hv : v ∈ A) :
      (edgeGraph F).Reachable u v := by
    have cl : PrefixClosed (d.F j) A := fun _ ha _ h => (cells A hA).absorb ha h
    refine (closed_tree cl hu ((cells A hA).reach hu hv)).mono (edgeGraph_mono ?_)
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    obtain ⟨hn,sub⟩ := mem_insideEdges.mp h₂
    exact mem_filter.mpr ⟨mem_insideEdges.mpr ⟨hn,fun z hz =>
      mem_cities.mpr ⟨A,hA,sub z hz⟩⟩,(mem_filter.mp h₁).2.trans lt⟩
  intro u hu₀ v hv₀
  obtain ⟨U,hU,hu⟩ := mem_cities.mp hu₀
  obtain ⟨V,hV,hv⟩ := mem_cities.mp hv₀
  have path : Reach (link c t) S U V := conn U hU V hV
  clear hV hv₀
  induction path generalizing v with
  | refl => exact same hU hu hv
  | @tail W Z _ step ih =>
    obtain ⟨hw,hz,ne,e,he⟩ := step
    obtain ⟨he,hl⟩ := mem_inter.mp he
    obtain ⟨p,hp,q,hq,rfl⟩ := (mem_filter.mp he).2
    have hne : p ≠ q := mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp (mem_filter.mp hl).1).2
    have bridge : s(p,q) ∈ F := by
      refine mem_filter.mpr ⟨mem_insideEdges.mpr ⟨mt Sym2.mk_isDiag_iff.mp hne,?_⟩,
        (mem_filter.mp hl).2⟩
      intro r hr
      rcases Sym2.mem_iff.mp hr with rfl|rfl
      · exact mem_cities.mpr ⟨W,hw,hp⟩
      · exact mem_cities.mpr ⟨Z,hz,hq⟩
    exact (ih p hp).trans ((edgeGraph_adj.mpr ⟨bridge,hne⟩).reachable.trans (same hz hq hv))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.lift_reach
