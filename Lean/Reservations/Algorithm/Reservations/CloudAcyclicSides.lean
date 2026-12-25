import Reservations.CloudAcyclicExits
import Reservations.SmallImageCore

/-! # Two separate counted terminals reserved for each isolated exit

A leaf X has a host u whose simultaneous removal with X disconnects
the biconnected core. On the side not containing the other exit, take
a neighbor p of X. This neighbor has two terminal neighbors, one of
which, q, differs from X. Both p and q are counted. Neither can see
any other exit in the terminal graph, even by a path through other
counted terminals. -/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2500000

variable {V : Type*} [DecidableEq V] {G A : SimpleGraph V}
  {J U W C D : Finset V} {X Y u : V}

/-- An isolated exit has a side containing no other exit and no outside
neighbor except X and its host. -/
theorem exit_side (bic : Biconnected G J) (keep : Retains G A J U)
    (hu : U ⊆ W) (hw : W ⊆ J) (hs : C ∈ clusters A J)
    (xy : X ≠ Y) (pair : C ∩ U = {X,Y}) (uc : u ∈ C) (uw : u ∉ W)
    (deg : (J.filter (G.Adj u)).card = 2)
    (iso : ∀ v ∈ J, G.Adj X v → v ∈ W)
    (sep : ¬connectedOn G ((J.erase u).erase X)) :
    ∃ F : Finset V, F ⊆ J ∧ Disjoint F U ∧
      (∀ p ∈ F, ∀ q ∈ W, G.Adj p q → q ∈ F ∨ q = X) ∧
      ∃ p ∈ F, p ∈ W ∧ G.Adj p X := by
  have xs : X ∈ C ∩ U := by rw [pair]; simp
  have ys : Y ∈ C ∩ U := by rw [pair]; simp
  have xj := component_sub hs (mem_inter.mp xs).1
  have yj := component_sub hs (mem_inter.mp ys).1
  have uj := component_sub hs uc
  have ux : u ≠ X := fun h => uw (h.symm ▸ hu (mem_inter.mp xs).2)
  have uy : u ≠ Y := fun h => uw (h.symm ▸ hu (mem_inter.mp ys).2)
  have hn : ¬ G.Adj u X := fun h => uw (iso u uj h.symm)
  have closed : ∀ v ∈ C, v ≠ X → v ≠ Y → ∀ z ∈ J, G.Adj v z → z ∈ C := by
    intro v hv vx vy z hz e
    apply no_exit keep hs hv _ hz e
    intro vu
    have h : v ∈ C ∩ U := mem_inter.mpr ⟨hv,vu⟩
    rw [pair,mem_insert,mem_singleton] at h
    exact h.elim vx vy
  let L := (J.erase u).erase X
  have yl : Y ∈ L := mem_erase.mpr ⟨xy.symm,mem_erase.mpr ⟨uy.symm,yj⟩⟩
  obtain ⟨a,b,hab,ha,hb,hba,cov⟩ := split_two bic uj xj ux deg hn sep
  obtain ⟨f,hf,uf,yn⟩ : ∃ f ∈ L, G.Adj u f ∧ Y ∉ cluster G L f := by
    rcases cov Y yl with y|y
    · refine ⟨b,hb,(mem_filter.mp (show b ∈ J.filter (G.Adj u) by rw [hab]; simp)).2,?_⟩
      intro yb
      exact hba (mem_cluster.mpr ⟨hb,(mem_cluster.mp y).2.trans (mem_cluster.mp yb).2.symm⟩)
    · refine ⟨a,ha,(mem_filter.mp (show a ∈ J.filter (G.Adj u) by rw [hab]; simp)).2,?_⟩
      intro ya
      exact hba (mem_cluster.mpr ⟨hb,(mem_cluster.mp ya).2.trans (mem_cluster.mp y).2.symm⟩)
  let F := cluster G L f
  have fl : F ⊆ L := filter_subset _ _
  have fj : F ⊆ J := fl.trans ((erase_subset _ _).trans (erase_subset _ _))
  have fn : F.Nonempty := ⟨f,cluster_self _ hf⟩
  have un : u ∉ F := fun h => (mem_erase.mp (mem_erase.mp (fl h)).2).1 rfl
  have xn : X ∉ F := fun h => (mem_erase.mp (fl h)).1 rfl
  have fc : F ⊆ C := cluster_closed
    (closed u uc ux uy f (mem_erase.mp (mem_erase.mp hf).2).2 uf) closed yn
  have dis : Disjoint F U := by
    refine disjoint_left.mpr fun v vf vu => ?_
    have h : v ∈ C ∩ U := mem_inter.mpr ⟨fc vf,vu⟩
    rw [pair,mem_insert,mem_singleton] at h
    exact h.elim (fun e => xn (e ▸ vf)) (fun e => yn (e ▸ vf))
  obtain ⟨p,pf,px⟩ := region_exit bic uj fj un yj yn uy.symm fn
    (w:=X) (fun v hv z hz e => cluster_nb v hv z hz e)
  refine ⟨F,fj,dis,?_,p,pf,iso p (fj pf) px.symm,px⟩
  intro v vf z zw e
  rcases cluster_nb v vf z (hw zw) e with h|h|h
  · exact .inl h
  · exact (uw (h ▸ zw)).elim
  exact .inr h

/-- A vertex paid to X must not also be paid to any other exit.
The last field records the length-one or length-two path to X. -/
def exitClaim (G : SimpleGraph V) (W U D : Finset V) (X : V) : Finset V :=
  (D \ U).filter fun v => ∀ Y ∈ U, G.Adj v Y ∨
    (∃ p ∈ W \ U, G.Adj v p ∧ G.Adj p Y) → Y = X

theorem isolated_claim (bic : Biconnected G J) (keep : Retains G A J U)
    (hu : U ⊆ W) (hw : W ⊆ J) (hs : C ∈ clusters A J)
    (xy : X ≠ Y) (pair : C ∩ U = {X,Y}) (uc : u ∈ C) (uw : u ∉ W)
    (deg : (J.filter (G.Adj u)).card = 2)
    (iso : ∀ v ∈ J, G.Adj X v → v ∈ W)
    (sep : ¬connectedOn G ((J.erase u).erase X))
    (counted : ∀ v ∈ W \ U, 2 ≤ (W.filter (G.Adj v)).card)
    (hc : D ∈ clusters G W) (xd : X ∈ D) :
    ∃ P : Finset V, P ⊆ exitClaim G W U D X ∧ P.card = 2 ∧
      ∀ v ∈ P, G.Adj v X ∨ (∃ p ∈ W \ U, G.Adj v p ∧ G.Adj p X) := by
  obtain ⟨F,_,dis,closed,p,pf,pw,px⟩ := exit_side bic keep hu hw hs xy pair uc uw deg iso sep
  have pn := disjoint_left.mp dis pf
  have pd := component_adj hc xd pw px.symm
  have low := counted p (mem_sdiff.mpr ⟨pw,pn⟩)
  obtain ⟨q,hq⟩ : ((W.filter (G.Adj p)).erase X).Nonempty :=
    card_pos.mp (by
      have xu : X ∈ U := (mem_inter.mp (show X ∈ C ∩ U by rw [pair]; simp)).2
      have := card_erase_add_one (show X ∈ W.filter (G.Adj p) from mem_filter.mpr ⟨hu xu,px⟩)
      omega)
  obtain ⟨qx,qh⟩ := mem_erase.mp hq
  obtain ⟨qw,pq⟩ := mem_filter.mp qh
  have qf := (closed p pf q qw pq).resolve_right qx
  have qd := component_adj hc pd qw pq
  have sub : {p,q} ⊆ F := insert_subset pf (singleton_subset_iff.mpr qf)
  have ds : {p,q} ⊆ D := insert_subset pd (singleton_subset_iff.mpr qd)
  refine ⟨{p,q},?_,card_pair pq.ne,?_⟩
  · intro v hv
    have vf := sub hv
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ds hv,disjoint_left.mp dis vf⟩,?_⟩
    intro y yu e
    have step (z) (zf : z ∈ F) (zy : G.Adj z y) : y = X :=
      (closed z zf y (hu yu) zy).resolve_left (fun yf => disjoint_left.mp dis yf yu)
    rcases e with e|⟨z,hz,vz,zy⟩
    · exact step _ vf e
    obtain ⟨zw,zn⟩ := mem_sdiff.mp hz
    have xu : X ∈ U := (mem_inter.mp (show X ∈ C ∩ U by rw [pair]; simp)).2
    exact step z ((closed v vf z zw vz).resolve_right (fun h => zn (h.symm ▸ xu))) zy
  intro v hv
  rw [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact .inl px
  exact .inr ⟨p,mem_sdiff.mpr ⟨pw,pn⟩,pq.symm,px⟩

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.isolated_claim
