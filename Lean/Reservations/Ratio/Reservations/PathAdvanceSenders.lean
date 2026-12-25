import Reservations.PathNextResidual

/-!
# §6.7. One sender supports at most two exceptional leaves

Fix a single owner V sending to a collection of exceptional leaves.
For each leaf choose its double owner. Deleting any one chosen owner
and its leaf still connects the other chosen owners through V. The
two-exit bound on the path therefore limits the number chosen to two.
Counting the incidence relation from both sides bounds the number of
exceptional claims by the number of singles as well as doubles.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.MissBatch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {V W : Piece n}
  {H T : Labels q.final.card} (M : q.MissBatch H T J)

theorem pressured_of_claim (hx : x ∈ subtourLP n) (hw : W ∈ M.claims) :
    ∃ U, M.Pressed U W := by
  obtain ⟨ht,short⟩ := mem_filter.mp hw
  exact M.pressured hx ht (M.short_unmet hx ht short)

theorem sender_limit (hx : x ∈ subtourLP n) (hv : V ∈ M.singles) :
    (M.claims.filter fun W => V ∈ M.senders W).card ≤ 2 := by
  let A := M.claims.filter fun W => V ∈ M.senders W
  choose! host valid using fun W (hw : W ∈ A) =>
    M.pressured_of_claim hx (mem_filter.mp hw).1
  have inj : Set.InjOn host A := by
    intro W hw Z hz he
    have eq := (valid _ hw).sole
    rw [he,(valid _ hz).sole] at eq
    exact (singleton_inj.mp eq).symm
  have sub : A.image host ⊆ J ∩ q.ordinary := by
    intro U hu
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hu
    exact (valid _ hw).regular
  change A.card ≤ 2
  rw [← card_image_of_injOn inj]
  refine M.path.exposed_le sub ?_
  intro U hu
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hu
  have h := valid W hw
  refine ⟨W,h.terminal,h.linked,?_⟩
  have wo := (mem_sdiff.mp (mem_filter.mp h.terminal).1).2
  have vo := M.sub (M.single_sub hv)
  have vu : V ≠ host W := fun eq => (mem_sdiff.mp h.host).2 (eq ▸ hv)
  let L := (J.erase (host W)).erase W
  have vL : V ∈ L := mem_erase.mpr ⟨fun eq => wo (eq ▸ (mem_inter.mp vo).2),
    mem_erase.mpr ⟨vu,(mem_inter.mp vo).1⟩⟩
  have step (X) (hx : X ∈ (A.image host).erase (host W)) :
      (remaining R.graph L).Reachable X V := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp mem
    have hz' := valid Z hz
    have xt := mem_inter.mp hz'.regular
    have zt := mem_sdiff.mp (mem_filter.mp hz'.terminal).1
    have zL : Z ∈ L := mem_erase.mpr ⟨fun eq => ne (congrArg host eq),
      mem_erase.mpr ⟨fun eq => zt.2 (eq.symm ▸ (mem_inter.mp h.regular).2),zt.1⟩⟩
    have xL : host Z ∈ L := mem_erase.mpr ⟨fun eq => wo (eq ▸ xt.2),mem_erase.mpr ⟨ne,xt.1⟩⟩
    have xz : (remaining R.graph L).Adj (host Z) Z :=
      ⟨(q.neighbors_mem hz'.linked).2,xL,zL⟩
    have vz : (remaining R.graph L).Adj V Z :=
      ⟨(q.neighbors_mem (mem_filter.mp (mem_filter.mp hz).2).2).2,vL,zL⟩
    exact xz.reachable.trans vz.symm.reachable
  exact fun X hX Y hY => (step X hX).trans (step Y hY).symm

theorem claims_le_singles (hx : x ∈ subtourLP n) : M.claims.card ≤ M.singles.card := by
  have h := sum_le_sum (s:=M.singles) fun _ hv => M.sender_limit hx hv
  have each (W) (hw : W ∈ M.claims) :
      (∑ V ∈ M.singles, if V ∈ M.senders W then 1 else 0 : ℕ) = 2 := by
    obtain ⟨U,pressed⟩ := M.pressured_of_claim hx hw
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show M.senders W ⊆ M.singles from filter_subset _ _),sum_const,nsmul_eq_mul,mul_one,
      pressed.two, Nat.cast_id]
  simp only [card_filter] at h
  rw [sum_comm,sum_congr rfl each,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  simp only [Nat.cast_id] at h
  omega

theorem claim_limits (hx : x ∈ subtourLP n) :
    3*M.claims.card ≤ (H \ q.trialEdges T J).card ∧
    2*M.claims.card ≤ (q.isolates J).card := by
  have := M.claims_le_singles hx
  have h := M.claims_le hx
  have lower := M.lower
  have parts := M.parts
  have count := M.count
  omega

end Reservations.Bands.Region.Schedule.MissBatch
#print axioms Reservations.Bands.Region.Schedule.MissBatch.claim_limits
