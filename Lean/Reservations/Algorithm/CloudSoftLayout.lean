import CloudSoftOrder

/-! # Concatenating the component orders -/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1600000
set_option maxRecDepth 8900
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
  {J W C : Finset V} {a b x y z w : V} {N : ℕ}

def position (G H : SimpleGraph V) (W : Finset V) (N : ℕ)
    (id : Finset V → ℕ) (start : Finset V → V) (x : V) :=
  let C := cluster G W x
  id C * (N+1) + place H C (start C) x + 1

theorem positions (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (hf : H.IsAcyclic) (f : EligibleSites G H J W) (hN : W.card ≤ N)
    (id : Finset V → ℕ) (start : Finset V → V)
    (upper : ∀ C ∈ clusters G W, id C < N)
    (key : ∀ C ∈ clusters G W, ∀ D ∈ clusters G W, id C = id D → C = D)
    (atC : ∀ C ∈ clusters G W, Anchor H J C (start C)) :
    Layout G W (N*(N+1)) (position G H W N id start) := by
  let C := cluster G W
  let s := fun u => id (C u)
  let p := position G H W N id start
  have cl (x) (hx : x ∈ W) : C x ∈ clusters G W := mem_image_of_mem _ hx
  have span (x) : s x * (N+1) < p x ∧ p x ≤ (s x + 1)*(N+1) := by
    have bound : place H (C x) (start (C x)) x ≤ N :=
      (card_le_card (show priorSet H (C x) (start (C x)) x ⊆ C x from fun _ h => (mem_filter.mp h).1)).trans ((card_le_card (show C x ⊆ W from fun _ h => (mem_cluster.mp h).1)).trans hN)
    change s x * (N+1) < s x * (N+1) + place H (C x) (start (C x)) x + 1 ∧
      s x * (N+1) + place H (C x) (start (C x)) x + 1 ≤ _
    rw [Nat.add_mul,one_mul]
    omega
  have mono (x y) (lt : p x ≤ p y) : s x ≤ s y := by
    by_contra! gt
    have bound : p y ≤ s x * (N+1) := (span y).2.trans (Nat.mul_le_mul_right _ gt)
    exact (not_lt_of_ge (lt.trans bound)) (span x).1
  have same {x y} (hx : x ∈ W) (hy : y ∈ W) (eq : s x = s y) : C x = C y :=
    key _ (cl _ hx) _ (cl _ hy) eq
  have near {x y} (hx : x ∈ W) (hy : y ∈ W) (e : G.Adj x y) : s x = s y :=
    congrArg id (cluster_eq (mem_cluster.mpr ⟨hy,
      (show (remaining G W).Adj x y from ⟨e,hx,hy⟩).reachable⟩))
  have pos {x y} (hx : x ∈ W) (eq : C y = C x) :
      p x = s y * (N+1) + place H (C y) (start (C y)) x + 1 := by
    rw [show s y = s x from congrArg id eq,eq]
    rfl
  constructor
  · intro x hx
    exact ⟨(Nat.zero_le _).trans_lt (span x).1,(span x).2.trans
      (Nat.mul_le_mul_right _ (upper _ (cl _ hx)))⟩
  · intro x hx y hy e
    have eq : C x = C y := same hx hy (le_antisymm (mono x y e.le) (mono y x e.ge))
    have hit : y ∈ C x := eq.symm ▸ cluster_self G hy
    by_contra bad
    change p x = p y at e
    rw [pos hx (y:=x) rfl,pos hy eq] at e
    rcases (atC _ (cl _ hx)).compare hc hf (cluster_self G hx) hit bad with lt|lt
    · exact (ne_of_lt lt.2.2) (by omega)
    exact (ne_of_lt lt.2.2) (by omega)
  intro x hx y hy z hz w hw xy yz zw xz yw
  have e₁ := near hx hz xz
  have e₂ := near hy hw yw
  have xy' := mono x y xy.le
  have yz' := mono y z yz.le
  have eqY := same hx hy (by omega)
  have eqZ := same hx hz e₁
  have eqW := same hx hw (by omega)
  have sites : EligibleSites G H J (C x) := fun i hi => f i (mem_cluster.mp hi).1
  change p x < p y at xy
  change p y < p z at yz
  change p z < p w at zw
  rw [pos hx (y:=x) rfl,pos hy eqY] at xy
  rw [pos hy eqY,pos hz eqZ] at yz
  rw [pos hz eqZ,pos hw eqW] at zw
  exact (atC _ (cl _ hx)).non_crossing h le hc hf sites
    (cluster_self G hx) (eqY.symm ▸ cluster_self G hy)
    (eqZ.symm ▸ cluster_self G hz) (eqW.symm ▸ cluster_self G hw)
    (by omega) (by omega) (by omega) xz yw

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.positions
