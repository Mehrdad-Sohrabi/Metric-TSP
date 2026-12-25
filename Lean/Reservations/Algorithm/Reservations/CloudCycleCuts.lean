import Reservations.CloudJointMatching
import Reservations.CloudCycleForest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Independent contact cuts for at least half the separated sites -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

def EndsAt (L : d.Schedules hx) (i : Fin L.m) (e : Label (n+1)) :=
  ∃ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
    ∃ u ∈ X.A, ∃ v ∈ Y.A, e = s(u,v)

def ContactCuts (L : d.Schedules hx) (A : Finset (Fin L.m)) : Prop :=
  ∀ i ∈ A, ∃ f : Piece (n+1) → Prop,
    (∀ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
      f (part L (Early.base L i) X.A) ∧ ¬f (part L (Early.base L i) Y.A)) ∧
    ∀ j ∈ A, j < i → L.site i = L.site j →
      ∀ U ∈ contacts L j, ∀ V ∈ contacts L j,
        (f (part L (Early.base L j) U) ↔ f (part L (Early.base L j) V))

theorem ContactCuts.sub (C : ContactCuts L S) (h : A ⊆ S) : ContactCuts L A := by
  intro i hi
  obtain ⟨f,a,g⟩ := C i (h hi)
  exact ⟨f,a,fun j hj => g j (h hj)⟩

theorem ContactCuts.biUnion (B : d.Region → Finset (Fin L.m))
    (cuts : ∀ R, ContactCuts L (B R)) (reg : ∀ R, ∀ i ∈ B R, L.site i = R) :
    ContactCuts L (univ.biUnion B) := by
  intro i hi
  obtain ⟨R,_,hr⟩ := mem_biUnion.mp hi
  obtain ⟨f,a,g⟩ := cuts R i hr
  refine ⟨f,a,?_⟩
  intro j hj lt same
  obtain ⟨Q,_,hq⟩ := mem_biUnion.mp hj
  have eq := (reg _ _ hr).symm.trans (same.trans (reg _ _ hq))
  exact g j (eq.symm ▸ hq) lt same

theorem anchor_shade (full : ∀ R, (L.localPlan R).Full) (far : farClass L i)
    (reg : ∀ j ∈ S, L.site j = R) (hi : i ∈ S)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (third : Bypass.Third L i (Early.base L i) X.A Y.A) :
    let key := part L (Early.base L i)
    ∃ z, ∃ f : Piece (n+1) → Prop, key X.A ≠ z ∧ key Y.A ≠ z ∧ f (key X.A) ∧ ¬f (key Y.A) ∧
      ∀ j ∈ S, j < i → ∀ a ∈ (contacts L j).image key, a ≠ z →
        ∀ b ∈ (contacts L j).image key, b ≠ z → (f a ↔ f b) := by
  let key := part L (Early.base L i)
  have glue : Connected L i key := prefix_connected (Early.base_band L i)
  obtain ⟨Z,hz,nx,ny⟩ := third
  let shade := fun k => ∃ U ∈ (L.localPlan (L.site i)).final, key U = k ∧
    (graph L i Z).Reachable X.A U
  have detect (A) (a : A ∈ (L.localPlan (L.site i)).final) (ne : key A ≠ key Z) :
      shade (key A) ↔ (graph L i Z).Reachable X.A A := by
    refine ⟨?_,fun h => ⟨A,a,rfl,h⟩⟩
    rintro ⟨B,b,eq,path⟩
    exact path.trans (glue B b A a eq Z (fun same => ne (eq.symm.trans same)))
  refine ⟨key Z,shade,nx.symm,ny.symm,⟨X.A,(mem_filter.mp X.final).2,rfl,.refl _⟩,?_,?_⟩
  · intro h
    exact sever far (full _) X Y hz (fun e => nx.symm (congrArg key e))
      (fun e => ny.symm (congrArg key e)) ((detect Y.A (mem_filter.mp Y.final).2 ny.symm).mp h).symm
  intro j hj lt a ha na b hb nb
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
  have eq := (reg i hi).trans (reg j hj).symm
  have F {C} (h : C ∈ contacts L j) : C ∈ (L.localPlan (L.site i)).final := by
    rw [eq]
    exact stays h
  have p := earlier hz lt eq hA (fun e => na (congrArg key e))
  have q := earlier hz lt eq hB (fun e => nb (congrArg key e))
  change shade (key A) ↔ shade (key B)
  rw [detect A (F hA) na,detect B (F hB) nb]
  exact ⟨fun h => h.trans (p.symm.trans q),fun h => h.trans (q.symm.trans p)⟩

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.anchor_shade
