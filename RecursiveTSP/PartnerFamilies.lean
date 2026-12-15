import RecursiveTSP.ReferencePairing

/-!
# Taking the nearest and farthest partners

We can take the farthest partner among all root-free, connected middle
shores with admissible witnesses. This family contains every partner
in the first two cases and is fixed by the reference outcome alone.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R : Labels n}
    {B : Bundles c x} {e : Sym2 (Fin n)} {s : Bool}

namespace Pairing
variable (p q : Pairing x r R)

def middleShore : Prop := full p.S R ∧ AvoidsRootEdge r p.S

def farthest : Prop := ∀ q : Pairing x r R, q.middleShore → q.f = p.f → q.side = p.side →
    q.S ⊆ p.S

theorem same_partner (he : p.f = q.f) (hs : p.S = q.S) : p.g = q.g := by
  have hc := p.cut
  rw [hs,q.cut,he] at hc
  have hg : q.g ∈ ({q.f,p.g} : Labels n) := hc ▸ mem_insert_of_mem (mem_singleton_self _)
  exact (mem_singleton.mp ((mem_insert.mp hg).resolve_left q.pair.diff.symm)).symm

theorem farthest_unique (hp : p.middleShore) (hq : q.middleShore)
    (h : p.farthest) (h' : q.farthest) (he : p.f = q.f) (hs : p.side = q.side) :
    p.S = q.S ∧ p.g = q.g := by
  have hu := Subset.antisymm (h' p hp he hs) (h q hq he.symm hs.symm)
  exact ⟨hu,p.same_partner q he hu⟩

theorem larger (hp : p.middleShore) (hw : ¬p.farthest) (hx : x ∈ subtourLP n) :
    ∃ q : Pairing x r R, q.middleShore ∧ p.f = q.f ∧ p.side = q.side ∧ p.S ⊂ q.S := by
  unfold farthest at hw
  push Not at hw
  obtain ⟨q,hq,he,hs,hn⟩ := hw
  exact ⟨q,hq,he.symm,hs.symm,
    (p.comparable_shores q hx he.symm hs.symm hp.1 hq.1).resolve_right hn,hn⟩

/-- The second claim in (27) identifies a small witness for the opposite
sector whenever the fixed edge has a farther partner. -/
theorem opposite_zero (hp : p.middleShore) (hw : ¬p.farthest) (hx : x ∈ subtourLP n) :
    ZeroWitness x r p.flip.labels 0.00025 := by
  obtain ⟨q,hq,he,hs,hlt⟩ := p.larger hp hw hx
  exact ⟨p.S,q.S,⟨sdiff_nonempty.mpr hlt.2,
    by rw [inter_eq_right.mpr hlt.1]; exact hp.1.nonempty,hq.2⟩,
    p.captures_larger q hx he hs hp.1 hq.1,by linarith only [q.small]⟩

/-- The first claim in (27) by subtracting this large opposite interface. -/
theorem nearer_mass (hp : p.middleShore) (hw : ¬p.farthest) (hx : x ∈ subtourLP n) :
    (∑ e ∈ p.labels, x e) ≤ 1+1.5*0.00025 := by
  obtain ⟨S,D,hd,hi,hm⟩ := p.opposite_zero hp hw hx
  have h := (hd.interface_mass hx).trans
    (sum_le_sum_of_subset_of_nonneg hi (fun e _ _ => hx.1 e))
  have hsum : (∑ e ∈ p.labels, x e) + (∑ e ∈ p.flip.labels, x e) ≤ 2.00025 := by
    rw [← sum_union p.disjoint,p.partition]
    exact p.small
  linarith only [hsum,h,hm]

/-- Build a nested family by filtering the possible label sets. The
pairings themselves need not carry computable equality or enumeration. -/
def family (hx : x ∈ subtourLP n) (e : Sym2 (Fin n)) (s : Bool)
    (P : Pairing x r R → Prop) : PartnerChain n := by
  classical
  let C := univ.filter fun F : Labels n => ∃ p, P p ∧ p.f = e ∧ p.side = s ∧ p.labels = F
  refine ⟨C,?_⟩
  intro F hF G hG
  obtain ⟨p,_,hp,hs,rfl⟩ := (mem_filter.mp hF).2
  obtain ⟨q,_,hq,ht,rfl⟩ := (mem_filter.mp hG).2
  exact p.nested q hx (hp.trans hq.symm) (hs.trans ht.symm)

theorem mem_family {hx : x ∈ subtourLP n} {P : Pairing x r R → Prop} {F : Labels n} :
    F ∈ (family hx e s P).sets ↔ ∃ p, P p ∧ p.f = e ∧ p.side = s ∧ p.labels = F := by
  classical
  simp [family]

/-- If the excess can be above γ, the interface is an entire marked
bundle through f. Such a bundle is unique and can pay both zero tests. -/
def residualOK (B : Bundles c x) (p : Pairing x r R) : Prop :=
  cutSum x p.D ≤ 2.003 ∨ ∃ h ∈ B.family, p.f ∈ h ∧ h = interface p.D p.S

def zeroOK (p : Pairing x r R) : Prop := ZeroWitness x r p.labels 0.00025

def innerOK (p : Pairing x r R) : Prop :=
  p.zeroOK ∧ (∑ e ∈ p.labels, x e) ≤ 1+1.5*0.00025

theorem inner_of_neither (hp : p.middleShore) (hf : ¬p.farthest) (hg : ¬p.flip.farthest)
    (hx : x ∈ subtourLP n) : p.innerOK :=
  ⟨p.flip.opposite_zero hp hg hx,p.nearer_mass hp hf hx⟩

theorem common_zero (hp : p.residualOK B) (hq : q.residualOK B) (he : p.f = q.f) :
    ZeroWitness x r p.labels 0.003 ∨ ZeroWitness x r q.labels 0.003 ∨
      ZeroWitness x r (p.labels ∩ q.labels) 0.017 := by
  rcases hp with h | ⟨H,hH,hf,hi⟩
  · exact Or.inl ⟨_,_,p.first,p.captures,by linarith only [h]⟩
  rcases hq with h | ⟨K,hK,hg,hj⟩
  · exact Or.inr (Or.inl ⟨_,_,q.first,q.captures,by linarith only [h]⟩)
  have hhk : H = K := by
    by_contra hne
    exact disjoint_left.mp (B.disjoint hH hK hne) hf (he.symm ▸ hg)
  have hs : interface p.D p.S = interface q.D q.S := hi.symm.trans (hhk.trans hj)
  exact Or.inr (Or.inr ⟨_,_,p.first,subset_inter p.captures (hs.symm ▸ q.captures),
    by linarith only [p.bound]⟩)

def residualTests (B : Bundles c x) (r : RootEdge n) (R : Labels n)
    (hx : x ∈ subtourLP n) (e : Sym2 (Fin n)) : ResidualTests x r where
  left := family hx e true (residualOK (r := r) (R := R) B)
  right := family hx e false (residualOK (r := r) (R := R) B)
  onLeft := by
    intro F hF
    obtain ⟨p,_,_,_,rfl⟩ := mem_family.mp hF
    exact p.partnerWitness
  onRight := by
    intro F hF
    obtain ⟨p,_,_,_,rfl⟩ := mem_family.mp hF
    exact p.partnerWitness
  common := by
    intro F hF G hG
    obtain ⟨p,hp,he,_,rfl⟩ := mem_family.mp hF
    obtain ⟨q,hq,hg,_,rfl⟩ := mem_family.mp hG
    exact p.common_zero q hp hq (he.trans hg.symm)

theorem in_residual (hp : p.residualOK B) (hx : x ∈ subtourLP n) :
    p.labels ∈ (residualTests B r R hx p.f).left.sets ∨
    p.labels ∈ (residualTests B r R hx p.f).right.sets := by
  cases hs : p.side with
  | false => exact .inr ((mem_family (hx := hx)).mpr ⟨p,hp,rfl,hs,rfl⟩)
  | true => exact .inl ((mem_family (hx := hx)).mpr ⟨p,hp,rfl,hs,rfl⟩)

def zeroChain (r : RootEdge n) (R : Labels n) (hx : x ∈ subtourLP n)
    (e : Sym2 (Fin n)) (s : Bool) : ZeroChain x r where
  toPartnerChain := family hx e s (zeroOK (r := r) (R := R))
  small := by
    intro F hF
    obtain ⟨p,hp,_,_,rfl⟩ := mem_family.mp hF
    exact hp

def innerChain (r : RootEdge n) (R : Labels n) (hx : x ∈ subtourLP n)
    (e : Sym2 (Fin n)) (s : Bool) : InnerChain x r where
  toPartnerChain := family hx e s (innerOK (r := r) (R := R))
  small := by
    intro F hF
    obtain ⟨p,hp,_,_,rfl⟩ := mem_family.mp hF
    exact hp.1
  offDiag := by
    intro F hF
    obtain ⟨p,_,_,_,rfl⟩ := mem_family.mp hF
    exact p.subset.trans (cutEdges_subset_edgeFinset'' _)
  mass := by
    intro F hF
    obtain ⟨p,hp,_,_,rfl⟩ := mem_family.mp hF
    exact hp.2

end Pairing
end RecursiveTSP.Retention
