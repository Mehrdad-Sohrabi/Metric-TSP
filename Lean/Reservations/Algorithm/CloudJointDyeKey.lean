import CloudJointColors
import Reservations.CloudCycleDistant
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Level-tagged names for the early components

A component is named by the pair of its level identifier and its least
city. The tag distinguishes different levels. At each fixed level the
regions are disjoint and absorb early paths, so local separating cuts
extend to the full collection of earlier sites. -/
noncomputable section
namespace Reservations.Paper.Cable.Coloring
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route Manuscript.Sparse Manuscript.Sparse.Triangle
set_option maxHeartbeats 1320000
set_option maxRecDepth 8200
variable {n : ℕ} {c x' : Vec (n+1)} {d : Bands c x'} {hx : x' ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i j : Fin L.m} {U V : Piece (n+1)} {S : Finset (Fin L.m)}
  {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {code : ℤ ↪ ℕ}

def localColor (L : d.Schedules hx) (i : Fin L.m) :=
  spanAt (L.lowPrefix (Early.base L i))

def tip (L : d.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) : ℕ :=
  if h : ∃ u, localColor L i u = U then
    (U.min' (by
      obtain ⟨a,ha⟩ := h
      exact ⟨a,ha ▸ spanAt_mem.mpr (.refl _)⟩)).val
  else n+1

def token (L : d.Schedules hx) (code : ℤ ↪ ℕ) (i : Fin L.m) (U : Piece (n+1)) : Key :=
  (code (L.site i).level,tip L i U)

def names (L : d.Schedules hx) (code : ℤ ↪ ℕ) (i : Fin L.m) (a : Fin (n+1)) :=
  token L code i (localColor L i a)

def allNames (L : d.Schedules hx) (T : Labels (n+1)) (code : ℤ ↪ ℕ) (i : Fin L.m) :=
  (traced L T i).image (names L code i)

theorem tip_eq (a : Fin (n+1)) :
    tip L i (localColor L i a) =
      ((localColor L i a).min' (show (localColor L i a).Nonempty from
        ⟨a,spanAt_mem.mpr (.refl _)⟩)).val := by
  unfold tip
  rw [dite_eq_left (show ∃ b, localColor L i b = localColor L i a from ⟨a,rfl⟩)]

theorem identify (e : names L code i u = token L code i U) :
    localColor L i u = U := by
  have h := (Prod.mk.inj e).2
  change tip L i (localColor L i u) = tip L i U at h
  rw [tip_eq] at h
  have hu : (localColor L i u).Nonempty := ⟨u,spanAt_mem.mpr (.refl _)⟩
  by_cases yes : ∃ a, localColor L i a = U
  · obtain ⟨a,rfl⟩ := yes
    rw [tip_eq] at h
    have ha : (localColor L i a).Nonempty := ⟨a,spanAt_mem.mpr (.refl _)⟩
    have mu := min'_mem _ hu
    have ma := min'_mem _ ha
    rw [Fin.ext h] at mu
    exact span_eq_iff.mpr ((spanAt_mem.mp mu).trans (spanAt_mem.mp ma).symm)
  rw [tip,dite_eq_right yes] at h
  exact (ne_of_lt ((localColor L i u).min' hu).isLt h).elim

theorem token_const (e : (L.site i).level = (L.site j).level) :
    token L code i = token L code j ∧ localColor L i = localColor L j := by
  have s : localColor L i = localColor L j := by rw [localColor,localColor,Early.base,Early.base,e]
  refine ⟨?_,s⟩
  funext U
  have q : tip L i U = tip L j U := by
    by_cases h : ∃ u, localColor L i u = U
    · have k : ∃ u, localColor L j u = U := s ▸ h
      rw [tip,tip,dite_eq_left h,dite_eq_left k]
    have k : ¬∃ u, localColor L j u = U := by rw [←s]; exact h
    rw [tip,tip,dite_eq_right h,dite_eq_right k]
  simp only [token,e,q]

theorem identical (hu : u ∈ (L.site i).P) (hv : v ∈ (L.site j).P)
    (e : names L code i u = names L code j v) :
    L.site i = L.site j ∧ localColor L i u = localColor L j v := by
  have lev : (L.site i).level = (L.site j).level := code.injective (congrArg Prod.fst e)
  obtain ⟨tokens,city⟩ := token_const (code:=code) lev
  have same : localColor L i u = localColor L j v := identify (code:=code) (by
    rw [e,tokens]; rfl)
  rw [←city] at same
  have own : v ∈ (L.site i).P := by
    refine (L.site i).upper.absorb hu ((span_eq_iff.mp same).mono (edgeGraph_mono ?_))
    intro f h
    obtain ⟨hf,lt⟩ := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨hf,lt.trans_le (Early.base_band L i).2⟩
  exact ⟨Classical.byContradiction fun bad => disjoint_left.mp (Bands.Region.disjoint lev bad) own hv,
    by rw [←city]; exact same⟩

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.identical
