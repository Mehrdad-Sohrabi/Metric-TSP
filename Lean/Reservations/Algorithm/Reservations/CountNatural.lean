import Reservations.CountRays

/-!
# Integer weights of the test laws

Each vector is a positive multiple of a ray at mean s/100.
We keep integer weights until the last normalization.
-/
namespace Reservations.Exterior.CertKernel.Count
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

structure Row where
  (a b c d e f : ℕ)

def Row.total (r : Row) := r.a+r.b+r.c+r.d+r.e+r.f
def Row.amt (r : Row) (j : ℕ) : ℕ :=
  if j = 0 then r.a else if j = 1 then r.b else if j = 2 then r.c
  else if j = 3 then r.d else if j = 4 then r.e else 0

def aNat (s : ℕ) := if s < 200 then 2*(s-100) else s
def bNat (s : ℕ) := if s < 200 then 2*(s-100)^2 else s^2-20000

def a1 (s : ℕ) : Row := ⟨100-s,s,0,0,0,0⟩
def a2 (s : ℕ) : Row := ⟨100*(200-s),s*(200-s),s^2,0,0,0⟩
def a3 (s : ℕ) : Row := ⟨20000*(300-s),200*s*(300-s),s^2*(300-s),s^3,0,0⟩
def a4 (s : ℕ) : Row := ⟨2400000000,24000000*s,120000*s^2,400*s^3,s^4,0⟩
def b2 (s : ℕ) : Row := ⟨0,200-s,s-100,0,0,0⟩
def b3 (s : ℕ) : Row := ⟨0,200*(300-s),(300-s)*aNat s,bNat s,0,0⟩
def b4 (s : ℕ) : Row := ⟨0,24000000,120000*aNat s,400*bNat s,s*bNat s,0⟩
def c3 (s : ℕ) : Row := ⟨0,0,300-s,s-200,0,0⟩
def c4 (s : ℕ) : Row := ⟨0,0,120000,400*(s-200),s*(s-200),0⟩
def d3 : Row := ⟨0,0,0,1,0,0⟩
def d4 : Row := ⟨0,0,0,0,1,0⟩
def d5 : Row := ⟨0,0,0,0,0,1⟩

def rows (s : ℕ) : List Row :=
  [a4 s,d3,d4,d5] ++ (if s < 300 then [a3 s] else []) ++
    (if s < 200 then [a2 s] else []) ++
    (if s < 100 then [a1 s] else [b4 s] ++ (if s < 300 then [b3 s] else []) ++
      (if s < 200 then [b2 s] else [c4 s] ++ (if s < 300 then [c3 s] else [])))

noncomputable section
def Row.real (r : Row) : Vector := ⟨r.a,r.b,r.c,r.d,r.e,r.f⟩

def Vector.scale (q : ℝ) (w : Vector) : Vector :=
  ⟨q*w.a,q*w.b,q*w.c,q*w.d,q*w.e,q*w.f⟩

theorem scale_alpha {s : ℕ} (hs : 100 ≤ s) :
    (aNat s : ℝ) = 200*alpha (s/100) ∧ (bNat s : ℝ) = 20000*beta (s/100) := by
  have h₀ : (100:ℝ) ≤ s := by exact_mod_cast hs
  by_cases hm : s < 200
  · have h₁ : (s:ℝ) < 200 := by exact_mod_cast hm
    have e : extra (s/100) = (s:ℝ)/100-1 := by
      unfold extra
      rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    simp only [aNat,bNat,beta,alpha,ite_eq_left hm,e,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hs]
    push_cast
    constructor <;> ring
  · have hm' : 200 ≤ s := by omega
    have h₁ : (200:ℝ) ≤ s := by exact_mod_cast hm'
    have e : extra (s/100) = 1 := by
      unfold extra
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    have h₂ : 20000 ≤ s^2 := by nlinarith
    simp only [aNat,bNat,beta,alpha,ite_eq_right hm,e,Nat.cast_sub h₂]
    push_cast
    constructor <;> ring

theorem row_of_ray {s : ℕ} {w : Vector} (hw : Ray (s/100) w) :
    ∃ r ∈ rows s, ∃ q : ℝ, 0 < q ∧ r.real = Vector.scale q w := by
  have h₁ : (s:ℝ)/100 < 1 ↔ s < 100 := by rw [div_lt_iff₀ (by norm_num)];norm_num
  have h₂ : (s:ℝ)/100 < 2 ↔ s < 200 := by rw [div_lt_iff₀ (by norm_num)];norm_num
  have h₃ : (s:ℝ)/100 < 3 ↔ s < 300 := by rw [div_lt_iff₀ (by norm_num)];norm_num
  have h₄ : 1 ≤ (s:ℝ)/100 ↔ 100 ≤ s := by rw [le_div_iff₀ (by norm_num)];norm_num
  have h₅ : 2 ≤ (s:ℝ)/100 ↔ 200 ≤ s := by rw [le_div_iff₀ (by norm_num)];norm_num
  cases hw with
  | a₁ h =>
    have hh := h₁.mp h
    refine ⟨a1 s,by simp [rows,hh],100,by norm_num,?_⟩
    simp only [a1,Row.real,Vector.scale,Nat.cast_sub hh.le]
    push_cast;congr 1 <;> ring
  | a₂ h =>
    have hh := h₂.mp h
    refine ⟨a2 s,by simp [rows,hh],10000,by norm_num,?_⟩
    simp only [a2,Row.real,Vector.scale,Nat.cast_mul,Nat.cast_sub hh.le]
    push_cast;congr 1 <;> ring
  | a₃ h =>
    have hh := h₃.mp h
    refine ⟨a3 s,by simp [rows,hh],2000000,by norm_num,?_⟩
    simp only [a3,Row.real,Vector.scale,Nat.cast_mul,Nat.cast_sub hh.le]
    push_cast;congr 1 <;> ring
  | a₄ =>
    refine ⟨a4 s,by simp [rows],2400000000,by norm_num,?_⟩
    simp only [a4,Row.real,Vector.scale]
    push_cast;congr 1 <;> ring
  | b₂ hl h =>
    have hh := h₂.mp h
    have hl' := h₄.mp hl
    refine ⟨b2 s,by simp [rows,hh,not_lt.mpr hl'],100,by norm_num,?_⟩
    simp only [b2,Row.real,Vector.scale,Nat.cast_sub hh.le,Nat.cast_sub hl']
    push_cast;congr 1 <;> ring
  | b₃ hl h =>
    have hh := h₃.mp h
    have hl' := h₄.mp hl
    refine ⟨b3 s,by simp [rows,hh,not_lt.mpr hl'],20000,by norm_num,?_⟩
    simp only [b3,Row.real,Vector.scale,Nat.cast_mul,Nat.cast_sub hh.le,
      (scale_alpha hl').1,(scale_alpha hl').2]
    push_cast;congr 1 <;> ring
  | b₄ hl =>
    have hl' := h₄.mp hl
    refine ⟨b4 s,by simp [rows,not_lt.mpr hl'],24000000,by norm_num,?_⟩
    simp only [b4,Row.real,Vector.scale,Nat.cast_mul,(scale_alpha hl').1,(scale_alpha hl').2]
    push_cast;congr 1 <;> ring
  | c₃ hl h =>
    have hh := h₃.mp h
    have hl' := h₅.mp hl
    refine ⟨c3 s,by simp [rows,not_lt.mpr hl',hh,show ¬s < 100 by omega],100,by norm_num,?_⟩
    simp only [c3,Row.real,Vector.scale,Nat.cast_sub hh.le,Nat.cast_sub hl']
    push_cast;congr 1 <;> ring
  | c₄ hl =>
    have hl' := h₅.mp hl
    refine ⟨c4 s,by simp [rows,not_lt.mpr hl',show ¬s < 100 by omega],120000,by norm_num,?_⟩
    simp only [c4,Row.real,Vector.scale,Nat.cast_mul,Nat.cast_sub hl']
    push_cast;congr 1 <;> ring
  | d₃ => exact ⟨d3,by simp [rows],1,by norm_num,by simp [Row.real,d3,Vector.scale]⟩
  | d₄ => exact ⟨d4,by simp [rows],1,by norm_num,by simp [Row.real,d4,Vector.scale]⟩
  | d₅ => exact ⟨d5,by simp [rows],1,by norm_num,by simp [Row.real,d5,Vector.scale]⟩

end
end Reservations.Exterior.CertKernel.Count
