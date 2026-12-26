import Std

/-! Gaussian Fermat at multiples of 19. Lean 4.24.0, standard library only.
The multiplication law, finite checks and abstract iteration are proved below.
The number-field argument producing a bounded, successor-closed set of
valuations from a counterexample is an explicit hypothesis. See Sections 3–5.
-/
namespace Gaussian19
structure GInt where
  re : Int
  im : Int

namespace GInt
instance : Zero GInt := ⟨⟨0,0⟩⟩
instance : One GInt := ⟨⟨1,0⟩⟩
instance : Add GInt := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Mul GInt := ⟨fun a b =>
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩
def power (a : GInt) : Nat → GInt
  | 0 => 1
  | n+1 => power a n * a
instance : Pow GInt Nat := ⟨power⟩

theorem mr (a b : GInt) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mi (a b : GInt) : (a*b).im = a.re*b.im + a.im*b.re := rfl
theorem one_re : (1 : GInt).re = 1 := rfl
theorem one_im : (1 : GInt).im = 0 := rfl

theorem assoc (a b c : GInt) : a * b * c = a * (b * c) := by
  change GInt.mk _ _ = GInt.mk _ _
  congr 1 <;> simp only [mr, mi] <;> grind

theorem power_add (a : GInt) (m n : Nat) :
    a ^ (m+n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    change a ^ m = a ^ m * (1 : GInt)
    generalize a ^ m = b
    cases b
    change GInt.mk _ _ = GInt.mk _ _
    congr 1 <;> simp only [one_re, one_im] <;> grind
  | succ n ih =>
    change a ^ (m+n) * a = a ^ m * (a ^ n * a)
    rw [ih, assoc]

theorem power_mul (a : GInt) (m n : Nat) :
    a ^ (m*n) = (a ^ m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, power_add, ih]
    rfl

def norm (a : GInt) : Int := a.re*a.re + a.im*a.im
theorem norm_mul (a b : GInt) : norm (a*b) = norm a * norm b := by
  simp only [norm, mr, mi]
  grind

theorem norm_ne {a : GInt} (ha : a ≠ 0) : norm a ≠ 0 := by
  intro h
  unfold norm at h
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have hx : 0 ≤ -x := by omega
      have hh := Int.mul_nonneg hx hx
      grind
  have hr := sq a.re
  have hi := sq a.im
  have xr : a.re * a.re = 0 := by omega
  have xi : a.im * a.im = 0 := by omega
  have r := (Int.mul_eq_zero.mp xr).elim id id
  have i := (Int.mul_eq_zero.mp xi).elim id id
  apply ha
  cases a
  simp at r i
  subst_vars
  rfl

theorem power_ne {a : GInt} (n : Nat) (ha : a ≠ 0) : a ^ n ≠ 0 := by
  induction n with
  | zero => exact fun h => absurd (congrArg GInt.re h) (by decide : (1:Int) ≠ 0)
  | succ n ih =>
    intro h
    change a ^ n * a = 0 at h
    have hz := congrArg norm h
    rw [norm_mul] at hz
    exact (Int.mul_eq_zero.mp hz).elim (norm_ne ih) (norm_ne ha)
end GInt

def Holds (k : Nat) : Prop :=
  ∀ a b c : GInt, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^k + b^k ≠ c^k

theorem multiples {k : Nat} (h : Holds k) (n : Nat) : Holds (k*n) := by
  intro a b c ha hb hc heq
  rw [Nat.mul_comm k n, GInt.power_mul, GInt.power_mul, GInt.power_mul] at heq
  exact h _ _ _ (GInt.power_ne n ha) (GInt.power_ne n hb) (GInt.power_ne n hc) heq

theorem family_iff : Holds 19 ↔ ∀ n : Nat, 0 < n → Holds (19*n) := by
  constructor
  · exact fun h n _ => multiples h n
  · intro h
    simpa only [Nat.mul_one] using h 1 Nat.one_pos

theorem paper_form {k : Nat} (hk : Holds k) (a b c : GInt)
    (h : a ^ k + b ^ k = c ^ k) : a * b * c = 0 := by
  have zl (x : GInt) : 0 * x = 0 := by
    change GInt.mk (0*x.re - 0*x.im) (0*x.im + 0*x.re) = GInt.mk 0 0
    simp
  have zr (x : GInt) : x * 0 = 0 := by
    change GInt.mk (x.re*0 - x.im*0) (x.re*0 + x.im*0) = GInt.mk 0 0
    simp
  by_cases ha : a = 0
  · subst a; simp only [zl]
  by_cases hb : b = 0
  · subst b; simp only [zl, zr]
  by_cases hc : c = 0
  · subst c; simp only [zr]
  exact (hk a b c ha hb hc h).elim

theorem fermat19n (base19 : Holds 19) (n : Nat) (hn : 0 < n)
    (a b c : GInt) (h : a^(19*n) + b^(19*n) = c^(19*n)) : a*b*c = 0 :=
  paper_form (family_iff.mp base19 n hn) a b c h

def height (m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => 2*height m n - 19

theorem closed_form (m : Nat) (hm : 19 < m) (n : Nat) :
    height m n = 19 + 2^n*(m-19) := by
  induction n with
  | zero => simp [height]; omega
  | succ n ih =>
    rw [height, ih, Nat.pow_succ, Nat.mul_right_comm (2^n) 2 (m-19)]
    omega

theorem growth (m : Nat) (hm : 19 < m) (n : Nat) : m+n ≤ height m n := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [height]; omega

/-- V is the finite list of possible valuations at one fixed P for one fixed S. -/
theorem no_iteration (V : List Nat) (m : Nat) (hm : 19 < m) (start : m ∈ V)
    (step : ∀ v ∈ V, 19 < v → 2*v-19 ∈ V) : False := by
  have mem (n : Nat) : height m n ∈ V := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have := growth m hm n
      exact step _ ih (by omega)
  have bound (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rw [List.sum_cons]
      rcases hx with h | h
      · omega
      · have := ih h; omega
  have := bound V _ (mem V.sum)
  have := growth m hm V.sum
  omega


namespace Checks
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000
def J : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 25, 27, 29, 31, 33, 35]
def M : List (List Nat) := [[8, 14, 2, 17, 0, 13, 11, 7, 18, 10, 1, 10, 7, 5, 16, 2, 17],
  [14, 0, 7, 10, 7, 2, 13, 16, 10, 11, 17, 8, 2, 13, 18, 1, 5],
  [2, 7, 10, 17, 16, 10, 13, 8, 0, 5, 13, 7, 18, 17, 14, 11, 1],
  [17, 10, 17, 7, 11, 8, 7, 5, 2, 2, 0, 1, 13, 10, 13, 14, 18],
  [0, 7, 16, 11, 2, 1, 17, 18, 8, 13, 10, 14, 7, 2, 10, 17, 13],
  [13, 2, 10, 8, 1, 16, 0, 11, 17, 14, 10, 5, 17, 7, 13, 18, 2],
  [11, 13, 13, 7, 17, 0, 18, 2, 17, 16, 2, 10, 5, 14, 1, 7, 8],
  [7, 16, 8, 5, 18, 11, 2, 14, 7, 13, 17, 2, 10, 10, 0, 13, 17],
  [18, 10, 0, 2, 8, 17, 17, 7, 7, 1, 13, 16, 14, 13, 2, 5, 11],
  [10, 11, 5, 2, 13, 14, 16, 13, 1, 7, 7, 17, 17, 8, 2, 0, 10],
  [1, 17, 13, 0, 10, 10, 2, 17, 13, 7, 14, 2, 11, 18, 5, 8, 16],
  [10, 8, 7, 1, 14, 5, 10, 2, 16, 17, 2, 18, 0, 17, 7, 13, 13],
  [7, 2, 18, 13, 7, 17, 5, 10, 14, 17, 11, 0, 16, 1, 8, 10, 2],
  [5, 13, 17, 10, 2, 7, 14, 10, 13, 8, 18, 17, 1, 2, 11, 16, 7],
  [16, 18, 14, 13, 10, 13, 1, 0, 2, 2, 5, 7, 8, 11, 7, 17, 10],
  [2, 1, 11, 14, 17, 18, 7, 13, 5, 0, 8, 13, 10, 16, 17, 10, 7],
  [17, 5, 1, 18, 13, 2, 8, 17, 11, 10, 16, 13, 2, 7, 10, 7, 0]]
def V : List (List Nat) := [[4, 2, 5, 15, 10, 17, 0, 16, 9, 14, 7, 4, 6, 13, 8, 18, 2],
  [2, 8, 2, 2, 9, 10, 13, 17, 17, 8, 16, 17, 17, 16, 15, 4, 0],
  [5, 2, 5, 15, 5, 17, 1, 13, 2, 6, 16, 7, 9, 10, 2, 0, 7],
  [15, 2, 15, 0, 17, 6, 12, 8, 8, 4, 2, 0, 8, 11, 2, 12, 9],
  [10, 9, 5, 17, 3, 17, 15, 7, 13, 4, 5, 17, 16, 11, 6, 15, 5],
  [17, 10, 17, 6, 17, 6, 14, 6, 4, 16, 13, 8, 4, 4, 10, 2, 13],
  [0, 13, 1, 12, 15, 14, 5, 8, 7, 6, 16, 0, 10, 7, 4, 2, 15],
  [16, 17, 13, 8, 7, 6, 8, 6, 15, 4, 11, 13, 12, 11, 3, 8, 11],
  [9, 17, 2, 8, 13, 4, 7, 15, 8, 6, 16, 15, 8, 3, 17, 10, 15],
  [14, 8, 6, 4, 4, 16, 6, 4, 6, 13, 13, 2, 1, 17, 7, 11, 10],
  [7, 16, 16, 2, 5, 13, 16, 11, 16, 13, 16, 15, 15, 4, 0, 15, 3],
  [4, 17, 7, 0, 17, 8, 0, 13, 15, 2, 15, 9, 1, 9, 1, 0, 15],
  [6, 17, 9, 8, 16, 4, 10, 12, 8, 1, 15, 1, 14, 13, 16, 18, 14],
  [13, 16, 10, 11, 11, 4, 7, 11, 3, 17, 4, 9, 13, 6, 15, 13, 1],
  [8, 15, 2, 2, 6, 10, 4, 3, 17, 7, 0, 1, 16, 15, 12, 18, 8],
  [18, 4, 0, 12, 15, 2, 2, 8, 10, 11, 15, 0, 18, 13, 18, 18, 18],
  [2, 0, 7, 9, 5, 13, 15, 11, 15, 10, 3, 15, 14, 1, 8, 18, 8]]

theorem order : 4^76 % 1217 = 1 ∧ 4^38 % 1217 ≠ 1 ∧ 4^4 % 1217 ≠ 1 := by decide
theorem prime1217 : ((List.range 34).all fun i => 1217%(i+2) != 0) = true := by
  decide +kernel
theorem consecutive : ((List.range 1217).all fun i =>
    i^64 % 1217 != 1 || (i+1)^64 % 1217 != 1) = true := by decide +kernel
theorem excluded : 19^64 % 1217 = 76 := by decide

def val (a b : Nat) : Nat :=
  let r := a*b%76
  let w := 2436 - (4^r%1217 + 4^(76-r)%1217)
  (w%1217)^64%1217
def rowCheck (b : Nat) (row : List Nat) : Bool :=
  row.length == 17 && (J.zip row).all fun (a,m) =>
    m < 19 && val a b == 4^(4*m)%1217
theorem matrixEntries :
    (J.length == 17 && M.length == 17 &&
     (J.zip M).all fun (b,row) => rowCheck b row) = true := by decide +kernel

-- V contains the rows of the inverse; M and its inverse are symmetric.
def dot (x y : List Nat) := ((x.zip y).map fun (a,b) => a*b).sum % 19
def checkRow (r : List Nat) (i : Nat) : Bool :=
  (V.zipIdx.all fun (c,j) => dot r c == (if i == j then 1 else 0))
theorem rightInverse :
    (V.length == 17 && V.all (fun c => c.length == 17) &&
     M.zipIdx.all fun (r,i) => checkRow r i) = true := by decide +kernel
end Checks

/-- External mathematical implication. The class field argument, its
application to factor ratios, and S-unit finiteness are not formalized.
The independent finite checks above do not discharge this premise. -/
def FieldBridge : Prop :=
  ∀ a b c : GInt, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^19 + b^19 = c^19 →
  ∃ (V : List Nat) (m : Nat), 19 < m ∧ m ∈ V ∧
    ∀ v ∈ V, 19 < v → 2*v-19 ∈ V

theorem base19_of_bridge (bridge : FieldBridge) : Holds 19 := by
  intro a b c ha hb hc h
  obtain ⟨V,m,hm,start,step⟩ := bridge a b c ha hb hc h
  exact no_iteration V m hm start step

theorem bridge_iff_base : FieldBridge ↔ Holds 19 := by
  constructor
  · exact base19_of_bridge
  · intro h a b c ha hb hc heq
    exact (h a b c ha hb hc heq).elim

theorem paper19 (bridge : FieldBridge) (n : Nat) (hn : 0 < n)
    (a b c : GInt) (h : a^(19*n) + b^(19*n) = c^(19*n)) : a*b*c = 0 :=
  fermat19n (base19_of_bridge bridge) n hn a b c h
end Gaussian19

#print Gaussian19.FieldBridge
#print axioms Gaussian19.Checks.consecutive
#print axioms Gaussian19.Checks.matrixEntries
#print axioms Gaussian19.Checks.rightInverse
#print axioms Gaussian19.closed_form
#print axioms Gaussian19.no_iteration
#print axioms Gaussian19.family_iff
#print axioms Gaussian19.paper19
#check Gaussian19.fermat19n
#check Gaussian19.paper19
#print axioms Gaussian19.bridge_iff_base
#check Gaussian19.bridge_iff_base
