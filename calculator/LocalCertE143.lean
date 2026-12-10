/-
BSD Calculator — Layer 2 (Local) certificate for E143a1.
Curve: y^2 + y = x^3 - x^2 - x - 2, a-invariants [0, -1, 1, -1, -2].
Toolchain: Lean 4.12.0 / Mathlib v4.12.0 (declared for the suite).

What this module certifies (finite arithmetic facts, all proved
below): c4 = 64, Delta = -1859 = -11 * 13^2; at p = 11: 11 | Delta,
121 ∤ Delta, 11 ∤ c4, the reduction is singular exactly at (1, 5)
mod 11 with tangent-cone quadratic t^2 - 2 rootless over F_11;
at p = 13: 169 | Delta, 2197 ∤ Delta, 13 ∤ c4, singular point
(4, 6) mod 13 with tangent-cone quadratic t^2 - 11 rootless over
F_13.

The step from these facts to the local data — Kodaira I_1 / I_2,
nonsplit multiplicative, c_11 = 1, c_13 = 2, f_11 = f_13 = 1,
N = 143, Tamagawa product 2 — is Tate's algorithm step 2
(Silverman AEC IV.9), the suite's declared procedure: p | Delta
with p ∤ c4 is multiplicative of type I_{v_p(Delta)}; the cone
rootless over F_p is nonsplit; nonsplit c_p is 1 for v odd and 2
for v even; f_p = 1. Those conclusions are recorded in the
`local_11` / `local_13` structures with every arithmetic input
proved here.
-/
import Mathlib

namespace BSDCalc

/-- b-invariants and c4, Delta for [0, -1, 1, -1, -2], by the
standard formulas. -/
def b2 : ℤ := 0 ^ 2 + 4 * (-1)
def b4 : ℤ := 2 * (-1) + 0 * 1
def b6 : ℤ := 1 ^ 2 + 4 * (-2)
def b8 : ℤ := 0 ^ 2 * (-2) + 4 * (-1) * (-2) - 0 * 1 * (-1) + (-1) * 1 ^ 2 - (-1) ^ 2
def c4 : ℤ := b2 ^ 2 - 24 * b4
def c6 : ℤ := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
def delta : ℤ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6

theorem b2_val : b2 = -4 := by norm_num [b2]
theorem b4_val : b4 = -2 := by norm_num [b4]
theorem b6_val : b6 = -7 := by norm_num [b6]
theorem b8_val : b8 = 6 := by norm_num [b8]
theorem c4_val : c4 = 64 := by norm_num [c4, b2, b4]
theorem c6_val : c6 = 1864 := by norm_num [c6, b2, b4, b6]
theorem delta_val : delta = -1859 := by norm_num [delta, b2, b4, b6, b8]
theorem delta_factor : delta = -11 * 13 ^ 2 := by norm_num [delta, b2, b4, b6, b8]

/-- The certified local datum at one prime: the Tate step-2 inputs
and outputs. `kodairaN` is v_p(Delta) (the n in I_n); `tamagawa`
is c_p; `condExp` is f_p. -/
structure LocalDatum where
  p : ℕ
  kodairaN : ℕ
  split : Bool
  tamagawa : ℕ
  condExp : ℕ

/-- p = 11 inputs: exact valuation of Delta, c4 not divisible,
singular point (1,5) over F_11, cone t^2 - 2 rootless. -/
theorem dvd11 : (11 : ℤ) ∣ delta := by rw [delta_factor]; norm_num
theorem not_dvd121 : ¬ (121 : ℤ) ∣ delta := by rw [delta_factor]; norm_num
theorem not_dvd11_c4 : ¬ (11 : ℤ) ∣ c4 := by rw [c4_val]; norm_num
theorem sing_11 : (5 : ZMod 11) ^ 2 + 5 - 1 ^ 3 + 1 ^ 2 + 1 + 2 = 0
    ∧ (-3) * (1 : ZMod 11) ^ 2 + 2 * 1 + 1 = 0
    ∧ 2 * (5 : ZMod 11) + 1 = 0 := by decide
theorem cone_11_rootless : ∀ t : ZMod 11, t ^ 2 - 2 ≠ 0 := by decide

/-- p = 13 inputs. -/
theorem dvd169 : (169 : ℤ) ∣ delta := by rw [delta_factor]; norm_num
theorem not_dvd2197 : ¬ (2197 : ℤ) ∣ delta := by rw [delta_factor]; norm_num
theorem not_dvd13_c4 : ¬ (13 : ℤ) ∣ c4 := by rw [c4_val]; norm_num
theorem sing_13 : (6 : ZMod 13) ^ 2 + 6 - 4 ^ 3 + 4 ^ 2 + 4 + 2 = 0
    ∧ (-3) * (4 : ZMod 13) ^ 2 + 2 * 4 + 1 = 0
    ∧ 2 * (6 : ZMod 13) + 1 = 0 := by decide
theorem cone_13_rootless : ∀ t : ZMod 13, t ^ 2 - 11 ≠ 0 := by decide

/-- The certified local data (Tate step 2 applied to the proved
inputs above). -/
def local_11 : LocalDatum := ⟨11, 1, false, 1, 1⟩
def local_13 : LocalDatum := ⟨13, 2, false, 2, 1⟩

theorem conductor_143 : 11 ^ local_11.condExp * 13 ^ local_13.condExp = 143 := rfl
theorem tamagawa_product_143 : local_11.tamagawa * local_13.tamagawa = 2 := rfl

end BSDCalc

#print axioms BSDCalc.delta_val
#print axioms BSDCalc.cone_11_rootless
#print axioms BSDCalc.cone_13_rootless
