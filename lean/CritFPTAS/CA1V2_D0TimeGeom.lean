import CritFPTAS.CA1V2_D0Layout

/-! Uniform geometric constants for the two kinds of optional contacts. -/
noncomputable section
namespace CritFPTAS.CA1V2J.D0.Time
open ConcreteCA1.L

set_option autoImplicit false
variable {d : ℕ}

def extPrice (d : ℕ) : ℝ := 32 * (d : ℝ) * ((d : ℝ) + 1) ^ 3

def param (D : ℕ) (K : ℝ) : GeomG37.Param where
  D0 := D
  Cdisp := 2
  Csup := 1
  Cext := 1 + |K|
  Cpiv := 1 + |K|
  Cf := 1
  Cb := 1
  hCsup := zero_le_one
  hCext := by positivity
  hCpiv := by positivity
  hCf := zero_le_one
  hCb := zero_le_one

def g3first (d D : ℕ) (K : ℝ) : ℝ :=
  2 * SC.Hrel.g3C d D (1 + |K|) (1 + |K|)

theorem g3first_nn (d D : ℕ) (K : ℝ) : 0 ≤ g3first d D K :=
  mul_nonneg (by norm_num) (SC.Hrel.g3C_nonneg d D (by positivity) (by positivity))

def g3rate : ℝ := 4 * SCGeom.c1G7 gammaT

theorem g3rate_pos : 0 < g3rate := by
  norm_num [g3rate, SCGeom.c1G7, gammaT, CmT]

theorem g3rate_lt : g3rate < SCGeom.gammaG1 CmT ^ 2 / 32 := by
  norm_num [g3rate, SCGeom.c1G7, gammaT, SCGeom.gammaG1, CmT]

def g3second (hd : 2 ≤ d) (D : ℕ) (K : ℝ) : ℝ :=
  (GeomG37.g3_second_un (Cm := CmT) hd (by decide)
    g3rate_pos g3rate_lt (param D K)).choose +
  (GeomG37.g3_second_sh (Cm := CmT) hd (by decide)
    g3rate_pos g3rate_lt (param D K)).choose

theorem g3second_nn (hd : 2 ≤ d) (D : ℕ) (K : ℝ) : 0 ≤ g3second hd D K :=
  add_nonneg
    (GeomG37.g3_second_un (Cm := CmT) hd (by decide)
      g3rate_pos g3rate_lt (param D K)).choose_spec.1
    (GeomG37.g3_second_sh (Cm := CmT) hd (by decide)
      g3rate_pos g3rate_lt (param D K)).choose_spec.1

def g4 (d D : ℕ) (K : ℝ) : ℝ :=
  max 2 ((1 + |K|) * 4 * (d : ℝ) ^ (D + 1) * max 1 (SCGeom.CG1 d 2 (((d : ℝ)+1)/d)))

theorem g4_ge (d D : ℕ) (K : ℝ) : 2 ≤ g4 d D K := le_max_left _ _

end CritFPTAS.CA1V2J.D0.Time
end
