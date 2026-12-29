import CritFPTAS.SCGeomDefs

/-! Matrix constants available before the choice of the D0 tube.
The parameter s is the switch decay. N is the distance bound in G3.
The factor B lies outside the effective row sum. -/

noncomputable section
namespace CritFPTAS.CA1V2J.DartBase

set_option autoImplicit false

def aggregate (d : ℕ) (s Ku Kz : ℝ) : ℝ :=
  let row := Ku * (2 + (1 - Real.exp (-(4 * s)))⁻¹) + Kz * (1 - Real.exp (-s))⁻¹
  let sheet := (d : ℝ) * (4 * ((2*((d:ℝ)+1)) * (2*((d:ℝ)+1)+1)))
  let port := 2 * (4 * sheet) * (2 * SCGeom.CG1 d 2 (((d : ℝ)+1)/d) *
    Real.exp (SCGeom.gammaG1 97 * Real.log d))
  row * (sheet + port) * (3 * ((1 - Real.exp (-s))⁻¹) ^ 4)

def limit (d N : ℕ) (Z : ℝ) : ℝ :=
  let i : ℕ := 0
  let δ := Real.log d / 1048576
  let decay := Real.exp (-(SCGeom.gammaG1 97 * Real.log d / 24))
  let column := 2 * (SCGeom.CG1 d 2 (((d : ℝ)+1)/d) *
    SCGeom.dneg (Real.log d) (SCGeom.gammaG1 97 * i))
  let count := 2 * SC.Hrel.g3C d N 2 2 * (1 + (i : ℝ) + i) ^ 4
  let capacity := (1 * Real.exp (308 * δ * ((i : ℝ) + 1))) * column * (1 - decay)⁻¹
  let rate := column * 1 ^ 3 * count *
    ((1 - (1/2 : ℝ))⁻¹ * ((1 - Real.exp (-δ))⁻¹ ^ 3 * (1 - decay)⁻¹ ^ 4)) ^ 2
  min 1 (min ((1 / 2 : ℝ) ^ 2 / (1 + |capacity|)) (Z / (1 + |rate|)))

def cap (d N : ℕ) (s Ku B Z : ℝ) :=
  limit d N Z / (1 + |B * aggregate d s Ku 0|)

theorem cap_pos (d N : ℕ) (s Ku B Z : ℝ) (hz : 0 < Z) :
    0 < cap d N s Ku B Z := by
  unfold cap limit
  dsimp only
  positivity

end CritFPTAS.CA1V2J.DartBase
end
