import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D0
import CritFPTAS.CA1V2_D1
import CritFPTAS.CA1V2_D2
import CritFPTAS.CA1V2_D3
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_D5
import CritFPTAS.CA1V2_D6
import CritFPTAS.CA1V2_D7
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_D10
import CritFPTAS.CA1V2_D11
import CritFPTAS.CA1V2_D12

/-!
# CA-1 v2, D13. Assembly of the selected design

The plan and path price are fixed at each positive loss before the instance.
All projections are defined on every input. The guard enters only in
`Stage` (CA1V2JSelected.lean:203–210).
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open AH ReadoutAsm CA2

variable {d m : ℕ}

/-- The common engine for the packed readout model (CA1V2JA.lean:241–315). -/
def kit (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d) : LocalKit Q p x where
  Ω := Ω L p x
  ms := ms L p x
  μ := μ L p x
  prob := prob L p x
  Name := Name L p x
  ft := ft L p x
  de := de L p x
  iv := iv L p x
  kind := kind L p x
  shape := shape L p x
  coef := coef Q L p x
  fore := fore L p x
  env := env L p x
  bs := bs L p x
  phi := phi Q L p x
  du := du L p x
  dz := dz L p x
  dom := dom L
  succ := succ L p x
  delta := delta Q L p x
  sd := sd Q L p x
  E := E L p x
  ng := ng L p x
  ip := ip L p x
  u := u L p x
  v := v L p x
  op := op Q L p x
  mark := mark L p x
  scale := scale L p x

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

local notation "L₀" => plan hd Q ε h

/-- Install D5's pre-grid count in the instance update (CA1V2JA.lean:473–519). -/
def make : Make Q L₀ := fun p x => {
  tune := tune L₀ p x (M20 L₀ p x)
  trace := trace x
  original := original x
  start := start L₀ p x
  reduce := reduce L₀ x
  finals := finals L₀ p x
  value := value Q L₀ p x
  split := split L₀ p x
  parts := parts L₀ p x
  compatible := compatible L₀ p x
  classKey := classKey L₀ p x
  tags := tags L₀ x
  reads := reads L₀ p x
  emissions := emissions x
  M20 := M20 L₀ p x
  horizon := horizon L₀ p x
  rows := rows L₀ p x
  kit := kit Q L₀ p x
  full := full Q L₀ p x
  jet := jet Q L₀ p x
  fiber := fiber L₀ p x
  key := key L₀ p x
  corrections := corrections L₀ p x
  requests := requests L₀ p x
  recipients := recipients L₀ p x
  route := route L₀ p x
  registers := registers L₀ p x
  depth := depth L₀ p x
  updates := updates Q L₀ p x
  shadow := shadow Q L₀ p x
}

/-- Counting uses the engine's sample unchanged (CA1V2JSelected.lean:39–46). -/
def aux (p : Par) (x : Instc d) : Aux (make hd Q ε h p x) where
  count := count (Z hd Q ε h) (make hd Q ε h p x) id
  rounds := rounds L₀ p x
  bracket := bracket Q x
  localVal := localVal Q L₀ p x
  relative := relative L₀ p x
  recorded := recorded L₀ p x
  ban := ban L₀ p x

/-- Uniform prices and their instance producers (CA1V2JA.lean:709–713). -/
def g : SlotData hd Q where
  plan := plan hd Q
  Cg := Cg hd Q
  C18 := C18 hd Q
  make := make hd Q

/-- The fixed family verified by Stage2 (CA1V2JSelected.lean:48–51,208). -/
def ca1 : Design := fun hd Q => {
  g := g hd Q
  Z := Z hd Q
  aux := aux hd Q
}

end CritFPTAS.CA1V2J
end
