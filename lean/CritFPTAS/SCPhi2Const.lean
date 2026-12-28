import CritFPTAS.SCPhiPlace
import CritFPTAS.SCZ12Defs
import CritFPTAS.ProbeG9Core
import CritFPTAS.Probe2LAYOUTCore
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# D6 round 2 (`d6phi2`): the constants of Φ, version 2 (`SCPhi2Const`)

Obligation `d6phi2` (D6 round 2).  Design log: `reports/SCPHI2-design.md`.  This file does **not**
edit the v1 definitions (`SCPhiPlace.PhiConst`); it adds the versioned `PhiConst2` alongside, with
a projection `PhiConst2.toV1` so that every v1 definition and lemma that survives is reused.

## Changes applied (authoritative lists: GAPS 2026-12-23 ~13:50 and ~16:00; PROBE-SYNTHESIS §3.1;
PROBE2-SYNTHESIS §4.1; GAPS "(Z12) consumer obligations")

* **D-1** ((G9) in slope form, round-1 synthesis §3.1): the slope `S₉ = ⌈1/δ⌉₊` and the offset
  `K₉ = ⌈D_c + C_Z⌉₊` with `C_Z = (1+δ)h₀ + δ` are **definitions** of the constants (`S9`, `K9`),
  not free fields (P16: computations are fixed definitions); `δ` (`deltaZ1`) is a field, with the
  source condition `0 < 2δ ≤ ω < 1/4` (`shortening.md:32`, reused `ProbeG9.ParamOK`) in `Ok`.
* **D2-3** (LAYOUT N1, L1): the block constants `Lblk`, `bblk` with `Ok` clause
  `4(Lblk + bblk + 1) ≤ Blast` (`B_last = 4(L+b+1)`, reused `Probe2Layout.Blast`); `Blast + Dc ≤ Bbuf`
  is kept (v1); `Dstar := d^(3·Blast+3)` and `h0 := Blast + 1` are definitions; `PhiConst.c₁` is
  renamed `c1WL` (the W-L span constant, PARAMS-SC #52; not `c1G7` of (G7)).
* **(Z12) consumer obligation** (GAPS 2026-12-23, scz12 review): the (Z12) loss `ε_Z12` and the
  counting constant `C` are fields (`epsZ12`, `CZ12`); `B′ = z12B ε C` (`BZ12`) is a definition
  (reused `SC.Z12.z12B`).
* **D-11** (PRED H-names): the (B21) marker scale `K` of `H_i^{B21} = K·d′_i` (future-dependent) is
  the field `KmarkB21`, a name distinct from the (N4) cap `H_i` (which lives in the rows,
  `RowD.rho`).
* **D6-HID constants** (`projection.md:96`: "Fix a smooth `h` taking values in `[0,1]` with open
  zero and one plateaux"; `shortening.md:13`: "an independent threshold with a fixed smooth density
  supported on `[1/2,1]`"): the fixed functions `hProm` and `thDens` are constants of Φ, chosen
  before every input.
* **D6-UNIV constant** (v1 risk R7; M2 `RDConst.Caux`): `Caux`, the auxiliary-degree ratio
  `aux ≤ Caux·cost` enforced on the record universe.

* **Statement review (2026-12-23, item MEDIUM):** `Ok` gains the PARAMS-SC #47 clause
  `B_last + 1 ≤ D_c` (`D₀ ≥ B_last`), so that `Probe2Layout.BufFacts` follows from `Ok`
  (`Ok.bufFacts`, proved).  Non-vacuity of `Ok` is the frozen node `ok_satisfiable`.

Everything here is a definition or a proved arithmetic fact (sorry-free).

Reused: `SC.Phi.PhiConst`, `PhiConst.Ok`, `PhiConst.beta`, `ell0` (v1, root); `ProbeG9.ParamOK`,
`ProbeG9.CZ`, `ProbeG9.sharp_of_paramOK` (probe round 1, `ProbeG9Core`); `Probe2Layout.Blast`,
`Probe2Layout.K9`, `Probe2Layout.BufFacts` (probe round 2, `Probe2LAYOUTCore`); `SC.Z12.z12B`.
-/

namespace CritFPTAS.SC.Phi

open Finset

/-- **The fixed constants of D6, version 2** (PARAMS-SC names; design log §3).  Fields of v1 keep
their meaning (`c₁` renamed `c1WL`); new fields: the block constants `Lblk, bblk` (D2-3), the (G9)
rate `deltaZ1` and the (K4) fraction `omegaK4` (D-1), the (Z12) constants `epsZ12, CZ12`, the (B21)
marker scale `KmarkB21` (D-11), the auxiliary ratio `Caux`, and the two fixed functions of the
hidden law, `hProm` (projection §2) and `thDens` (shortening (Z1)). -/
structure PhiConst2 where
  g : ℕ
  Bbuf : ℕ
  Blast : ℕ
  Dc : ℕ
  c1WL : ℕ
  Hc : ℕ
  ε0 : ℝ
  M20 : ℕ
  Lblk : ℕ
  bblk : ℕ
  deltaZ1 : ℝ
  omegaK4 : ℝ
  epsZ12 : ℝ
  CZ12 : ℝ
  KmarkB21 : ℝ
  Caux : ℕ
  hProm : ℝ → ℝ
  thDens : ℝ → ℝ

namespace PhiConst2

variable (K : PhiConst2)

/-- The v1 constants (`c1WL ↦ c₁`), so that every v1 definition is reused unchanged. -/
def toV1 : PhiConst :=
  ⟨K.g, K.Bbuf, K.Blast, K.Dc, K.c1WL, K.Hc, K.ε0, K.M20⟩

/-- **`h₀ = B_last + 1`** (D2-3; LAYOUT L1: "h₀ := B_last + 1"; SC-SHORTENING.I4). -/
def h0 : ℕ := K.Blast + 1

/-- **`D_* = d^{3B_last+3}`** (D2-3; LAYOUT L1: "D_* = d^{3B_last+3}"; G9 S1 witness-free radius). -/
def Dstar (d : ℕ) : ℕ := d ^ (3 * K.Blast + 3)

/-- **`C_Z = (1+δ)h₀ + δ`** (round-1 synthesis D-1; reused `ProbeG9.CZ`). -/
noncomputable def CZ : ℝ := ProbeG9.CZ K.deltaZ1 K.h0

/-- **The (G9) slope `S₉ = ⌈1/δ⌉₊`** (D-1: "S = ⌈1/δ⌉₊"). -/
noncomputable def S9 : ℕ := ⌈1 / K.deltaZ1⌉₊

/-- **The (G9) offset `K₉ = ⌈D_c + C_Z⌉₊`** (D-1: "K = ⌈D_c + C_Z⌉₊"). -/
noncomputable def K9 : ℕ := ⌈(K.Dc : ℝ) + K.CZ⌉₊

/-- **`B′ = z12B(ε_Z12, C)`** of (Z12) (reused `SC.Z12.z12B`; GAPS "(Z12) consumer obligations"). -/
noncomputable def BZ12 : ℝ := SC.Z12.z12B K.epsZ12 K.CZ12

/-- **The side conditions** (each clause quotes its source):
* v1 (`PhiConst.Ok` of `toV1`): `g ≥ 6`, `g > 4B_buf + 4`, `D_c ≥ 1`, `B_last + D_c ≤ B_buf`,
  `ε0 > 0`;
* D2-3 / LAYOUT L1: `1 ≤ L` and `4(L + b + 1) ≤ B_last` ("B_blk := B_last := 4(L_blk + b_blk + 1)
  … Instantiation clause: `4*(Lblk+bblk+1) ≤ Blast`");
* D-1 / `shortening.md:32`: "Use the natural stop of (K4) with parameters `0<2δ≤ω<1/4`"
  (`ProbeG9.ParamOK`);
* (Z12): `ε > 0`, `C ≥ 0` (`SC.Z12.z12_bound`'s hypotheses `hε`, `hC`);
* `projection.md:96`: `h` smooth with values in `[0,1]`;
* `shortening.md:13`: the threshold density is smooth, nonnegative, supported in `[1/2,1]`, of
  mass one;
* `projection.md:96`: `h` has "open zero and one plateaux, constant near both endpoints";
* **A20-POS** (`SCAn.A20.a20Dens_nonneg`; `cover.md` §3: "The positive lower bound of the starting
  density ensures positivity for large `C_ε`"): the truncation degree `M20` is large enough that the
  truncated (A20) density is nonnegative, so that the (A20)-fin grid weights form a probability law
  (needed when the atoms are part of M2's `ΦHid`; v1 needed only the moments);
* **PARAMS-SC #47 / LAYOUT `BufFacts.cover`** (`cover.md:21`: "This covers all block and last-piece
  displacements", `D₀ ≥ B_last` with `D_c = D₀ + 1`): `B_last + 1 ≤ D_c` (statement review of
  `d6phi2`, item MEDIUM: added so that the LAYOUT consumers can derive `Probe2Layout.BufFacts` from
  `Ok`, `Ok.bufFacts`). -/
def Ok : Prop :=
  K.toV1.Ok ∧ 1 ≤ K.Lblk ∧ Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast ∧
    ProbeG9.ParamOK K.deltaZ1 K.omegaK4 ∧ 0 < K.epsZ12 ∧ 0 ≤ K.CZ12 ∧
    (∀ n : ℕ, ContDiff ℝ n K.hProm) ∧ (∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1) ∧
    (∀ n : ℕ, ContDiff ℝ n K.thDens) ∧ (∀ x, 0 ≤ K.thDens x) ∧
    (∀ x, K.thDens x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 1) ∧
    ∫ x in Set.Icc (1 / 2 : ℝ) 1, K.thDens x = 1 ∧
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ (∀ x, x ≤ a → K.hProm x = 0) ∧
      (∀ x, b ≤ x → K.hProm x = 1)) ∧
    (∀ u v : ℝ, 0 ≤ SCAn.A20.a20Dens K.ε0 (SCAn.A20.a20C K.ε0) K.M20 u v) ∧
    K.Blast + 1 ≤ K.Dc

variable {K}

/-- The A20-POS clause of `Ok`. -/
theorem Ok.a20pos (hK : K.Ok) :
    ∀ u v : ℝ, 0 ≤ SCAn.A20.a20Dens K.ε0 (SCAn.A20.a20C K.ε0) K.M20 u v :=
  hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The PARAMS-SC #47 clause of `Ok` (`D₀ = D_c − 1 ≥ B_last`). -/
theorem Ok.cover (hK : K.Ok) : K.Blast + 1 ≤ K.Dc := hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem Ok.v1 (hK : K.Ok) : K.toV1.Ok := hK.1

theorem Ok.param (hK : K.Ok) : ProbeG9.ParamOK K.deltaZ1 K.omegaK4 := hK.2.2.2.1

theorem Ok.delta_pos (hK : K.Ok) : 0 < K.deltaZ1 := hK.param.pos

/-- `S₉ ≥ 1` (D-1: "`1 ≤ S9` in `Ok`" — here a consequence, since `δ < 1/4`). -/
theorem Ok.one_le_S9 (hK : K.Ok) : 1 ≤ K.S9 := by
  have hp := hK.param
  have hδ := hp.pos
  have h1 : (1 : ℝ) ≤ 1 / K.deltaZ1 := by
    rw [le_div_iff₀ hδ]; linarith [hp.two_le, hp.lt_quarter]
  unfold S9
  exact_mod_cast le_trans h1 (Nat.le_ceil _)

/-- `C_Z ≥ 0`. -/
theorem Ok.CZ_nonneg (hK : K.Ok) : 0 ≤ K.CZ := by
  have := hK.delta_pos
  unfold CZ ProbeG9.CZ
  positivity

/-- The two buffer clauses of `Ok` used by the LAYOUT consumers: `B_last + D_c ≤ B_buf` and
`4B_buf + 4 < g`. -/
theorem Ok.buf (hK : K.Ok) : K.Blast + K.Dc ≤ K.Bbuf ∧ 4 * K.Bbuf + 4 < K.g :=
  ⟨hK.1.2.2.2.1, hK.1.2.1⟩

/-- **The LAYOUT buffer facts from `Ok`** (**proved**; statement review item MEDIUM): with
`D₀ = D_c − 1`, `Probe2Layout.BufFacts B_last D₀ B_buf g` (`cover`: `D₀ ≥ B_last`, PARAMS-SC #47;
`buf`: `B_last + D_c ≤ B_buf`; `gap`: `4B_buf + 4 < g`). -/
theorem Ok.bufFacts (hK : K.Ok) : Probe2Layout.BufFacts K.Blast (K.Dc - 1) K.Bbuf K.g := by
  have h1 := hK.cover
  have h2 := hK.buf
  exact ⟨by omega, by omega, h2.2⟩

/-- `h₀ = B_last + 1 ≥ 4(L+b+1) + 1` (D2-3). -/
theorem Ok.h0_ge (hK : K.Ok) : 4 * (K.Lblk + K.bblk + 1) + 1 ≤ K.h0 := by
  have := hK.2.2.1
  unfold Probe2Layout.Blast at this
  unfold h0; omega

/-- **Bridge to LAYOUT's `K₉`** (`Probe2Layout.K9 δ D₀ B_last = (D₀+1) + C_Z(δ, B_last+1)`): with
`D_c = D₀ + 1`, `K₉ = ⌈Probe2Layout.K9 δ (D_c − 1) B_last⌉₊`. -/
theorem K9_eq_layout (hDc : 1 ≤ K.Dc) :
    K.K9 = ⌈Probe2Layout.K9 K.deltaZ1 (K.Dc - 1) K.Blast⌉₊ := by
  have : ((K.Dc - 1 : ℕ) : ℝ) + 1 = (K.Dc : ℝ) := by
    rw [Nat.cast_sub hDc]; push_cast; ring
  unfold K9 Probe2Layout.K9 CZ h0
  rw [this]

/-- **(G9) in slope form from the affine form** (D-1; adjudicator `g9_slope_form`, re-proved here):
if `δt ≤ m + D_c + C_Z` then `t ≤ S₉(m + K₉)`. -/
theorem g9_slope (hK : K.Ok) {m t : ℕ} (hG9 : K.deltaZ1 * t ≤ m + K.Dc + K.CZ) :
    t ≤ K.S9 * (m + K.K9) := by
  have hδ := hK.delta_pos
  have hCZ := hK.CZ_nonneg
  have hK' : (K.Dc : ℝ) + K.CZ ≤ (K.K9 : ℝ) := Nat.le_ceil _
  have hS : 1 / K.deltaZ1 ≤ (K.S9 : ℝ) := Nat.le_ceil _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hK0 : (0 : ℝ) ≤ K.K9 := Nat.cast_nonneg _
  have ht : (t : ℝ) ≤ (1 / K.deltaZ1) * (m + K.K9) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
    nlinarith
  have h2 : (1 / K.deltaZ1) * ((m : ℝ) + K.K9) ≤ (K.S9 : ℝ) * (m + K.K9) :=
    mul_le_mul_of_nonneg_right hS (by positivity)
  exact_mod_cast le_trans ht h2

end PhiConst2

end CritFPTAS.SC.Phi
