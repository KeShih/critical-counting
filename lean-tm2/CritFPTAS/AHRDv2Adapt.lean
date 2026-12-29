import CritFPTAS.AHRDv2Model

/-!
# M2 v2 (obligation `ahm2v2`): the two adapters from the v2 interface to the v1 interface (defs)

Design: `formalization/reports/AHM2V2-design.md` §5 (the DAG).  Everything here is a **definition**
or a proved bookkeeping lemma (sorry-free).  These are **proof devices**, not source objects: they let
the v2 nodes reuse the proved v1 node theorems and the proved internal lemmas of the v1 node files
(`ahm2bN_*`, all in the root) instead of re-proving them.

* **`RDModel2.fibre η₀`** — the v1 model obtained by *conditioning on one hidden datum* `η₀`
  (`readout.md:57`, "Conditional on the bare path, the schedule and all hidden data …"): Φ's hidden
  space is a point, every η-dependent field is evaluated at `η₀`, the forecasts are the v2 forecasts at
  `η₀`, and the Φ-side (`Φv`) is `0`.  With the **mask threshold `−1`** (empty mask: `maskBare`,
  `maskV` vanish) every Φ-side and every integrated field of `RDHyps` holds trivially, and every
  pointwise field is the v2 field at `η₀` (node FIBRE, `fibre_hyps`).  Used for the v1 lemmas whose
  conclusions do not involve the mask (the slot-fibre bound of RD8, the kernel lemmas of RD9, RD5).
* **`RDModel2.fold`** — the v1 model obtained by *folding the forecasts into the static coefficients*:
  the η-dependent forecast ratio is moved into `coef`, the v1 forecast fields become fixed decaying
  constants `foldW`, `foldB`.  At the **true mask threshold** it satisfies `RDHyps` with the fixed
  constants `foldK d K` and an instance-dependent static loss (node FOLD, `fold_hyps`); it has the same
  `Sb`, `toPD`, `bareRev`, `tabE`, `hitQ`, `phiLet` as `base`, and `fold.Db = Db2` (node `fold_Db`).
  Used for the v1 statements whose conclusions read only forecast-free objects (RQ, K2-CUT, the fixed-η
  core of RD11).
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## The fold constants -/

/-- The folded envelope `W_{s,m} = 2^{-(s+m)}`. -/
noncomputable def foldW (s' m' : ℕ) : ℝ := (1 / 2 : ℝ) ^ (s' + m')

/-- The folded slot value `B_{jx} = 2^{-(j+1)}`. -/
noncomputable def foldB (j : ℕ) : ℂ := (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ)

/-- The constants of the fold: those of `K`, with the forecast bounds raised to `1` and the (R19),
(B26) constants of the decaying folded forecasts (`∑ 4^{-(s+m)} ≤ 4/9`, `∑ d 4^{-(j+1)} ≤ d/3`). -/
noncomputable def foldK (d : ℕ) (K : RDConst) : RDConst :=
  { K with
    Wmax := max 1 K.Wmax
    Bmax := max 1 K.Bmax
    c19 := (fun _ => 1)
    C19 := (fun _ => 3)
    c26 := 1 / ((d : ℝ) + 1)
    C26 := 3 }

theorem foldK_ok {d : ℕ} {K : RDConst} (hK : K.Ok) : (foldK d K).Ok := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9, -, -, -, h13⟩ := hK
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine ⟨h1, h2, h3, h4, le_trans zero_le_one (le_max_left _ _),
    le_trans zero_le_one (le_max_left _ _), h7, h8, h9, fun _ _ => ⟨?_, ?_⟩, ?_, ?_, h13⟩
  · show (0 : ℝ) < 1; norm_num
  · show (0 : ℝ) ≤ 3; norm_num
  · show (0 : ℝ) < 1 / ((d : ℝ) + 1); positivity
  · show (0 : ℝ) ≤ 3; norm_num

theorem foldW_pos (s' m' : ℕ) : 0 < foldW s' m' := by unfold foldW; positivity

theorem foldB_ne (j : ℕ) : foldB j ≠ 0 := by
  unfold foldB
  exact_mod_cast (show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity).ne'

namespace RDModel2

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B)

/-! ## The fibre at one hidden datum -/

/-- **The fibre of a v2 model at the hidden datum `η₀`** (a v1 model; see the module docstring). -/
noncomputable def fibre (η₀ : 𝓜.base.ΦHid) : RDModel P Qd t H Qlen r₁ κ c B where
  ΦHid := Unit
  μΦ := Measure.dirac ()
  Piece := 𝓜.base.Piece
  Name := 𝓜.base.Name
  supp := 𝓜.base.supp
  pad := 𝓜.base.pad
  csupp := 𝓜.base.csupp
  Pl := 𝓜.base.Pl
  split := 𝓜.base.split
  valid := fun w ρ _ => 𝓜.base.valid w ρ η₀
  wrec := fun w ρ _ => 𝓜.base.wrec w ρ η₀
  xImp := fun w ρ _ => 𝓜.base.xImp w ρ η₀
  forbids := fun w ρ _ => 𝓜.base.forbids w ρ η₀
  permForb := fun w ρ _ => 𝓜.base.permForb w ρ η₀
  wPl := fun w ρ _ => 𝓜.base.wPl w ρ η₀
  PValid := fun w ρ _ => 𝓜.base.PValid w ρ η₀
  Φv := fun _ _ _ _ _ => 0
  degU := 0
  degZ := 0
  dom := Set.univ
  nIv := 𝓜.base.nIv
  nKind := 𝓜.base.nKind
  nShape := 𝓜.base.nShape
  coef := fun w ρ _ => 𝓜.base.coef w ρ η₀
  fore := fun w => 𝓜.fore w η₀
  Wenv := fun w => 𝓜.Wenv w η₀
  Bsl := fun w => 𝓜.Bsl w η₀
  WK := 𝓜.base.WK
  Wp := 𝓜.base.Wp
  Wv := 𝓜.base.Wv
  mξ := 𝓜.base.mξ
  Oth := 𝓜.base.Oth
  othLaw := 𝓜.base.othLaw
  issued := fun w ρ _ => 𝓜.base.issued w ρ η₀
  succ := fun w ρ _ => 𝓜.base.succ w ρ η₀
  hitb := fun w ρ _ => 𝓜.base.hitb w ρ η₀
  Qb := fun w ρ _ => 𝓜.base.Qb w ρ η₀
  yS := fun _ => 𝓜.base.yS η₀
  yD := fun _ => 𝓜.base.yD η₀
  EQ := 𝓜.base.EQ
  uQ := 𝓜.base.uQ
  vQ := 𝓜.base.vQ
  MQ := fun _ => 𝓜.base.MQ η₀
  hitQ := fun _ => 𝓜.base.hitQ η₀
  scaleQ := 𝓜.base.scaleQ

/-! ## The fold -/

/-- The folded terminal forecast: `W_{s,m}²` for an `O` name, `W_{s,m}` for a `P` name at its
interval `(s, m)`, `1` otherwise. -/
noncomputable def foldFore (n : 𝓜.base.Name) : ℂ :=
  match 𝓜.base.nIv n, 𝓜.base.nKind n with
  | some a, NKind.O => ((foldW a.start a.len : ℝ) : ℂ) ^ 2
  | some a, NKind.P => ((foldW a.start a.len : ℝ) : ℂ)
  | _, _ => 1

/-- The folded static coefficient: the v2 coefficient times the ratio of the true forecast (slot value
at the pivot) to the folded one. -/
noncomputable def foldCoef (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (n : 𝓜.base.Name) :
    RPol :=
  match 𝓜.base.nIv n, 𝓜.base.nKind n with
  | some a, NKind.D x =>
      MvPolynomial.C (𝓜.Bsl w η (procTime a) x / foldB (procTime a)) * 𝓜.base.coef w ρ η n
  | none, NKind.D _ => 𝓜.base.coef w ρ η n
  | _, _ => MvPolynomial.C (𝓜.fore w η n / 𝓜.foldFore n) * 𝓜.base.coef w ρ η n

/-- **The fold of a v2 model** (a v1 model; see the module docstring). -/
noncomputable def fold : RDModel P Qd t H Qlen r₁ κ c B :=
  { 𝓜.base with
    coef := 𝓜.foldCoef
    fore := fun _ n => 𝓜.foldFore n
    Wenv := fun _ s' m' => foldW s' m'
    Bsl := fun _ j _ => foldB j }

end RDModel2

end CritFPTAS.AH
