import CriticalCounting.HardCore.D3.SourceKernel

/-!
# (U15) and the terminal sum from the frozen-word (H2) bound; the physical D.3 inputs

Paper (App. D.3, line ~1385):

> At each a_t compare the model with D_p ∪ D_{<t} ∪ U to that with v additionally deleted. Let M_t
> be the maximum calibrated tested norm there and at the candidate children, each after
> deleting the pivot and that child's preceding siblings, even at a source. By (H2),
>   Σ_p P(p) ∫ Σ_t M_t² dχ ≤ p.                                                    (U15)
> Indeed freeze the word and candidate y first; the earlier fresh erasures are independent of p.
> Pay p(G(x, y) + e^{−AL}), then use G s̄ ≤ p. Calibration is a bounded lifted divided
> difference placed outside the displacement on u.

and, for ordinary terminals (line ~1519): "fix χ, t, γ, l before summing p; (H2) costs
p(G(x, y_l) + e^{−AL}) for ‖Tu‖²".

Main results.
* `siteChange P H J F y t`: the actual lifted (vertex) change at a site `y` of the angle field
  when the row's vertex `v = st.x` is additionally deleted, with the prior `H`, frozen fixed
  restrictions `F`, the latent union and the prefix's own omissions (the row state).
* `H2Site`: the frozen-word (H2) consequence of the normalized common-input estimate (the
  Dot note `D3-U14-final-summation`, display (3)), as a `Prop` on these objects: for every
  admissible frozen `F` and site `y`, `Σ_p P(p)‖U_{p,y}u‖² ≤ P_*(G(x,y) + f_*)`.
* `raw_dens`: Fubini for the raw prefix sum and the fresh law (the fresh word is independent of
  the outer prefix).
* `U15_of_H2`: **(H2) ⇒ (U15)** once `M_t²` is dominated by `C_Ψ²` times the sum of the actual
  site changes over the tested sites of the launch (the parent and its candidate children):
  `𝓜 = C_Ψ² P_* Σ_j Σ_a μ Σ_i Σ_{y ∈ sites} (G(x,y) + f_*)`.
* `termSum_of_H2`: the same for the ordinary-terminal input (with `Tr^{2/r}` dominated by the
  squared terminal changes, after `term_jensen`).
* `d3Inputs_of_physical`: the `D3Inputs` of `Summation` (hence, by `hlogInput_of_U21`, the
  hypothesis `hlog`) from: (U21) on admitted rows; `M` and the terminal dominated by actual
  site changes; (H2) for site changes; the (U20) source charge dominated by the Green function
  from the launch site; (U23); (U22); and the remote tail.

Deviations. (H2) itself (D.2) is a hypothesis (`H2Site`); the paper needs it only for
score-admissible frozen sets (`adm`). The calibration bound (calibrated ≤ `C_Ψ` × uncalibrated)
and the replacement of the maximum by a sum are folded into the domination hypothesis `hMdom`.

Review note (adversarial referee, 2026-12-13). `H2Site` is a faithful shape of the lifted (H2);
`U15_of_H2` and `termSum_of_H2` are genuine (Fubini plus the domination hypotheses).
`d3Inputs_of_physical` still takes (U21), (U22) and Remote as hypotheses, and so inherits the
circularity recorded in `Summation.lean`. `hMdom` uses one fixed set per launch, where the paper
gives each child its own pivot and preceding siblings.
-/

noncomputable section

open Finset

namespace CriticalCounting.HardCore.D3

open CriticalCounting.ForecastSwap CriticalCounting.ForecastSwap.LiftedPulse
  CriticalCounting.ForecastSwap.RawSpike CriticalCounting.Triangular
  CriticalCounting.RawRowTrial CriticalCounting.HardCore.Walk

variable {m : ℕ} {Ω : Fin m → Type*}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (H : Finset V)
  (J : ∀ j, Ω j → Finset V)

/-- The actual lifted change at a site `y` for additionally deleting the row's vertex. -/
def siteChange (F : Finset V) (y : V) (t : Slot P) : Vertex Ω :=
  unionField J fun U => match t.val with
    | none => 0
    | some st => hcAngle G (lamC d) ((st.S \ (H ∪ F ∪ U)).erase st.x) y -
        hcAngle G (lamC d) (st.S \ (H ∪ F ∪ U)) y

variable [∀ j, Fintype (Ω j)]

/-- **(H2)** for frozen data (Dot note display (3)): for every admissible frozen fixed set `F`
and tested site `y`, the outer-prefix sum of the tested squared site changes is at most
`P_*(G(x, y) + f_*)`, `x` the start vertex. -/
def H2Site (μ : ∀ j, Ω j → ℝ) (α : ℝ) (k : ℕ) (adm : Finset V → Prop) (Pstar fstar : ℝ)
    (n : ℕ) (s : Slot P) (x : V) : Prop :=
  ∀ F, adm F → ∀ y : V,
    raw (step P) (fun t => cost μ α k (siteChange P H J F y t)) n s ≤
      Pstar * (green G d x y + fstar)

section Fubini

variable {S : Type*} {child : S → Fin d → S} {ι : Type*} [Fintype ι]

theorem raw_dens (μ : ∀ j, Ω j → ℝ) (F : S → ∀ j, Ω j → ι → ℝ) (n : ℕ) (s : S) :
    raw child (dens μ F) n s = ∑ j, ∑ a, μ j a * ∑ i, raw child (fun t => F t j a i) n s := by
  unfold dens
  rw [raw_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [raw_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [raw_const_mul, raw_sum]

end Fubini

variable {ι : Type*} [Fintype ι]

/-- The general frozen-word summation: a launch density dominated by actual site changes is
paid by (H2). -/
theorem dens_of_H2 {μ : ∀ j, Ω j → ℝ} (hμ : ∀ j a, 0 ≤ μ j a) {α : ℝ} {k : ℕ}
    {adm : Finset V → Prop} {Pstar fstar C : ℝ} (hC : 0 ≤ C)
    (Fd : Slot P → ∀ j, Ω j → ι → ℝ) (sites fixedSet : ∀ j, Ω j → ι → Finset V)
    (hadm : ∀ j a i, 0 < μ j a → adm (fixedSet j a i))
    (hdom : ∀ t j a i, Fd t j a i ≤
      C * ∑ y ∈ sites j a i, cost μ α k (siteChange P H J (fixedSet j a i) y t))
    {n : ℕ} {s : Slot P} {x : V} (hH2 : H2Site P H J μ α k adm Pstar fstar n s x) :
    raw (step P) (dens μ Fd) n s ≤
      C * Pstar * ∑ j, ∑ a, μ j a * ∑ i, ∑ y ∈ sites j a i, (green G d x y + fstar) := by
  have hpt (t : Slot P) : dens μ Fd t ≤
      dens μ (fun t j a i => C * ∑ y ∈ sites j a i,
        cost μ α k (siteChange P H J (fixedSet j a i) y t)) t :=
    sum_le_sum fun j _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => hdom t j a i) (hμ j a)
  refine (raw_mono (step P) hpt n s).trans ?_
  rw [raw_dens]
  calc ∑ j, ∑ a, μ j a * ∑ i, raw (step P) (fun t => C * ∑ y ∈ sites j a i,
          cost μ α k (siteChange P H J (fixedSet j a i) y t)) n s
      ≤ ∑ j, ∑ a, μ j a * ∑ i, (C * (Pstar * ∑ y ∈ sites j a i, (green G d x y + fstar))) := by
        refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
        rcases (hμ j a).eq_or_lt with hz | hp
        · rw [← hz, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hp.le
        rw [raw_const_mul, raw_sum]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [mul_sum]
        exact sum_le_sum fun y _ => hH2 _ (hadm j a i hp) y
    _ = C * Pstar * ∑ j, ∑ a, μ j a * ∑ i, ∑ y ∈ sites j a i, (green G d x y + fstar) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, ← mul_sum]; ring

/-- **(H2) ⇒ (U15).** -/
theorem U15_of_H2 {μ : ∀ j, Ω j → ℝ} (hμ : ∀ j a, 0 ≤ μ j a) {α : ℝ} {k : ℕ}
    {adm : Finset V → Prop} {Pstar fstar CΨ2 : ℝ} (hCΨ : 0 ≤ CΨ2)
    (Mx : Slot P → ∀ j, Ω j → ι → ℝ) (sites fixedSet : ∀ j, Ω j → ι → Finset V)
    (hadm : ∀ j a i, 0 < μ j a → adm (fixedSet j a i))
    (hMdom : ∀ t j a i, Mx t j a i ^ (2:ℝ) ≤
      CΨ2 * ∑ y ∈ sites j a i, cost μ α k (siteChange P H J (fixedSet j a i) y t))
    {n : ℕ} {s : Slot P} {x : V} (hH2 : H2Site P H J μ α k adm Pstar fstar n s x) :
    U15 (step P) μ Mx n s
      (CΨ2 * Pstar * ∑ j, ∑ a, μ j a * ∑ i, ∑ y ∈ sites j a i, (green G d x y + fstar)) :=
  dens_of_H2 P H J hμ hCΨ _ sites fixedSet hadm hMdom hH2

/-- **(H2) ⇒ terminal sum**: `Tr^{2/r}` (after `term_jensen`, the averaged squared terminal
change) dominated by the actual terminal site changes at their frozen priors. -/
theorem termSum_of_H2 {μ : ∀ j, Ω j → ℝ} (hμ : ∀ j a, 0 ≤ μ j a) {α : ℝ} {k : ℕ}
    {adm : Finset V → Prop} {Pstar fstar CT r : ℝ} (hCT : 0 ≤ CT)
    (Tr : Slot P → ∀ j, Ω j → ι → ℝ) (tsites tfixed : ∀ j, Ω j → ι → Finset V)
    (hadm : ∀ j a i, 0 < μ j a → adm (tfixed j a i))
    (hTdom : ∀ t j a i, Tr t j a i ^ (2 / r) ≤
      CT * ∑ y ∈ tsites j a i, cost μ α k (siteChange P H J (tfixed j a i) y t))
    {n : ℕ} {s : Slot P} {x : V} (hH2 : H2Site P H J μ α k adm Pstar fstar n s x) :
    TermSum (step P) μ Tr r n s
      (CT * Pstar * ∑ j, ∑ a, μ j a * ∑ i, ∑ y ∈ tsites j a i, (green G d x y + fstar)) :=
  dens_of_H2 P H J hμ hCT _ tsites tfixed hadm hTdom hH2

section Downstream

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {P : PortNumbering G d}

open CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
  CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored
  CriticalCounting.ForecastLayers.Dyadic.Branch.Physical
  CriticalCounting.ForecastLayers.Dyadic.Branch CriticalCounting.ForecastLayers.Dyadic
  CriticalCounting.Seeds CriticalCounting.ForecastLayers CriticalCounting.Integration
  CriticalCounting.Fourier CriticalCounting.ForecastLayers.Dyadic.Chronology

variable {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r} (β : ℝ)

/-- **The physical D.3 inputs at one grade, prior and start.** `D3Inputs` (hence `hlog`, via
`hlogInput_of_U21`) follows from: (U21) on admitted rows; the launch maxima `M` and the
terminal input dominated by actual site changes; (H2) for site changes at the start; the (U20)
source charge dominated by the ambient Green function from the launch site; (U23) on a graph
of maximum degree `≤ d+1`; (U22); and the remote tail. -/
theorem d3Inputs_of_physical (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : P.PortInj)
    {ι : Type*} [Fintype ι] (q : ℕ) (H : Finset V) (st : HState V d) (hs : P.Good st)
    (tested : Slot P → Bool) (Mx Hs Tr Ic : Slot P → ∀ j, NomBlocks P s t r j → ι → ℝ)
    {ex cc ε cH Ccr εrem bM bH bT bI : ℝ} (hex1 : 1 ≤ ex) (hex2 : ex ≤ 2)
    -- (U21), (U22) and the remote tail, as stated in `Summation`
    (h21 : U21 (passing P s t r E c) β q
      (fun u => unionChange (wordsAt P s t r c) (ellRow P H u)) tested Mx Hs Tr Ic ex cc ε cH)
    (h22 : U22 (step P) (passing P s t r E c) Ic (st.S.card+1) (start P st hs) bI)
    (hrem : Remote (step P) (passing P s t r E c) β q
      (fun u => unionChange (wordsAt P s t r c) (ellRow P H u)) tested Ccr
      (st.S.card+1) (start P st hs) εrem)
    -- (H2) for actual site changes at this start, and the dominations of `M` and `T`
    {adm : Finset V → Prop} {Pstar fstar CΨ2 CT : ℝ} (hCΨ : 0 ≤ CΨ2) (hCT : 0 ≤ CT)
    (hH2 : H2Site P H (wordsAt P s t r c) (passing P s t r E c) β q adm Pstar fstar
      (st.S.card+1) (start P st hs) st.x)
    (sites fixedSet tsites tfixed : ∀ j, NomBlocks P s t r j → ι → Finset V)
    (hadm : ∀ j a i, 0 < passing P s t r E c j a → adm (fixedSet j a i))
    (hadmT : ∀ j a i, 0 < passing P s t r E c j a → adm (tfixed j a i))
    (hMdom : ∀ u j a i, Mx u j a i ^ (2:ℝ) ≤ CΨ2 * ∑ y ∈ sites j a i,
      cost (passing P s t r E c) β q
        (siteChange P H (wordsAt P s t r c) (fixedSet j a i) y u))
    (hTdom : ∀ u j a i, Tr u j a i ^ (2 / ex) ≤ CT * ∑ y ∈ tsites j a i,
      cost (passing P s t r E c) β q
        (siteChange P H (wordsAt P s t r c) (tfixed j a i) y u))
    (hbM : CΨ2 * Pstar * ∑ j, ∑ a, passing P s t r E c j a * ∑ i,
      ∑ y ∈ sites j a i, (green G d st.x y + fstar) ≤ bM)
    (hbT : CT * Pstar * ∑ j, ∑ a, passing P s t r E c j a * ∑ i,
      ∑ y ∈ tsites j a i, (green G d st.x y + fstar) ≤ bT)
    -- the source charge, (U23) and the launch intensity
    (launch : ∀ j, NomBlocks P s t r j → ι → Option V) {ch C23 Amax : ℝ} (hch : 0 ≤ ch)
    (hC23 : 0 ≤ C23) (h23 : U23 G d C23)
    (hH : ∀ u j a i, 0 ≤ Hs u j a i)
    (hdead : ∀ u : Slot P, u.val = none → ∀ j a i, Hs u j a i = 0)
    (hdom : ∀ (u : Slot P) b, u.val = some b → ∀ j a i,
      Hs u j a i ≤ ch * launchGreen (G := G) (d := d) (launch j a i) b.x)
    (hA : ∀ x : V, ∑ j, ∑ a, passing P s t r E c j a * ∑ i,
      launchGreen (G := G) (d := d) (launch j a i) x ≤ Amax) (hAmax : 0 ≤ Amax)
    (hbH : ch ^ (2 / ex) * srcConst V d C23 ex * Amax ≤ bH) :
    D3Inputs (c := c) (E := E) β q H st hs tested Mx Hs Tr Ic ex cc ε cH Ccr εrem bM bH bT bI := by
  classical
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  refine ⟨h21, ?_, ?_, ?_, h22, hrem⟩
  · exact (U15_of_H2 P H _ hμ hCΨ Mx sites fixedSet hadm hMdom hH2).trans hbM
  · exact (hitSum_of_U23 P hd hdeg hinj hμ launch Hs hex1 hex2 hch hC23 h23 hH hdead hdom hA
      hAmax _ _).trans hbH
  · exact (termSum_of_H2 P H _ hμ hCT Tr tsites tfixed hadmT hTdom hH2).trans hbT

end Downstream

end CriticalCounting.HardCore.D3
