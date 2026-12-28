import CritFPTAS.AHV8
import CritFPTAS.AHReadTable

/-!
# APPROXHYP milestone M1: (I2), (V9), paired (V6) + `CoefRead` `→ ApproxHypT` (FORMAL-COND)

Design: `formalization/reports/APPROXHYP-design.md` §0 (milestone M1), §1.2 S1–S5, §2.2 (COEFREAD,
M1), §4.2 items 16–18, §5 item 2 ("M1 : V8Inputs ∧ CoefRead → ApproxHypT FORMAL-COND. Freeze
CoefRead as a concrete Prop on 𝒞, M_T, U and T6."). Log: §6.7.

Target: `CritFPTAS.ApproxHypT d hd` (`PublicTable.lean:204–220`), itself, with its quantifier
structure `∃ rb₀ ∀ rb ≥ rb₀ ∃ bexp₀ ∀ bexp ≥ bexp₀ ∃ C a CJ tab, ∀ P …`; the resource clauses are
`TabRes` (`AHAssembly`, `= UADAT.TableRes` by `Iff.rfl`).

## `CoefRead` (node COEFREAD = S2 + S3 + S4)

Sources (verbatim):

* `proof/combination.md:9–17` ((B25)): "`Φ(u,1,1)=M_T c_* U 𝒞(u)` on live letters, `sup_{|u|≤ρ,
  |z|≤e^ν, v∈𝒟} ‖Φ(u,z,v)‖_{2,live} ≤ C(2n+2)^C e^{CT}`"; `:120–126` (the two cutoffs).
* `proof/readout.md:3`: "We prove that the finite coefficients retained in combination satisfy the
  approximation hypothesis of the algorithm"; `:5`: "Use a common integer cutoff `H=O(L)` … and the
  rounded mask `M_T` of (V8), `T=O(L)`"; `:116`: "This permits errors `exp(−D₀L)` for a sufficiently
  large fixed `D₀` at these circle points"; `:133`: "Append the rounded mask as in (V8), the bounded
  constant `c_*`, and the local contraction `U`. … The resulting contact products have gauge
  `exp(O_d(L))`"; `:135`: "Thus the approximation hypothesis follows from (V8) and (B25)".
* Design §1.2 S4: "There is one table `𝔗_read = 𝔗_rev(H) ⊕ 𝔗_req^{(1..4)}(B, CH) ⊕ ballRead(r₁) ⊕
  dummy-terminal copies`, with `H = ⌈C₂L⌉` … For every `D₀` there is `C(D₀)` such that every retained
  `κ` has some `f_κ` with `InGaugeT 𝔗_read (e^{C(D₀)L}) f_κ` and `‖f_κ − [κ]Φ^let‖ ≤ e^{−D₀L}`"; S3:
  "For every `C₁` there are `C₂, C₃`" (so the cutoff `H` depends on the target precision).

`CoefRead d hd Qd R` states, for the window `R`: for every **large** damping (`∃ rb₀ ∀ rb ≥ rb₀
∃ bexp₀ ∀ bexp ≥ bexp₀`; `interpolation.md:5`, "The radius and fixed exponent in `U` can be increased
a finite number of times. We always do so for all the estimates together", and `pivots.md:106`,
"Take `U` large enough … for all the preceding estimates"), every mask constant `C_T`, degree constant
`C_d` and precision `D₀`, there are the readout parameters `κ, c, B, aA2` (with exactly the
hypotheses of `readTable_res`, node T6; `aA2` is the (A2) exponent of the table, not the `ζ`-degree
`a` of `(a,b,e)`, and not the Hölder exponent of `readout.md:120` with `p = 4a`, which belongs to the
proof of `CoefRead`), the cutoff constants `C_H, C_Q`, the ball radius `r₁`
and a gauge constant `C₁` — all before the graph — such that in every problem, for every rational
`D⁺` in the sandwich, every level `t`, every `s ∈ (0,1/2)`, every mask threshold `0 ≤ T ≤ C_T L` and
every exponent `(a,b,e)` with `a+b+e ≤ C_d L`, the coefficient function `coefFn` (= the conditional
average of `M_T c_* U [ζ^a x^b w^e]𝒞`) is within `e^{−D₀L}` in `L²(μ_t)` of a function of gauge
`e^{C₁L}` on the **fixed** table `readTable P ⌈C_H L⌉ κ c B ⌈C_Q L⌉ r₁` (T6, proved resources and
(A2)).  It is a concrete Prop on `𝒞` (`Cpoly`), `M_T` (`maskV`), `U` (`dampU`) and T6
(`readTable`).  Not trivially satisfiable: the table is fixed, its resources are those of
`readTable_res`, and the `(0,0,0)` coefficient function is the nonzero `M_T c_* U`
(`coefFn_origin`).  It does not imply `ApproxHypT` by itself: it says nothing about `UA`, which
enters only through (V8).

Uniformity choices (all harmless, recorded in §6.7): `T` ranges over `[0, C_T L]` and `C_d L` bounds
the degree (the readout uses `T = O(L)` only through `e^{CT}`, `combination.md:16, 26`).  The damping
threshold comes first, before `C_T, C_d, D₀` (V4 F2 order "… then (b,r) of U, then C_T, then C_d");
at small damping the readout is not claimed by the source (the gauge bound `|f| ≤ N` needs the
envelope `e^{Cδ(1+R_t)}` of (V6) absorbed by `U`), review §6.7.1 P1.  The window `R` is a parameter:
`𝒞` depends on it and the source chooses it inside (V6), after `δ` (`pivots.md:50`, "we can choose
`R`"), so `CoefRead` is asked only at the window that (V6) supplies (`V6CoefRead`).  The state-phase
corollary with `CoefRead` at **every** window was removed (review §6.7.1, P2): at `R = 0` the
polynomial `𝒞` does not depend on `ζ`, so `CoefRead 0` would assert that the masked coefficients of
`H` itself are readable — a claim the source never makes (the window device of `pivots.md` §1 exists
because they are not) — and it would make (V6) redundant.

## Main statements

* `m1_approxHypT_paired` (frozen; **the M1 ledger statement**, exact-source form): `I2Hyp d Qd →
  V9Hyp d hd → V6CoefRead d hd Qd → ApproxHypT d hd`, where `V6CoefRead` pairs, at every `δ`, the
  window `R` of (V6) with `CoefRead` at that window.
* `approxHypT_of_v8At` (frozen; S5 assembly at one window): `V8StmtAt d hd Qd R → CoefRead d hd Qd R →
  ApproxHypT d hd`.  It takes the larger of the two damping thresholds, applies (V8) at `s/4`,
  `CoefRead` at precision `D₀ = 2C_γ + 2` with `C_T, C_d` doubled (`scaleL n (s/4) ≤ 2 scaleL n s`),
  the resources `readTable_res` (T6), and `approxHypT_of_family` (A1).
* `v6Hyp_of_v6CoefRead` (proved): the paired input contains the source's (V6) on its own.

All are proved here.  Since round 2 of the M1 proof phase (design §6.7.3) `v_asm_at` (V-ASM,
`AHV8`) is proved too, so all three are sorry-free: `m1_approxHypT_paired` is FORMAL-COND on exactly
(I2), (V9) and the paired (V6)+`CoefRead`.

Helpers (proved): `levelNorm_sum_mul_le` (Minkowski for finite weighted sums), `levelNormSq_sub_comm`,
`scaleL_quarter_le`.
-/

namespace CritFPTAS.AH

open Finset

/-- **COEFREAD** (design §2.2; S2 + S3 + S4): at every large damping, every retained coefficient
function of (V8) is `e^{−D₀L}`-approximable at gauge `e^{C₁L}` on the fixed readout table T6.  The
damping threshold is chosen first (`interpolation.md:5`, `pivots.md:106`); `aA2` is the (A2) exponent
of `readTable_res` (the Hölder exponent `p = 4a` of `readout.md:120` is internal to the proof). -/
def CoefRead (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ (CT Cd D₀ : ℝ),
    ∃ (κ c : ℚ) (B : ℕ) (aA2 CH CQ : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧ 0 < aA2 ∧
      (κ : ℝ) * Real.exp aA2 < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∀ T : ℝ, 0 ≤ T → T ≤ CT * scaleL n s →
        ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          ∃ f : Fn d,
            InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                f tt w - coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w) t ≤
              Real.exp (-D₀ * scaleL n s) ^ 2

/-! ### Helpers (proved) -/

/-- Minkowski for a finite weighted sum in the live level norm. -/
theorem levelNorm_sum_mul_le {d N : ℕ} (T : DeletionTree d N) {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (h : ι → Fn d) (t : ℕ) :
    Real.sqrt (T.levelNormSq (fun tt w => ∑ i ∈ s, γ i * h i tt w) t) ≤
      ∑ i ∈ s, |γ i| * Real.sqrt (T.levelNormSq (h i) t) := by
  rw [levelNormSq_eq]
  calc Real.sqrt (∑ w : Word d t, liveMass T w * (∑ i ∈ s, γ i * h i t w) ^ 2)
      ≤ ∑ i ∈ s, Real.sqrt (∑ w : Word d t, liveMass T w * (γ i * h i t w) ^ 2) :=
        sqrt_wsum_sum_le _ _ _ (fun i w => γ i * h i t w) (fun w _ => liveMass_nonneg T w)
    _ = ∑ i ∈ s, |γ i| * Real.sqrt (T.levelNormSq (h i) t) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sqrt_wsum_smul _ _ _ _ (fun w _ => liveMass_nonneg T w), levelNormSq_eq]

theorem levelNormSq_sub_comm {d N : ℕ} (T : DeletionTree d N) (f g : Fn d) (t : ℕ) :
    T.levelNormSq (fun tt w => f tt w - g tt w) t = T.levelNormSq (fun tt w => g tt w - f tt w) t := by
  rw [levelNormSq_eq, levelNormSq_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

theorem scaleL_quarter_le {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    scaleL n (s / 4) ≤ 2 * scaleL n s := by
  unfold scaleL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx : 0 < (2 * (n : ℝ) + 2) / s := div_pos (by linarith) hs0
  have h4 : (4 : ℝ) ≤ (2 * (n : ℝ) + 2) / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have e : (2 * (n : ℝ) + 2) / (s / 4) = 4 * ((2 * (n : ℝ) + 2) / s) := by
    field_simp
  rw [e, Real.log_mul (by norm_num) hx.ne']
  have := Real.log_le_log (by norm_num) h4
  linarith

/-- **Assembly (S5) at one window** (`readout.md:133–135`; design §1.2 S5): (V8) at the window `R`
and `CoefRead` at the same window give `ApproxHypT`.  (V8) is applied at `s/4`, `CoefRead` at the
precision `D₀ = 2C_γ + 2` with `C_T, C_d` doubled (`scaleL n (s/4) ≤ 2 scaleL n s`), the resources
are `readTable_res` (T6), and the family is closed by `approxHypT_of_family` (A1).  The damping
thresholds are the larger of those of (V8) and of `CoefRead`. -/
theorem approxHypT_of_v8At (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (hV8 : V8StmtAt d hd Qd R) (hCR : CoefRead d hd Qd R) : ApproxHypT d hd := by
  classical
  obtain ⟨rb₀, hrb⟩ := hV8
  obtain ⟨rb₁, hrb₁⟩ := hCR
  apply approxHypT_of_family d hd
  refine ⟨max rb₀ rb₁, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb (le_of_max_le_left hrb')
  obtain ⟨bexp₁, hb₁⟩ := hrb₁ rb (le_of_max_le_right hrb')
  refine ⟨max bexp₀ bexp₁, fun bexp hbexp => ?_⟩
  obtain ⟨CT, Cd, Cγ, hCT, hCd, hCγ, hfam⟩ := hb bexp (le_of_max_le_left hbexp)
  obtain ⟨κ, c, B, a, CH, CQ, r₁, C₁, hκ, hc, ha, hκa, hB, hC₁, hread⟩ :=
    hb₁ bexp (le_of_max_le_right hbexp) (2 * CT) (2 * Cd) (2 * Cγ + 2)
  obtain ⟨Cres, CJ, hCres, hCJ, hres⟩ := readTable_res hd hκ hc ha hκa hB CH CQ r₁
  refine ⟨max Cres (2 * Cγ), a, CJ,
    fun {V} _ _ P _ n _ s => readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁,
    le_max_of_le_left hCres, ha, hCJ, ?_, ?_⟩
  · intro V _ _ P Dp n t s hs0 hs1 hn hD
    exact TabRes.mono (hres V P n s hs0 hs1) (le_max_left _ _) (scaleL_pos' hs0 hs1).le
  · intro D₀
    refine ⟨C₁, hC₁, ?_⟩
    intro V _ _ P Dp n t s hs0 hs1 hn hD
    have hs4 : 0 < s / 4 := by positivity
    have hs4' : s / 4 < 1 / 2 := by linarith
    obtain ⟨γ, hγsum, herr⟩ := hfam V P Dp n t (s / 4) hs4 hs4' hn hD
    have hL : 0 < scaleL n s := scaleL_pos' hs0 hs1
    have hL4pos : 0 < scaleL n (s / 4) := scaleL_pos' hs4 hs4'
    have hL4 : scaleL n (s / 4) ≤ 2 * scaleL n s := scaleL_quarter_le hs0 hs1
    set K := ⌊Cd * scaleL n (s / 4)⌋₊ with hK
    have hdeg : ∀ α ∈ degBox K, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ 2 * Cd * scaleL n s := by
      intro α hα
      have h1 : α.1 + α.2.1 + α.2.2 ≤ K := (Finset.mem_filter.1 hα).2
      have h2 : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
      have h3 : (K : ℝ) ≤ Cd * scaleL n (s / 4) := Nat.floor_le (mul_nonneg hCd hL4pos.le)
      have h4 : Cd * scaleL n (s / 4) ≤ 2 * Cd * scaleL n s := by nlinarith
      linarith
    have hT0 : 0 ≤ CT * scaleL n (s / 4) := mul_nonneg hCT hL4pos.le
    have hT1 : CT * scaleL n (s / 4) ≤ 2 * CT * scaleL n s := by nlinarith
    set F : ℕ × ℕ × ℕ → Fn d := fun α =>
      coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n (CT * scaleL n (s / 4)) α with hF
    have hex : ∀ α : degBox K, ∃ f : Fn d,
        InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) (gaugeExp C₁ n s) f ∧
        (P.toTree hd).levelNormSq (fun tt w => f tt w - F α.1 tt w) t ≤
          Real.exp (-(2 * Cγ + 2) * scaleL n s) ^ 2 :=
      fun α => hread V P Dp n t s hs0 hs1 hn hD _ hT0 hT1 α.1 (hdeg α.1 α.2)
    choose f hf using hex
    -- the weight sum
    have hγ' : ∑ α ∈ degBox K, |γ α| ≤ Real.exp (2 * Cγ * scaleL n s) := by
      refine hγsum.trans ?_
      unfold gaugeExp
      exact Real.exp_le_exp.2 (by nlinarith)
    refine ⟨degBox K, inferInstance, fun α => γ α.1, fun α => f α, ?_, ?_, ?_⟩
    · rw [Finset.sum_coe_sort (degBox K) (fun α => |γ α|)]
      refine hγ'.trans ?_
      unfold gaugeExp
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)
    · -- the error: `UA − Σ γ f = (UA − Σ γ F) + Σ γ (F − f)`
      set UA : Fn d := (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) with hUA
      set E1 : Fn d := fun tt w => UA tt w - ∑ α ∈ degBox K, γ α * F α tt w with hE1
      set E2 : Fn d := fun tt w => ∑ α ∈ (degBox K).attach, γ α.1 * (F α.1 tt w - f α tt w)
        with hE2
      have hsplit : (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) = E1 + E2 := by
        funext tt w
        simp only [Pi.add_apply, hE1, hE2]
        rw [← Finset.sum_attach (degBox K) (fun α => γ α * F α tt w)]
        rw [show (∑ α : degBox K, γ α.1 * f α tt w) =
            ∑ α ∈ (degBox K).attach, γ α.1 * f α tt w from rfl]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hE1n : Real.sqrt ((P.toTree hd).levelNormSq E1 t) ≤ s / 4 := by
        calc Real.sqrt ((P.toTree hd).levelNormSq E1 t) ≤ Real.sqrt ((s / 4) ^ 2) :=
              Real.sqrt_le_sqrt herr
          _ = s / 4 := Real.sqrt_sq hs4.le
      have hfα : ∀ α : degBox K,
          Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => F α.1 tt w - f α tt w) t) ≤
            Real.exp (-(2 * Cγ + 2) * scaleL n s) := by
        intro α
        rw [levelNormSq_sub_comm]
        calc Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => f α tt w - F α.1 tt w) t)
            ≤ Real.sqrt (Real.exp (-(2 * Cγ + 2) * scaleL n s) ^ 2) :=
              Real.sqrt_le_sqrt (hf α).2
          _ = Real.exp (-(2 * Cγ + 2) * scaleL n s) := Real.sqrt_sq (Real.exp_pos _).le
      have hE2n : Real.sqrt ((P.toTree hd).levelNormSq E2 t) ≤ s / 4 := by
        have h1 := levelNorm_sum_mul_le (P.toTree hd) (degBox K).attach (fun α => γ α.1)
          (fun α tt w => F α.1 tt w - f α tt w) t
        have h2 : ∑ α ∈ (degBox K).attach, |γ α.1| *
              Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => F α.1 tt w - f α tt w) t) ≤
            ∑ α ∈ (degBox K).attach, |γ α.1| * Real.exp (-(2 * Cγ + 2) * scaleL n s) :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hfα α) (abs_nonneg _)
        have h3 : ∑ α ∈ (degBox K).attach, |γ α.1| * Real.exp (-(2 * Cγ + 2) * scaleL n s) ≤
            Real.exp (2 * Cγ * scaleL n s) * Real.exp (-(2 * Cγ + 2) * scaleL n s) := by
          rw [← Finset.sum_mul, Finset.sum_attach (degBox K) (fun α => |γ α|)]
          exact mul_le_mul_of_nonneg_right hγ' (Real.exp_pos _).le
        have h4 : Real.exp (2 * Cγ * scaleL n s) * Real.exp (-(2 * Cγ + 2) * scaleL n s) =
            Real.exp (-scaleL n s) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have h5 : Real.exp (-scaleL n s) ^ 2 ≤ s / 4 := by
          have he := exp_neg_scaleL_le (n := n) hs0
          have he0 : 0 ≤ Real.exp (-scaleL n s) := (Real.exp_pos _).le
          calc Real.exp (-scaleL n s) ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ he0 he 2
            _ ≤ s / 4 := by nlinarith
        exact h1.trans (h2.trans (h3.trans (h4.le.trans h5)))
      have htot : Real.sqrt ((P.toTree hd).levelNormSq
          (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t) ≤ s / 2 := by
        rw [hsplit]
        calc Real.sqrt ((P.toTree hd).levelNormSq (E1 + E2) t)
            ≤ Real.sqrt ((P.toTree hd).levelNormSq E1 t) +
                Real.sqrt ((P.toTree hd).levelNormSq E2 t) := levelNorm_add_le _ _ _ _
          _ ≤ s / 4 + s / 4 := add_le_add hE1n hE2n
          _ = s / 2 := by ring
      have hnn := levelNormSq_nonneg' (P.toTree hd)
        (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t
      calc (P.toTree hd).levelNormSq
            (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t
          = Real.sqrt ((P.toTree hd).levelNormSq
              (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
    · intro α
      refine ⟨f α, (hf α).1, ?_⟩
      have h0 : (P.toTree hd).levelNormSq (fun tt w => f α tt w - f α tt w) t = 0 := by
        rw [levelNormSq_eq]
        simp
      rw [h0]
      exact sq_nonneg _

/-- **The paired input of M1** (exact source form, §6.7): for the charge constants of (V6), at every
`δ > 0` some window `R` satisfies (V6) **and** the readout `CoefRead` at that same window
(`pivots.md:50`, "we can choose `R`", and the readout chain for the polynomial `𝒞` of that `R`). -/
def V6CoefRead (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6At d Qd cZ CZ δ R ∧ CoefRead d hd Qd R

/-- **M1, exact source form** (corrected split, §6.7; the M1 ledger statement, §6.7.1): `ApproxHypT`
is FORMAL-COND on (I2), (V9) and the paired (V6) + `CoefRead`.  Proved modulo `v_asm_at` (V-ASM). -/
theorem m1_approxHypT_paired (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hyp d Qd) (hV9 : V9Hyp d hd) (hV6R : V6CoefRead d hd Qd) : ApproxHypT d hd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  obtain ⟨δ, hδ, hasm⟩ := v_asm_at d hd Qd hI2 hV9 cZ CZ hcZ
  obtain ⟨R, hR6, hRC⟩ := h δ hδ
  exact approxHypT_of_v8At d hd Qd R (hasm R hR6) hRC

/-- The paired input contains the source's (V6) on its own (`V6Hyp`, `pivots.md:50–57`). -/
theorem v6Hyp_of_v6CoefRead (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (h : V6CoefRead d hd Qd) : V6Hyp d Qd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  exact ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun _ hR => hR.1⟩

end CritFPTAS.AH
