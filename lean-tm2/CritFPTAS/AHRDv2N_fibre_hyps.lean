import CritFPTAS.AHM2v2Defs

/-!
# ahm2v2 node `fibre_hyps` (FIBRE): the fibre at one hidden datum is a v1 instance

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.fibre_hyps`); design report
`formalization/reports/AHM2V2-design.md` §5–§6.  `may_assume`: none.

Proof: every pointwise field of `RDHyps` is the `RDHyps2` field at `η₀` (definitional unfolding of
`RDModel2.fibre`; the fibre's class-D product is `Db2` at `η₀` by unfolding); under the empty mask
(threshold `−1`) `maskV = 0` (`maskV_neg`), so `coefFn = 0` and the Φ-side fields hold with `Φv = 0`,
and `bareE = 0` (`bareE_eq_zero_of_neg'`), so (R19), (B26), (R10) hold; functions on `Unit` are
measurable and integrable against `dirac ()`.
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory

/-- The empty mask: at a negative threshold `M_T` vanishes. -/
theorem maskV_neg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (n : ℕ) {T : ℝ} (hT : T < 0) (t : ℕ) (w : Word d t) : maskV P n T t w = 0 := by
  unfold maskV maskT
  rw [if_neg]
  intro h
  have : (0 : ℝ) ≤ ((maskSum P (vertexCost P) n t w : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith

theorem fibre_hyps {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (hK : K.Ok) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (η₀ : 𝓜.base.ΦHid) :
    RDHyps hd (𝓜.fibre η₀) K ε ξ Ccap Dp rb bexp n s (-1) R := by
  obtain ⟨-, -, -, hCB, -, -, -, -, -, h19, -, h26, -⟩ := hK
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hmV : ∀ w : Word d t, maskV P n (-1) t w = 0 := fun w => maskV_neg P n hneg t w
  have : Subsingleton (𝓜.fibre η₀).ΦHid := (inferInstance : Subsingleton Unit)
  have : Finite (𝓜.fibre η₀).ΦHid := (inferInstance : Finite Unit)
  have : MeasurableSingletonClass (𝓜.fibre η₀).ΦHid := ⟨fun _ => Subsingleton.measurableSet⟩
  exact
  { kid := by
      intro α w _
      show ∑ ρ, (postW Qd w ρ : ℂ) * ∑ k ∈ range (0 + 1), (0 : ℂ) = _
      simp [coefFn, hmV w]
    kbd := by
      intro u _ z _ v _
      have h0 : ∀ (w : Word d t) (ρ : Fin t → Fin m), (𝓜.fibre η₀).phiAt w ρ u z v = 0 := by
        intro w ρ
        show ∑ α ∈ boxU 0, ∑ k ∈ range (0 + 1),
          u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k * (0 : ℂ) = 0
        simp
      simp only [h0, mul_zero, Finset.sum_const_zero, norm_zero]
      norm_num
      positivity
    hol := ⟨isOpen_univ, Set.subset_univ _, fun _ _ _ _ => differentiableOn_const 0⟩
    deg := fun _ _ _ _ _ => rfl
    phidef := by
      intro w _ ρ α k β _ _ _
      refine ⟨Integrable.of_finite, ?_⟩
      show taylorCoef β (fun _ => (0 : ℂ)) = _
      rw [hmV w]
      simp [taylorCoef]
    rd4 := fun w ρ _ => hH.rd4 w ρ η₀
    names := hH.names
    xsplit := fun w ρ _ n => hH.xsplit w ρ η₀ n
    reqexp := fun w hw ρ _ h => hH.reqexp w hw ρ η₀ h
    cert := fun w ρ _ => hH.cert w ρ η₀
    aux := fun w ρ _ => hH.aux w ρ η₀
    r18 := fun w ρ _ => hH.r18 w ρ η₀
    r18hom := fun w ρ _ => hH.r18hom w ρ η₀
    length := hH.length
    fore := fun w n a ha => hH.fore w η₀ n a ha
    envBd := fun w s' m' => hH.envBd w η₀ s' m'
    bslBd := fun w j x => hH.bslBd w η₀ j x
    locl := fun w w' ρ ρ' _ => hH.locl w w' ρ ρ' η₀
    pcent := fun n a ha hk w ρ _ => hH.pcent n a ha hk w ρ η₀
    r19 := by
      intro b₀ hb₀
      rw [bareE_eq_zero_of_neg' P Qd n hneg t]
      have := (h19 b₀ hb₀).2
      positivity
    b26 := by
      rw [bareE_eq_zero_of_neg' P Qd n hneg t]
      positivity
    r10 := by
      intro c₀ _ _
      refine ⟨Integrable.of_finite, ?_⟩
      simp only [bareE_eq_zero_of_neg' P Qd n hneg t, integral_zero]
      positivity
    hitsucc := fun w ρ _ h j x hx => hH.hitsucc w ρ η₀ h j x hx
    realSD := fun _ Hh h y hy w hw D hD => hH.realSD η₀ Hh h y hy w hw D hD
    realQ := fun _ Hh h y hy w hw D hD x hx => hH.realQ η₀ Hh h y hy w hw D hD x hx
    oth := hH.oth
    qdeg := fun w ρ _ h x μ hμ => hH.qdeg w ρ η₀ h x μ hμ
    normQ := ⟨hH.normQ.1, hH.normQ.2.1, hH.normQ.2.2.1, hH.normQ.2.2.2.1,
      fun _ Hh h y hy => hH.normQ.2.2.2.2 η₀ Hh h y hy⟩
    meas := ⟨fun _ _ _ _ _ => ⟨Subsingleton.measurable, Subsingleton.measurable⟩,
      fun _ _ _ _ _ => Subsingleton.measurable, fun _ _ _ _ _ => Subsingleton.measurableSet,
      fun _ _ _ _ _ _ _ _ => ⟨Subsingleton.measurable, Subsingleton.measurable⟩,
      fun _ _ _ _ _ _ => Subsingleton.measurable, fun _ _ _ _ _ _ => Subsingleton.measurableSet⟩ }

end CritFPTAS.AH.N2
