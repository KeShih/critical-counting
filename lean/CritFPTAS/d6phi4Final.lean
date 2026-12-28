import CritFPTAS.d6phi4Defs
import CritFPTAS.d6phi4N_end_sentinel_nonvacuous
import CritFPTAS.d6phi4N_run_phiCoef4
import CritFPTAS.d6phi4N_valid4_z12_disjoint
import CritFPTAS.d6phi4N_sentinel_t0
import CritFPTAS.d6phi4N_degLocW4_nonvacuous

/-!
# D6 round 4: the assembly (`d6phi4Final`, sorry-free)

Obligation `d6phi4`.  Design log: `reports/SCPHI4-design.md`.  This file is the frozen skeleton
`d6phi4Nodes` (sha256 in the design log) with each of the five node bodies replaced by the node proof
`exact N4.<node> …` from `d6phi4N_<node>.lean`; every statement and every target proof is verbatim.
It is **sorry-free**.  For a root splice the coordinator takes `SCPhi4Valid`, `d6phi4Defs`, the five
node files and this file, never the skeleton.

Nodes (proved): `end_sentinel_nonvacuous`, `run_phiCoef4`, `valid4_z12_disjoint`, `sentinel_t0`,
`degLocW4_nonvacuous`.  Targets (assembled): `end_sentinel_regression`, `fix4_t0`, `phi4_t0_Z3`,
`valid4_nonvacuous`, `selfhit_instance4`, `redraw_law_v4`, `phiHidM4_isProb`, `phiHidM4Pi_isProb`.
Named obligations (frozen definitions in `SCPhi4Valid`, INTERFACE-PENDING): `DegLocW4` (owner
ConcreteA), `Z3Gen`, `Z3Val`, `Z12CodeAt4`.
-/

namespace CritFPTAS.SC.Phi

open Finset MeasureTheory

/-! ## Nodes -/

/-- **Node END-SENTINEL** (frozen; COMP-T14 §2.1, §4 FIX-1/FIX-2; `words.md:15–17`).  On the
counterexample family of `CompT14.model4_not_rdHyps2` (the directed path with `d − 1` dummy slots,
the constant word), which is fully obstructed for both permanent sets, the run wall `[0, t]` is a
record of the v4 universe of the run generator that uses position `0` and the last `g − 1` positions
(specified span `[0, t]`, padded span `[0, t + g − 1]`), v3 cannot record it (`¬ WF2`), it alone is a
v4-valid placement against `SCB25.permBare` and `permD` for every filter passing it, and every
v4-well-formed wall passing `WallCore4` there has core `[0, t]`. -/
theorem end_sentinel_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd2 : 2 ≤ d) (hd : 0 < d)
    (N t : ℕ) (δ : ℕ × ℕ × ℕ) :
    (Icc 0 t ⊆ SCB25.permBare (Path4.pathP N d hd) (Path4.wC d t hd) ∧
      Icc 0 t ⊆ permD (Path4.pathP N d hd) (Path4.wC d t hd)) ∧
    wallRun hd t δ ∈ univ4 K (GnRun hd t δ) t ∧ (wallRun hd t δ).base.tkind = OKind.wall ∧
    (wallRun hd t δ).base.udeg = δ ∧
    (wallRun hd t δ).base.first = 0 ∧ (wallRun hd t δ).base.last = t ∧
    (wallRun hd t δ).base.pad K.toV1 = Icc 0 (t + K.g - 1) ∧
    ¬ WF2 K t (wallRun hd t δ) ∧
    (∀ filt : IRec2 d → IRec2 d → Prop, filt (wallRun hd t δ) (wallRun hd t δ) →
      PValidR4 K id id filt (SCB25.permBare (Path4.pathP N d hd) (Path4.wC d t hd))
          {wallRun hd t δ} (∅ : Finset (IRec2 d)) ∧
        PValidR4 K id id filt (permD (Path4.pathP N d hd) (Path4.wC d t hd))
          {wallRun hd t δ} (∅ : Finset (IRec2 d))) ∧
    ∀ I : IRec2 d, WF4 K t I →
      WallCore4 K (SCB25.permBare (Path4.pathP N d hd) (Path4.wC d t hd)) I →
        I.base.term.s = 0 ∧ I.base.term.e = t := by
  exact N4.end_sentinel_nonvacuous K hg hd2 hd N t δ

/-- **Node RUN-COEF** (frozen; COMP-T14 §4 "Regression check": a positive counterpart of
`model4_not_rdHyps2`).  For every path problem, keyed index, `δ`, permanent set on the path containing
`0`, exterior factor, path and `v`: with the run generator `GnRun t δ` and the trivial values
`valsOne`, `[u^δ z^{|δ|+1}] Φ v4 = ext` (the run wall's weight; `K.Ok`, `2 ≤ d` and `hℓ` make the
hidden law a probability measure). -/
theorem run_phiCoef4 {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd2 : 2 ≤ d) (hd : 0 < d)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (hK : K.Ok)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a)
    (δ : ℕ × ℕ × ℕ) (Pi : Word d t → Finset ℕ) (hPi : ∀ w, 0 ∈ Pi w ∧ Pi w ⊆ range (t + 1))
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (v : ℂ) :
    (mkIn4Pi K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V) Pi).phiCoef K t ext p δ
      (δ.1 + δ.2.1 + δ.2.2 + 1) v = (ext : ℂ) := by
  exact N4.run_phiCoef4 hd2 hd K hK P X hℓ δ Pi hPi ext p v

/-- **Node D6-UNIV-CODE v4** (frozen; v4 form of the root node `valid_z12_disjoint`,
`d6phi2Nodes.lean`; W-D §2.1 (V1), (L2); A6/A4 derivation B).  On a simple path, with the physical
(Z12) coding at path positions (`Z12CodeAt4`), the records of a v4-valid placement are disjoint
families with pairwise disjoint physical reads and emitting labels. -/
theorem valid4_z12_disjoint {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X) {R D : Finset (IRec2 d)}
    (hR : R ⊆ (mkIn4 K P X Gn Vl).pieceSet4 K tt) (hD : D ⊆ (mkIn4 K P X Gn Vl).nameSet4 K tt)
    (hv : PValidR4 K id id ((mkIn4 K P X Gn Vl).toIn2.filt p η) ((mkIn4 K P X Gn Vl).perm p) R D)
    (hsimp : Vals2.PathSimple P p.1) (hcode : Z12CodeAt4 K P X Vl p (univ4 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X (Vl.rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint (Vl.emCode p) := by
  exact N4.valid4_z12_disjoint K P X Gn Vl tt p η hR hD hv hsimp hcode

/-- **Node SENTINEL-t0** (frozen; FIX-4 Z3, COMP-T14 §4; `pivots.md:111`).  If the universe of a Φ v4
bundle is the v4 universe at `t = 0` of a generator meeting `Z3Gen`, the permanent set is `{0}` and the
filter passes the sentinel, then the v4 placement sum at `t = 0` is `1 + w(W₀)`. -/
theorem sentinel_t0 (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd : 0 < d) {Pth : Type}
    (In : PhiIn4 d Pth) (Gn : UnivGen d) (hU : In.toIn2.U = univ4 K Gn 0) (hZ : Z3Gen K Gn hd)
    (p : Pth) (hPi : In.perm p = {0}) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ)
    (hf : In.toIn2.filt p η (sentW0 hd) (sentW0 hd)) :
    In.phiPoly K 0 p η a v = 1 + In.toIn2.wFun K p (sentW0 hd) η a v := by
  exact N4.sentinel_t0 K hg hd In Gn hU hZ p hPi η a v hf

/-- **Node DEGLOC-NONVAC** (frozen; LOCAL_WORKFLOW §2 rule 5 for the named generator obligation
`DegLocW4`, owner ConcreteA; COMP-T14 §2.3).  `DegLocW4` holds for the run generator carrying the top
`w`-degree `(d − 1) t` (so, unlike v3, it does not exclude the top coefficient of `𝒞`), and it excludes
the run wall with `w`-degree `(d − 1)(t + 1) + 1`. -/
theorem degLocW4_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    DegLocW4 K (GnRun hd t (0, 0, (d - 1) * t)) t ∧
      (wallRun hd t (0, 0, (d - 1) * t)).base.udeg.2.2 = (d - 1) * t ∧
      ¬ DegLocW4 K (GnRun hd t (0, 0, (d - 1) * (t + 1) + 1)) t := by
  exact N4.degLocW4_nonvacuous K hg hd t

/-! ## Targets (assembled from the nodes) -/

/-- **Target END-SENTINEL-REGRESSION** (assembled; COMP-T14 §4).  On the counterexample family with
`Π = SCB25.permBare` (the permanent set of `RD4L.In4`), the run bundle has
`[u^{(0,0,1)} z²] Φ v4 = ext` (the coefficient that `RDHyps2.kid` forced to vanish under v3,
`CompT14S.phiCoef_eq_zero`), and the generator carrying the top `w`-degree satisfies `DegLocW4` and has
`[u^{(0,0,(d−1)t)} z^{(d−1)t+1}] Φ v4 = ext` (the coefficient `CompT14D.kid_model4_forces_top_w`
forced to vanish under v3). -/
theorem end_sentinel_regression (K : PhiConst2) (hK : K.Ok) {d m : ℕ} (hd2 : 2 ≤ d) (hd : 0 < d)
    (N t : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 (Fin (N + 1)) d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (ext : ℝ) (ρ : Fin t → Fin m) (v : ℂ) :
    (mkIn4Pi K (Path4.pathP N d hd) X (GnRun hd t (0, 0, 1))
        (valsOne m t (Hid2.Hid0 X.toV2) Tag (Fin (N + 1)))
        (fun w => SCB25.permBare (Path4.pathP N d hd) w)).phiCoef K t ext
        (Path4.wC d t hd, ρ) (0, 0, 1) 2 v = (ext : ℂ) ∧
    DegLocW4 K (GnRun hd t (0, 0, (d - 1) * t)) t ∧
    (mkIn4Pi K (Path4.pathP N d hd) X (GnRun hd t (0, 0, (d - 1) * t))
        (valsOne m t (Hid2.Hid0 X.toV2) Tag (Fin (N + 1)))
        (fun w => SCB25.permBare (Path4.pathP N d hd) w)).phiCoef K t ext
        (Path4.wC d t hd, ρ) (0, 0, (d - 1) * t) ((d - 1) * t + 1) v = (ext : ℂ) := by
  have hg : 1 ≤ K.g := by have := hK.1.1; dsimp only [PhiConst2.toV1] at this; omega
  have hPi : ∀ w : Word d t, 0 ∈ SCB25.permBare (Path4.pathP N d hd) w ∧
      SCB25.permBare (Path4.pathP N d hd) w ⊆ range (t + 1) :=
    fun w => ⟨(SCB25.mem_permBare_ends _ w).1, permBare_subset_range _ w⟩
  refine ⟨?_, (degLocW4_nonvacuous K hg hd t).1, ?_⟩
  · have h := run_phiCoef4 hd2 hd K hK (Path4.pathP N d hd) X hℓ (0, 0, 1)
      (fun w => SCB25.permBare (Path4.pathP N d hd) w) hPi ext (Path4.wC d t hd, ρ) v (Tag := Tag)
    simpa using h
  · have h := run_phiCoef4 hd2 hd K hK (Path4.pathP N d hd) X hℓ (0, 0, (d - 1) * t)
      (fun w => SCB25.permBare (Path4.pathP N d hd) w) hPi ext (Path4.wC d t hd, ρ) v (Tag := Tag)
    simpa using h

/-- **Target FIX-4** (assembled; COMP-T14 §4 Z3).  The sentinel wall `W₀` has cost `1`, is v4-
well-formed at `t = 0` and not v2-well-formed; `Z3Gen` is satisfiable (by the run generator at `t = 0`);
and for the Φ v4 bundle `mkIn4Pi` with `Π = SCB25.permBare` and a generator meeting `Z3Gen`, the v4
placement sum at `t = 0` is `1 + w(W₀)` whenever the filter passes `W₀`. -/
theorem fix4_t0 (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd : 0 < d) :
    (sentW0 hd).base.cost K.toV1 = 1 ∧ WF4 K 0 (sentW0 hd) ∧ ¬ WF2 K 0 (sentW0 hd) ∧
    Z3Gen K (GnRun hd 0 (0, 0, 0)) hd ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
      (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d), Z3Gen K Gn hd →
      ∀ (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (p : Word d 0 × (Fin 0 → Fin m))
        (η : (mkIn4Pi K P X Gn Vl (fun w => SCB25.permBare P w)).toIn2.Hid)
        (a : (mkIn4Pi K P X Gn Vl (fun w => SCB25.permBare P w)).toIn2.A20H K) (v : ℂ),
        (mkIn4Pi K P X Gn Vl (fun w => SCB25.permBare P w)).toIn2.filt p η (sentW0 hd)
          (sentW0 hd) →
        (mkIn4Pi K P X Gn Vl (fun w => SCB25.permBare P w)).phiPoly K 0 p η a v =
          1 + (mkIn4Pi K P X Gn Vl (fun w => SCB25.permBare P w)).toIn2.wFun K p (sentW0 hd) η a v := by
  refine ⟨cost_sentW0, wf4_wallRun hg, not_wf2_wallRun, z3Gen_GnRun hg, ?_⟩
  intro V _ _ m Tag _ _ P X Gn hZ Vl p η a v hf
  exact sentinel_t0 K hg hd _ Gn rfl hZ p (permBare_zero P p.1) η a v hf

/-- **Target FIX-4 under Z3** (assembled from `sentinel_t0`; COMP-T14 §4 Z3, `pivots.md:111` under
`phidef`'s exterior factor).  If the universe of a Φ v4 bundle is the v4 universe at `t = 0` of a
generator meeting `Z3Gen`, the values meet `Z3Val` and the permanent set at the path is `{0}`, then
the v4 placement sum at `t = 0` is `1 + (c_*⁻¹ − 1) z`, and for a probability hidden law
`Φ v4(u, 1, 1) = ext · c_*⁻¹` (the empty path carries the scalar one once `ext = M_T c_* U`). -/
theorem phi4_t0_Z3 (K : PhiConst2) (hK : K.Ok) {d : ℕ} (hd : 0 < d) {Pth : Type}
    (In : PhiIn4 d Pth) (Gn : UnivGen d) (hU : In.toIn2.U = univ4 K Gn 0) (hZ : Z3Gen K Gn hd)
    (hV : Z3Val In hd) (p : Pth) (hPi : In.perm p = {0}) :
    (∀ (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ), In.phiPoly K 0 p η a v =
      1 + MvPolynomial.C ((((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ)) * MvPolynomial.X 3) ∧
    (IsProbabilityMeasure In.toIn2.μH → ∀ (ext : ℝ) (u : Fin 3 → ℂ),
      In.phi K 0 ext p u 1 1 = (ext : ℂ) * (((AH.cstar d)⁻¹ : ℝ) : ℂ)) := by
  have hg : 1 ≤ K.g := by have := hK.1.1; dsimp only [PhiConst2.toV1] at this; omega
  have hpoly : ∀ (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ), In.phiPoly K 0 p η a v =
      1 + MvPolynomial.C ((((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ)) * MvPolynomial.X 3 := by
    intro η a v
    obtain ⟨hval, hda, hf⟩ := hV p η
    rw [sentinel_t0 K hg hd In Gn hU hZ p hPi η a v hf]
    congr 1
    have ha : In.toIn2.a20Fac K p (sentW0 hd) η a = 1 := by
      unfold PhiIn2.a20Fac
      refine Finset.prod_eq_one fun τ _ => ?_
      rw [(hda τ).1, (hda τ).2, pow_zero, pow_zero, mul_one]
    have hc : (sentW0 hd).base.cost K.toV1 = 1 := cost_sentW0
    unfold PhiIn2.wFun
    rw [hval v, ha, hc]
    have hsg : PhiIn.sgnC (sentW0 hd).base.sgn = 1 := rfl
    have hax : (sentW0 hd).base.aux = 0 := rfl
    have hud : (sentW0 hd).base.udeg = (0, 0, 0) := rfl
    rw [hsg, hax, hud]
    simp [PhiIn.monoU]
  refine ⟨hpoly, fun hprob ext u => ?_⟩
  have hsum : ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) = 1 := by
    obtain ⟨-, h1⟩ := a20Law_prob K hK In.toIn2
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  unfold PhiIn4.phi
  simp_rw [hpoly]
  simp only [map_add, map_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  have he : PhiIn.evalAt u 1 1 3 = 1 := rfl
  rw [he, mul_one, ← Finset.sum_mul, hsum, one_mul, MeasureTheory.integral_const, probReal_univ,
    one_smul]
  push_cast
  ring

/-- **Target VALID4-NONVACUOUS** (assembled; LOCAL_WORKFLOW §2 rule 5 for `ValidR4`): the v3 models
(self-hit; decorated wall, wall-terminated stretch, free piece at gap exactly `g`) are v4 models, and
the v3 teeth (a set-demand self-target; a free piece at gap `g − 1`) still bite in v4. -/
theorem valid4_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) :
    ((∃ (t : ℕ) (I : IRec2 3),
      I.base.str ≠ [] ∧ WF4 K t I ∧ ValidR4 K id (fun _ _ => True) ∅ ({I} : Finset (IRec2 3)) ∧
        arr2 I I ∧ ∃ q ∈ I.base.rows.zip I.rx, q.1.tgt = some I.base.tmark) ∧
    ∃ (t : ℕ) (J : IRec2 3), WF4 K t J ∧ ValidR2 K id (fun _ _ => True) ({J} : Finset (IRec2 3)) ∧
      ¬ ValidR4 K id (fun _ _ => True) ∅ ({J} : Finset (IRec2 3))) ∧
    ∃ (t : ℕ) (Pi : Finset ℕ) (W F F' : IRec2 3) (o : ℕ),
      W.base.tkind = OKind.wall ∧ 0 < W.base.dec ∧ W.base.str ≠ [] ∧
      o ∈ Pi ∧ F.base.tkind ≠ OKind.wall ∧ F.base.first = o + K.g + 1 ∧
      WF4 K t W ∧ WF4 K t F ∧ ValidR4 K id (fun _ _ => True) Pi {W, F} ∧
      ¬ Disjoint (W.base.pad K.toV1) (obsOf K.g Pi) ∧
      F'.base.tkind ≠ OKind.wall ∧ F'.base.first + 1 = F.base.first ∧ WF4 K t F' ∧
      ValidR2 K id (fun _ _ => True) {W, F'} ∧ ¬ ValidR4 K id (fun _ _ => True) Pi {W, F'} := by
  obtain ⟨⟨⟨t1, I, hs, hwI, hvI, harr, hq⟩, t2, J, hwJ, hv2J, hnJ⟩,
    t, Pi, W, F, F', o, hW, hdec, hstr, ho, hF, hFf, hwW, hwF, hv3, hmeet, hF', hF'f, hwF', hv2,
    hn3⟩ := valid3_nonvacuous K hg
  refine ⟨⟨⟨t1, I, hs, hwI.toWF4 hg, hvI.toValidR4, harr, hq⟩, t2, J, hwJ.toWF4 hg, hv2J,
    fun h => hnJ (validR4_iff_validR3_of_empty.mp h)⟩,
    t, Pi, W, F, F', o, hW, hdec, hstr, ho, hF, hFf, hwW.toWF4 hg, hwF.toWF4 hg, hv3.toValidR4,
    hmeet, hF', hF'f, hwF'.toWF4 hg, hv2, fun h => hn3 (h.toValidR3_of_wallCore ?_)⟩
  intro i hi hwi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact (hv3.2.2 i (Finset.mem_insert_self _ _)).2 hwi
  · rw [Finset.mem_singleton.mp hi] at hwi
    exact absurd hwi hF'

/-- **Target SELF-HIT v4** (assembled from the root `selfhit_instance`): a v4-well-formed record with
a nonempty stretch and an `O` terminal is alone a valid placement, has an arrow to itself, and its view
has a stretch demand to a different row of its own word (Lemma E exercised non-vacuously). -/
theorem selfhit_instance4 (K : PhiConst2) (hg : 1 ≤ K.g) : ∃ (t : ℕ) (I : IRec2 3),
    I.base.str ≠ [] ∧ I.base.tkind = OKind.O ∧ WF4 K t I ∧
      ValidR2 K id (fun _ _ => True) ({I} : Finset (IRec2 3)) ∧ arr2 I I ∧
      ∃ a b : ℕ ⊕ ℕ, ∃ w : ℕ,
        (arrowView I.rx).out a = Probe2A2.Out.demand (Probe2A2.Tgt.stretch w) b ∧ a ≠ b ∧
          (arrowView I.rx).word a = (arrowView I.rx).word b := by
  obtain ⟨t, I, h1, h2, h3, h4, h5, h6⟩ := selfhit_instance K
  exact ⟨t, I, h1, h2, h3.toWF4 hg, h4, h5, h6⟩

section HidLaw

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- **Target REDRAW-LAW v4** (assembled from the root `redraw_law_v3`): the hidden law of Φ v4 is the
v3 law (`mkIn4Pi`'s `μH` is `muPhi3` by definition), so given the status table and `(u, ρ, θ)` the
redrawn configuration has the hard-core law. -/
theorem redraw_law_v4 (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) (τ : Finset V)
    (s : X.toV2.St → Bool) :
    (mkIn4Pi K P X Gn Vl Pi).toIn2.μH = (X.muPhi3 K P : Measure (Hid2.Hid K X.toV2)) ∧
    (∀ B : Set (Hid2.Cont V X.toV2.St), MeasurableSet B →
      X.muPhi3 K P {η | Hid2.spinRedraw K X.toV2 η = τ ∧ Hid2.status K X.toV2 η = s ∧
          Hid3.cont K X.toV2 η ∈ B} =
        ENNReal.ofReal (Hid2.spinLaw P τ) *
          X.muPhi3 K P {η | Hid2.status K X.toV2 η = s ∧ Hid3.cont K X.toV2 η ∈ B}) ∧
    X.muPhi3 K P {η | Hid2.spinRedraw K X.toV2 η = τ ∧ Hid2.status K X.toV2 η = s} =
      ENNReal.ofReal (Hid2.spinLaw P τ) * X.muPhi3 K P {η | Hid2.status K X.toV2 η = s} :=
  ⟨rfl, redraw_law_v3 K hK P hd X hℓ τ s⟩

/-- **Target D6-HID v4** (assembled from the root `muPhi2_isProb`, `a20Law_prob`, `withA20_isProb`): the
law of Φ v4's hidden data with the (A20)-fin atoms is a probability measure (bundle `mkIn4`). -/
theorem phiHidM4_isProb (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid2.HidIdx V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X a) (Gn : UnivGen d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) :
    IsProbabilityMeasure
      (Hid2.withA20 (mkIn4 K P X Gn Vl).toIn2.μH ((mkIn4 K P X Gn Vl).toIn2.a20Law K)) := by
  have : IsProbabilityMeasure (mkIn4 K P X Gn Vl).toIn2.μH := muPhi2_isProb K hK P hd X hℓ
  obtain ⟨h0, h1⟩ := a20Law_prob K hK (mkIn4 K P X Gn Vl).toIn2
  exact withA20_isProb _ _ h0 h1

/-- **Target D6-HID v4, keyed bundle** (as `phiHidM4_isProb`, for `mkIn4Pi`). -/
theorem phiHidM4Pi_isProb (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid3.HidIdx3 V d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) :
    IsProbabilityMeasure
      (Hid2.withA20 (mkIn4Pi K P X Gn Vl Pi).toIn2.μH ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K)) := by
  have : IsProbabilityMeasure (mkIn4Pi K P X Gn Vl Pi).toIn2.μH :=
    muPhi2_isProb K hK P hd X.toV2 hℓ
  obtain ⟨h0, h1⟩ := a20Law_prob K hK (mkIn4Pi K P X Gn Vl Pi).toIn2
  exact withA20_isProb _ _ h0 h1

end HidLaw

end CritFPTAS.SC.Phi
