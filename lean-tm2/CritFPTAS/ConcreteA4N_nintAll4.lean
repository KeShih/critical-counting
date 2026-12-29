import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-INT (proof; design log `reports/CONCRETEA4-design.md`; adapted from the v3 proof
`ConcreteAN_nintAll.lean`: `mkIn3Pi → mkIn4Pi`, `PValidR3 → PValidR4`, `pieceSet → pieceSet4`) -/

noncomputable section

namespace CritFPTAS.ConcreteA4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.ConcreteA

section Helpers

private def MeasBdd {α : Type*} [MeasurableSpace α] (f : α → ℂ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M

private lemma MeasBdd.const {α : Type*} [MeasurableSpace α] (c : ℂ) :
    MeasBdd (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, norm_nonneg c, fun _ => le_rfl⟩

private lemma MeasBdd.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℂ} {g : α → β} (hf : MeasBdd f) (hg : Measurable g) :
    MeasBdd (fun x => f (g x)) :=
  ⟨hf.1.comp hg, let ⟨M, h0, hM⟩ := hf.2; ⟨M, h0, fun x => hM (g x)⟩⟩

private lemma MeasBdd.of_fintype {α β : Type*} [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : β → ℂ) {g : α → β}
    (hg : Measurable g) : MeasBdd (fun x => f (g x)) :=
  ⟨(measurable_of_finite f).comp hg, ∑ b : β, ‖f b‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (g x))⟩

private lemma MeasBdd.add {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : MeasBdd f) (hg : MeasBdd g) : MeasBdd (fun x => f x + g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg0, hMg⟩ := hg
  exact ⟨hfm.add hgm, Mf + Mg, add_nonneg hMf0 hMg0,
    fun x => (norm_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

private lemma MeasBdd.mul {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : MeasBdd f) (hg : MeasBdd g) : MeasBdd (fun x => f x * g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg0, hMg⟩ := hg
  refine ⟨hfm.mul hgm, Mf * Mg, mul_nonneg hMf0 hMg0, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hMf x) (hMg x) (norm_nonneg _) hMf0

private lemma MeasBdd.div_const {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : MeasBdd f) (c : ℂ) : MeasBdd (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (MeasBdd.const c⁻¹)

private lemma MeasBdd.ite {α : Type*} [MeasurableSpace α] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) {f g : α → ℂ} (hf : MeasBdd f) (hg : MeasBdd g) :
    MeasBdd (fun x => if P x then f x else g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, _, hMg⟩ := hg
  refine ⟨Measurable.ite hP hfm hgm, max Mf Mg, hMf0.trans (le_max_left _ _), fun x => ?_⟩
  dsimp only
  split_ifs
  · exact (hMf x).trans (le_max_left _ _)
  · exact (hMg x).trans (le_max_right _ _)

private lemma MeasBdd.sum {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    {f : ι → α → ℂ} (h : ∀ i ∈ S, MeasBdd (f i)) :
    MeasBdd (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using MeasBdd.const (0 : ℂ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma MeasBdd.prod {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    {f : ι → α → ℂ} (h : ∀ i ∈ S, MeasBdd (f i)) :
    MeasBdd (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using MeasBdd.const (1 : ℂ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert hi] using h1.mul h2

private lemma MeasBdd.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : MeasBdd f) : Integrable f μ := by
  obtain ⟨hm, M, _, hM⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

private lemma measBdd_gateV {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) (v : ℂ) :
    MeasBdd (fun η => gateV r f η v) := by
  unfold gateV
  split_ifs with h
  · obtain ⟨Cb, hCb⟩ := h.2.2.2 v
    exact ⟨h.2.2.1 v, max Cb 0, le_max_right _ _, fun η => (hCb η).trans (le_max_left _ _)⟩
  · exact MeasBdd.const 0

private lemma measBdd_pow_nat {α : Type*} [MeasurableSpace α] (c : ℂ) (M : ℕ) {k : α → ℕ}
    (hm : Measurable k) (hb : ∀ x, k x ≤ M) : MeasBdd (fun x => c ^ k x) := by
  refine ⟨(measurable_of_countable (fun n : ℕ => c ^ n)).comp hm, (max ‖c‖ 1) ^ M,
    pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _, fun x => ?_⟩
  rw [norm_pow]
  calc ‖c‖ ^ k x ≤ (max ‖c‖ 1) ^ k x := pow_le_pow_left₀ (norm_nonneg c) (le_max_left _ _) _
    _ ≤ (max ‖c‖ 1) ^ M := pow_le_pow_right₀ (le_max_right _ _) (hb x)

private lemma measurable_drop_nint {V : Type} [DecidableEq V] {d : ℕ}
    (K : PhiConst2) (X : Hid2.HidIdx V d) : Measurable (Hid2.drop K X) := by
  unfold Hid2.drop
  exact measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

private lemma measurable_trials_nint {V : Type} [DecidableEq V] {d : ℕ}
    (K : PhiConst2) (X : Hid2.HidIdx V d) : Measurable (Hid2.trials K X) := by
  unfold Hid2.trials
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

private lemma pvalidR4_iff_const_and_filt {d : ℕ} (K : PhiConst2)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (R D : Finset (IRec2 d)) :
    PValidR4 K id id filt Pi R D ↔
      PValidR4 K id id (fun _ _ => True) Pi R D ∧
        ∀ i ∈ R, ∀ j ∈ R, (i = j ∨ j.base.tmark ∈ i.base.tgts) → filt i j := by
  unfold PValidR4 ValidR4 ValidR2
  tauto

end Helpers

/-- N4-INT: Φ v4's integrand is integrable at every point of the normal form (`combination.md:9`; `KIDDefs.lean:399`). -/
theorem nintAll4_proof : NIntAll4 := by
  classical
  intro V _ _ d m t Tag _ _ C M20 K hK hd P X Gn Vl Pi w ρ' u z v
  let X' := nfX X
  let Vl' := nfVl C M20 X Vl
  let In := mkIn4Pi K P X' Gn Vl' Pi
  let p : Word d t × (Fin t → Fin m) := (w, ρ')
  have : IsProbabilityMeasure (X'.muPhi3 K P) :=
    muPhi2_isProb K hK P hd X'.toV2 (nfX_ell X)
  have hdrop : Measurable (Hid2.drop K X'.toV2) := measurable_drop_nint K X'.toV2
  have htr : Measurable (Hid2.trials K X'.toV2) := measurable_trials_nint K X'.toV2
  -- 1. `val0` is measurable and bounded in `η0`
  have hval0 : ∀ I : IRec2 d,
      MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 => Vals2.val0 X'.toV2 (Vl'.toVals2 P.G) p I η0 v) := by
    intro I
    unfold Vals2.val0
    refine MeasBdd.sum Finset.univ fun β _ => (MeasBdd.const _).mul ?_
    change MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 =>
      (Vl'.coefW β p I v * Vl'.multW β p η0 I v *
        Vals3.runPart d P.G (Vl'.runs p I) (Vl'.spin η0)) *
      ∏ i ∈ Finset.range I.base.rows.length, Vl'.base.rowVal β p η0 I i v)
    have hmult : MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 => Vl'.multW β p η0 I v) :=
      measBdd_gateV C.rHolN (fun η' => pin I (Vl.multW β p η' I)) v
    have hrun : MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 =>
        Vals3.runPart d P.G (Vl'.runs p I) (Vl'.spin η0)) :=
      MeasBdd.of_fintype (fun σ : Finset V => Vals3.runPart d P.G (Vl.runs p I) σ) measurable_fst
    have hrow : ∀ i ∈ Finset.range I.base.rows.length,
        MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 => Vl'.base.rowVal β p η0 I i v) := fun i _ =>
      measBdd_gateV C.rHolN (fun η' => pin I (Vl.base.rowVal β p η' I i)) v
    exact (((MeasBdd.const _).mul hmult).mul hrun).mul (MeasBdd.prod _ hrow)
  -- 2. `uZ` is measurable and bounded in `η0`
  have huZ : ∀ a j, MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 => (Vl'.toVals2 P.G).uZ p η0 a j) := by
    intro a j
    change MeasBdd (fun η0 : Hid2.Hid0 X'.toV2 =>
      if Measurable (fun η' => Vl.base.uZ p η' a j) ∧ ∀ η', ‖Vl.base.uZ p η' a j‖ ≤ 1
      then Vl.base.uZ p η0 a j else 0)
    split_ifs with h
    · exact ⟨h.1, 1, zero_le_one, h.2⟩
    · exact MeasBdd.const 0
  -- 3. `z12Fac` is measurable and bounded in `η`
  have hz12 : ∀ I : IRec2 d, MeasBdd (fun η : Hid2.Hid K X'.toV2 =>
      Vals2.z12Fac K X'.toV2 ((Vl'.toVals2 P.G).uZ p (Hid2.drop K X'.toV2 η))
        ((Vl'.toVals2 P.G).rdCode p I) ((Vl'.toVals2 P.G).emCode p I)
        (Hid2.trials K X'.toV2 η)) := by
    intro I
    unfold Vals2.z12Fac SC.Z12.phaseProd SC.Z12.emitProd
    refine (MeasBdd.prod Finset.univ fun a _ => MeasBdd.prod _ fun j _ => ?_).mul ?_
    · unfold SC.Z12.z12Emit
      have htra : Measurable fun η : Hid2.Hid K X'.toV2 => Hid2.trials K X'.toV2 η a :=
        (measurable_pi_apply a).comp htr
      have hX : MeasBdd (fun η : Hid2.Hid K X'.toV2 =>
          SC.Z12.z12X (Hid2.trials K X'.toV2 η a)) :=
        MeasBdd.of_fintype
          (fun o : SC.Z12.Out (SC.Z12.Ka K.BZ12 (Hid2.JA X'.toV2) (Hid2.ℓA X'.toV2) a) =>
            SC.Z12.z12X o) htra
      have hcond : MeasurableSet {η : Hid2.Hid K X'.toV2 | (Hid2.trials K X'.toV2 η a).1 = true} :=
        (measurableSet_singleton true).preimage (measurable_fst.comp htra)
      have hite : MeasBdd (fun η : Hid2.Hid K X'.toV2 =>
          if (Hid2.trials K X'.toV2 η a).1 = true then
            (Vl'.toVals2 P.G).uZ p (Hid2.drop K X'.toV2 η) a.1 j
          else 1) :=
        MeasBdd.ite hcond ((huZ a.1 j).comp hdrop) (MeasBdd.const 1)
      exact (hX.mul hite).div_const _
    · exact MeasBdd.of_fintype (fun ω : Hid2.Z12Om K X'.toV2 =>
        SC.Z12.readProd K.BZ12 (Hid2.JA X'.toV2) (Hid2.ℓA X'.toV2)
          (Vals2.readsA X'.toV2 ((Vl'.toVals2 P.G).rdCode p I)) ω) htr
  -- 4. `a20Fac` is measurable and bounded in `η`
  have ha20 : ∀ (I : IRec2 d) (a : In.toIn2.A20H K),
      MeasBdd (fun η : Hid2.Hid K X'.toV2 => In.toIn2.a20Fac K p I η a) := by
    intro I a
    unfold PhiIn2.a20Fac
    refine MeasBdd.prod Finset.univ fun τ _ => ?_
    have hdemM : Measurable fun η0 : Hid2.Hid0 X'.toV2 => (Vl'.toVals2 P.G).dem p η0 I τ := by
      change Measurable fun η0 : Hid2.Hid0 X'.toV2 =>
        if Measurable (fun η' => Vl.base.dem p η' I τ) then min (Vl.base.dem p η0 I τ) M20 else 0
      split_ifs with h
      · exact h.min measurable_const
      · exact measurable_const
    have hdemB : ∀ η0 : Hid2.Hid0 X'.toV2, (Vl'.toVals2 P.G).dem p η0 I τ ≤ M20 := by
      intro η0
      change (if Measurable (fun η' => Vl.base.dem p η' I τ)
        then min (Vl.base.dem p η0 I τ) M20 else 0) ≤ M20
      split_ifs
      · exact min_le_right _ _
      · exact Nat.zero_le _
    have hothM : Measurable fun η0 : Hid2.Hid0 X'.toV2 => (Vl'.toVals2 P.G).oth p η0 I τ := by
      change Measurable fun η0 : Hid2.Hid0 X'.toV2 =>
        if Measurable (fun η' => Vl.base.oth p η' I τ) then min (Vl.base.oth p η0 I τ) M20 else 0
      split_ifs with h
      · exact h.min measurable_const
      · exact measurable_const
    have hothB : ∀ η0 : Hid2.Hid0 X'.toV2, (Vl'.toVals2 P.G).oth p η0 I τ ≤ M20 := by
      intro η0
      change (if Measurable (fun η' => Vl.base.oth p η' I τ)
        then min (Vl.base.oth p η0 I τ) M20 else 0) ≤ M20
      split_ifs
      · exact min_le_right _ _
      · exact Nat.zero_le _
    exact (measBdd_pow_nat _ M20 (hdemM.comp hdrop) (fun η => hdemB (Hid2.drop K X'.toV2 η))).mul
      (measBdd_pow_nat _ M20 (hothM.comp hdrop) (fun η => hothB (Hid2.drop K X'.toV2 η)))
  -- 5. Evaluated record weight `aeval (wFun)` is measurable and bounded in `η`
  have hwFun : ∀ (I : IRec2 d) (a : In.toIn2.A20H K),
      MeasBdd (fun η : Hid2.Hid K X'.toV2 =>
        MvPolynomial.aeval (PhiIn.evalAt u z v) (In.toIn2.wFun K p I η a v)) := by
    intro I a
    have hfun : (fun η : Hid2.Hid K X'.toV2 =>
        MvPolynomial.aeval (PhiIn.evalAt u z v) (In.toIn2.wFun K p I η a v)) =
        fun η => (PhiIn.sgnC I.base.sgn * In.toIn2.val p I η v * In.toIn2.a20Fac K p I η a) *
          MvPolynomial.aeval (PhiIn.evalAt u z v) (PhiIn.monoU I.base.udeg) *
          MvPolynomial.aeval (PhiIn.evalAt u z v) (MvPolynomial.X (R := ℂ) 3 ^ I.base.cost K.toV1) *
          MvPolynomial.aeval (PhiIn.evalAt u z v) (MvPolynomial.X (R := ℂ) 5 ^ I.base.aux) := by
      funext η
      unfold PhiIn2.wFun
      simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hfun]
    have hval : MeasBdd (fun η : Hid2.Hid K X'.toV2 => In.toIn2.val p I η v) :=
      ((hval0 I).comp hdrop).mul (hz12 I)
    exact (((((MeasBdd.const _).mul hval).mul (ha20 I a)).mul (MeasBdd.const _)).mul
      (MeasBdd.const _)).mul (MeasBdd.const _)
  -- 6. Placement validity set is measurable in `η`
  have hfilt : ∀ I J : IRec2 d,
      MeasurableSet {η0 : Hid2.Hid0 X'.toV2 | (Vl'.toVals2 P.G).filt p η0 I J} := by
    intro I J
    have hset : {η0 : Hid2.Hid0 X'.toV2 | (Vl'.toVals2 P.G).filt p η0 I J} =
        {η0 : Hid2.Hid0 X'.toV2 | I = J ∧ I.base.implicitShape = true} ∪
          {η0 : Hid2.Hid0 X'.toV2 |
            MeasurableSet {η' : Hid2.Hid0 X'.toV2 | Vl.base.filt p η' I J} ∧
              Vl.base.filt p η0 I J} := by
      ext η0
      rfl
    rw [hset]
    refine (MeasurableSet.const _).union ?_
    by_cases hm : MeasurableSet {η' : Hid2.Hid0 X'.toV2 | Vl.base.filt p η' I J}
    · simp [hm]
    · simp [hm]
  have hpvalid : ∀ R D : Finset (IRec2 d),
      MeasurableSet {η : Hid2.Hid K X'.toV2 |
        PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D} := by
    intro R D
    have hset : {η : Hid2.Hid K X'.toV2 |
          PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D} =
        {η : Hid2.Hid K X'.toV2 |
          PValidR4 K id id (fun _ _ => True) (In.perm p) R D} ∩
        ⋂ i ∈ R, ⋂ j ∈ R, {η : Hid2.Hid K X'.toV2 |
          (i = j ∨ j.base.tmark ∈ i.base.tgts) → In.toIn2.filt p η i j} := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact pvalidR4_iff_const_and_filt K _ _ R D
    rw [hset]
    refine (MeasurableSet.const _).inter ?_
    refine Finset.measurableSet_biInter R fun i _ => Finset.measurableSet_biInter R fun j _ => ?_
    by_cases hij : i = j ∨ j.base.tmark ∈ i.base.tgts
    · simp only [hij, true_implies]
      exact (hfilt i j).preimage hdrop
    · simp [hij]
  -- 7. Combine into the full integrand
  have hmain : MeasBdd (fun η : Hid2.Hid K X'.toV2 =>
      ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v)) := by
    refine MeasBdd.sum Finset.univ fun a _ => (MeasBdd.const _).mul ?_
    have hpoly : (fun η : Hid2.Hid K X'.toV2 =>
        MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v)) =
        fun η => ∑ R ∈ (In.pieceSet4 K t).powerset,
          ∑ D ∈ (In.nameSet4 K t).powerset,
            if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
              (∏ I ∈ R, MvPolynomial.aeval (PhiIn.evalAt u z v) (In.toIn2.wFun K p I η a v)) *
                ∏ J ∈ D, MvPolynomial.aeval (PhiIn.evalAt u z v) (In.toIn2.wFun K p J η a v)
            else 0 := by
      funext η
      unfold PhiIn4.phiPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      split_ifs <;> simp [map_mul, map_prod]
    rw [hpoly]
    refine MeasBdd.sum _ fun R _ => MeasBdd.sum _ fun D _ => ?_
    exact MeasBdd.ite (hpvalid R D)
      ((MeasBdd.prod R fun I _ => hwFun I a).mul (MeasBdd.prod D fun J _ => hwFun J a))
      (MeasBdd.const 0)
  exact hmain.integrable

end CritFPTAS.ConcreteA4
