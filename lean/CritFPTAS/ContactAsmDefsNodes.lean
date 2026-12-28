import CritFPTAS.ContactAsmDefs

/-!
# CONTACT-ASM: proved bridges, node propositions and the conditional assembly (sorry-free)

Design log `formalization/reports/CONTACTASM-design.md` (DAG §4). Source: COMPUTABLE-SIMPLIFIED.md
§3 Step 6 ("transfer of `a5C_eq_terms`, `valT_kronObj`, `valT_bsum`, `jterm_approx`; the
`contactExistsC_holds` arithmetic; CCP preservation …; the endpoint bound for the cost layer") and
learner.md §5.1 Lemma 2.

* **Proved here:** `ballL_nodup`; `termOfQ_eq` (a Q-term is the I4 term with another table);
  `val_specTermQ_of`, `val_termOfQ_of` (from node `kAggQ_eq`); `a5C_eq_termsQ_of` (from
  `tidxL_spec`); `contractQ_val`, `jtermQ_acc` (the construction of `I4.jterm_approx`);
  `objSumL_val`; the CCP bridges `layerCCP_smulQ`, `layerCCP_foldLast`, `layerCCP_mono`,
  `layerCCP_zero`, `compQ_ccp_of`; `compQ_acc_of`; the conditional target
  `contactQ_spec_of_nodes` (from the node propositions and the root's `CITN.citN_spec`).
* **Node propositions `P_<node>`** (statements of `ContactAsmNodes.lean`, checked there by
  `example : P_<node> := @<node>`): `ballL_sub`, `ballL_complete`, `kAggQ_eq`, `tidxL_spec`,
  `tabConst_jointQ`, `tabBound_jointQ`, `termsQ_bounds`, `compQ_size`, `layerCCP_kronObj`,
  `layerCCP_bsum`, `foldE_sq_le`, `compQ_endpoint`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm

open Finset
open scoped RealInnerProductSpace
open CritFPTAS.I4 CritFPTAS.KEnum
open CriticalCounting.Ising.Cost (sizeQ)

variable {d : ℕ}

/-! ## Elementary facts -/

section Basic

variable {V : Type} [DecidableEq V]

/-- The ball list has no duplicates. -/
theorem ballL_nodup (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) :
    (ballL P r p c).Nodup := by
  unfold ballL
  split_ifs
  · exact List.nodup_dedup _
  · exact List.nodup_singleton c

variable [Fintype V] {rt : ℕ} (tab : LocalTable d rt)

/-- **A Q-term is the I4 term with another table** (IntegT4KD.lean:238: same known side, scale,
horizons). -/
theorem termOfQ_eq (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool)
    (ℓ₀ : Letter d) (i : TIdx x t) :
    termOfQ tab P tabs sEs x t cmp ℓ₀ i =
      { termOf tab P tabs x t cmp ℓ₀ i with tab := (termOfQ tab P tabs sEs x t cmp ℓ₀ i).tab } := by
  rcases i with ⟨c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ <;> rfl

end Basic

/-! ## Node propositions -/

section Props

/-- Node **CA-B1** (`ballL_sub`): the ball list lies in the ball. -/
def P_ballL_sub : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (r : ℕ) (p : Option V)
    (c z : V), z ∈ ballL P r p c → z ∈ P.gsBall r c

/-- Node **CA-B2** (`ballL_complete`): at the dart of a run the ball list is the whole ball. -/
def P_ballL_complete : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (st : WalkState V), P.run w = some st → ∀ (r : ℕ) (z : V), z ∈ P.gsBall r st.cur →
      z ∈ ballL P r st.pred st.cur

/-- Node **CA-K** (`kAggQ_eq`): on live histories the known aggregate does not see which list of
the ball is read. -/
def P_kAggQ_eq : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (rt Rb : ℕ)
    (𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (j : ℕ) (w : Word d j), P.live w →
    tableAgg P ((substTab 𝔗K s₀ ℓs).append (ballReadQ P Rb)) (ratVec c.u)
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w =
      tableAgg P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)) (ratVec c.u)
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w

/-- Node **CA-I** (`tidxL_spec`): `tidxL` lists every term index once. -/
def P_tidxL_spec : Prop :=
  ∀ {V : Type} [DecidableEq V] {Lv : ℕ} (x : LPair V d Lv) (t : ℕ),
    (tidxL x t).Nodup ∧ ∀ i, i ∈ tidxL x t

/-- Node **CA-TC** (`tabConst_jointQ`): `I4.tabConst_joint` (IntegT4KDB.lean:152) for `ballReadQ`. -/
def P_tabConst_jointQ : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Rb : ℕ) {a CJ : ℝ}
    {k₀ : ℕ}, 0 < a → ∀ {𝔗U 𝔗K : PublicTable V d}, TabConst a CJ k₀ 𝔗U → TabConst a CJ k₀ 𝔗K →
    ∀ (s : ℕ) (ℓs : Letter d),
      TabConst a (CJ + (CJ + CBc d a Rb)) (k₀ + (k₀ + 1))
        (𝔗U.append ((substTab 𝔗K s ℓs).append (ballReadQ P Rb)))

/-- Node **CA-TB** (`tabBound_jointQ`): `I4.tabBound_joint` (IntegT4KDB.lean:229) for `ballReadQ`. -/
def P_tabBound_jointQ : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Rb : ℕ) (_v₀ : V)
    (_ℓ₀ : Letter d) {𝔗U 𝔗K : PublicTable V d} {k₀ K Ns mm B : ℕ}, 𝔗U.k ≤ k₀ → 𝔗K.k ≤ k₀ →
    TabBound 𝔗U K Ns mm B → TabBound 𝔗K K Ns mm B → ∀ (s : ℕ) (ℓs : Letter d),
      ∃ K' Ns' mm' B' : ℕ,
        TabBound (𝔗U.append ((substTab 𝔗K s ℓs).append (ballReadQ P Rb))) K' Ns' mm' B' ∧
        tabW d K' Ns' mm' B' ≤
          (tabW d K Ns mm B + 2) ^ ((4 * k₀ + 2) + 1 + qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb))

/-- Node **CA-KD** (`termsQ_bounds`): the bounds of `I4.a5_term_decomp` (IntegT4Nodes.lean:96) for
the listed Q-terms, with the joint constants of `a5_term_decomp_proof` (IntegT4KDF.lean:337). -/
def P_termsQ_bounds : Prop :=
  ∀ (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
  ∃ C₁ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t ρ : ℕ) (cmp : Bool),
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ ∧
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ ∧
    ∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t ∧
      TabConst a (CJ + (CJ + CBc d a (rt + 2))) (k₀ + (k₀ + 1)) τE.τ.tab ∧
      τE.τ.size ≤ (x.1.size + x.2.size + t + 2) ^ C₁ ∧
      ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        ∃ K' Ns' mm' B' : ℕ, TabBound τE.τ.tab K' Ns' mm' B' ∧
          tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁

/-- Node **CA-S** (`compQ_size`): the size arithmetic of `I4.jterm_approx` and
`I4.contactExistsC_holds` (IntegT4Nodes.lean:132, :175) for one component of `contactQE`. -/
def P_compQ_size : Prop :=
  ∀ (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (C₀ C₁ : ℕ), ∃ G : ℕ,
  ∀ (p : Prec) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ) (cmp : Bool) (K Ns mm B : ℕ), 0 < η →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ →
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ →
    (∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧
      τE.τ.size ≤ (x.1.size + x.2.size + t + 2) ^ C₁ ∧
      ∃ K' Ns' mm' B' : ℕ, TabBound τE.τ.tab K' Ns' mm' B' ∧
        tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ ∧
        ∀ η' : ℚ, 0 < η' → (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').size ≤
          (Fintype.card V + tabW d K' Ns' mm' B' + τE.τ.h + ⌈η'⁻¹⌉₊ + 2) ^ C₀) →
    (compQ tab hd p P tabs sEs x t η cmp).size ≤
      (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ G

/-- Node **CA-C1** (`layerCCP_kronObj`): learner.md Lemma 2(b), the CCP part. -/
def P_layerCCP_kronObj : Prop :=
  ∀ {V : Type} [DecidableEq V] (τ : JTerm V d), (∀ κ, IsContrQ (τ.A κ)) →
    ∀ (o : ObjRepT V d) (t : ℕ), o.LayerCCP t → (kronObj τ o).LayerCCP t

/-- Node **CA-C2** (`layerCCP_bsum`): learner.md Lemma 2(d), the CCP part. -/
def P_layerCCP_bsum : Prop :=
  ∀ {V : Type} [DecidableEq V] (a b : ObjRepT V d) (t : ℕ), a.LayerCCP t → b.LayerCCP t →
    (ObjRepT.bsum a b).LayerCCP t

/-- Node **CA-E1** (`foldE_sq_le`): learner.md Lemma 2(b), "`foldLast` replaces `e'` by
`Λ_{hU}(A⊗1)*(e⊗vK)`, of norm `≤ θc`". -/
def P_foldE_sq_le : Prop :=
  ∀ {V : Type} [DecidableEq V] (o : ObjRepT V d) (h j : ℕ), j < h → o.LayerCCP h →
    ∑ y, ((o.foldE j y : ℚ) : ℝ) ^ 2 ≤ (1 + 1 / ((h : ℝ) + 1)) ^ 2 * ∑ y, ((o.e y : ℚ) : ℝ) ^ 2

/-- Node **CA-E2** (`compQ_endpoint`): learner.md §5.1 after Lemma 2, "`c_t ≤ √#terms + θ_t Σ|σ_i|
≤ poly(size x, ρ)`", for one component of `contactQE`. -/
def P_compQ_endpoint : Prop :=
  ∀ (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (C₁ : ℕ), ∃ G : ℕ,
  ∀ (p : Prec) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ) (cmp : Bool) (K Ns mm B : ℕ), 0 < η →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ →
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ →
    (∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t ∧ ∀ η' : ℚ, 0 < η' →
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').LayerCCP τE.τ.h ∧
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').EndpointLE 1) →
    (compQ tab hd p P tabs sEs x t η cmp).EndpointLE
      (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ G
        : ℕ) : ℝ)

end Props

/-! ## Values: transfer of `a5C_eq_terms` -/

section Values

variable {V : Type} [Fintype V] [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A Q-scheduled term has the value of the I4 one** (from node `kAggQ_eq`, through
`I4.readFn_joint`, IntegT4KFac.lean:248). -/
theorem val_specTermQ_of (H : P_kAggQ_eq (d := d)) (P : DirectedProblem V d) (rt Rb : ℕ)
    (𝔗U 𝔗K : PublicTable V d) (hU h : ℕ) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d)
    (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ)
    (σ : ℚ) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (specTermQ P rt Rb 𝔗U 𝔗K hU h c s₀ ℓs useStep spec abits σ).val P M u v =
      (specTerm P rt Rb 𝔗U 𝔗K hU h c s₀ ℓs useStep spec abits σ).val P M u v := by
  rw [specTermQ, specTerm, val_mkJ, val_mkJ]
  unfold liveInt
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.live w
  · rw [if_pos hw, readFn_joint, readFn_joint, H P rt Rb 𝔗K c s₀ ℓs useStep spec h w hw]
  · simp only [if_neg hw, zero_mul]

variable {rt : ℕ} (tab : LocalTable d rt)

/-- **A Q-term has the value of the I4 term.** -/
theorem val_termOfQ_of (H : P_kAggQ_eq (d := d)) (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv)
    (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (i : TIdx x t) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (termOfQ tab P tabs sEs x t cmp ℓ₀ i).val P M u v = (termOf tab P tabs x t cmp ℓ₀ i).val P M u v := by
  rcases i with ⟨c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ <;>
    exact val_specTermQ_of H P _ _ _ _ _ _ _ _ _ _ _ _ _ M u v

/-- **The identity of KD for the listed Q-terms** (`I4.a5C_eq_terms`, IntegT4KD.lean:688). -/
theorem a5C_eq_termsQ_of (H : P_kAggQ_eq (d := d)) (Hl : P_tidxL_spec (d := d)) (hd : 2 ≤ d)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (u v : E) (M : TKey V d → E →L[ℝ] E) :
    a5C hd P (P.tableFactor tab) (evalPairL P tabs x) cmp (slice t (readFn P (tabs t) u v M)) =
      ((termsE tab hd P tabs sEs x t cmp).map fun τE => τE.τ.val P M u v).sum := by
  classical
  rw [a5C_eq_terms tab hd P tabs x t cmp (ell0 hd) u v M, termsE, List.map_map]
  obtain ⟨hnd, hall⟩ := Hl x t
  have huniv : (tidxL x t).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hall i)
  rw [← List.sum_toFinset _ hnd, huniv]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (val_termOfQ_of tab H P tabs sEs x t cmp (ell0 hd) i M u v).symm

end Values

/-! ## One term: contraction, accuracy (the construction of `I4.jterm_approx`) -/

section OneTerm

variable {V : Type} [DecidableEq V]

/-- **The value of the contraction** (`I4.contract_known`, IntegT4Contract.lean:403). -/
theorem contractQ_val (τ : JTerm V d) (hτ : τ.Contr) (o : ObjRepT V d) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (M : TKey V d → E →L[ℝ] E) :
    (contractQ τ o).valT τ.hU M u v = o.valT τ.h (τ.ops M) (tvec u τ.uK) (tvec v τ.vK) := by
  unfold contractQ
  split_ifs with hh
  · rw [hh, valT_kronObj, ObjRepT.valT_foldLast _ _ _ _ _ fun e _ he => opsU_eq τ M e.1 he]
    exact ObjRepT.valT_congr_lt _ _ _ _ _ _ fun κ hκ => (opsU_lt τ M κ hκ).symm
  · have hh' : τ.h = τ.hU := by have := hτ.2.2.2.2.1; have := hτ.2.2.2.2.2; omega
    rw [hh', valT_kronObj]
    exact ObjRepT.valT_congr_lt _ _ _ _ _ _ fun κ hκ => (opsU_lt τ M κ hκ).symm

variable [Fintype V]

/-- **The accuracy of one term** (`I4.jterm_approx`, IntegT4Nodes.lean:132, accuracy part), from
the CIT-N accuracy on its joint table. -/
theorem jtermQ_acc (p : Prec) (P : DirectedProblem V d) (τE : JTermE V d) (η : ℚ)
    (hτ : τE.τ.Contr)
    (hacc : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
      |(CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η).valT τE.τ.h M u v -
        liveInt P τE.τ.tab τE.τ.h u v M| ≤ η)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
    (M : TKey V d → E →L[ℝ] E) (hU : UnitData u v M) :
    |(jtermQ p P τE η).valT τE.τ.hU M u v - τE.τ.val P M u v| ≤ |(τE.τ.σ : ℝ)| * η := by
  rw [jtermQ, ObjRepT.valT_smulQ, contractQ_val τE.τ hτ, JTerm.val, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hacc _ _ _ _ (tensor_unitData τE.τ hτ hU)) (abs_nonneg _)

end OneTerm

/-! ## Block sums -/

section Sums

variable {V : Type} [DecidableEq V]

/-- **The value of a block sum** (`ObjRepT.valT_bsum`, IntegT4Sum.lean:128). -/
theorem objSumL_val (os : List (ObjRepT V d)) (t : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (objSumL os).valT t M u v = (os.map fun o => o.valT t M u v).sum := by
  induction os with
  | nil => simp [objSumL, ObjRepT.valT_zero]
  | cons o os ih => simp [objSumL, ObjRepT.valT_bsum, ih]

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

theorem abs_list_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, |f a| ≤ g a) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self) (ih fun b hb =>
      h b (List.mem_cons_of_mem _ hb)))

end Sums

/-! ## The contractive-chain property -/

section CCP

variable {V : Type} [DecidableEq V]

theorem layerCCP_smulQ (c : ℚ) (o : ObjRepT V d) (t : ℕ) :
    (o.smulQ c).LayerCCP t ↔ o.LayerCCP t := Iff.rfl

theorem layerCCP_foldLast (o : ObjRepT V d) (s t : ℕ) :
    (o.foldLast s).LayerCCP t ↔ o.LayerCCP t := Iff.rfl

theorem layerCCP_zero (t : ℕ) : (ObjRepT.zero : ObjRepT V d).LayerCCP t := by
  intro j _ E _ _ M _ z
  have h0 : ∀ g : Fin (ObjRepT.zero : ObjRepT V d).r → ℝ, ∑ p, g p = 0 :=
    fun g => Fin.sum_univ_zero g
  rw [h0, h0, mul_zero]

/-- **CCP at a higher level gives CCP at a lower one** (`θ_h ≤ θ_t` for `t ≤ h`). -/
theorem layerCCP_mono {o : ObjRepT V d} {h t : ℕ} (H : o.LayerCCP h) (ht : t ≤ h) :
    o.LayerCCP t := by
  intro j hj E _ _ M hM z
  refine (H j (by omega) E M hM z).trans ?_
  have h1 : (1 : ℝ) / ((h : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    have : (t : ℝ) ≤ h := by exact_mod_cast ht
    gcongr
  have h2 : (0 : ℝ) ≤ 1 + 1 / ((h : ℝ) + 1) := by positivity
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 (by linarith) 2) ?_
  exact Finset.sum_nonneg fun p _ => by positivity

theorem objSumL_ccp (Hb : P_layerCCP_bsum (d := d)) (t : ℕ) :
    ∀ os : List (ObjRepT V d), (∀ o ∈ os, o.LayerCCP t) → (objSumL os).LayerCCP t
  | [], _ => layerCCP_zero t
  | o :: os, h => Hb o (objSumL os) t (h o List.mem_cons_self)
      (objSumL_ccp Hb t os fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

/-- **CCP of one term objective**, from CCP of the CIT-N output at its horizon. -/
theorem jtermQ_ccp (Hk : P_layerCCP_kronObj (d := d)) [Fintype V] (p : Prec)
    (P : DirectedProblem V d) (τE : JTermE V d) (η : ℚ) (hτ : τE.τ.Contr)
    (hc : (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η).LayerCCP τE.τ.h) :
    (jtermQ p P τE η).LayerCCP τE.τ.hU := by
  rw [jtermQ, layerCCP_smulQ]
  have hk : (kronObj τE.τ (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η)).LayerCCP τE.τ.hU :=
    Hk τE.τ hτ.1 _ _ (layerCCP_mono hc hτ.2.2.2.2.1)
  unfold contractQ
  split_ifs
  · exact (layerCCP_foldLast _ _ _).2 hk
  · exact hk

end CCP

/-! ## One component: accuracy and CCP -/

section Comp

variable {V : Type} [Fintype V] [DecidableEq V] {rt : ℕ} (tab : LocalTable d rt)

theorem sigTot_nonneg (ts : List (JTermE V d)) : 0 ≤ sigTot ts := by
  unfold sigTot
  exact List.sum_nonneg fun q hq => by
    obtain ⟨τE, -, rfl⟩ := List.mem_map.1 hq
    exact abs_nonneg _

/-- **Accuracy of one component** (`I4.contactExistsC_holds`, accuracy part, IntegT4Nodes.lean:175),
from the KD identity and the per-term CIT-N accuracy. -/
theorem compQ_acc_of (H : P_kAggQ_eq (d := d)) (Hl : P_tidxL_spec (d := d)) (hd : 2 ≤ d)
    (p : Prec) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) (hη : 0 < η)
    (cmp : Bool)
    (hτ : ∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t)
    (hcit : ∀ τE ∈ termsE tab hd P tabs sEs x t cmp, ∀ η' : ℚ, 0 < η' →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
        (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |(CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').valT τE.τ.h M u v -
          liveInt P τE.τ.tab τE.τ.h u v M| ≤ η')
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
    (M : TKey V d → E →L[ℝ] E) (hU : UnitData u v M) :
    |(compQ tab hd p P tabs sEs x t η cmp).valT t M u v -
        a5C hd P (P.tableFactor tab) (evalPairL P tabs x) cmp
          (slice t (readFn P (tabs t) u v M))| ≤ η := by
  set ts := termsE tab hd P tabs sEs x t cmp with hts
  set S := sigTot ts with hS
  have hS0 : 0 ≤ S := sigTot_nonneg ts
  set η' : ℚ := η / (S + 1) with hη'
  have hη'0 : 0 < η' := div_pos hη (by linarith)
  rw [a5C_eq_termsQ_of tab H Hl hd P tabs sEs x t cmp u v M]
  have hc : compQ tab hd p P tabs sEs x t η cmp = objSumL (ts.map fun τE => jtermQ p P τE η') := rfl
  rw [hc, objSumL_val, List.map_map, ← hts]
  have hsub : (ts.map ((fun o => o.valT t M u v) ∘ fun τE => jtermQ p P τE η')).sum -
      (ts.map fun τE => τE.τ.val P M u v).sum =
      (ts.map fun τE => (jtermQ p P τE η').valT t M u v - τE.τ.val P M u v).sum := by
    rw [list_sum_map_sub]
    rfl
  rw [hsub]
  refine (abs_list_sum_le ts _ (fun τE => |(τE.τ.σ : ℝ)| * η') fun τE hτE => ?_).trans ?_
  · have h1 := (hτ τE hτE).2
    have h2 := jtermQ_acc p P τE η' (hτ τE hτE).1 (hcit τE hτE η' hη'0) E u v M hU
    rwa [h1] at h2
  · have hsum : (ts.map fun τE => |(τE.τ.σ : ℝ)| * (η' : ℝ)).sum = (S : ℝ) * η' := by
      rw [hS, sigTot, Rat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun τE _ => ?_
      simp [Rat.cast_abs]
    rw [hsum]
    have hSr : (0 : ℝ) ≤ S := by exact_mod_cast hS0
    have hηr : (0 : ℝ) < η := by exact_mod_cast hη
    have : ((η' : ℚ) : ℝ) = (η : ℝ) / ((S : ℝ) + 1) := by rw [hη']; push_cast; ring
    rw [this, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith

/-- **CCP of one component**, from CCP of the CIT-N outputs (learner.md Lemma 2(b)–(d)). -/
theorem compQ_ccp_of (Hk : P_layerCCP_kronObj (d := d)) (Hb : P_layerCCP_bsum (d := d))
    (hd : 2 ≤ d) (p : Prec) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) (hη : 0 < η)
    (cmp : Bool)
    (hτ : ∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t)
    (hcit : ∀ τE ∈ termsE tab hd P tabs sEs x t cmp, ∀ η' : ℚ, 0 < η' →
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').LayerCCP τE.τ.h) :
    (compQ tab hd p P tabs sEs x t η cmp).LayerCCP t := by
  have hS0 := sigTot_nonneg (termsE tab hd P tabs sEs x t cmp)
  have hη' : 0 < η / (sigTot (termsE tab hd P tabs sEs x t cmp) + 1) := div_pos hη (by linarith)
  refine objSumL_ccp Hb t _ fun o ho => ?_
  obtain ⟨τE, hτE, rfl⟩ := List.mem_map.1 ho
  have := jtermQ_ccp Hk p P τE _ (hτ τE hτE).1 (hcit τE hτE _ hη')
  rwa [(hτ τE hτE).2] at this

end Comp

/-! ## The conditional target -/

/-- **The target from its nodes** (sorry-free assembly; the statement is `ContactAsm.contactQ_spec`,
`ContactAsm.lean`). CIT-N enters through the root theorem `CITN.citN_spec` (citnFinal.lean:609). -/
theorem contactQ_spec_of_nodes (Hval : P_kAggQ_eq (d := d)) (Hl : P_tidxL_spec (d := d))
    (Hterms : P_termsQ_bounds (d := d)) (Hsize : P_compQ_size (d := d))
    (Hend : P_compQ_endpoint (d := d)) (Hk : P_layerCCP_kronObj (d := d))
    (Hb : P_layerCCP_bsum (d := d)) (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
        ContactIntSpecTEAt hd tab a CJ k₀ (contactQE hd tab ⟨kθ, kp, kc⟩) ∧
        ContactEndpointEAt a CJ k₀ (contactQE hd tab ⟨kθ, kp, kc⟩) := by
  obtain ⟨kθ₀, hcit⟩ := CITN.citN_spec hd
  refine ⟨kθ₀, fun kθ hkθ a CJ k₀ ha hCJ => ?_⟩
  obtain ⟨C₁, hT⟩ := Hterms hd tab a CJ k₀ ha hCJ
  have hCJ' : 0 ≤ CJ + (CJ + CBc d a (rt + 2)) := by
    have := CBc_nonneg d a (rt + 2); positivity
  obtain ⟨kp₀, hkp⟩ := hcit kθ hkθ a (CJ + (CJ + CBc d a (rt + 2))) (k₀ + (k₀ + 1)) ha hCJ'
  refine ⟨kp₀, fun kp kc hkp₀ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hkp kp kc hkp₀
  obtain ⟨G, hG⟩ := Hsize hd tab C₀ C₁
  obtain ⟨G', hG'⟩ := Hend hd tab C₁
  refine ⟨⟨G + 1, fun V _ _ P tabs sEs Lv x t η ρ hη htc h1 h2 hg => ?_⟩,
    ⟨G', fun V _ _ P tabs sEs Lv x t η ρ hη htc h1 h2 hg K Ns mm B hTB => ?_⟩⟩
  · have hTb := fun cmp => hT V P tabs sEs Lv x t ρ cmp htc h1 h2 hg
    have hci := fun cmp (τE : JTermE V d) (hτE : τE ∈ termsE tab hd P tabs sEs x t cmp)
        (η' : ℚ) (hη' : 0 < η') =>
      hC₀ V P τE.τ.tab τE.sE τE.τ.h η' hη' ((hTb cmp).2.2 τE hτE).2.2.1
    have hτ := fun cmp (τE : JTermE V d) (hτE : τE ∈ termsE tab hd P tabs sEs x t cmp) =>
      And.intro ((hTb cmp).2.2 τE hτE).1 ((hTb cmp).2.2 τE hτE).2.1
    have hacc : I4.ContactAccC hd tab V P tabs Lv x t η
        (contactQE hd tab ⟨kθ, kp, kc⟩ V P tabs sEs Lv x t η) := fun E _ _ _ u v M hU => by
      have e1 := compQ_acc_of tab Hval Hl hd ⟨kθ, kp, kc⟩ P tabs sEs x t η hη true (hτ true)
        (fun τE hτE η' hη' => (hci true τE hτE η' hη').1) E u v M hU
      have e2 := compQ_acc_of tab Hval Hl hd ⟨kθ, kp, kc⟩ P tabs sEs x t η hη false (hτ false)
        (fun τE hτE η' hη' => (hci false τE hτE η' hη').1) E u v M hU
      exact ⟨by simpa [a5C, contactQE] using e1, by simpa [a5C, contactQE] using e2⟩
    refine ⟨⟨I4.contactAcc_of_accC hacc, fun K Ns mm B hTB => ?_⟩, ?_, ?_⟩
    · have hs := fun cmp => hG ⟨kθ, kp, kc⟩ V P tabs sEs Lv x t η ρ cmp K Ns mm B hη
        (hTb cmp).1 (hTb cmp).2.1 fun τE hτE => by
          obtain ⟨hc1, -, -, hsz, htb⟩ := (hTb cmp).2.2 τE hτE
          obtain ⟨K', Ns', mm', B', hTB', hW⟩ := htb K Ns mm B hTB
          exact ⟨hc1, hsz, K', Ns', mm', B', hTB', hW, fun η' hη' =>
            (hci cmp τE hτE η' hη').2.1 K' Ns' mm' B' hTB'⟩
      exact add_le_pow_succ (by omega) (hs true) (hs false)
    · exact compQ_ccp_of tab Hk Hb hd _ P tabs sEs x t η hη true (hτ true)
        fun τE hτE η' hη' => (hci true τE hτE η' hη').2.2.1
    · exact compQ_ccp_of tab Hk Hb hd _ P tabs sEs x t η hη false (hτ false)
        fun τE hτE η' hη' => (hci false τE hτE η' hη').2.2.1
  · have hTb := fun cmp => hT V P tabs sEs Lv x t ρ cmp htc h1 h2 hg
    have he := fun cmp => hG' ⟨kθ, kp, kc⟩ V P tabs sEs Lv x t η ρ cmp K Ns mm B hη
      (hTb cmp).1 (hTb cmp).2.1 fun τE hτE => by
        obtain ⟨hc1, hU1, htc1, -, -⟩ := (hTb cmp).2.2 τE hτE
        exact ⟨hc1, hU1, fun η' hη' => ⟨(hC₀ V P τE.τ.tab τE.sE τE.τ.h η' hη' htc1).2.2.1,
          (hC₀ V P τE.τ.tab τE.sE τE.τ.h η' hη' htc1).2.2.2⟩⟩
    exact ⟨he true, he false⟩

end CritFPTAS.ContactAsm
