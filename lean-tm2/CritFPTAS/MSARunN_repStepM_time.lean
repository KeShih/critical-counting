import CritFPTAS.MSARunDefs

/-! RUN-M T9 uses V5, T6, T7 and the frozen CN-M1, CN-M2, TM-LAW hypotheses of MSARunNodes.lean:352. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (tabF tabF_val tabF_time_le' readF_le)
open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts TabParams)
open CritFPTAS.LOPerc.N (lmoT_P1)

variable {d : ℕ}

/-- Uniform bound for argument sizes and elementary level operations in MSARunDefs.lean:61. -/
private def stepBase (Z : ℕ) : ℕ :=
  10 * Z + 5 + 2 * (Z * (2 * Z + 6)) + (Z * (Z + (3 * Z + 6) ^ 2 + 1) + 1) +
    2 * (2 * Z * (Z + 1) + 1) + (Z + 3) ^ 2

private theorem stepBudget (D : ℕ) : ∃ C : ℕ, ∀ Z ce : ℕ,
    9 * (Z * (6 * ((ce + 1) * stepBase Z ^ D) + 1) + 1) + 2 * ((ce + 1) * stepBase Z ^ D) ≤
      (ce + 1) * (Z + 2) ^ C := by
  have h : lmoT_P1 (fun Z =>
      9 * (Z * (6 * stepBase Z ^ D + 1) + 1) + 2 * stepBase Z ^ D) := by
    unfold stepBase
    repeat' (first
      | with_reducible exact lmoT_P1.var
      | with_reducible apply lmoT_P1.add
      | with_reducible apply lmoT_P1.mul
      | with_reducible apply lmoT_P1.pow
      | with_reducible apply lmoT_P1.const)
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun Z ce => le_trans ?_ (Nat.mul_le_mul_left _ (hC Z))⟩
  nlinarith only [Nat.zero_le ce, Nat.zero_le (Z * ce)]

section Mixtures

variable {V : Type} [DecidableEq V] {Lv Z b : ℕ}

private theorem scaleMixM_time (q : ℚ) (m : MixRepT V d)
    (hq : sizeQ q ≤ 2 * Z + 5) (hm : m.size ≤ Z) :
    (scaleMixM q m).time ≤ stepBase Z := by
  have hl := m.len_le_size.trans hm
  simp only [scaleMixM, time_bind, time_pure, add_zero]
  refine (tabF_time_le' hl _ (c := Z + (3 * Z + 6) ^ 2) ?_).trans (by unfold stepBase; omega)
  intro i
  rw [time_bind]
  refine Nat.add_le_add (readF_le hl _ _) ?_
  change (sizeQ q + sizeQ (m.coef i) + 1) ^ 2 ≤ _
  have := m.sizeQ_coef_le_size i
  exact Nat.pow_le_pow_left (by omega) _

omit [DecidableEq V] in
private theorem appendMixM_time (m n : MixRepT V d) (hm : m.len ≤ Z) (hn : n.len ≤ Z) :
    (appendMixM m n).time ≤ stepBase Z := by
  have hl : m.len + n.len ≤ 2 * Z := by omega
  simp only [appendMixM, time_bind, time_pure, add_zero]
  refine (Nat.add_le_add (tabF_time_le' hl _ (c := Z) ?_)
    (tabF_time_le' hl _ (c := Z) ?_)).trans (by unfold stepBase; omega)
  all_goals
    intro i
    cases i using Fin.addCases
    · simp only [Fin.addCases_left]
      exact readF_le hm _ _
    · simp only [Fin.addCases_right]
      exact readF_le hn _ _

private theorem scalePairM_time (R : ℚ) (x : LPair V d Lv)
    (hn : Lv ≤ Z) (hx : x.1.size + x.2.size ≤ Z) (hr : sizeQ R ≤ Z) (hb : stepBase Z ≤ b) :
    (scalePairM R x).time ≤ 2 * (Z * (6 * b + 1) + 1) := by
  have hz : Z ≤ b := by unfold stepBase at hb; omega
  have h (u : LRep V d Lv) (hu : u.size ≤ Z) :
      (tabF fun t => do
        let m ← readF u t
        scaleMixM R m).time ≤ Z * (6 * b + 1) + 1 := by
    apply tabF_time_le' hn
    intro i
    rw [time_bind]
    have hs := scaleMixM_time R (u i) (Z := Z) (by omega) ((I4.mix_size_le_LRep u i).trans hu)
    exact (Nat.add_le_add (readF_le hn _ _) hs).trans (by omega)
  simp only [scalePairM, time_bind, time_pure, add_zero]
  rw [two_mul]
  exact Nat.add_le_add (h x.1 (by omega)) (h x.2 (by omega))

private theorem mixLM_bounds (γ : ℚ) (x y : LRep V d Lv)
    (hn : Lv ≤ Z) (hx : x.size ≤ Z) (hy : ∀ i, (y i).size ≤ Z)
    (hg : sizeQ γ ≤ Z) (hb : stepBase Z ≤ b) :
    (mixLM γ x y).time ≤ b + (Z * (6 * b + 1) + 1) ∧
    ∀ i, ((mixLM γ x y).val i).size ≤ 2 * (Z * (2 * Z + 6)) := by
  have hz : Z ≤ b := by unfold stepBase at hb; omega
  have hg' : sizeQ (1 - γ) ≤ 2 * Z + 5 := by
    have := sizeQ_sub_le 1 γ
    rw [sizeQ_one] at this
    omega
  have hx' (i) := (I4.mix_size_le_LRep x i).trans hx
  constructor
  · unfold mixLM
    rw [time_bind]
    refine Nat.add_le_add ?_ (tabF_time_le' hn _ ?_)
    · change (sizeQ 1 + sizeQ γ + 1) ^ 2 ≤ b
      rw [sizeQ_one]
      exact (Nat.pow_le_pow_left (show 2 + sizeQ γ + 1 ≤ Z + 3 by omega) 2).trans
        (by unfold stepBase at hb; omega)
    · intro i
      simp only [time_bind]
      have h1 := scaleMixM_time _ _ hg' (hx' i)
      have h2 := scaleMixM_time γ _ (by omega) (hy i)
      have h3 := appendMixM_time ((x i).scale (1 - γ)) ((y i).scale γ) (Z := Z)
        ((x i).len_le_size.trans (hx' i)) ((y i).len_le_size.trans (hy i))
      exact (Nat.add_le_add (readF_le hn _ i) (Nat.add_le_add (readF_le hn _ i)
        (Nat.add_le_add h1 (Nat.add_le_add h2 h3)))).trans (by omega)
  · intro i
    let a := (x i).scale (1 - γ)
    let a' := (y i).scale γ
    change (appendMixM a a').val.size ≤ _
    have he : (appendMixM a a').val = a.append a' := by
      simp only [appendMixM, val_bind, tabF_val, val_pure, MixRepT.append]
      congr 1 <;> funext j <;> cases j using Fin.addCases <;> simp [readF]
    rw [he, MixRepT.size_append, two_mul]
    exact Nat.add_le_add
      ((MixRepT.size_scale_le' _ _).trans (Nat.mul_le_mul (hx' i) (by omega)))
      ((MixRepT.size_scale_le' _ _).trans (Nat.mul_le_mul (hy i) (by omega)))

end Mixtures

/-- Charge the nine level loops and the two subtractions of MSARunDefs.lean:290. -/
private theorem step_time_of_calls {V : Type} [Fintype V] [DecidableEq V] {Lv Z b rt : ℕ}
    (p : Prec) (n ceK : ℕ) (kc : LocC d rt) (hd : 2 ≤ d) (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (R γ ηL ηC : ℚ)
    (x : LPair V d Lv) (o : Fin Lv → ObjRepT V d × ObjRepT V d)
    (hn : Lv ≤ Z) (hx : x.1.size + x.2.size ≤ Z) (hr : sizeQ R ≤ Z) (hg : sizeQ γ ≤ Z)
    (hb : stepBase Z ≤ b)
    (hv : ∀ i : Fin Lv,
      (contactQEM p n ceK kc hd P.S.card P tabs sEs lawT (scalePairL R x) i ηL).val = o i)
    (ht : ∀ i : Fin Lv,
      (contactQEM p n ceK kc hd P.S.card P tabs sEs lawT (scalePairL R x) i ηL).time ≤ b)
    (hl : ∀ i : Fin Lv, (LOPerc.lmoPercM ceK V (o i).1 i ηL).time ≤ b ∧
      (LOPerc.lmoPercM ceK V (o i).2 i ηL).time ≤ b ∧
      (LOPerc.lmoPerc V (o i).1 i ηL).size + (LOPerc.lmoPerc V (o i).2 i ηL).size ≤ Z)
    (hc : ∀ (i : Fin Lv) (m : MixRepT V d), m.size ≤ 2 * (Z * (2 * Z + 6)) →
      (compressQSM p n ceK P (tabs i) (sEs i) lawT i m ηC).time ≤ b) :
    (repStepM p n ceK kc hd P.S.card P tabs sEs lawT R γ ηL ηC x).time ≤
      9 * (Z * (6 * b + 1) + 1) + 2 * b := by
  let w := Z * (6 * b + 1) + 1
  let y : LPair V d Lv := (fun i => LOPerc.lmoPerc V (o i).1 i ηL,
    fun i => LOPerc.lmoPerc V (o i).2 i ηL)
  have hz : Z ≤ b := by unfold stepBase at hb; omega
  have hs := scalePairM_time R x hn hx hr hb
  have hyv : (linPairM p n ceK kc hd P.S.card P tabs sEs lawT (scalePairL R x) ηL).val = y := by
    simp only [linPairM, val_bind, val_pure, tabF_val, readF, val_charge, hv, LOPerc.lmoPercM_val, y]
  have hyt : (linPairM p n ceK kc hd P.S.card P tabs sEs lawT (scalePairL R x) ηL).time ≤
      3 * w := by
    simp only [linPairM, time_bind, time_pure, add_zero]
    refine (Nat.add_le_add (tabF_time_le' hn _ (c := 6 * b) ?_)
      (Nat.add_le_add (tabF_time_le' hn _ (c := 6 * b) ?_)
        (tabF_time_le' hn _ (c := 6 * b) ?_))).trans (by unfold w; omega)
    · intro i
      simp only [time_bind, time_pure, add_zero, hv]
      exact (Nat.add_le_add (ht i) (Nat.add_le_add (hl i).1 (hl i).2.1)).trans (by omega)
    all_goals
      intro i
      simp only [time_bind, time_pure, add_zero]
      exact (readF_le hn _ _).trans (by omega)
  have hy (i) : (y.1 i).size + (y.2 i).size ≤ Z := (hl i).2.2
  have h1 := mixLM_bounds γ x.1 y.1 hn (by omega)
    (fun i => (Nat.le_add_right _ _).trans (hy i)) hg hb
  have h2 := mixLM_bounds γ x.2 y.2 hn (by omega)
    (fun i => (Nat.le_add_left _ _).trans (hy i)) hg hb
  have hm : (mixPairM γ x y).time ≤ 2 * (b + w) := by
    simp only [mixPairM, time_bind, time_pure, add_zero]
    rw [two_mul]
    exact Nat.add_le_add h1.1 h2.1
  have hloop (u : LRep V d Lv) (hu : ∀ i, (u i).size ≤ 2 * (Z * (2 * Z + 6))) :
      (tabF fun i : Fin Lv => do
        let m ← readF u i
        compressQSM p n ceK P (tabs i) (sEs i) lawT i m ηC).time ≤ w := by
    refine tabF_time_le' hn _ (c := 6 * b) fun i => ?_
    rw [time_bind]
    exact (Nat.add_le_add (readF_le hn u i) (hc i (u i) (hu i))).trans (by omega)
  have hct : (compressPairM p n ceK P tabs sEs lawT (mixPairM γ x y).val ηC).time ≤
      2 * w := by
    simp only [compressPairM, time_bind, time_pure, add_zero]
    rw [two_mul]
    exact Nat.add_le_add (hloop _ h1.2) (hloop _ h2.2)
  have hscale : (scalePairM R x).val = scalePairL R x := rfl
  simp only [repStepM, time_bind, hscale, hyv]
  exact (Nat.add_le_add hs (Nat.add_le_add hyt (Nat.add_le_add hm hct))).trans (by unfold w; omega)

set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

set_option quotPrecheck false in
local notation "U_citNM_time" =>
  (∀ {d : ℕ}, ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → CITNM.LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (CITNM.citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C)

set_option quotPrecheck false in
local notation "U_tabLawM_val" =>
  (∀ {d : ℕ} (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (MSATab.tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V),
    (MSATab.tabLawM tp P n q i.val p c ℓ T).val = (MSATab.tabQ tp V P Dp n q t).tab.law i t p c ℓ T)

/-- One priced iteration with bounded input and pure outputs, MSARunNodes.lean:352. -/
theorem repStepM_time_proof
    (H5 : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
      (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
      (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
      (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
      {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) (cmp : Bool),
      (compQM p n ceK (locC tab) hd sCard P tabs sEs lawT x t η cmp).val =
        ContactAsm.compQ tab hd p P tabs sEs x t η cmp)
    (H6 : ∀ (Hcv : U_citNM_val) (Hct : U_citNM_time) {rt : ℕ}
      (tab : LocalTable d rt) (hd : 2 ≤ d) (kθ kp : ℕ), ∃ C : ℕ, ∀ (kc ceK cL N K Ns mm B : ℕ)
        (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
        (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (Lv : ℕ) (x : LPair V d Lv)
        (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
        (∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T ∧
          (lawT i.val q c ℓ T).time ≤ cL) →
        (∀ t' t'', (tabs t').k = (tabs t'').k) →
        (∀ t' i j q c ℓ, ((sEs t').L i j q c ℓ).length ≤ N) →
        (∀ t', TabBound (tabs t') K Ns mm B) →
        (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
        (contactQEM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK (locC tab) hd P.S.card P tabs sEs lawT x t
            η).time ≤
          (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + x.1.size +
            x.2.size + ρ + Lv + t + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C)
    (H7 : ∀ (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp kc : ℕ),
      ∃ C : ℕ, ∀ (ceK cL N K Ns mm B : ℕ) (V : Type) [Fintype V] [DecidableEq V]
        (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
        (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t : ℕ) (m : MixRepT V d) (η : ℚ),
        0 < η →
        (∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T ∧
          (lawT i.val q c ℓ T).time ≤ cL) →
        (∀ i j q c ℓ, (sE.L i j q c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
        (compressQSM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawT t m η).time ≤
          (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + m.size + t +
            sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C)
    (Hcv : U_citNM_val) (Hct : U_citNM_time) (Hlaw : U_tabLawM_val)
    (K : MSAConsts d) : ∃ C : ℕ, ∀ (ceK cL N Kt Ns mm B S : ℕ) (V : Type) [Fintype V]
      [DecidableEq V] (P : DirectedProblem V d) (q R γ ηL ηC : ℚ)
      (x : LPair V d (Fintype.card V)),
      0 < ηL → 0 < ηC →
      (∀ t (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab.k) p c ℓ T,
        (MSATab.tabLawM K.tp P (Fintype.card V) q i.val p c ℓ T).time ≤ cL) →
      (∀ t (i : Fin (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab.k) j p c ℓ,
        ((MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum.L i j p c ℓ).length ≤ N) →
      (∀ t, TabBound (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab Kt Ns mm B) →
      Fintype.card V ≤ S → x.1.size + x.2.size ≤ S →
      (∀ t : Fin (Fintype.card V), (x.1 t).gauge ≤ 1 ∧ (x.2 t).gauge ≤ 1) →
      |R| ≤ S → sizeQ R + sizeQ γ + sizeQ ηL + sizeQ ηC + ⌈ηL⁻¹⌉₊ + ⌈ηC⁻¹⌉₊ ≤ S →
      (∀ t : Fin (Fintype.card V),
        (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).1.size +
          (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).2.size ≤ S ∧
        (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).1.EndpointLE (S : ℝ) ∧
        (ContactAsm.contactQE K.hd K.tab K.p V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (Fintype.card V) (scalePairL R x) t ηL).2.EndpointLE (S : ℝ) ∧
        ((MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (scalePairL R x) ηL).1 t).size +
          ((MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
            (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
            (scalePairL R x) ηL).2 t).size ≤ S) →
      (repStepM K.p (Fintype.card V) ceK (locC K.tab) K.hd P.S.card P
          (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab)
          (fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum)
          (fun i p c ℓ T => MSATab.tabLawM K.tp P (Fintype.card V) q i p c ℓ T) R γ ηL ηC x).time ≤
        (ceK + 1) * (tabW d Kt Ns mm B + (N + 2) ^ (2 * Kt + 2) + S + cL + 2) ^ C := by
  obtain ⟨A, hA⟩ := H6 Hcv Hct K.tab K.hd K.p.kθ K.p.kp
  obtain ⟨B', hB⟩ := LOPerc.lmoPercM_time_le_kla (d := d)
  obtain ⟨E, hE⟩ := H7 Hcv Hct K.p.kθ K.p.kp K.p.kc
  let D := A + B' + E + 1
  obtain ⟨C, hC⟩ := stepBudget D
  refine ⟨C, ?_⟩
  intro ceK cL N Kt Ns mm B S V _ _ P q R γ ηL ηC x hL hηC hprice hlen htab hn hx hg hR hbits hout
  let Z := tabW d Kt Ns mm B + (N + 2) ^ (2 * Kt + 2) + S + cL
  let b := (ceK + 1) * stepBase Z ^ D
  have hZ : S ≤ Z := by unfold Z; omega
  have hbase : 10 * Z + 5 + 2 * (Z * (2 * Z + 6)) ≤ stepBase Z := by unfold stepBase; omega
  have hb : stepBase Z ≤ b :=
    (I4.le_pow_of_le (by omega) le_rfl (show 1 ≤ D by unfold D; omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos ceK))
  have hpow {a e : ℕ} (ha : a ≤ stepBase Z) (he : e ≤ D) : (ceK + 1) * a ^ e ≤ b :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ha e).trans (Nat.pow_le_pow_right (by omega) he))
  let tabs := fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).tab
  let sEs : (t : ℕ) → SuppEnum (tabs t) :=
    fun t => (MSATab.tabQ K.tp V P (fun _ => 0) (Fintype.card V) q t).enum
  let lawT := MSATab.tabLawM K.tp P (Fintype.card V) q
  have hT : ∀ t (i : Fin (tabs t).k) j p c ℓ T,
      (lawT i.val p c ℓ T).val = (tabs t).law i j p c ℓ T :=
    fun _ i j p c ℓ T => Hlaw K.tp V P (fun _ => 0) (Fintype.card V) q j i p c ℓ T
  have hcost : ∀ t (i : Fin (tabs t).k) j p c ℓ T,
      (lawT i.val p c ℓ T).val = (tabs t).law i j p c ℓ T ∧ (lawT i.val p c ℓ T).time ≤ cL :=
    fun t i j p c ℓ T => ⟨hT t i j p c ℓ T, hprice t i p c ℓ T⟩
  have hk : ∀ t t', (tabs t).k = (tabs t').k := fun _ _ => rfl
  let o := fun t : Fin (Fintype.card V) =>
    ContactAsm.contactQE K.hd K.tab K.p V P tabs sEs (Fintype.card V) (scalePairL R x) t ηL
  refine le_trans (step_time_of_calls K.p (Fintype.card V) ceK (locC K.tab) K.hd P tabs sEs lawT
    R γ ηL ηC x o (hn.trans hZ) (hx.trans hZ) (by omega) (by omega) hb ?_ ?_ ?_ ?_) (hC Z ceK)
  · intro i
    have hv := H5 Hcv K.p (Fintype.card V) ceK K.tab K.hd P.S.card P tabs sEs lawT
      hT hk rfl rfl (scalePairL R x) i ηL
    simp only [contactQEM, val_bind, val_pure, hv, o, ContactAsm.contactQE]
  · intro i
    have hρ : ∀ j, ((scalePairL R x).1 j).gauge ≤ S ∧ ((scalePairL R x).2 j).gauge ≤ S := by
      intro j
      simp only [scalePairL, LRep.scale, MixRepT.gauge_scale]
      exact ⟨(mul_le_of_le_one_right (abs_nonneg R) (hg j).1).trans hR,
        (mul_le_of_le_one_right (abs_nonneg R) (hg j).2).trans hR⟩
    have hsz : (scalePairL R x).1.size + (scalePairL R x).2.size ≤ Z * (2 * Z + 6) := by
      refine (Nat.add_le_add (LRep.size_scale_le R x.1) (LRep.size_scale_le R x.2)).trans ?_
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul (hx.trans hZ) (by omega)
    refine (hA K.p.kc ceK cL N Kt Ns mm B V P tabs sEs lawT (Fintype.card V) (scalePairL R x)
      i ηL S hL hcost hk hlen htab hρ).trans (hpow ?_ (by unfold D; omega))
    have := i.isLt
    unfold Z at *
    omega
  · intro i
    obtain ⟨hs, he₁, he₂, hy⟩ := hout i
    change (o i).1.size + (o i).2.size ≤ S at hs
    have hor (u : ObjRepT V d) (hu : u.size ≤ S) (he : u.EndpointLE (S : ℝ)) :
        (LOPerc.lmoPercM ceK V u i ηL).time ≤ b := by
      have hco : LOPerc.cO u ≤ S + 3 := by
        exact_mod_cast LOPerc.cO_le_of_endpointLE u (Nat.cast_nonneg S) he
      have := i.isLt
      exact (hB V u i ηL ceK hL).trans (hpow (by omega) (by unfold D; omega))
    exact ⟨hor _ ((Nat.le_add_right _ _).trans hs) he₁,
      hor _ ((Nat.le_add_left _ _).trans hs) he₂, hy.trans hZ⟩
  · intro i m hm
    refine (hE ceK cL N Kt Ns mm B V P (tabs i) (sEs i) lawT i m ηC hηC (hcost i)
      (hlen i) (htab i)).trans (hpow ?_ (by unfold D; omega))
    have := i.isLt
    unfold Z at *
    omega

end CritFPTAS.MSARun
