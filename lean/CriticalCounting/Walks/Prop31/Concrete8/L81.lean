import CriticalCounting.Walks.Prop31.Concrete8.Sharing

/-!
# Concrete8/L81: Lemma 8.1 on the concrete objects, in L9's form `Join.Lemma81Hyp`

Lane L15. Paper (§8, Lemma 8.1 (Ordered deletions), tex 637–643):

> `Σ_j ‖U_j u‖²/(h_j + δ) ⪯ ‖u‖²` (eq:sharing). We may retain any subset of indices with their
> original earlier emissions. … (eq:back) bounds each individual summand by `C‖u‖²` without the
> partition assumption.

L9 (`Join/Emit.lean`) consumes Lemma 8.1 as `Join.Lemma81Hyp G d Uf GoodI GoodW Dc y δ ε CI M`.

## Objects
* `rootAng P Dw st D a = Y^D_∅(a)` — the directed root angle of the query start `st` with prior `D`
  and vacancies `U(a)`, as a function of the assignment (L6's `angAt` at the empty prefix).
* **`UfC … σ u D z = ‖(Ỹ^{D ∪ {z}}_∅ − Ỹ^D_∅) u‖²_{ℋ_s}`** (L6's lifts of sign `σ`, norm `nrm2`).
* `GoodIC X = b_{S_*}(N_all(X)) ≤ S`; `GoodWC X = PartitionOK (b, K₀, ε₀) X ∧ GoodIC X` (L3's forms).

## Statements
* `zc_root_eq`: L8's root difference `nsq (Zc … [])` is `UfC` (bridge Glue `liftSysL6_L`, `nrm2_eq`).
* `individual_C`: the individual bound (B3 S8.12) on the concrete objects.
* **`lemma81_concrete`**: `Join.Lemma81Hyp G d (UfC …) (GoodIC …) (GoodWC …) D_c y δ ε_w CI M` with
  `CI = C'_ch(2+2β)²‖u‖²`, `ε_w = (n+1)e^{-c₀L⁴}`, `M = P8C … K₀ · ‖u‖²`, under `Trial`, the mask data,
  admissibility of `D_c` (`b(D_c) ≤ V + 93S`, contains the predecessors), the path threshold `≤ S`,
  `b(N[y]) ≤ S`, and `Small81` (all smallness conditions, proved from `L` in `Const.lean`).

## Deviations
`GoodW`/`GoodI` do not need simplicity of the word (the stage argument never uses it); `Lemma81Hyp`
supplies it anyway.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Transport Sec8
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### The concrete `Uf` -/

section Uf

variable (P : PortNumbering G d) {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st : HState V d)

/-- The root angle `Y^D_∅` of the query start, as a function of the assignment. -/
def rootAng (D : Finset V) : Lift.Asg Ω → ℂ := fun a => (angL P st [] (D ∪ Lift.Asg.U Dw a) : ℂ)

/-- **The concrete `Uf`** of L9's `Lemma81Hyp`: `‖(Ỹ^{D ∪ {z}}_∅ − Ỹ^D_∅) u‖²` in `ℋ_s`. -/
def UfC (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (sl : ℕ) (σ : Sgn) (u : Lift.Asg Ω → ℂ) (D : Finset V)
    (zz : V) : ℝ :=
  nrm2 ρ sl (fun a => lift ρ α sl σ (rootAng P Dw st (insert zz D)) u a -
    lift ρ α sl σ (rootAng P Dw st D) u a)

lemma UfC_nonneg (ρ : ∀ j, Ω j → ℝ) (hρ : ∀ j ω, 0 < ρ j ω) (α : ℝ) (sl : ℕ) (σ : Sgn)
    (u : Lift.Asg Ω → ℂ) (D : Finset V) (zz : V) : 0 ≤ UfC P Dw st ρ α sl σ u D zz := by
  unfold UfC; rw [nrm2_eq hρ]
  exact nsq_nonneg (fun a => (piW_pos hρ sl a).le) _

lemma cx_Yfam_root (D : Finset V) (keep : List (Fin d) → Bool) (hk : keep [] = true) (sl : ℕ) :
    cx (Yfam P Dw st D keep sl []) = res sl (rootAng P Dw st D) := by
  funext a
  simp [cx, Yfam, hk, rootAng, res]

/-- **Bridge**: L8's root difference is the concrete `Uf`. -/
theorem nsq_root_eq (ρ : ∀ j, Ω j → ℝ) (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α) (sl : ℕ)
    (σ : Sgn) (u : Lift.Asg Ω → ℂ) (D₁ : Finset V) (zz : V) (keep : List (Fin d) → Bool)
    (hk : keep [] = true) :
    nsq (piW ρ sl) (((liftSysL6 hρ sl hα).Lr (sgnB σ) (Yfam P Dw st (insert zz D₁) keep sl []) -
        (liftSysL6 hρ sl hα).Lr (sgnB σ) (Yfam P Dw st D₁ keep sl [])) (res sl u)) =
      UfC P Dw st ρ α sl σ u D₁ zz := by
  unfold UfC LiftSys.Lr
  rw [cx_Yfam_root P Dw st _ keep hk, cx_Yfam_root P Dw st _ keep hk, LinearMap.sub_apply,
    liftSysL6_L, liftSysL6_L, nrm2_eq hρ]
  rfl

end Uf

/-! ### The individual bound and Lemma 8.1 in L9's form -/

section Main

variable (P : PortNumbering G d) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- The stop of the individual comparison (B3 S8.12). -/
def stopI (st : HState V d) (Sst : Finset V) (S : ℝ) (n : ℕ) (X : List V) (E X' : ℕ → Finset V)
    (z : ℕ → V) (Dc : Finset V) (j : Fin X.length) : List (Fin d) → Bool :=
  hstop (baseCmp P st Sst (2 * S) n (Djp X E X' z Dc j))

/-- **The individual bound** (B3 S8.12) on the concrete objects (no partition needed). -/
theorem individual_C (hd : 2 ≤ d) (hinj : PortInj P) {α Sp Vb β : ℝ} (hα : 0 < α) (sl : ℕ)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β) (hSp : 0 ≤ Sp)
    {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀)
    {X : List V} {E X' : ℕ → Finset V} {z : ℕ → V} {Dc : Finset V} (hE : Join.EmitOK G X E X' z)
    (hu₀ : u₀ ∈ Dc) (hq : ∀ j, qw j ∈ Dc) (hDc : AccLe G d Sst (indS Dc) (Vb + 93 * Sp))
    (hX : AccLe G d Sst (Geom.nbW G X) Sp)
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hloc : AccLe G d Sst (Geom.nbW G [st.x]) Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    {γ : ℝ} (hβ : 0 ≤ β) (hγJ0 : 0 ≤ γJ) (hγ0 : 0 ≤ γ)
    (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (hγr : γ ≤ Holo.rCh d / 4)
    (hsm : T71Small (Fintype.card V) (max (CCh d) (Holo.Cch d hd)) (cCh d) γ)
    (σ : Sgn) (u : Lift.Asg (Supp ρ) → ℂ) (j : Fin X.length) :
    UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u (Dj X E X' Dc j) (z j) ≤
      CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2 * nrm2 (rhoS ρ) sl u *
        (Join.resG G d (univ \ Dj X E X' Dc j) st.x (z j) +
          ((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4))) := by
  have : NeZero d := ⟨by omega⟩
  set n := Fintype.card V with hn
  set Dw := (sysOf P Sst ℓ σw qw ρ).Dw
  have hst : P.Good st := hdir.1
  have hu : P.nbr st.x st.inc = some u₀ := hdir.2.1
  have hstS : st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hw := piW_pos (rhoS_pos ρ) sl
  have hw0 : ∀ a, 0 ≤ piW (rhoS ρ) sl a := fun a => (hw a).le
  set PI : CmpData d (Lift.AsgS (Supp ρ) sl) := cmpOf P Dw st (Dj X E X' Dc j)
    (Djp X E X' z Dc j) (keepC P st Sst Sp) (stopI P st Sst Sp n X E X' z Dc j) sl with hPI
  have hcDj : Dc ⊆ Dj X E X' Dc j := fun v hv => by
    unfold Dj Join.prior; exact mem_union_left _ (mem_union_left _ hv)
  have h1 : TrialSub (liftSysL6 (rhoS_pos ρ) sl hα) PI.Y1 β :=
    trialSub_C P hα sl hSp hT hdir (hcDj hu₀) (fun i => hcDj (hq i))
      (cost_of_sub X Dc hDc hX (Dj_sub X E X' z Dc hE j))
  have h2 : TrialSub (liftSysL6 (rhoS_pos ρ) sl hα) PI.Y2 β :=
    trialSub_C P hα sl hSp hT hdir (hcDj.trans (Dj_sub_Djp X E X' z Dc j) hu₀)
      (fun i => (hcDj.trans (Dj_sub_Djp X E X' z Dc j)) (hq i))
      (cost_of_sub X Dc hDc hX (Djp_sub X E X' z Dc hE j))
  have hJ : TrialSub (liftSysL6 (rhoS_pos ρ) sl hα) PI.J γJ :=
    trialSub_mask P hinj Sst hα sl hdir ∅ (keepC P st Sst Sp) sbar hs0 hcov hsmall hB hγJ
  have H : CmpHyp PI := by
    refine cmpHyp_C P Dw st Sst Sp hd hst _ _ _ sl fun p hp => ?_
    obtain ⟨h1', h2', h3'⟩ := hstop_plain_false P st Sst Sp n (by linarith) hp
    exact ⟨h1', fun hV => h2' (VIn_mono P st (union_subset (Dj_sub_Djp X E X' z Dc j)
      subset_rfl) hV), h3'⟩
  obtain ⟨hβγ, hJγ⟩ := const_le_chord hd hβ hγJ0 hγ0 hγ
  have hAO : ∀ p, PI.stop p = false →
      PertHyp (piW (rhoS ρ) sl) (Holo.Cch d hd) γ (chordR hw0 (liftSysL6 (rhoS_pos ρ) sl hα)
        (sgnB σ) PI p) := fun p _ =>
    Holo.pertHyp_chordR_holo hd hw (isSimLift_bool (rhoS_pos ρ) sl hα (sgnB σ)) PI H p hγ0 hγr
      (fun x => chordIn_opLe hw0 hβ hγJ0 h1 h2 hJ hβγ hJγ (sgnB σ) p x)
  have hind := lemma81_individual hd hw0 (liftSysL6 (rhoS_pos ρ) sl hα) (sgnB σ) H hβ h1 h2 hJ hAO
    hγ0 hγ n hsm (res sl u)
  have hkeep : keepC P st Sst Sp [] = true := by simp [keepC]
  rw [show PI.Y2 = Yfam P Dw st (insert (z j) (Dj X E X' Dc j)) (keepC P st Sst Sp) sl from rfl,
    show PI.Y1 = Yfam P Dw st (Dj X E X' Dc j) (keepC P st Sst Sp) sl from rfl,
    nsq_root_eq P Dw st (rhoS ρ) (rhoS_pos ρ) hα sl σ u _ _ _ hkeep, ← nrm2_eq (rhoS_pos ρ)] at hind
  refine hind.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · -- the nonzero-stop probability
    have hg := rho_generic P Dw st (keepC P st Sst Sp) sl Sst hst le_rfl (n := n) (c := 2 * Sp)
      (Dj_sub_Djp X E X' z Dc j) (Dj_sub_Djp X E X' z Dc j) (T := {z j}) (fun v hv => by
        rcases mem_insert.mp hv with rfl | h
        · exact mem_union_right _ (mem_singleton_self _)
        · exact mem_union_left _ h) (stopI P st Sst Sp n X E X' z Dc j) (y := [])
      (fun k hk => by simp at hk)
    simp only [List.length_nil, Nat.sub_zero] at hg
    refine hg.trans ((cp_or_le _).trans (add_le_add (sjh_C P st n X E X' z Dc hinj j) ?_))
    have h2 := cp_cut_le P hd hinj hst hu hstS (y := []) (runL_nil P st) (c₁ := Sp)
      (by simpa using hloc) (by linarith) hL hc₀ (n := n) (c := 2 * Sp)
    simpa using h2
  · have : 0 ≤ CprCh d (Holo.Cch d hd) := by
      unfold CprCh
      have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) (Holo.Cch d hd))
      positivity
    have := nrm2_nonneg (rhoS_pos ρ) sl u
    positivity

/-- Good words for the individual bound: `b_{S_*}(N_all(X)) ≤ S`. -/
def GoodIC (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (Sst : Finset V) (Sp : ℝ)
    (X : List V) : Prop :=
  AccLe G d Sst (Geom.nbW G X) Sp

/-- Good words for (eq:sharing): L3's Lemma 5.2 partition (window `b`, at most `K₀` pieces, mass
`ε₀`) and `b(N_all) ≤ S`. -/
def GoodWC (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (Sst : Finset V) (Sp : ℝ) (b : ℕ)
    (K₀ ε0 : ℝ) (X : List V) : Prop :=
  Geom.PartitionOK G d b K₀ ε0 X ∧ GoodIC G d Sst Sp X

lemma P8C_mono (hd : 2 ≤ d) {β a δ σ1 : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hσ0 : 0 < σ1)
    (hσ1 : σ1 < 1 / 2) (b : ℕ) {K K' : ℝ} (hK : K ≤ K') :
    P8C d hd β a δ σ1 b K ≤ P8C d hd β a δ σ1 b K' := by
  unfold P8C
  have h1 := c2S_pos hd hσ0 hσ1
  have h2 : 0 ≤ max (C2S d) (Holo.CSec d hd) := (by have := one_le_C2S hd; linarith :
    (0 : ℝ) ≤ C2S d).trans (le_max_left _ _)
  have h3 : 0 < δ ^ (2 * σ1 - 1) := Real.rpow_pos_of_pos hδ _
  have h4 : 0 ≤ 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) (Holo.CSec d hd) / c2S d σ1) * a⁻¹ *
      δ ^ (2 * σ1 - 1) * (3 * CE d (Holo.CFst d hd) ^ 2 * (2 * b + 1)) := by positivity
  nlinarith

/-- `‖Z(root)‖²` of the comparison of target `j` is the concrete `Uf`. -/
lemma nsq_Zc_root {α Sp a : ℝ} (hα : 0 < α) (sl : ℕ) {st : HState V d} {n : ℕ}
    {X : List V} {E X' : ℕ → Finset V} {z : ℕ → V} {Dc : Finset V} (σ : Sgn)
    (u : Lift.Asg (Supp ρ) → ℂ) (j : Fin X.length) :
    nsq (piW (rhoS ρ) sl) (Zc (liftSysL6 (rhoS_pos ρ) sl hα) (sgnB σ)
        (PC P st Sst Sp a n X E X' z Dc (sysOf P Sst ℓ σw qw ρ).Dw sl j) (res sl u) []) =
      UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u (Dj X E X' Dc j) (z j) := by
  have hkeep : keepC P st Sst Sp [] = true := by simp [keepC]
  rw [← nsq_root_eq P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) (rhoS_pos ρ) hα sl σ u _ _ _ hkeep]
  unfold Zc
  simp only [List.length_nil, pow_zero, one_smul]
  rfl

/-- **Lemma 8.1 on the concrete objects, in L9's form** (`Join.Lemma81Hyp`). -/
theorem lemma81_concrete (hd : 2 ≤ d) (hinj : PortInj P) {α Sp Vb β : ℝ} (hα : 0 < α) (sl : ℕ)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β) (hSp : 0 ≤ Sp)
    {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀) {Dc : Finset V}
    (hu₀ : u₀ ∈ Dc) (hq : ∀ j, qw j ∈ Dc) (hDc : AccLe G d Sst (indS Dc) (Vb + 93 * Sp))
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hloc : AccLe G d Sst (Geom.nbW G [st.x]) Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    {b : ℕ} {K₀ ε0 a δ γ γ1 γ2 σ1 : ℝ}
    (hsm : Small81 d hd (Fintype.card V) (Fintype.card V) β γJ a ε0
      (((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4))) δ γ γ1 γ2 σ1)
    (σ : Sgn) (u : Lift.Asg (Supp ρ) → ℂ) :
    Join.Lemma81Hyp G d (UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u)
      (GoodIC G d Sst Sp) (GoodWC G d Sst Sp b K₀ ε0) Dc st.x δ
      (((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)))
      (CprCh d (Holo.Cch d hd) * (2 + 2 * β) ^ 2 * nrm2 (rhoS ρ) sl u)
      (P8C d hd β a δ σ1 b K₀ * nrm2 (rhoS ρ) sl u) where
  individual X _ _ hg E X' z hEm j hj := by
    have h := individual_C P hd hinj hα sl hT hSp hdir hEm hu₀ hq hDc hg sbar hs0 hcov hsmall hB hγJ
      hthr hloc hL hc₀ hsm.β0 hsm.γJ0 hsm.γ0 hsm.γge hsm.γr hsm.small σ u ⟨j, hj⟩
    exact h
  sharing X hnd _ hg E X' z hEm J hJ := by
    obtain ⟨pd, hpd, hK⟩ := exists_partData hg.1
    set J' : Finset (Fin X.length) := univ.filter fun i => (i : ℕ) ∈ J with hJ'
    have hJeq : J = J'.map ⟨Fin.val, Fin.val_injective⟩ := by
      ext j
      simp only [mem_map, hJ', mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨⟨j, mem_range.mp (hJ h)⟩, h, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    have hJc : J'.card ≤ Fintype.card V :=
      (card_le_univ J').trans (by simpa using hnd.length_le_card)
    have hsh := sharing_C P hd hinj hα sl hT hSp hdir hEm hu₀ hq hDc hg.2 hpd sbar hs0 hcov hsmall
      hB hγJ hthr hloc hL hc₀ hsm (sgnB σ) (res sl u) J' hJc
    rw [hJeq, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have e : ∀ i : Fin X.length,
        UfC P (sysOf P Sst ℓ σw qw ρ).Dw st (rhoS ρ) α sl σ u (Join.prior Dc E X' i) (z i) /
          (Join.resG G d (univ \ Join.prior Dc E X' i) st.x (z i) + δ) =
        nsq (piW (rhoS ρ) sl) (Zc (liftSysL6 (rhoS_pos ρ) sl hα) (sgnB σ)
          (PC P st Sst Sp a (Fintype.card V) X E X' z Dc (sysOf P Sst ℓ σw qw ρ).Dw sl i)
          (res sl u) []) / (Join.resG G d (univ \ Dj X E X' Dc i) st.x (z i) + δ) := by
      intro i
      rw [nsq_Zc_root P hα sl σ u i]
      rfl
    rw [sum_congr rfl fun i _ => e i]
    refine hsh.trans ?_
    rw [← nrm2_eq (rhoS_pos ρ)]
    exact mul_le_mul_of_nonneg_right (P8C_mono hd hsm.a0 hsm.δ0 hsm.σ0 hsm.σ1h b hK)
      (nrm2_nonneg (rhoS_pos ρ) sl u)

end Main

end CriticalCounting.Walks.Prop31.Concrete8
