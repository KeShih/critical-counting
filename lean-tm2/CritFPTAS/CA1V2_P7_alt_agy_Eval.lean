import CritFPTAS.CA1V2_P7_alt_agy_Disint

/-!
# CA-1 v2, P7 (altAgy). Single-slot cube calculus (K7/K8/K3/K4/K9)
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section SlotCalculus

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- `promAt` depends only on leaf statuses. -/
theorem promAt_congr {n : ℕ} (t : PTree n) (s₁ s₂ : SC.Proj.Pos n → Bool)
    (h : ∀ γ ∈ SC.Proj.leaves t, s₁ γ = s₂ γ) :
    SC.Proj.promAt t s₁ = SC.Proj.promAt t s₂ := by
  induction t generalizing s₁ s₂ with
  | leaf => rfl
  | node c ih =>
    simp only [SC.Proj.promAt]
    have h1 : ∀ k : Fin (n + 1), SC.Proj.isLeaf (c k) = true → s₁ [k] = s₂ [k] := by
      intro k hk
      have hck : c k = leaf := by cases h' : c k <;> simp [h', SC.Proj.isLeaf] at hk ⊢
      exact h [k] (CompT11.N.mem_leaves_node_t11.mpr
        ⟨k, [], rfl, by rw [hck]; exact CompT11.N.mem_leaves_leaf_t11.mpr rfl⟩)
    have hex : (∃ k, SC.Proj.isLeaf (c k) = true ∧ s₁ [k] = true) ↔
        (∃ k, SC.Proj.isLeaf (c k) = true ∧ s₂ [k] = true) :=
      exists_congr fun k => and_congr_right fun hk => by rw [h1 k hk]
    by_cases he : ∃ k, SC.Proj.isLeaf (c k) = true ∧ s₁ [k] = true
    · rw [if_pos he, if_pos (hex.mp he)]
    · rw [if_neg he, if_neg (mt hex.mpr he)]
      congr 1; funext k
      exact ih k (fun γ => s₁ (k :: γ)) (fun γ => s₂ (k :: γ))
        fun γ hγ => h (k :: γ) (CompT11.N.mem_leaves_node_t11.mpr ⟨k, γ, rfl, hγ⟩)

/-- Nodes of `promAt t s` are a subset of nodes of `t`. -/
theorem nodes_promAt_sub {n : ℕ} (t : PTree n) (s : SC.Proj.Pos n → Bool) :
    SC.Proj.nodes (SC.Proj.promAt t s) ⊆ SC.Proj.nodes t := by
  induction t generalizing s with
  | leaf => simp [SC.Proj.promAt, SC.Proj.nodes]
  | node c ih =>
    intro q hq
    simp only [SC.Proj.promAt] at hq
    split_ifs at hq
    · simp [SC.Proj.nodes] at hq
    · cases q with
      | nil => simp [SC.Proj.nodes]
      | cons k q =>
        rw [CompT11.mem_nodes_cons_t11] at hq ⊢
        exact ih k (fun δ => s (k :: δ)) hq

/-- For a fixed slot `D`, deformation `e` (at `v = 1`), spin `σ`, gap `g`, and node `z`,
define the status-averaged heat `R0`, node vector field `V_z`, and summed slot field `slotField`. -/
def slotR0 (D : D8.SlotD x.V d) (e : D8.Deform d) (σ : Finset x.V) (g : Option ℕ)
    (z : SC.Proj.Pos (d - 1)) (u : D8.Dart x → ℝ) : ℂ :=
  let K := D6.Grid L p x
  let pins := D8.terminals x K D e
  SCCube.statusAvg (fun q : D8.Dart x => K.hProm (u q))
    (fun pm => D8.heat x K D e pins σ g z pm)

def nodeField (D : D8.SlotD x.V d) (e : D8.Deform d) (σ : Finset x.V) (g : Option ℕ)
    (z : SC.Proj.Pos (d - 1)) (q : D8.Dart x) (u : D8.Dart x → ℝ) : ℂ :=
  let K := D6.Grid L p x
  let pins := D8.terminals x K D e
  let y := D8.zVD D z
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  @SCCube.k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS y)
    (slotR0 L p x D e σ g z) (D8.WqT K y T) (D8.fqT y) q u

def slotField (D : D8.SlotD x.V d) (e : D8.Deform d) (σ : Finset x.V) (g : Option ℕ)
    (q : D8.Dart x) (u : D8.Dart x → ℝ) : ℂ :=
  ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) D e),
    nodeField L p x D e σ g z q u

def deformStops {d : ℕ} : D8.Deform d → D8.Stops d
  | none => fun _ => false
  | some (s, _) => s

def gapCoeff (K : PhiConst2) (D : D8.SlotD x.V d) (sp : D8.Stops d)
    (T : PTree (d - 1)) (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) : ℝ :=
  match g with
  | none => SC.Proj.k3C K.Lblk T (SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp) none
      (decide (D.u ∈ σ)) (D8.sigTD D σ) z
  | some g0 => SC.Proj.k4C K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
      (fun q => sp q = true) T (SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp)
      (decide (D.u ∈ σ)) (D8.sigTD D σ) z

/-- Exact evaluation of `D8.heat` at `v = 1` with `StopRootsOK` in terms of `gapCoeff` and `trD`. -/
theorem heat_eval_at_one (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (hb : 2 ≤ (D6.Grid L p x).bblk)
    {D : D8.SlotD x.V d} (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D D) sp)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) :
    let K := D6.Grid L p x
    let pins := D8.terminals x K D e
    let sp := deformStops e
    let st := D8.marks x D (pins ∪ D8.terminals x K D none)
      (fun q => if q.2 = D8.zVD D z then false else pm q)
    D8.heat x K D e pins σ g z pm =
      ((gapCoeff x K D sp (SC.Proj.actT K.bblk (T0D D) sp st) σ g z *
        SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ) := by
  intro K pins sp st
  have hL : 1 ≤ K.Lblk := hK.2.1
  unfold D8.heat gapCoeff
  cases e with
  | none =>
    cases g <;> simp only [SCShort.z4KOrig, sp, deformStops, st, SC.Proj.actT,
      CompT11.shortAt_false_t11, Complex.ofReal_mul, Bool.false_eq_true]
  | some sv =>
    obtain ⟨sp0, v0⟩ := sv
    obtain ⟨rfl, hstop0⟩ := he sp0 v0 rfl
    have hz4 := SCShort.z4_at_one (d - 1) (by omega)
      SC.Proj.k1_ofReal
      (fun hL' hb' T0 sp' hsp' st' => SC.Proj.layout_pieces_ok hL' hb' T0 sp' hsp' st')
      (fun {_ _ _} hL' {_ _ _ _ _} hc => SC.Proj.k4c_reach hL' hc)
      K.Lblk K.bblk K.Bbuf K.omegaK4 0 (T0D D) sp0 st D.J (decide (D.u ∈ σ)) (D8.sigTD D σ)
      hL hb hstop0
    cases g with
    | none =>
      have h1 := hz4.2.1 none (fun _ _ h => nomatch h) z
      change SCShort.z4C K.Lblk K.bblk (T0D D) sp0 st none (decide (D.u ∈ σ)) (D8.sigTD D σ) 1 z * _ = _
      rw [h1]; simp only [sp, deformStops, Complex.ofReal_mul]
    | some g0 =>
      change SCShort.z4K K.Lblk K.bblk K.Bbuf K.omegaK4 (some g0) (T0D D) D.J sp0 st
        (decide (D.u ∈ σ)) (D8.sigTD D σ) 1 z * _ = _
      simp only [SCShort.z4K, SC.Proj.k4C, sp, deformStops]
      cases hc : SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
          (fun q => sp0 q = true) with
      | a => simp
      | b => rw [hz4.2.1 none (fun _ _ h => nomatch h) z, Complex.ofReal_mul]
      | d => rw [hz4.2.1 none (fun _ _ h => nomatch h) z, Complex.ofReal_mul]
      | c =>
        have hreach := SC.Proj.k4c_reach hL hc
        have hov : SCShort.OvOK K.Lblk K.bblk (T0D D) sp0
            (some (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J, SC.Proj.pN (d - 1))) := by
          intro a pa hq; cases hq; exact ⟨rfl, hreach⟩
        rw [hz4.2.1 _ hov z, Complex.ofReal_mul]

/-- At `v = 1` with `StopRootsOK`, `D8.heat` depends on `pm` ONLY through `pm (occEdgeD D γ)` for
`γ ∈ pins` with `(occEdgeD D γ).2 ≠ zVD D z`. -/
theorem heat_depends_on_pins (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (hb : 2 ≤ (D6.Grid L p x).bblk)
    {D : D8.SlotD x.V d} (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D D) sp)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1))
    (pm₁ pm₂ : D8.Dart x → Bool)
    (hpm : ∀ γ ∈ D8.terminals x (D6.Grid L p x) D e,
      (D8.occEdgeD D γ).2 ≠ D8.zVD D z → pm₁ (D8.occEdgeD D γ) = pm₂ (D8.occEdgeD D γ)) :
    D8.heat x (D6.Grid L p x) D e (D8.terminals x (D6.Grid L p x) D e) σ g z pm₁ =
    D8.heat x (D6.Grid L p x) D e (D8.terminals x (D6.Grid L p x) D e) σ g z pm₂ := by
  let K := D6.Grid L p x
  let pins := D8.terminals x K D e
  let sp := deformStops e
  let st : (D8.Dart x → Bool) → D8.Stops d := fun pm =>
    D8.marks x D (pins ∪ D8.terminals x K D none)
      (fun q => if q.2 = D8.zVD D z then false else pm q)
  have hact_eq : SC.Proj.actT K.bblk (T0D D) sp (st pm₁) =
      SC.Proj.actT K.bblk (T0D D) sp (st pm₂) := by
    unfold SC.Proj.actT
    refine promAt_congr _ _ _ fun γ hγ => ?_
    have hlay : SC.Proj.shortAt K.bblk (T0D D) sp = D8.layout x K D e := by
      cases e <;> simp [sp, deformStops, D8.layout, CompT11.shortAt_false_t11]
    rw [hlay] at hγ
    unfold st D8.marks
    by_cases hlab : (CompT11.layLab D.c γ).isSome
    · have hpin : γ ∈ pins := mem_filter.mpr ⟨hγ, hlab⟩
      simp only [mem_union, hpin, true_or, decide_true, Bool.true_and]
      by_cases h2 : (D8.occEdgeD D γ).2 = D8.zVD D z
      · simp [h2]
      · simp [h2, hpm γ hpin h2]
    · have h1 : γ ∉ pins := fun h => hlab (mem_filter.mp h).2
      have h2 : γ ∉ D8.terminals x K D none := fun h => hlab (mem_filter.mp h).2
      simp [h1, h2]
  rw [heat_eval_at_one L p x hd hK hb e he σ g z pm₁,
    heat_eval_at_one L p x hd hK hb e he σ g z pm₂]
  change ((gapCoeff x K D sp (SC.Proj.actT K.bblk (T0D D) sp (st pm₁)) σ g z * _ : ℝ) : ℂ) = _
  rw [hact_eq]

/-- `slotR0` does not read any coordinate `q ∈ Qz`. -/
theorem slotR0_indep_Qz (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (hb : 2 ≤ (D6.Grid L p x).bblk)
    {D : D8.SlotD x.V d} {u₀ : x.V}
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c)
    (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D D) sp)
    (σ : Finset x.V) (g : Option ℕ) {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) D e))
    {q : D8.Dart x} (hq : q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z))
    (u : D8.Dart x → ℝ) (t : ℝ) :
    slotR0 L p x D e σ g z (Function.update u q t) = slotR0 L p x D e σ g z u := by
  set K := D6.Grid L p x
  have hprops := occEdgeD_props (x := x) (K := K) hcut e
  unfold slotR0
  refine SCCube.statusAvg_indep_one (fun r => K.hProm (u r))
    (fun r => K.hProm (Function.update u q t r)) q
    (fun r hr => by rw [Function.update_of_ne hr]) _ fun pm b => ?_
  refine heat_depends_on_pins L p x hd hK hb e he σ g z _ _ fun γ hγ hne2 => ?_
  have hne : D8.occEdgeD D γ ≠ q := by
    intro heq
    have hq' := (mem_filter.mp hq).2.2
    rw [← heq] at hq'
    rcases hq' with h1 | h2
    · exact (hprops.2 z hz).2.1 γ (mem_union_left _ hγ) h1
    · exact hne2 h2
  exact Function.update_of_ne hne b pm

/-- `slotR0` is `C²` in `u`. -/
theorem slotR0_C2 (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (e : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) :
    ContDiff ℝ 2 (slotR0 L p x D e σ g z) := by
  have hh : ContDiff ℝ 2 (D6.Grid L p x).hProm := hK.2.2.2.2.2.2.1 2
  unfold slotR0 SCCube.statusAvg
  refine ContDiff.sum fun pm _ => ?_
  refine ContDiff.mul (ofReal_C2 ?_) contDiff_const
  unfold SCCube.statusWt
  refine contDiff_prod fun q _ => ?_
  have hc : ContDiff ℝ 2 (fun u : D8.Dart x → ℝ => (D6.Grid L p x).hProm (u q)) :=
    hh.comp (contDiff_apply ℝ (fun _ => ℝ) q)
  by_cases hs : pm q = true
  · simp only [hs, ↓reduceIte]; exact hc
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact contDiff_const.sub hc

/-- `nodeField` and `slotField` are `C²` and vanish on their own faces. -/
theorem nodeField_C2 (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (e : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (q : D8.Dart x) :
    ContDiff ℝ 2 (nodeField L p x D e σ g z q) := by
  have hh : ContDiff ℝ 2 (D6.Grid L p x).hProm := hK.2.2.2.2.2.2.1 2
  set K := D6.Grid L p x
  set pins := D8.terminals x K D e
  set y := D8.zVD D z
  set T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  unfold nodeField SCCube.k8Field
  dsimp only
  split_ifs with hq
  · refine (slotR0_C2 L p x hK D e σ g z).mul (ofReal_C2 ?_)
    have hW : ∀ r, ContDiff ℝ 2 (fun u : D8.Dart x → ℝ => D8.WqT K y T r (u r)) :=
      fun r => (WqT_C2 K hh y T r).comp (contDiff_apply ℝ (fun _ => ℝ) r)
    have hL : ∀ r, ContDiff ℝ 2 (fun u : D8.Dart x → ℝ =>
        SCCube.Lq (D8.WqT K y T) (D8.fqT y) r (u r)) :=
      fun r => contDiff_const.mul ((fqT_C2 y r).comp (contDiff_apply ℝ (fun _ => ℝ) r))
    have hG0 : ContDiff ℝ 2 (SCCube.Gq (D8.WqT K y T) (D8.fqT y) q) := by
      unfold SCCube.Gq
      refine primitive_C2 (((WqT_C2 K hh y T q).of_le (by norm_num)).sub ?_)
      unfold SCCube.Lq
      exact contDiff_const.mul ((fqT_C2 y q).of_le (by norm_num))
    exact ((contDiff_prod fun r _ => hL r).mul (hG0.comp (contDiff_apply ℝ (fun _ => ℝ) q))).mul
      (contDiff_prod fun r _ => hW r)
  · exact contDiff_const

theorem slotField_C2 (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (e : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (q : D8.Dart x) :
    ContDiff ℝ 2 (slotField L p x D e σ g q) :=
  ContDiff.sum fun z _ => nodeField_C2 L p x hK D e σ g z q

theorem nodeField_face (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (e : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (q : D8.Dart x)
    (u : D8.Dart x → ℝ) (hu : u q = 0 ∨ u q = 1) :
    nodeField L p x D e σ g z q u = 0 := by
  have hh : Continuous (D6.Grid L p x).hProm := (hK.2.2.2.2.2.2.1 0).continuous
  exact @SCCube.k8Field_face (D8.Dart x) _ D8.ordVV _ _ _ _ q (WqT_cont _ hh _ _ q)
    (fqT_cont _ q) (fqT_int _ q) u hu

theorem slotField_face (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (e : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (q : D8.Dart x) (u : D8.Dart x → ℝ) (hu : u q = 0 ∨ u q = 1) :
    slotField L p x D e σ g q u = 0 :=
  Finset.sum_eq_zero fun z _ => nodeField_face L p x hK D e σ g z q u hu

/-- Partial derivative of `slotR0` along any dart `e₀`. -/
theorem pderiv_slotR0 (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (sdef : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1))
    (e₀ : D8.Dart x) (u : D8.Dart x → ℝ) :
    SCCube.pderiv (slotR0 L p x D sdef σ g z) e₀ u =
      ((deriv (D6.Grid L p x).hProm (u e₀) : ℝ) : ℂ) *
        SCCube.statusAvg (fun q => (D6.Grid L p x).hProm (u q))
          (fun pm => D8.heat x (D6.Grid L p x) D sdef (D8.terminals x (D6.Grid L p x) D sdef) σ g z
              (Function.update pm e₀ true) -
            D8.heat x (D6.Grid L p x) D sdef (D8.terminals x (D6.Grid L p x) D sdef) σ g z
              (Function.update pm e₀ false)) := by
  set K := D6.Grid L p x
  set pins := D8.terminals x K D sdef
  set H : (D8.Dart x → Bool) → ℂ := fun pm => D8.heat x K D sdef pins σ g z pm
  have hhd : DifferentiableAt ℝ K.hProm (u e₀) := (hK.2.2.2.2.2.2.1 1).differentiable (by norm_num) (u e₀)
  let A : ℂ := ∑ τ : {j // j ≠ e₀} → Bool,
    ((∏ j : {j // j ≠ e₀}, if τ j then K.hProm (u j.1) else 1 - K.hProm (u j.1) : ℝ) : ℂ) *
      H ((Equiv.funSplitAt e₀ Bool).symm (true, τ))
  let B : ℂ := ∑ τ : {j // j ≠ e₀} → Bool,
    ((∏ j : {j // j ≠ e₀}, if τ j then K.hProm (u j.1) else 1 - K.hProm (u j.1) : ℝ) : ℂ) *
      H ((Equiv.funSplitAt e₀ Bool).symm (false, τ))
  have hfun : (fun t : ℝ => slotR0 L p x D sdef σ g z (Function.update u e₀ t)) =
      fun t : ℝ => ((K.hProm t : ℝ) : ℂ) * A + ((1 - K.hProm t : ℝ) : ℂ) * B := by
    funext t
    unfold slotR0
    rw [SCCube.statusAvg_split (fun q => K.hProm (Function.update u e₀ t q)) e₀ H, Fintype.sum_bool]
    have hprod : ∀ τ : {j // j ≠ e₀} → Bool,
        (∏ j : {j // j ≠ e₀}, if τ j then K.hProm (Function.update u e₀ t j.1)
          else 1 - K.hProm (Function.update u e₀ t j.1)) =
        ∏ j : {j // j ≠ e₀}, if τ j then K.hProm (u j.1) else 1 - K.hProm (u j.1) := fun τ =>
      Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2]
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, hprod, Complex.ofReal_mul,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have hdiff_avg : SCCube.statusAvg (fun q => K.hProm (u q))
      (fun pm => H (Function.update pm e₀ true) - H (Function.update pm e₀ false)) = A - B := by
    rw [SCCube.statusAvg_split (fun q => K.hProm (u q)) e₀]
    simp only [SCCube.update_funSplitAt_symm, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
    have hsum1 : ((K.hProm (u e₀) : ℝ) : ℂ) + ((1 - K.hProm (u e₀) : ℝ) : ℂ) = 1 := by
      push_cast; ring
    rw [← add_mul, hsum1, one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, A, B]
  rw [SCCube.pderiv, hfun, hdiff_avg]
  have hd1 : HasDerivAt (fun t : ℝ => ((K.hProm t : ℝ) : ℂ)) ((deriv K.hProm (u e₀) : ℝ) : ℂ) (u e₀) :=
    hhd.hasDerivAt.ofReal_comp
  have hd2 : HasDerivAt (fun t : ℝ => ((1 - K.hProm t : ℝ) : ℂ))
      (-((deriv K.hProm (u e₀) : ℝ) : ℂ)) (u e₀) := by
    have := (hasDerivAt_const (u e₀) (1 : ℝ)).sub hhd.hasDerivAt
    simpa [zero_sub] using this.ofReal_comp
  have htot := (hd1.mul_const A).add (hd2.mul_const B)
  change deriv ((fun t : ℝ => ((K.hProm t : ℝ) : ℂ) * A) +
    fun t : ℝ => ((1 - K.hProm t : ℝ) : ℂ) * B) (u e₀) = _
  rw [htot.deriv]
  ring

/-- `Bmat` of `nodeField` equals the status average of `D8.output`'s matrix entry (both near
`e₀ ∈ Qz` and remote `e₀ ∉ Qz`). -/
theorem Bmat_nodeField_eq (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (hb : 2 ≤ (D6.Grid L p x).bblk)
    {D : D8.SlotD x.V d} {u₀ : x.V}
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c)
    (sdef : D8.Deform d)
    (he : ∀ sp v, sdef = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D D) sp)
    (σ : Finset x.V) (g : Option ℕ) {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) D sdef))
    (q e₀ : D8.Dart x) (u : D8.Dart x → ℝ) :
    let K := D6.Grid L p x
    let pins := D8.terminals x K D sdef
    let y := D8.zVD D z
    let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
    let Qz := SC.Cover.incTags x.P.GS y
    let field := fun c : ℂ => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c) (D8.WqT K y T) (D8.fqT y)
    let R := fun pm => D8.heat x K D sdef pins σ g z pm
    SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q e₀ u =
      SCCube.statusAvg (fun r => K.hProm (u r)) fun pm =>
        if e₀ ∈ Qz then SCCube.Bmat (fun _ : Unit => field (R pm)) () q e₀ u
        else if ∃ γ ∈ pins, D8.occEdgeD D γ = e₀ then
          (-((deriv K.hProm (u e₀) : ℝ) : ℂ)) *
            field (R (Function.update pm e₀ true) - R (Function.update pm e₀ false)) q u
        else 0 := by
  intro K pins y T Qz field R
  let scl : (D8.Dart x → ℝ) → ℂ := fun v => field 1 q v
  have hfield_mul : ∀ (c : ℂ) (v : D8.Dart x → ℝ), field c q v = c * scl v := by
    intro c v
    unfold scl field SCCube.k8Field
    split_ifs <;> ring
  have hnode_eq : nodeField L p x D sdef σ g z q = fun v => slotR0 L p x D sdef σ g z v * scl v := by
    funext v
    change @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (slotR0 L p x D sdef σ g z) (D8.WqT K y T)
      (D8.fqT y) q v = slotR0 L p x D sdef σ g z v * field 1 q v
    unfold field SCCube.k8Field
    split_ifs <;> ring
  by_cases heQ : e₀ ∈ Qz
  · have hR0_c : ∀ t : ℝ, slotR0 L p x D sdef σ g z (Function.update u e₀ t) =
        slotR0 L p x D sdef σ g z u := fun t =>
      slotR0_indep_Qz L p x hd hK hb hcut sdef he σ g hz heQ u t
    have hB1 : SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q e₀ u =
        slotR0 L p x D sdef σ g z u * (-SCCube.pderiv scl e₀ u) := by
      unfold SCCube.Bmat SCCube.pderiv
      dsimp only
      rw [hnode_eq]
      simp only [hR0_c, deriv_const_mul_field']
      ring
    have hB2 : ∀ pm, SCCube.Bmat (fun _ : Unit => field (R pm)) () q e₀ u =
        R pm * (-SCCube.pderiv scl e₀ u) := by
      intro pm
      unfold SCCube.Bmat SCCube.pderiv
      dsimp only
      simp only [hfield_mul, deriv_const_mul_field']
      ring
    simp_rw [if_pos heQ, hB2]
    rw [hB1]
    unfold slotR0 SCCube.statusAvg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pm _ => by ring
  · have hscl_const : ∀ t : ℝ, scl (Function.update u e₀ t) = scl u := by
      intro t
      unfold scl field SCCube.k8Field
      split_ifs with hq
      · congr 2
        have hne_q : q ≠ e₀ := fun h => heQ (h ▸ hq)
        rw [Function.update_of_ne hne_q]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun r hr => ?_
          have hne_r : r ≠ e₀ := fun h => heQ (h ▸ (mem_filter.mp hr).1)
          rw [Function.update_of_ne hne_r]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hne_r : r ≠ e₀ := fun h => heQ (h ▸ (mem_filter.mp hr).1)
          rw [Function.update_of_ne hne_r]
      · rfl
    have hB1 : SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q e₀ u =
        (-SCCube.pderiv (slotR0 L p x D sdef σ g z) e₀ u) * scl u := by
      unfold SCCube.Bmat SCCube.pderiv
      dsimp only
      rw [hnode_eq]
      simp only [hscl_const, deriv_mul_const_field']
      ring
    rw [hB1, pderiv_slotR0 L p x hK D sdef σ g z e₀ u]
    by_cases hex : ∃ γ ∈ pins, D8.occEdgeD D γ = e₀
    · simp only [if_neg heQ, if_pos hex, hfield_mul]
      unfold SCCube.statusAvg
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun pm _ => by ring
    · simp only [if_neg heQ, if_neg hex]
      have hzero : ∀ pm, D8.heat x (D6.Grid L p x) D sdef (D8.terminals x (D6.Grid L p x) D sdef) σ g z
            (Function.update pm e₀ true) -
          D8.heat x (D6.Grid L p x) D sdef (D8.terminals x (D6.Grid L p x) D sdef) σ g z
            (Function.update pm e₀ false) = 0 := by
        intro pm
        refine sub_eq_zero.mpr (heat_depends_on_pins L p x hd hK hb sdef he σ g z _ _ fun γ hγ _ => ?_)
        have hne : D8.occEdgeD D γ ≠ e₀ := fun h => hex ⟨γ, hγ, h⟩
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      simp only [SCCube.statusAvg, hzero, mul_zero, Finset.sum_const_zero, neg_zero, zero_mul]

private lemma mem_pathsLen_len {n : ℕ} :
    ∀ (k : ℕ) (p : SC.Proj.Pos n), p ∈ SC.Phi.Layout2.pathsLen k → p.length = k
  | 0, p, hp => by simp only [SC.Phi.Layout2.pathsLen, List.mem_singleton] at hp; subst hp; rfl
  | k + 1, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨i, _, q, hq, rfl⟩
      simp [mem_pathsLen_len k q hq]

private lemma layoutAux_dvd_len {n : ℕ} (L b : ℕ) :
    ∀ (f : ℕ) (t : PTree n) (r : SC.Proj.Pos n) (k : PieceKind),
      (r, k) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ r.length
  | 0, t, r, k, hr => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hr
      rw [hr.1]; simp
  | f + 1, t, r, k, hr => by
      unfold SC.Phi.Layout2.layoutAux at hr
      split_ifs at hr with hreg
      · simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hr
        rcases hr with ⟨rfl, _⟩ | ⟨p, hp, hsub⟩
        · simp
        · cases ht : t.sub p with
          | none => simp [ht] at hsub
          | some s =>
              simp only [ht, List.mem_map, Prod.mk.injEq] at hsub
              rcases hsub with ⟨⟨q, kq⟩, hq, rfl, _⟩
              rw [List.length_append, mem_pathsLen_len L p hp]
              exact dvd_add dvd_rfl (layoutAux_dvd_len L b f s q kq hq)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hr
        rw [hr.1]; simp

/-- `PiecesOK` holds under the weaker `StopRootsOK` (including when `stopped [] = true`). -/
theorem piecesOK_of_stopRootsOK {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (stopped st : SC.Proj.Pos n → Bool)
    (hStop : SCShort.StopRootsOK L b T0 stopped) :
    SC.Proj.PiecesOK L (SC.Proj.actT b T0 stopped st) (SC.Proj.isRegOf L b T0 stopped) := by
  cases hs0 : stopped [] with
  | true =>
    intro r hr
    exfalso
    unfold SC.Proj.isRegOf SC.Phi.Layout2.inheritLayout at hr
    simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at hr
    rcases hr with ⟨q, ⟨hq, hfilt⟩, hmap⟩
    split_ifs at hmap with hsq
    · simp at hmap
    · subst hmap
      have hnil_mem := hStop [] hs0
      simp only [Bool.not_eq_true', List.any_eq_false] at hfilt
      have hbad := hfilt ([], PieceKind.regular) hnil_mem
      simp [hs0] at hbad
      subst hbad
      exact hsq hs0
  | false =>
    have hStopOK : SC.Proj.StopOK L b T0 stopped := by
      intro r hr
      have hmem := hStop r hr
      refine ⟨?_, hmem⟩
      have hne : r ≠ [] := by intro hnil; subst hnil; rw [hs0] at hr; exact Bool.false_ne_true hr
      exact Nat.le_of_dvd (List.length_pos_of_ne_nil hne)
        (layoutAux_dvd_len L b T0.mx T0 r PieceKind.regular hmem)
    exact SC.Proj.layout_pieces_ok hL hb T0 stopped hStopOK st

/-- Main single-slot projection identity `(K3)/(K4) + (K7) + (K8)` at `v = 1` (covering both
`rp.stat i = true` and `rp.stat i = false`, and both `g = none` and `g = some g0`). -/
theorem slot_k3_k4_k7_k8 (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok)
    (hb : 2 ≤ (D6.Grid L p x).bblk) (w : Word d x.t)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {i : D6.Index d x.t} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hn : D6.weight x w i (some (j, s₀)) ≠ 1 → 1 ≤ n)
    (σ : Finset x.V) (hσ : σ ∈ indepSets x.P.G x.P.S)
    (sdef : D8.Deform d)
    (he : ∀ sp v, sdef = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D (D8.slot x w i n)) sp)
    (g : Option ℕ) (u : D8.Dart x → ℝ) (ρ : D8.Dart x → ℂ) :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let pins := D8.terminals x K D sdef
    let sp := deformStops sdef
    let isReg := SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp
    let π : D8.Dart x → ℝ := fun q => K.hProm (u q)
    let stOf : (D8.Dart x → Bool) → D8.Stops d :=
      fun pm => D8.marks x D (pins ∪ D8.terminals x K D none) pm
    let actOf : (D8.Dart x → Bool) → PTree (d - 1) :=
      fun pm => SC.Proj.actT K.bblk (T0D D) sp (stOf pm)
    let foreVal : (D8.Dart x → Bool) → ℂ := fun pm =>
      if D6.weight x w i (some (j, s₀)) = 1 then
        ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ)
      else (((1 - spinV σ (D6.vertex x w j)) *
        (SCStops.pD d - SC.Proj.tv (actOf pm) (D8.sigTD D σ) []) : ℝ) : ℂ)
    let stopVal : (D8.Dart x → Bool) → ℂ := fun pm =>
      match g with
      | none => 0
      | some g0 =>
        if D6.weight x w i (some (j, s₀)) = 1 then 0
        else (SC.Proj.k4U K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
          (fun q => sp q = true) (actOf pm) isReg (decide (D.u ∈ σ)) (D8.sigTD D σ) : ℂ)
    let physVal : SC.Proj.Pos (d - 1) → (D8.Dart x → Bool) → ℂ := fun z pm =>
      let y := D8.zVD D z
      let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
      let Qz := SC.Cover.incTags x.P.GS y
      SCCube.k8Rt Qz (fun _ => D8.heat x K D sdef pins σ g z pm) (D8.WqT K y T) (D8.fqT y) u
    SCCube.statusAvg π foreVal +
      (∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef), SCCube.statusAvg π (physVal z)) +
      (∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef), ∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
        (ρ q - 1) * SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u) =
      ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) -
        SCCube.statusAvg π stopVal +
        ∑ q : D8.Dart x, ρ q * SCCube.Bmat (fun _ : Unit => slotField L p x D sdef σ g) () q q u := by
  classical
  intro K D pins sp isReg π stOf actOf foreVal stopVal physVal
  have hL : 1 ≤ K.Lblk := hK.2.1
  have hh : Continuous K.hProm := (hK.2.2.2.2.2.2.1 0).continuous
  have hDu : D.u = D6.vertex x w j := by simp [D, D8.slot, hphys]
  have hsum1 : SCCube.statusAvg π (fun _ => (1 : ℂ)) = 1 := by
    unfold SCCube.statusAvg SCCube.statusWt
    simp only [mul_one, ← Complex.ofReal_sum]
    rw [statusWt_sum_one π, Complex.ofReal_one]
  have hsum1' : (∑ pm : D8.Dart x → Bool, (SCCube.statusWt π pm : ℂ)) = 1 := by
    simpa [SCCube.statusAvg] using hsum1
  by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
  · have hT0 : SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n = ⟨∅, {[]}, fun _ => u₀⟩ := by
      simp [D6.cut, hw1, hroot, D6.pin, SCLevels.truncCut]
    have hDc : D.c = D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n) := by
      simp [D, D8.slot, hphys]
    have hS0 : D.c.S = ∅ := by rw [hDc]; exact cutC_S_empty x hd (by rw [hT0])
    have hT0_leaf : T0D D = leaf := by unfold T0D CompT11.layT; simp [CompT11.treeOf, hS0]
    have hlay_leaf : D8.layout x K D sdef = leaf := by
      cases sdef with
      | none => exact hT0_leaf
      | some sv => simp [D8.layout, hT0_leaf, SC.Proj.shortAt]
    have hnodes : SC.Proj.nodes (D8.layout x K D sdef) = ∅ := by
      rw [hlay_leaf]; simp [SC.Proj.nodes]
    have hsf0 : slotField L p x D sdef σ g = fun _ _ => 0 := by
      funext q v
      dsimp only [slotField]
      rw [show D6.Grid L p x = K from rfl, hnodes]
      simp
    have hB0 : ∀ q, SCCube.Bmat (fun _ : Unit => slotField L p x D sdef σ g) () q q u = 0 := by
      intro q; simp [SCCube.Bmat, SCCube.pderiv, hsf0]
    have hfore : SCCube.statusAvg π foreVal =
        ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) := by
      have : foreVal = fun _ => ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) := by
        funext _; simp [foreVal, hw1]
      rw [this]
      unfold SCCube.statusAvg
      rw [← Finset.sum_mul, hsum1', one_mul]
    have hstop : SCCube.statusAvg π stopVal = 0 := by
      have : stopVal = fun _ => 0 := by funext _; cases g <;> simp [stopVal, hw1]
      rw [this]; simp [SCCube.statusAvg]
    simp [hnodes, hfore, hstop, hB0]
  · have hn1 : 1 ≤ n := hn hw1
    obtain ⟨_, hcutD, _, _, hreal⟩ := slot_geom x w hd i hphys hroot hadj hw1 hn1
    have hprops := occEdgeD_props (x := x) (K := K) hcutD sdef
    -- Step 1: `Bmat slotField () q q u = ∑ z ∈ nodes, Bmat nodeField_z () q q u`, vanishing off `Qz`
    have hB_sum : ∑ q : D8.Dart x, ρ q * SCCube.Bmat (fun _ : Unit => slotField L p x D sdef σ g) () q q u =
        ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef), ∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
          ρ q * SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u := by
      have hB_lin' : ∀ q : D8.Dart x,
          SCCube.Bmat (fun _ : Unit => slotField L p x D sdef σ g) () q q u =
            ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
              SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u := by
        intro q
        unfold SCCube.Bmat SCCube.pderiv slotField
        dsimp only
        have hd_z : ∀ z : SC.Proj.Pos (d - 1),
            DifferentiableAt ℝ (fun t => nodeField L p x D sdef σ g z q (Function.update u q t)) (u q) := by
          intro z
          have h1 := ((nodeField_C2 L p x hK D sdef σ g z q).differentiable (by norm_num)
            (Function.update u q (u q))).hasFDerivAt
          exact (h1.comp_hasDerivAt (u q) (hasDerivAt_update u q (u q))).differentiableAt
        have hhd_sum : ∀ (S : Finset (SC.Proj.Pos (d - 1))),
            HasDerivAt (fun t => ∑ z ∈ S, nodeField L p x D sdef σ g z q (Function.update u q t))
              (∑ z ∈ S, deriv (fun t => nodeField L p x D sdef σ g z q (Function.update u q t)) (u q)) (u q) := by
          intro S
          refine Finset.induction_on S ?_ fun a s ha ih => ?_
          · simpa using hasDerivAt_const (u q) (0 : ℂ)
          · have hfun : (fun t => ∑ z ∈ insert a s, nodeField L p x D sdef σ g z q (Function.update u q t)) =
                (fun t => nodeField L p x D sdef σ g a q (Function.update u q t)) +
                (fun t => ∑ z ∈ s, nodeField L p x D sdef σ g z q (Function.update u q t)) := by
              funext t; exact Finset.sum_insert ha
            rw [hfun, Finset.sum_insert ha]
            exact (hd_z a).hasDerivAt.add ih
        rw [(hhd_sum _).deriv, Finset.sum_neg_distrib]
      simp_rw [hB_lin', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
      have h0 : nodeField L p x D sdef σ g z q = fun _ => 0 := by
        funext v; simp [nodeField, SCCube.k8Field, hq]
      simp [SCCube.Bmat, SCCube.pderiv, h0]
    -- Step 2: (K8) at each `z ∈ nodes`
    have hK8_z : ∀ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
        let y := D8.zVD D z
        let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
        let Qz := SC.Cover.incTags x.P.GS y
        SCCube.statusAvg π (physVal z) -
          ∑ q ∈ Qz, SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u =
        SCCube.k8R Qz (slotR0 L p x D sdef σ g z) (D8.WqT K y T) u := by
      intro z hz y T Qz
      have hk8 := (@SC.Proj.k8 (D8.Dart x) _ _ D8.ordVV Qz (slotR0 L p x D sdef σ g z)
        (D8.WqT K y T) (D8.fqT y)
        (fun q => WqT_cont K hh y T q) (fun q => fqT_cont y q) (fun q => fqT_int y q)
        (fun q hq v t => slotR0_indep_Qz L p x hd hK hb hcutD sdef he σ g hz hq v t)).2 u
      have hB_eq : ∑ q ∈ Qz, SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u =
          -(∑ q ∈ Qz, SCCube.pderiv (nodeField L p x D sdef σ g z q) q u) := by
        simp [SCCube.Bmat, Finset.sum_neg_distrib]
      have hRt_eq : SCCube.statusAvg π (physVal z) =
          SCCube.k8Rt Qz (slotR0 L p x D sdef σ g z) (D8.WqT K y T) (D8.fqT y) u := by
        unfold physVal SCCube.k8Rt slotR0 SCCube.statusAvg
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun pm _ => by ring
      have hnf : ∀ q, nodeField L p x D sdef σ g z q =
          @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (slotR0 L p x D sdef σ g z)
            (D8.WqT K y T) (D8.fqT y) q := fun _ => rfl
      rw [hRt_eq, hB_eq]
      simp_rw [hnf]
      rw [hk8, sub_neg_eq_add, add_sub_cancel]
    -- Step 3: (K7) at each `z ∈ nodes`
    have hK7_z : ∀ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
        let y := D8.zVD D z
        let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
        let Qz := SC.Cover.incTags x.P.GS y
        SCCube.k8R Qz (slotR0 L p x D sdef σ g z) (D8.WqT K y T) u =
          SCCube.statusAvg π fun pm =>
            ((gapCoeff x K D sp (actOf pm) σ g z *
              SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ) := by
      intro z hz y T Qz
      let TzE : Finset (D8.Dart x) := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.occEdgeD D)
      have hprod_W : ((∏ q ∈ Qz, D8.WqT K y T q (u q) : ℝ) : ℂ) =
          ∏ e ∈ TzE, ((1 - π e : ℝ) : ℂ) := by
        rw [← Complex.ofReal_prod]
        congr 1
        have hsub : TzE ⊆ Qz := by
          intro e he
          obtain ⟨γ, hγ, rfl⟩ := mem_image.mp he
          obtain ⟨hγp, hne, hpar⟩ := mem_filter.mp hγ
          have h2 : (D8.occEdgeD D γ).2 = y := ((hprops.2 z hz).1 γ (mem_union_left _ hγp)).mpr ⟨hne, hpar⟩
          have hsome : (CompT11.layLab D.c γ).isSome := (mem_filter.mp hγp).2
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcutD.root_mem hv
          obtain ⟨α, i₀, hwa, rfl⟩ := wordOf_dropLast hne hwδ
          have hadj_gs := hcutD.adj (α ++ [i₀]) hδ (by simp)
          rw [List.dropLast_concat] at hadj_gs
          have hocc1 : (D8.occEdgeD D γ).1 = v := by simp [D8.occEdgeD, D8.zVD, hv]
          have hocc2 : (D8.occEdgeD D γ).2 = D.c.lab α := by
            simp [D8.occEdgeD, D8.zVD, hne, CompT11.layLab, hwa]
          refine mem_filter.mpr ⟨mem_univ _, ?_, Or.inr h2⟩
          rw [hocc1, hocc2, ← hlabδ]; exact hadj_gs.symm
        have hfilt : Qz.filter (fun q => q.2 = y ∧ q.1 ∈ T) = TzE := by
          ext e
          simp only [mem_filter]
          constructor
          · rintro ⟨_, he2, he1⟩
            obtain ⟨γ, hγ, hγ1⟩ := mem_image.mp he1
            obtain ⟨hγp, hne, hpar⟩ := mem_filter.mp hγ
            have hocc2 : (D8.occEdgeD D γ).2 = y :=
              ((hprops.2 z hz).1 γ (mem_union_left _ hγp)).mpr ⟨hne, hpar⟩
            exact mem_image.mpr ⟨γ, hγ, Prod.ext hγ1 (hocc2.trans he2.symm)⟩
          · intro he
            refine ⟨hsub he, ?_, ?_⟩
            · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp he
              obtain ⟨hγp, hne, hpar⟩ := mem_filter.mp hγ
              exact ((hprops.2 z hz).1 γ (mem_union_left _ hγp)).mpr ⟨hne, hpar⟩
            · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp he
              exact mem_image.mpr ⟨γ, hγ, rfl⟩
        rw [← Finset.prod_filter_mul_prod_filter_not Qz (fun q => q.2 = y ∧ q.1 ∈ T), hfilt]
        have h1 : ∏ q ∈ Qz.filter (fun q => ¬(q.2 = y ∧ q.1 ∈ T)), D8.WqT K y T q (u q) = 1 :=
          Finset.prod_eq_one fun q hq => by simp [D8.WqT, (mem_filter.mp hq).2]
        rw [h1, mul_one]
        refine Finset.prod_congr rfl fun e he => ?_
        have hmem := (mem_filter.mp (hfilt ▸ he)).2
        simp [D8.WqT, hmem, π]
      let Fz : (D8.Dart x → Bool) → ℂ := fun pm =>
        ((gapCoeff x K D sp (actOf pm) σ g z *
          SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ)
      have hFz_kill : ∀ pm, (∃ e ∈ TzE, pm e = true) → Fz pm = 0 := by
        rintro pm ⟨e, he, hpme⟩
        obtain ⟨γ, hγ, rfl⟩ := mem_image.mp he
        obtain ⟨hγp, hne, hpar⟩ := mem_filter.mp hγ
        have hγL : γ ∈ SC.Proj.leaves (SC.Proj.shortAt K.bblk (T0D D) sp) := by
          have hlay : SC.Proj.shortAt K.bblk (T0D D) sp = D8.layout x K D sdef := by
            cases sdef <;> simp [sp, deformStops, D8.layout, CompT11.shortAt_false_t11]
          rw [hlay]; exact (mem_filter.mp hγp).1
        have hst_true : stOf pm γ = true := by simp [stOf, D8.marks, hγp, hpme]
        have hnotN : z ∉ SC.Proj.nodes (actOf pm) := by
          have hk := SC.Proj.prom_kills (SC.Proj.shortAt K.bblk (T0D D) sp) (stOf pm) γ hγL hne hst_true
          rwa [hpar] at hk
        simp only [Fz, gapCoeff]
        cases g with
        | none => simp [SC.Proj.k3C, hnotN]
        | some g0 =>
          simp only [SC.Proj.k4C]
          cases SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J (fun q => sp q = true) <;>
            simp [SC.Proj.k3C, hnotN]
      have hFA : ∀ pm, Fz (SCCube.forceAbsent TzE pm) = D8.heat x K D sdef pins σ g z pm := by
        intro pm
        rw [heat_eval_at_one L p x hd hK hb sdef he σ g z pm]
        have hact_eq : actOf (SCCube.forceAbsent TzE pm) =
            actOf (fun q => if q.2 = y then false else pm q) := by
          unfold actOf SC.Proj.actT
          refine promAt_congr _ _ _ fun γ hγ => ?_
          have hlay : SC.Proj.shortAt K.bblk (T0D D) sp = D8.layout x K D sdef := by
            cases sdef <;> simp [sp, deformStops, D8.layout, CompT11.shortAt_false_t11]
          rw [hlay] at hγ
          unfold stOf D8.marks
          by_cases hlab : (CompT11.layLab D.c γ).isSome
          · have hpin : γ ∈ pins := mem_filter.mpr ⟨hγ, hlab⟩
            simp only [mem_union, hpin, true_or, decide_true, Bool.true_and, SCCube.forceAbsent]
            have hiff : D8.occEdgeD D γ ∈ TzE ↔ (D8.occEdgeD D γ).2 = y := by
              rw [(hprops.2 z hz).1 γ (mem_union_left _ hpin)]
              constructor
              · intro hmem
                obtain ⟨γ', hγ', heq⟩ := mem_image.mp hmem
                obtain ⟨hγ'p, hne', hpar'⟩ := mem_filter.mp hγ'
                have hγeq : γ' = γ := hprops.1 (mem_union_left _ hγ'p) (mem_union_left _ hpin) heq
                exact hγeq ▸ ⟨hne', hpar'⟩
              · rintro ⟨hne, hpar⟩
                exact mem_image.mpr ⟨γ, mem_filter.mpr ⟨hpin, hne, hpar⟩, rfl⟩
            by_cases h2 : (D8.occEdgeD D γ).2 = y
            · simp [h2, hiff.mpr h2]
            · simp [h2, mt hiff.mp h2]
          · have h1 : γ ∉ pins := fun h => hlab (mem_filter.mp h).2
            have h2 : γ ∉ D8.terminals x K D none := fun h => hlab (mem_filter.mp h).2
            simp [h1, h2]
        change ((gapCoeff x K D sp (actOf (SCCube.forceAbsent TzE pm)) σ g z * _ : ℝ) : ℂ) = _
        rw [hact_eq]
      rw [SCCube.k8R, hprod_W, SCCube.k7_status_factor π TzE Fz hFz_kill]
      simp_rw [hFA]
      rfl
    -- Step 4: Pointwise (K3)/(K4)
    have hK34_pt : ∀ pm : D8.Dart x → Bool,
        foreVal pm +
          ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
            ((gapCoeff x K D sp (actOf pm) σ g z *
              SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ) =
        ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) - stopVal pm := by
      intro pm
      have hstopRoots : SCShort.StopRootsOK K.Lblk K.bblk (T0D D) sp := by
        cases sdef with
        | none => intro r hr; simp [sp, deformStops] at hr
        | some sv =>
          obtain ⟨sp0, v0⟩ := sv
          obtain ⟨rfl, hstop0⟩ := he sp0 v0 rfl
          exact hstop0
      have hpieces : SC.Proj.PiecesOK K.Lblk (actOf pm) isReg :=
        piecesOK_of_stopRootsOK hL hb (T0D D) sp (stOf pm) hstopRoots
      have hnodes_act : SC.Proj.nodes (actOf pm) ⊆ SC.Proj.nodes (D8.layout x K D sdef) := by
        have hlay : SC.Proj.shortAt K.bblk (T0D D) sp = D8.layout x K D sdef := by
          cases sdef <;> simp [sp, deformStops, D8.layout, CompT11.shortAt_false_t11]
        rw [← hlay]; exact nodes_promAt_sub _ _
      have hnodes_sub : SC.Proj.nodes (actOf pm) ⊆ SC.Proj.nodes (T0D D) :=
        (nodes_promAt_sub _ _).trans (allPos_shortAt_sub K.bblk sp (T0D D)).1
      have hfeas : SC.Proj.TFeas (actOf pm) (decide (D.u ∈ σ)) (D8.sigTD D σ) := by
        have hσ_univ : σ ∈ indepSets x.P.GS univ :=
          mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), fun a ha b hb hab =>
            (mem_filter.mp hσ).2 a ha b hb hab.1⟩
        let hR : SC.Proj.Realize x.P.GS D.u (actOf pm) :=
          { lab := CompT11.layLab D.c
            node_some := fun z hz => hreal.1 z (hnodes_sub hz)
            root_adj := fun v hv => hreal.2.1 v hv
            adj := fun z hz k v w' hv hw' => hreal.2.2.1 z (hnodes_sub hz) k v w' hv hw'
            complete := fun z hz v w' hv hw' => hreal.2.2.2 z (hnodes_sub hz) v w' hv hw' }
        exact (SC.Proj.realize_bridge x.P.GS D.u (actOf pm) hR σ hσ_univ).1
      have hyUX : SC.Proj.yUX (decide (D.u ∈ σ)) (D8.sigTD D σ) =
          SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) := by
        have hlab0 : CompT11.layLab D.c [] = some u₀ := by
          simp only [CompT11.layLab, CompT11.wordOf, Option.map_some]
          exact congrArg some hcutD.root_lab
        have hd1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
        unfold SC.Proj.yUX SC.Words.yInc D8.sigTD SC.Proj.pullS SC.Proj.sp SC.Proj.bv spinV
        simp only [hDu, hlab0, hd1]
        by_cases h1 : D6.vertex x w j ∈ σ <;> by_cases h2 : u₀ ∈ σ <;> simp [h1, h2, hd1]
      have hpN : SC.Proj.pN (d - 1) = SCStops.pD d := by
        unfold SC.Proj.pN SCStops.pD; congr 1; exact_mod_cast (by omega : d - 1 + 1 = d)
      have hbv : 1 - SC.Proj.bv (decide (D.u ∈ σ)) = 1 - spinV σ (D6.vertex x w j) := by
        rw [hDu]; unfold SC.Proj.bv spinV; by_cases h : D6.vertex x w j ∈ σ <;> simp [h]
      have hk3 : SC.Proj.yUX (decide (D.u ∈ σ)) (D8.sigTD D σ) =
          (SC.Proj.pN (d - 1) - SC.Proj.tv (actOf pm) (D8.sigTD D σ) []) *
            (1 - SC.Proj.bv (decide (D.u ∈ σ))) +
          ∑ z ∈ SC.Proj.nodes (actOf pm),
            SC.Proj.k3C K.Lblk (actOf pm) isReg none (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
              SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z := by
        have he0 := SC.Proj.exp_ident (by omega : 2 ≤ d - 1 + 1) hL (actOf pm) isReg hpieces
          (decide (D.u ∈ σ)) (D8.sigTD D σ) hfeas none (fun _ _ h => by cases h)
        simp only [SC.Proj.tf, add_zero] at he0
        rw [SC.Proj.yUX_split (decide (D.u ∈ σ)) (D8.sigTD D σ)
          (SC.Proj.tv (actOf pm) (D8.sigTD D σ) []), he0]
      cases g with
      | none =>
        rw [hyUX, hpN, hbv] at hk3
        have hsum_ext : ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
            SC.Proj.k3C K.Lblk (actOf pm) isReg none (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
              SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z =
            ∑ z ∈ SC.Proj.nodes (actOf pm),
              SC.Proj.k3C K.Lblk (actOf pm) isReg none (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
                SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z :=
          (Finset.sum_subset hnodes_act fun z _ hz => by simp [SC.Proj.k3C, hz]).symm
        simp only [foreVal, stopVal, gapCoeff, hw1, ↓reduceIte, sub_zero]
        rw [← Complex.ofReal_sum, hsum_ext, ← Complex.ofReal_add]
        congr 1; linarith
      | some g0 =>
        have hk4 : SC.Proj.yUX (decide (D.u ∈ σ)) (D8.sigTD D σ) =
            (SC.Proj.pN (d - 1) - SC.Proj.tv (actOf pm) (D8.sigTD D σ) []) *
              (1 - SC.Proj.bv (decide (D.u ∈ σ))) +
            SC.Proj.k4U K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J (fun q => sp q = true)
              (actOf pm) isReg (decide (D.u ∈ σ)) (D8.sigTD D σ) +
            ∑ z ∈ SC.Proj.nodes (actOf pm),
              SC.Proj.k4C K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J (fun q => sp q = true)
                (actOf pm) isReg (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
                SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z := by
          cases hcase : SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
              (fun q => sp q = true) with
          | a =>
            simp only [SC.Proj.k4U, SC.Proj.k4C, hcase, zero_mul, Finset.sum_const_zero, add_zero]
            exact SC.Proj.yUX_split _ _ _
          | b => simpa only [SC.Proj.k4U, SC.Proj.k4C, hcase, add_zero] using hk3
          | d => simpa only [SC.Proj.k4U, SC.Proj.k4C, hcase, add_zero] using hk3
          | c =>
            simp only [SC.Proj.k4U, SC.Proj.k4C, hcase]
            have he0 := SC.Proj.exp_ident (by omega : 2 ≤ d - 1 + 1) hL (actOf pm) isReg hpieces
              (decide (D.u ∈ σ)) (D8.sigTD D σ) hfeas
              (some (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J, SC.Proj.pN (d - 1)))
              (fun a pa h => by
                cases h
                exact ⟨SC.Proj.k4c_reach hL hcase, SC.Proj.pN_pos (by omega),
                  SC.Proj.pN_lt_one (by omega)⟩)
            simp only [SC.Proj.tf] at he0
            rw [SC.Proj.yUX_split (decide (D.u ∈ σ)) (D8.sigTD D σ)
              (SC.Proj.tvO (actOf pm) (D8.sigTD D σ)
                (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J) (SC.Proj.pN (d - 1)) []), he0]
            simp only [SC.Proj.yT, SC.Proj.parS, if_true]
            ring
        rw [hyUX, hpN, hbv] at hk4
        have hsum_ext : ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
            SC.Proj.k4C K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J (fun q => sp q = true)
                (actOf pm) isReg (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
              SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z =
            ∑ z ∈ SC.Proj.nodes (actOf pm),
              SC.Proj.k4C K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J (fun q => sp q = true)
                  (actOf pm) isReg (decide (D.u ∈ σ)) (D8.sigTD D σ) z *
                SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z :=
          (Finset.sum_subset hnodes_act fun z _ hz => by
            unfold SC.Proj.k4C
            cases SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
                (fun q => sp q = true) <;> simp [SC.Proj.k3C, hz]).symm
        simp only [foreVal, stopVal, gapCoeff, hw1, ↓reduceIte]
        rw [← Complex.ofReal_sum, hsum_ext, ← Complex.ofReal_add, ← Complex.ofReal_sub]
        congr 1; linarith
    -- Combine Steps 1–4
    have hsplit_aux : ∀ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
        ∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
          (ρ q - 1) * SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u =
        (∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
          ρ q * SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u) -
        ∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
          SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u := fun z _ => by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hsplit_aux, Finset.sum_sub_distrib, ← hB_sum]
    let Gz : (D8.Dart x → Bool) → ℂ := fun pm => ∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
      ((gapCoeff x K D sp (actOf pm) σ g z *
        SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ)
    have hcomb : (∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef), SCCube.statusAvg π (physVal z)) -
        (∑ z ∈ SC.Proj.nodes (D8.layout x K D sdef),
          ∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
            SCCube.Bmat (fun _ : Unit => nodeField L p x D sdef σ g z) () q q u) =
        SCCube.statusAvg π Gz := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun z hz => (hK8_z z hz).trans (hK7_z z hz)]
      unfold SCCube.statusAvg Gz
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pm _ => (Finset.mul_sum ..).symm
    have havg_sum : SCCube.statusAvg π foreVal + SCCube.statusAvg π Gz =
        ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) -
          SCCube.statusAvg π stopVal := by
      unfold SCCube.statusAvg
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ pm, (SCCube.statusWt π pm : ℂ) * foreVal pm +
          (SCCube.statusWt π pm : ℂ) * Gz pm =
          (SCCube.statusWt π pm : ℂ) * ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) -
            (SCCube.statusWt π pm : ℂ) * stopVal pm := by
        intro pm
        rw [← mul_add, hK34_pt pm, mul_sub]
      simp_rw [hpt, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_mul, hsum1', one_mul]
    have halg : ∀ a b c e : ℂ, a + b + (c - e) = (a + (b - e)) + c := fun a b c e => by ring
    rw [halg, hcomb, havg_sum]

/-- `(K9)` directional row recombination: summing `yInc` over `s : Fin d` with multiplier `1 - d`
at `J` and `1` elsewhere gives `SC.Words.dirM d`. -/
theorem dirM_eq_sum_yInc (hd : 2 ≤ d) (a : ℝ) (σ : Fin d → ℝ) (J : Fin d) :
    ((SC.Words.dirM d a σ J : ℝ) : ℂ) =
      ∑ s : Fin d, (if s = J then (1 - (d : ℂ)) else 1) * ((SC.Words.yInc d a (σ s) : ℝ) : ℂ) := by
  have hcast : ∀ {n : ℕ} (hn : d = n + 1),
      ((SC.Words.dirM d a σ J : ℝ) : ℂ) =
        ∑ s : Fin d, (if s = J then (1 - (d : ℂ)) else 1) * ((SC.Words.yInc d a (σ s) : ℝ) : ℂ) := by
    intro n hn
    subst hn
    have h := SC.Proj.k9_dir_row a σ J J
    rw [h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold SC.Proj.rowA
    by_cases hs : s = J
    · simp [hs]
    · simp [hs, Ne.symm hs]
  exact hcast (by omega : d = (d - 1) + 1)

end SlotCalculus

end CritFPTAS.CA1V2J.P7.altAgy
