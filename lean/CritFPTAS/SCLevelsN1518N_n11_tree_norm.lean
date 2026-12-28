import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b node `n11_tree_norm` (`levels.md:82, 175, 187, 211`)

Proves `N11TreeNormStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n11_tree_norm_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518
open CritFPTAS.SCLevels
open CritFPTAS.SCCutsPre (Cut)

/-! ## 1. Elementary analytic and operator-norm helpers -/

section ElemHelpers

private lemma poly_le_exp {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (l : ℕ) :
    ((l : ℝ) + 1) ^ k ≤ ((k : ℝ) / δ + 1) ^ k * Real.exp (δ * l) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h1 : 1 + (δ / k) * (l : ℝ) ≤ Real.exp ((δ / k) * l) := by
    have := Real.add_one_le_exp ((δ / k) * l); linarith
  have h2 : (1 : ℝ) ≤ Real.exp ((δ / k) * l) := Real.one_le_exp (by positivity)
  have hlin : (l : ℝ) + 1 ≤ ((k : ℝ) / δ + 1) * Real.exp ((δ / k) * l) := by
    have hmul : (k : ℝ) / δ * ((δ / k) * (l : ℝ)) = (l : ℝ) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show (δ / k) * (l : ℝ) ≤ Real.exp ((δ / k) * l) by linarith)
      (show (0 : ℝ) ≤ (k : ℝ) / δ by positivity)]
  calc ((l : ℝ) + 1) ^ k
      ≤ (((k : ℝ) / δ + 1) * Real.exp ((δ / k) * l)) ^ k :=
        pow_le_pow_left₀ (by positivity) hlin k
    _ = ((k : ℝ) / δ + 1) ^ k * (Real.exp ((δ / k) * l)) ^ k := mul_pow _ _ k
    _ = ((k : ℝ) / δ + 1) ^ k * Real.exp (δ * l) := by
        rw [← Real.exp_nat_mul]; congr 2; field_simp

private lemma pow_inv_ceil_le_exp {d : ℕ} (hd : 2 ≤ d) (ct C0 : ℝ) (l : ℕ) :
    ((d : ℝ)⁻¹) ^ ⌈ct * l - C0⌉₊ ≤
      Real.exp (C0 * Real.log d) * Real.exp (-(ct * Real.log d) * l) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hm : ct * (l : ℝ) - C0 ≤ (⌈ct * l - C0⌉₊ : ℝ) := Nat.le_ceil _
  have heq : ((d : ℝ)⁻¹) ^ ⌈ct * l - C0⌉₊ =
      Real.exp (-((⌈ct * l - C0⌉₊ : ℝ) * Real.log d)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hd0, inv_pow]
  rw [heq, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- Schur `2→2` squared operator norm bound from row and column sums of a nonnegative matrix. -/
private lemma opNorm_sq_le_row_mul_col {α β : Type*} [Fintype β] (S : Finset α)
    (M : α → β → ℝ) (hM : ∀ a b, 0 ≤ M a b) {R C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ a ∈ S, ∑ b, M a b ≤ R) (hcol : ∀ b, ∑ a ∈ S, M a b ≤ C) (y : α → ℝ) :
    ∑ b, (∑ a ∈ S, y a * M a b) ^ 2 ≤ R * C * ∑ a ∈ S, y a ^ 2 := by
  have hpt : ∀ b : β, (∑ a ∈ S, y a * M a b) ^ 2 ≤ C * ∑ a ∈ S, y a ^ 2 * M a b := by
    intro b
    have habs : |∑ a ∈ S, y a * M a b| ≤ ∑ a ∈ S, |y a| * M a b := by
      calc |∑ a ∈ S, y a * M a b| ≤ ∑ a ∈ S, |y a * M a b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a ∈ S, |y a| * M a b := sum_congr rfl fun a _ => by
            rw [abs_mul, abs_of_nonneg (hM a b)]
    have hsq1 : (∑ a ∈ S, y a * M a b) ^ 2 ≤ (∑ a ∈ S, |y a| * M a b) ^ 2 := by
      rw [← sq_abs (∑ a ∈ S, y a * M a b)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun a => |y a| * Real.sqrt (M a b)) (fun a => Real.sqrt (M a b))
    have hlhs : ∑ a ∈ S, (|y a| * Real.sqrt (M a b)) * Real.sqrt (M a b) =
        ∑ a ∈ S, |y a| * M a b :=
      sum_congr rfl fun a _ => by rw [mul_assoc, Real.mul_self_sqrt (hM a b)]
    have hrhs1 : ∑ a ∈ S, (|y a| * Real.sqrt (M a b)) ^ 2 = ∑ a ∈ S, y a ^ 2 * M a b :=
      sum_congr rfl fun a _ => by rw [mul_pow, sq_abs, Real.sq_sqrt (hM a b)]
    have hrhs2 : ∑ a ∈ S, (Real.sqrt (M a b)) ^ 2 = ∑ a ∈ S, M a b :=
      sum_congr rfl fun a _ => Real.sq_sqrt (hM a b)
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hnonneg : 0 ≤ ∑ a ∈ S, y a ^ 2 * M a b :=
      sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hM a b)
    calc (∑ a ∈ S, y a * M a b) ^ 2
        ≤ (∑ a ∈ S, |y a| * M a b) ^ 2 := hsq1
      _ ≤ (∑ a ∈ S, y a ^ 2 * M a b) * (∑ a ∈ S, M a b) := hcs
      _ ≤ (∑ a ∈ S, y a ^ 2 * M a b) * C := mul_le_mul_of_nonneg_left (hcol b) hnonneg
      _ = C * ∑ a ∈ S, y a ^ 2 * M a b := mul_comm _ _
  calc ∑ b, (∑ a ∈ S, y a * M a b) ^ 2
      ≤ ∑ b, C * ∑ a ∈ S, y a ^ 2 * M a b := sum_le_sum fun b _ => hpt b
    _ = C * ∑ a ∈ S, y a ^ 2 * ∑ b, M a b := by
        rw [← mul_sum, sum_comm]
        congr 1; exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    _ ≤ C * ∑ a ∈ S, y a ^ 2 * R :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hrow a ha) (sq_nonneg _)) hC
    _ = R * C * ∑ a ∈ S, y a ^ 2 := by rw [← sum_mul]; ring

private lemma sq_sum_eq_sum_sq_of_pairwise_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → ℝ) (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x = 0 ∨ g y = 0) :
    (∑ x ∈ S, g x) ^ 2 = ∑ x ∈ S, g x ^ 2 := by
  by_cases hex : ∃ x₀ ∈ S, g x₀ ≠ 0
  · obtain ⟨x₀, hx₀, hg₀⟩ := hex
    have hzero : ∀ x ∈ S, x ≠ x₀ → g x = 0 := fun x hx hne =>
      (h x hx x₀ hx₀ hne).resolve_right hg₀
    rw [Finset.sum_eq_single x₀ hzero (fun h0 => absurd hx₀ h0),
        Finset.sum_eq_single x₀ (fun x hx hne => by simp [hzero x hx hne]) (fun h0 => absurd hx₀ h0)]
  · push Not at hex
    rw [Finset.sum_eq_zero hex, Finset.sum_eq_zero (fun x hx => by simp [hex x hx]), zero_pow (by norm_num)]

end ElemHelpers

/-! ## 2. Nonreversing walk stochasticity and `lW` operator-norm transfer -/

section NBMatHelpers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

private lemma nbMat_rowSum (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (w : V) :
    ∑ z, SCTransport.nbMat G d j w z = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  simp_rw [SCTransport.nbMat_walk hd hdeg σ j w]
  exact Walks.walkP_sum σ (by omega) j w

private lemma nbMat_colSum (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (z : V) :
    ∑ w, SCTransport.nbMat G d j w z = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  calc ∑ w, SCTransport.nbMat G d j w z
      = ∑ w, SCTransport.nbMat G d j z w := sum_congr rfl fun w _ => by
          rw [SCTransport.nbMat_walk hd hdeg σ j w z, SCTransport.nbMat_walk hd hdeg σ j z w]
          exact Walks.walkP_symm σ j w z
    _ = 1 := nbMat_rowSum hd hdeg j z

private lemma lW_row_sum_eq (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (a : V) (T₁ T₂ : Cut V d) (J : ℕ) :
    ∑ z, lW G d a T₁ T₂ J z = ((J : ℝ) + 1) * ∑ w, qW d a T₁ T₂ w := by
  unfold lW
  rw [sum_comm]
  calc ∑ j ∈ range (J + 1), ∑ z, ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z|
      = ∑ j ∈ range (J + 1), ∑ w, qW d a T₁ T₂ w := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        have habs : ∀ z, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z| =
            qW d a T₁ T₂ w * SCTransport.nbMat G d j w z := fun z => by
          rw [abs_of_nonneg (SCCutsPre.N.p9_norm_aux.nbMat_nonneg hd hdeg j w z)]
        rw [sum_congr rfl (fun z _ => habs z), ← mul_sum, nbMat_rowSum hd hdeg j w, mul_one]
    _ = ((J : ℝ) + 1) * ∑ w, qW d a T₁ T₂ w := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

private lemma qW_le_lW (a : V) (T₁ T₂ : Cut V d) (J : ℕ) (z : V) :
    qW d a T₁ T₂ z ≤ lW G d a T₁ T₂ J z := by
  unfold lW
  have h0mem : (0 : ℕ) ∈ range (J + 1) := mem_range.2 (Nat.zero_lt_succ J)
  have hterm : qW d a T₁ T₂ z = ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d 0 w z| := by
    have hnb : ∀ w : V, |SCTransport.nbMat G d 0 w z| = if w = z then 1 else 0 := fun w => by
      simp only [SCTransport.nbMat, Matrix.one_apply]
      split_ifs <;> norm_num
    simp_rw [hnb]
    simp
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun j => ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z|)
    (fun j _ => sum_nonneg fun w _ => mul_nonneg (qW_nonneg d a T₁ T₂ w) (abs_nonneg _)) h0mem

/-- Passing from `qW` to `lW` multiplies the `2→2` operator norm by at most `J + 1` (`levels.md:187`). -/
private lemma lW_opNorm_le {Λ : Type} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (L : LabLevel V d Λ) (I : Finset Λ) (J : ℕ) (y : Λ → ℝ) :
    ∑ z, (∑ α ∈ I, y α * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) J z) ^ 2 ≤
      ((J : ℝ) + 1) ^ 2 * ∑ w, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) ^ 2 := by
  set v : V → ℝ := fun w => ∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w
  have hrew : ∀ z : V, ∑ α ∈ I, y α * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) J z =
      ∑ j ∈ range (J + 1), ∑ w, v w * SCTransport.nbMat G d j w z := by
    intro z
    simp only [lW, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [show v w * SCTransport.nbMat G d j w z =
        ∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w * SCTransport.nbMat G d j w z by
      dsimp [v]; rw [sum_mul]]
    exact sum_congr rfl fun α _ => by
      rw [abs_of_nonneg (SCCutsPre.N.p9_norm_aux.nbMat_nonneg hd hdeg j w z)]; ring
  have hcs : ∀ z : V, (∑ j ∈ range (J + 1), ∑ w, v w * SCTransport.nbMat G d j w z) ^ 2 ≤
      ((J : ℝ) + 1) * ∑ j ∈ range (J + 1), (∑ w, v w * SCTransport.nbMat G d j w z) ^ 2 := by
    intro z
    have h := sq_sum_le_card_mul_sum_sq (s := range (J + 1))
      (f := fun j => ∑ w, v w * SCTransport.nbMat G d j w z)
    rw [card_range] at h; push_cast at h; exact h
  calc ∑ z, (∑ α ∈ I, y α * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) J z) ^ 2
      = ∑ z, (∑ j ∈ range (J + 1), ∑ w, v w * SCTransport.nbMat G d j w z) ^ 2 :=
        sum_congr rfl fun z _ => by rw [hrew z]
    _ ≤ ∑ z, ((J : ℝ) + 1) * ∑ j ∈ range (J + 1), (∑ w, v w * SCTransport.nbMat G d j w z) ^ 2 :=
        sum_le_sum fun z _ => hcs z
    _ = ((J : ℝ) + 1) * ∑ j ∈ range (J + 1), ∑ z, (∑ w, v w * SCTransport.nbMat G d j w z) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ ((J : ℝ) + 1) * ∑ _j ∈ range (J + 1), ∑ w, v w ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
        have hsch := opNorm_sq_le_row_mul_col (univ : Finset V) (SCTransport.nbMat G d j)
          (SCCutsPre.N.p9_norm_aux.nbMat_nonneg hd hdeg j) zero_le_one
          (fun w _ => le_of_eq (nbMat_rowSum hd hdeg j w))
          (fun z => le_of_eq (nbMat_colSum hd hdeg j z)) v
        simpa using hsch
    _ = ((J : ℝ) + 1) ^ 2 * ∑ w, v w ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end NBMatHelpers

/-! ## 3. Cut routes, Kraft bound, distance bounds, and column sums -/

section CutRoutes

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

private lemma isCutOrPin_root_lab {x a : V} {T : Cut V d} (hT : IsCutOrPin G d x a T) :
    T.lab [] = x := by
  rcases hT with hc | hp
  · exact hc.root_lab
  · exact hp.2.2

private lemma isCutOrPin_route_mem_pfrom {x a : V} {T : Cut V d} (hT : IsCutOrPin G d x a T)
    {b : List (Fin (d + 1))} (hb : b ∈ T.P) :
    SCCutsPre.route d T b ∈ Walks.pfrom G x := by
  rcases hT with hc | ⟨_, hP, hlab⟩
  · exact SCCutsPre.route_mem_pfrom hc b (mem_union_right _ hb)
  · rw [hP, mem_singleton] at hb; subst hb
    rw [SCCutsPre.route_nil, hlab]
    exact Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩

private lemma isCutOrPin_route_injOn {x a : V} {T : Cut V d} (hT : IsCutOrPin G d x a T) :
    Set.InjOn (SCCutsPre.route d T) (T.P : Set _) := by
  rcases hT with hc | ⟨_, hP, _⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    exact SCCutsPre.N.p9_norm_aux.route_injOn hc (mem_union_right _ hb₁) (mem_union_right _ hb₂) heq
  · intro b₁ hb₁ b₂ hb₂ _
    rw [mem_coe, hP, mem_singleton] at hb₁ hb₂
    rw [hb₁, hb₂]

private lemma prefix_of_route_prefix {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {b b' : List (Fin (d + 1))}
    (hb : b ∈ T.S ∪ T.P) (hb' : b' ∈ T.S ∪ T.P)
    (h : SCCutsPre.route d T b' <+: SCCutsPre.route d T b) : b' <+: b := by
  induction b using List.reverseRecOn generalizing b' with
  | nil =>
    have hl : b'.length + 1 ≤ 0 + 1 := by simpa [SCCutsPre.length_route] using h.length_le
    have hb'0 : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hb'0]
  | append_singleton γ i ih =>
    rw [SCCutsPre.route_concat] at h
    rcases List.prefix_concat_iff.1 h with heq | hpre
    · have heq' : b' = γ ++ [i] := SCCutsPre.N.p9_norm_aux.route_injOn hT hb' hb
        (by simpa [SCCutsPre.route_concat] using heq)
      simp [heq']
    · exact (ih (mem_union_left _ (SCCutsPre.dropLast_mem_S hT hb)) hb' hpre).trans
        (List.prefix_append γ [i])

/-- Kraft inequality for a cut or explicit pin (`levels.md:82`, `Paths.lean:440`). -/
private lemma isCutOrPin_leaf_sum_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x a : V} {T : Cut V d} (hT : IsCutOrPin G d x a T) :
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ ((d : ℝ) + 1) / d := by
  classical
  rcases hT with hc | ⟨_, hP, _⟩
  · let F := T.P.image (fun b => (SCCutsPre.route d T b).reverse)
    have hinj : Set.InjOn (fun b => (SCCutsPre.route d T b).reverse) (T.P : Set _) :=
      fun b₁ hb₁ b₂ hb₂ heq =>
        isCutOrPin_route_injOn (Or.inl hc) hb₁ hb₂ (List.reverse_injective heq)
    have hF : ∀ l ∈ F, l ∈ CriticalCounting.HardCore.Geometry.SP G ∧ l.getLast? = some x := by
      intro l hl
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hl
      obtain ⟨hhead, hnd, hchain⟩ := Walks.mem_pfrom.1 (SCCutsPre.route_mem_pfrom hc b (mem_union_right _ hb))
      have hne : (SCCutsPre.route d T b).reverse ≠ [] := by
        intro h; have := SCCutsPre.length_route T b
        rw [List.reverse_eq_nil_iff.1 h] at this; simp at this
      exact ⟨CriticalCounting.HardCore.Geometry.mem_SP.2
        ⟨hne, List.nodup_reverse.2 hnd, List.isChain_reverse.2 (hchain.imp fun _ _ h => h.symm)⟩,
        by simpa using hhead⟩
    have hpf : ∀ l ∈ F, ∀ l' ∈ F, l <:+ l' → l = l' := by
      intro l hl l' hl' hs
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hl
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hl'
      have hpre' : b <+: b' := prefix_of_route_prefix hc
        (mem_union_right _ hb') (mem_union_right _ hb) (List.reverse_suffix.1 hs)
      by_contra hne
      have hne' : b ≠ b' := fun h => hne (by rw [h])
      have hb'ne : b' ≠ [] := fun h => by subst h; exact hne' (List.prefix_nil.1 hpre')
      have hsplit : b' = b'.dropLast ++ [b'.getLast hb'ne] := (List.dropLast_append_getLast hb'ne).symm
      have hpre_dl : b <+: b'.dropLast := by
        rw [hsplit] at hpre'
        exact (List.prefix_concat_iff.1 hpre').resolve_left (fun h => hne' (h.trans hsplit.symm))
      have hbS : b ∈ T.S := SCCutsPre.prefix_mem_S hc b'.dropLast
        (hc.par_mem b' (mem_union_right _ hb') hb'ne) b hpre_dl
      exact Finset.disjoint_left.1 hc.disj hbS hb
    calc ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length
        = ∑ l ∈ F, CriticalCounting.HardCore.Geometry.wt d l := by
          dsimp [F]; rw [Finset.sum_image hinj]
          exact sum_congr rfl fun b _ => by
            simp [CriticalCounting.HardCore.Geometry.wt, SCCutsPre.length_route, inv_pow]
      _ ≤ ((d : ℝ) + 1) / d :=
          CriticalCounting.HardCore.Geometry.sum_wt_le_of_prefixFree hd hdeg x F hF hpf
  · rw [hP, sum_singleton, List.length_nil, pow_zero]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [le_div_iff₀ hd0]; linarith

private lemma qW_row_sum_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x a : V} {T₁ T₂ : Cut V d} (hT₁ : IsCutOrPin G d x a T₁)
    (hT₂ : SCCutsPre.IsCut G d x (some a) T₂) :
    ∑ z, qW d a T₁ T₂ z ≤ 2 * (((d : ℝ) + 1) / d) := by
  classical
  have hfib : ∀ T : Cut V d,
      ∑ z, ∑ b ∈ T.P.filter (fun b => T.lab b = z), ((d : ℝ)⁻¹) ^ b.length =
        ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length := fun T => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := T.lab) (t := (univ : Finset V))
      (fun _ _ => mem_univ _)]
  calc ∑ z, qW d a T₁ T₂ z
      ≤ ∑ z, ((∑ b ∈ T₁.P.filter (fun b => T₁.lab b = z), ((d : ℝ)⁻¹) ^ b.length) +
          ∑ b ∈ T₂.P.filter (fun b => T₂.lab b = z), ((d : ℝ)⁻¹) ^ b.length) :=
        sum_le_sum fun z _ => by unfold qW; split_ifs <;> [positivity; exact le_rfl]
    _ = (∑ b ∈ T₁.P, ((d : ℝ)⁻¹) ^ b.length) + ∑ b ∈ T₂.P, ((d : ℝ)⁻¹) ^ b.length := by
        rw [sum_add_distrib, hfib, hfib]
    _ ≤ ((d : ℝ) + 1) / d + ((d : ℝ) + 1) / d :=
        add_le_add (isCutOrPin_leaf_sum_le (by omega) hdeg hT₁)
          (isCutOrPin_leaf_sum_le (by omega) hdeg (Or.inl hT₂))
    _ = 2 * (((d : ℝ) + 1) / d) := by ring

/-- Every vertex on a leaf route of `T` has graph distance at most `b.length` from the root. -/
private lemma edist_le_of_mem_route {x a : V} {T : Cut V d} (hT : IsCutOrPin G d x a T)
    {b : List (Fin (d + 1))} (hb : b ∈ T.P) {v : V} (hv : v ∈ SCCutsPre.route d T b) :
    G.edist x v ≤ (b.length : ℕ∞) := by
  obtain ⟨hhead, -, hchain⟩ := Walks.mem_pfrom.1 (isCutOrPin_route_mem_pfrom hT hb)
  have hne : SCCutsPre.route d T b ≠ [] := by
    intro h; have := SCCutsPre.length_route T b; rw [h] at this; simp at this
  let w := SimpleGraph.Walk.ofSupport (SCCutsPre.route d T b) hne hchain
  have hv' : v ∈ w.support := by simpa [w] using hv
  have hstart : (SCCutsPre.route d T b).head hne = x := by
    rw [List.head?_eq_some_head hne] at hhead; exact Option.some.inj hhead
  calc G.edist x v = G.edist ((SCCutsPre.route d T b).head hne) v := by rw [hstart]
    _ ≤ ((w.takeUntil v hv').length : ℕ∞) := SimpleGraph.edist_le _
    _ ≤ (w.length : ℕ∞) := by exact_mod_cast w.length_takeUntil_le_length hv'
    _ = (b.length : ℕ∞) := by
        rw [show w.length = (SCCutsPre.route d T b).length - 1 from
          SimpleGraph.Walk.length_ofSupport hne hchain, SCCutsPre.length_route]; simp

/-- Nonzero `qW` entry implies graph distance at most `C₁ l` from the center. -/
private lemma edist_le_of_qW_ne_zero {K l : ℕ} {ct C0 C1 : ℝ} {a : V} {T₁ T₂ : Cut V d}
    (hpair : TreePairOK G d K ct C0 C1 l a T₁ T₂) {z : V} (hz : qW d a T₁ T₂ z ≠ 0) :
    ∃ k : ℕ, (k : ℝ) ≤ C1 * l ∧ G.edist (T₂.lab []) z ≤ (k : ℕ∞) := by
  rcases hpair with ⟨_, hT₁, hT₂, _, _, _, _, hw₁, hw₂⟩
  unfold qW at hz
  split_ifs at hz with hza
  · exact absurd rfl hz
  · have hne : (T₁.P.filter (fun b => T₁.lab b = z)).Nonempty ∨
        (T₂.P.filter (fun b => T₂.lab b = z)).Nonempty := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at hz
      simp at hz
    rcases hne with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨hbP, hbz⟩ := mem_filter.1 hb
      refine ⟨b.length, (hw₁.1 b hbP).2, edist_le_of_mem_route hT₁ hbP ?_⟩
      exact SCCutsPre.mem_route.2 ⟨b, List.prefix_refl b, hbz⟩
    · obtain ⟨hbP, hbz⟩ := mem_filter.1 hb
      refine ⟨b.length, (hw₂.1 b hbP).2, edist_le_of_mem_route (Or.inl hT₂) hbP ?_⟩
      exact SCCutsPre.mem_route.2 ⟨b, List.prefix_refl b, hbz⟩

/-- Column sum of one frontier across a fixed `(list, slab, short)` class (`levels.md:82`). -/
private lemma class_frontier_col_sum_le {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (P : LabGeom) (l : ℕ) (L : LabLevel V d Λ)
    (T : Λ → Cut V d) (S : Finset Λ)
    (hctr : ∀ α ∈ S, IsCutOrPin G d (L.ctr α) (L.aPre α) (T α))
    (hwin : ∀ α ∈ S, ∀ b ∈ (T α).P, (b.length : ℝ) ≤ P.C1 * l)
    (hMctr : ∀ u : V, (S.filter (fun α => L.ctr α = u)).card ≤ P.Mctr) (w : V) :
    ∑ α ∈ S, ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w), ((d : ℝ)⁻¹) ^ b.length ≤
      (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) * ((⌈P.C1 * l⌉₊ : ℝ) + 1) := by
  classical
  set U := ⌈P.C1 * l⌉₊
  have hlen : ∀ α ∈ S, ∀ b ∈ (T α).P.filter (fun b => (T α).lab b = w), b.length ∈ range (U + 1) := by
    intro α hα b hb
    rw [mem_range]
    have h1 : (b.length : ℝ) ≤ (U : ℝ) := (hwin α hα b (mem_filter.1 hb).1).trans (Nat.le_ceil _)
    have h2 : b.length ≤ U := by exact_mod_cast h1
    omega
  -- Reorder by leaf length `s ∈ range (U + 1)`
  have hstep : ∀ s ∈ range (U + 1),
      ∑ α ∈ S, ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w ∧ b.length = s),
          ((d : ℝ)⁻¹) ^ b.length ≤ (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) := by
    intro s _
    set F : Finset (Σ _ : Λ, List (Fin (d + 1))) :=
      S.sigma fun α => (T α).P.filter (fun b => (T α).lab b = w ∧ b.length = s)
    set Ps : Finset (List V) := (Walks.pfrom G w).filter (fun ρ => ρ.length = s + 1)
    let φ : (Σ _ : Λ, List (Fin (d + 1))) → List V := fun x => (SCCutsPre.route d (T x.1) x.2).reverse
    have hmaps : ∀ x ∈ F, φ x ∈ Ps := by
      rintro ⟨α, b⟩ hx
      rw [mem_sigma, mem_filter] at hx
      obtain ⟨hα, hbP, hbw, hbs⟩ := hx
      obtain ⟨hhead, hnd, hchain⟩ := Walks.mem_pfrom.1 (isCutOrPin_route_mem_pfrom (hctr α hα) hbP)
      refine mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨?_, List.nodup_reverse.2 hnd,
        List.isChain_reverse.2 (hchain.imp fun _ _ h => h.symm)⟩, ?_⟩
      · dsimp [φ]; rw [List.head?_reverse, SCCutsPre.route_getLast?, hbw]
      · dsimp [φ]; rw [List.length_reverse, SCCutsPre.length_route, hbs]
    have hfib : ∀ ρ ∈ Ps, (F.filter (fun x => φ x = ρ)).card ≤ P.Mctr := by
      intro ρ hρ
      have hmap_ctr : ∀ x ∈ F.filter (fun x => φ x = ρ), x.1 ∈ S.filter (fun α => L.ctr α = ρ.getLastD w) := by
        rintro ⟨α, b⟩ hx
        obtain ⟨hxF, hφ⟩ := mem_filter.1 hx
        rw [mem_sigma, mem_filter] at hxF
        obtain ⟨hα, hbP, _, _⟩ := hxF
        refine mem_filter.2 ⟨hα, ?_⟩
        obtain ⟨hhead, -, -⟩ := Walks.mem_pfrom.1 (isCutOrPin_route_mem_pfrom (hctr α hα) hbP)
        have hlast : ρ.getLast? = some (L.ctr α) := by
          rw [← hφ]; dsimp [φ]; rw [List.getLast?_reverse]; exact hhead
        rw [List.getLastD_eq_getLast?, hlast]; rfl
      have hinj_fst : Set.InjOn (fun x : (Σ _ : Λ, List (Fin (d + 1))) => x.1)
          ((F.filter (fun x => φ x = ρ) : Finset _) : Set _) := by
        rintro ⟨α₁, b₁⟩ hx₁ ⟨α₂, b₂⟩ hx₂ heq
        dsimp at heq; subst heq
        obtain ⟨hx₁F, hφ₁⟩ := mem_filter.1 hx₁
        obtain ⟨hx₂F, hφ₂⟩ := mem_filter.1 hx₂
        rw [mem_sigma, mem_filter] at hx₁F hx₂F
        have hreq : SCCutsPre.route d (T α₁) b₁ = SCCutsPre.route d (T α₁) b₂ :=
          List.reverse_injective (hφ₁.trans hφ₂.symm)
        have hbeq : b₁ = b₂ := isCutOrPin_route_injOn (hctr α₁ hx₁F.1) hx₁F.2.1 hx₂F.2.1 hreq
        subst hbeq; rfl
      exact (Finset.card_le_card_of_injOn _ hmap_ctr hinj_fst).trans (hMctr _)
    have hcard : F.card ≤ P.Mctr * Ps.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ ρ ∈ Ps, (F.filter (fun x => φ x = ρ)).card
          ≤ ∑ _ρ ∈ Ps, P.Mctr := sum_le_sum hfib
        _ = P.Mctr * Ps.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hPs : (Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ s ≤ ((d : ℝ) + 1) / d := by
      have h := SCPathCount.N1CAAux.sum_pfrom_len_le (G := G) (d := d) (by omega) hdeg w s
      have heq : ∑ ρ ∈ Ps, Walks.wd d ρ = (Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ s := by
        calc ∑ ρ ∈ Ps, Walks.wd d ρ
            = ∑ _ρ ∈ Ps, ((d : ℝ)⁻¹) ^ s := sum_congr rfl fun ρ hρ => by
                simp [Walks.wd, (mem_filter.1 hρ).2]
          _ = (Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ s := by rw [sum_const, nsmul_eq_mul]
      rwa [← heq]
    calc ∑ α ∈ S, ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w ∧ b.length = s), ((d : ℝ)⁻¹) ^ b.length
        = ∑ x ∈ F, ((d : ℝ)⁻¹) ^ s := by
          rw [Finset.sum_sigma]
          refine sum_congr rfl fun α _ => sum_congr rfl fun b hb => ?_
          rw [(mem_filter.1 hb).2.2]
      _ = (F.card : ℝ) * ((d : ℝ)⁻¹) ^ s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((P.Mctr * Ps.card : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (P.Mctr : ℝ) * ((Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ s) := by push_cast; ring
      _ ≤ (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) :=
          mul_le_mul_of_nonneg_left hPs (Nat.cast_nonneg _)
  have hsplit : ∀ α ∈ S,
      ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w), ((d : ℝ)⁻¹) ^ b.length =
        ∑ s ∈ range (U + 1),
          ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w ∧ b.length = s), ((d : ℝ)⁻¹) ^ b.length := by
    intro α hα
    rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (hlen α hα)]
    refine sum_congr rfl fun s _ => sum_congr ?_ fun _ _ => rfl
    ext b; simp [and_assoc]
  calc ∑ α ∈ S, ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w), ((d : ℝ)⁻¹) ^ b.length
      = ∑ s ∈ range (U + 1), ∑ α ∈ S,
          ∑ b ∈ (T α).P.filter (fun b => (T α).lab b = w ∧ b.length = s), ((d : ℝ)⁻¹) ^ b.length := by
        rw [sum_congr rfl hsplit, sum_comm]
    _ ≤ ∑ _s ∈ range (U + 1), (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) := sum_le_sum hstep
    _ = (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) * ((U : ℝ) + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Full-system column sum of `qW` (`levels.md:82`, using `P.nList`, `P.Mctr`, `P.Mslab`). -/
private lemma full_qW_col_sum_le {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (P : LabGeom) (C2t l : ℕ) (Zc : ℝ) (L : LabLevel V d Λ)
    (hLok : LabLevelOK G d P C2t l Zc L) (w : V) :
    ∑ α : Λ, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w ≤
      (P.nList : ℝ) * (1 + (P.Mslab : ℝ)) *
        (2 * (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) * ((⌈P.C1 * l⌉₊ : ℝ) + 1)) := by
  classical
  set Bcls : ℝ := 2 * (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) * ((⌈P.C1 * l⌉₊ : ℝ) + 1)
  have hBcls0 : 0 ≤ Bcls := by dsimp [Bcls]; positivity
  -- Bound a single `(j, R, b)` class
  have hcls : ∀ (j R : ℕ) (b : Bool),
      ∑ α ∈ univ.filter (fun α => L.lst α = j ∧ L.slab α = R ∧ L.sh α = b),
        qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w ≤ Bcls := by
    intro j R b
    set S := univ.filter (fun α => L.lst α = j ∧ L.slab α = R ∧ L.sh α = b)
    have hM : ∀ u : V, (S.filter (fun α => L.ctr α = u)).card ≤ P.Mctr := fun u => by
      have hsub : S.filter (fun α => L.ctr α = u) ⊆
          univ.filter (fun α => L.lst α = j ∧ L.slab α = R ∧ L.sh α = b ∧ L.ctr α = u) := by
        intro α hα; simp only [S, mem_filter, mem_univ, true_and] at hα ⊢
        exact ⟨hα.1.1, hα.1.2.1, hα.1.2.2, hα.2⟩
      exact (card_le_card hsub).trans (hLok.2.2.2.2.2.2.2.1 j R b u)
    have h1 := class_frontier_col_sum_le hd hdeg P l L L.T₁ S
      (fun α _ => by rw [hLok.2.2.1 α]; exact (hLok.2.2.2.1 α).2.1)
      (fun α _ γ hγ => ((hLok.2.2.2.1 α).2.2.2.2.2.2.2.1.1 γ hγ).2) hM w
    have h2 := class_frontier_col_sum_le hd hdeg P l L L.T₂ S
      (fun α _ => by rw [hLok.2.2.1 α]; exact Or.inl (hLok.2.2.2.1 α).2.2.1)
      (fun α _ γ hγ => ((hLok.2.2.2.1 α).2.2.2.2.2.2.2.2.1 γ hγ).2) hM w
    calc ∑ α ∈ S, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w
        ≤ ∑ α ∈ S, ((∑ γ ∈ (L.T₁ α).P.filter (fun γ => (L.T₁ α).lab γ = w), ((d : ℝ)⁻¹) ^ γ.length) +
            ∑ γ ∈ (L.T₂ α).P.filter (fun γ => (L.T₂ α).lab γ = w), ((d : ℝ)⁻¹) ^ γ.length) :=
          sum_le_sum fun α _ => by unfold qW; split_ifs <;> [positivity; exact le_rfl]
      _ = (∑ α ∈ S, ∑ γ ∈ (L.T₁ α).P.filter (fun γ => (L.T₁ α).lab γ = w), ((d : ℝ)⁻¹) ^ γ.length) +
          ∑ α ∈ S, ∑ γ ∈ (L.T₂ α).P.filter (fun γ => (L.T₂ α).lab γ = w), ((d : ℝ)⁻¹) ^ γ.length :=
          sum_add_distrib
      _ ≤ Bcls := by dsimp [Bcls]; linarith
  -- Partition `univ : Finset Λ` by `L.lst α ∈ range P.nList`
  rw [← Finset.sum_fiberwise_of_maps_to (g := L.lst) (t := range P.nList)
    (fun α _ => mem_range.2 (hLok.2.1 α))]
  calc ∑ j ∈ range P.nList, ∑ α ∈ univ.filter (fun α => L.lst α = j),
          qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w
      ≤ ∑ _j ∈ range P.nList, (1 + (P.Mslab : ℝ)) * Bcls := by
        refine sum_le_sum fun j _ => ?_
        -- Split by `L.sh α = true` vs `false`
        set Jt := (univ.filter (fun α => L.lst α = j)).filter (fun α => L.sh α = true)
        set Jf := (univ.filter (fun α => L.lst α = j)).filter (fun α => L.sh α = false)
        have hpart : ∑ α ∈ univ.filter (fun α => L.lst α = j), qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w =
            (∑ α ∈ Jt, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) +
            ∑ α ∈ Jf, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w := by
          rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun α => L.lst α = j))
            (fun α => L.sh α = true)]
          congr 1; refine sum_congr ?_ fun _ _ => rfl
          ext α; simp [Jf]
        rw [hpart]
        -- Short part: all have `L.slab α = l`
        have hshort : ∑ α ∈ Jt, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w ≤ Bcls := by
          have hsub : Jt ⊆ univ.filter (fun α => L.lst α = j ∧ L.slab α = l ∧ L.sh α = true) := by
            intro α hα
            simp only [Jt, mem_filter, mem_univ, true_and] at hα ⊢
            exact ⟨hα.1, hLok.2.2.2.2.1 α hα.2, hα.2⟩
          exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => qW_nonneg _ _ _ _ _).trans
            (hcls j l true)
        -- Regular part: at most `P.Mslab` slabs have a nonzero entry at `w`
        set Ract := (univ.image L.slab).filter (fun R =>
          ∃ α : Λ, L.lst α = j ∧ L.slab α = R ∧ L.sh α = false ∧
            w ∈ SC.Phi.Geo3.ballLv G (L.ctr α) ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊)
        have hreg : ∑ α ∈ Jf, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w ≤ (P.Mslab : ℝ) * Bcls := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := L.slab) (t := univ.image L.slab)
            (fun α _ => mem_image_of_mem L.slab (mem_univ α))]
          have hzero : ∀ R ∈ univ.image L.slab, R ∉ Ract →
              ∑ α ∈ Jf.filter (fun α => L.slab α = R), qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w = 0 := by
            intro R hR hnot
            refine sum_eq_zero fun α hα => ?_
            by_contra hq
            obtain ⟨hαJf, hαR⟩ := mem_filter.1 hα
            obtain ⟨hαj, hαsh⟩ := mem_filter.1 hαJf
            obtain ⟨k, hk, hed⟩ := edist_le_of_qW_ne_zero (hLok.2.2.2.1 α) hq
            have hk_le : k ≤ ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊ := by
              have h1 : (k : ℝ) ≤ (P.C1 + (C2t : ℝ)) * (l : ℝ) := by
                have : (0 : ℝ) ≤ (C2t : ℝ) * (l : ℝ) := by positivity
                linarith
              exact_mod_cast h1.trans (Nat.le_ceil _)
            have hball : w ∈ SC.Phi.Geo3.ballLv G (L.ctr α) ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊ := by
              change G.edist (L.ctr α) w ≤ _
              rw [hLok.2.2.1 α]
              exact hed.trans (by exact_mod_cast hk_le)
            exact hnot (mem_filter.2 ⟨hR, α, (mem_filter.1 hαj).2, hαR, hαsh, hball⟩)
          rw [← Finset.sum_subset (filter_subset _ _) hzero]
          calc ∑ R ∈ Ract, ∑ α ∈ Jf.filter (fun α => L.slab α = R),
                  qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w
              ≤ ∑ _R ∈ Ract, Bcls := by
                refine sum_le_sum fun R _ => ?_
                have hsub : Jf.filter (fun α => L.slab α = R) ⊆
                    univ.filter (fun α => L.lst α = j ∧ L.slab α = R ∧ L.sh α = false) := by
                  intro α hα; simp only [Jf, mem_filter, mem_univ, true_and] at hα ⊢
                  exact ⟨hα.1.1, hα.2, hα.1.2⟩
                exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => qW_nonneg _ _ _ _ _).trans
                  (hcls j R false)
            _ = (Ract.card : ℝ) * Bcls := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (P.Mslab : ℝ) * Bcls := mul_le_mul_of_nonneg_right
                (by exact_mod_cast hLok.2.2.2.2.2.2.2.2.1 j w) hBcls0
        linarith
    _ = (P.nList : ℝ) * (1 + (P.Mslab : ℝ)) * Bcls := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

end CutRoutes

/-! ## 4. Tree ball, ancestor-splitting LCA lemma, and operator norm -/

section TreeBall

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An acyclic induced metric ball is a tree (`levels.md:187`). -/
private lemma isTree_ballLv (G : SimpleGraph V) (c : V) (rad : ℕ)
    (hacyc : (G.induce (SC.Phi.Geo3.ballLv G c rad)).IsAcyclic) :
    (G.induce (SC.Phi.Geo3.ballLv G c rad)).IsTree := by
  let B := SC.Phi.Geo3.ballLv G c rad
  have hcB : c ∈ B := by change G.edist c c ≤ _; simp
  have hreach : ∀ u : B, (G.induce B).Reachable ⟨c, hcB⟩ u := by
    intro u
    have hu : G.edist c u.1 ≤ (rad : ℕ∞) := u.2
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu)
    have hmem : ∀ v ∈ p.support, v ∈ B := by
      intro v hv
      change G.edist c v ≤ (rad : ℕ∞)
      calc G.edist c v ≤ ((p.takeUntil v hv).length : ℕ∞) := SimpleGraph.edist_le _
        _ ≤ (p.length : ℕ∞) := by exact_mod_cast p.length_takeUntil_le_length hv
        _ ≤ (rad : ℕ∞) := hp.symm ▸ hu
    exact ⟨p.induce B hmem⟩
  have : Nonempty B := ⟨⟨c, hcB⟩⟩
  refine ⟨⟨fun u v => (hreach u).symm.trans (hreach v)⟩, hacyc⟩

/-- Unique-path LCA splitting on a tree (`levels.md:187`): every simple path of length `s` splits at
an ancestor at height `a` above `u` and `s - a` above `z`. -/
private lemma tree_lca_split {W : Type} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    (r₀ : W) (tPath : ∀ x : W, T.Walk r₀ x) (htPath : ∀ x, (tPath x).IsPath)
    {u z : W} (p : T.Walk u z) (hp : p.IsPath) :
    ∃ (a : ℕ) (w : W), a ≤ p.length ∧
      a ≤ (tPath u).length ∧ (tPath u).getVert ((tPath u).length - a) = w ∧
      p.length - a ≤ (tPath z).length ∧ (tPath z).getVert ((tPath z).length - (p.length - a)) = w := by
  classical
  let P : W → Bool := fun v => decide (v ∈ (tPath z).support)
  let L : List W := (tPath u).support.filter P
  have hr₀L : r₀ ∈ L := by
    simp [L, P, SimpleGraph.Walk.start_mem_support]
  have hLne : L ≠ [] := List.ne_nil_of_mem hr₀L
  let w : W := L.getLast hLne
  have hwL : w ∈ L := List.getLast_mem hLne
  have hwu : w ∈ (tPath u).support := (List.mem_filter.1 hwL).1
  have hwz : w ∈ (tPath z).support := of_decide_eq_true (List.mem_filter.1 hwL).2
  let p1 : T.Walk r₀ w := (tPath u).takeUntil w hwu
  let p2 : T.Walk w u := (tPath u).dropUntil w hwu
  let q1 : T.Walk r₀ w := (tPath z).takeUntil w hwz
  let q2 : T.Walk w z := (tPath z).dropUntil w hwz
  have hp2_path : p2.IsPath := (htPath u).dropUntil hwu
  have hq2_path : q2.IsPath := (htPath z).dropUntil hwz
  -- No vertex strictly after `w` on `p2` belongs to `(tPath z).support`
  have hdisj_tail : ∀ v ∈ p2.support.tail, v ∉ (tPath z).support := by
    intro v hv hvz
    have hsupp_eq : (tPath u).support = p1.support.dropLast ++ (w :: p2.support.tail) := by
      have h1 : (p1.append p2).support = p1.support.dropLast ++ p2.support :=
        SimpleGraph.Walk.support_append_eq_support_dropLast_append p1 p2
      rw [SimpleGraph.Walk.take_spec (tPath u) hwu] at h1
      rw [← SimpleGraph.Walk.cons_tail_support p2] at h1
      exact h1
    have hL_eq : L = (p1.support.dropLast.filter P) ++ (w :: p2.support.tail.filter P) := by
      dsimp [L]; rw [hsupp_eq, List.filter_append, List.filter_cons,
        if_pos (decide_eq_true hwz)]
    have hBne : p2.support.tail.filter P ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨hv, decide_eq_true hvz⟩)
    have hlast1 : w = (w :: p2.support.tail.filter P).getLast (List.cons_ne_nil _ _) := by
      have hq : L.getLast? = (w :: p2.support.tail.filter P).getLast? := by
        rw [hL_eq]
        exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
      rw [List.getLast?_eq_some_getLast hLne,
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hq
      exact Option.some.inj hq
    have hlast2 : (w :: p2.support.tail.filter P).getLast (List.cons_ne_nil _ _) =
        (p2.support.tail.filter P).getLast hBne := List.getLast_cons hBne
    have hw_tail : w ∈ p2.support.tail := by
      have hm : (p2.support.tail.filter P).getLast hBne ∈ p2.support.tail.filter P :=
        List.getLast_mem hBne
      rw [← hlast2, ← hlast1] at hm
      exact (List.mem_filter.1 hm).1
    have hnd : (w :: p2.support.tail).Nodup := by
      rw [SimpleGraph.Walk.cons_tail_support p2]; exact hp2_path.support_nodup
    exact (List.nodup_cons.1 hnd).1 hw_tail
  -- Hence `p2.reverse.append q2` is a simple path from `u` to `z`
  have hpath : (p2.reverse.append q2).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hp2_path.reverse.support_nodup, hq2_path.support_nodup.tail, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxp2 : x ∈ p2.support := by simpa [SimpleGraph.Walk.support_reverse] using hx
    have hxq2 : x ∈ q2.support := List.mem_of_mem_tail hy
    have hxqz : x ∈ (tPath z).support :=
      SimpleGraph.Walk.support_dropUntil_subset_support _ hwz hxq2
    rw [← SimpleGraph.Walk.cons_tail_support p2, List.mem_cons] at hxp2
    rcases hxp2 with rfl | hx_tail
    · have hnd : (w :: q2.support.tail).Nodup := by
        rw [SimpleGraph.Walk.cons_tail_support q2]; exact hq2_path.support_nodup
      exact (List.nodup_cons.1 hnd).1 hy
    · exact hdisj_tail x hx_tail hxqz
  -- By path uniqueness in the tree `T`, `p = p2.reverse.append q2`
  have hpeq : p = p2.reverse.append q2 :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u z).elim ⟨p, hp⟩ ⟨_, hpath⟩)
  have hplen : p.length = p2.length + q2.length := by
    rw [hpeq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  have hulen : (tPath u).length = p1.length + p2.length := by
    have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (tPath u) hwu)
    rw [SimpleGraph.Walk.length_append] at this; exact this.symm
  have hzlen : (tPath z).length = q1.length + q2.length := by
    have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (tPath z) hwz)
    rw [SimpleGraph.Walk.length_append] at this; exact this.symm
  refine ⟨p2.length, w, by omega, by omega, ?_, by omega, ?_⟩
  · rw [show (tPath u).length - p2.length = p1.length by omega]
    exact (tPath u).getVert_length_takeUntil hwu
  · rw [show p.length - p2.length = q2.length by omega,
        show (tPath z).length - q2.length = q1.length by omega]
    exact (tPath z).getVert_length_takeUntil hwz

private lemma walk_getLast?_support {W : Type} {T : SimpleGraph W} {u v : W} (p : T.Walk u v) :
    p.support.getLast? = some v := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    rw [SimpleGraph.Walk.support_cons, List.getLast?_cons, ih]
    simp

/-- Ancestor fiber count on an acyclic ball (`levels.md:187`, via `SCPathCount.N1CAAux.sum_pfrom_len_le`). -/
private lemma ancOpt_fiber_card_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (c : V) (rad : ℕ)
    [Fintype (SC.Phi.Geo3.ballLv G c rad)]
    (r₀ : SC.Phi.Geo3.ballLv G c rad)
    (tPath : ∀ x : SC.Phi.Geo3.ballLv G c rad, (G.induce (SC.Phi.Geo3.ballLv G c rad)).Walk r₀ x)
    (htPath : ∀ x, (tPath x).IsPath) (k : ℕ) (w : SC.Phi.Geo3.ballLv G c rad) :
    (((univ : Finset (SC.Phi.Geo3.ballLv G c rad)).filter (fun x =>
        k ≤ (tPath x).length ∧ (tPath x).getVert ((tPath x).length - k) = w)).card : ℝ) ≤
      ((d : ℝ) + 1) / d * (d : ℝ) ^ k := by
  classical
  let B := SC.Phi.Geo3.ballLv G c rad
  set F : Finset B := univ.filter (fun x =>
    k ≤ (tPath x).length ∧ (tPath x).getVert ((tPath x).length - k) = w)
  set Ps : Finset (List V) := (Walks.pfrom G w.1).filter (fun ρ => ρ.length = k + 1)
  let φ : B → List V := fun x => ((tPath x).support.drop ((tPath x).length - k)).map Subtype.val
  have hmaps : ∀ x ∈ F, φ x ∈ Ps := by
    intro x hx
    obtain ⟨hk, hanc⟩ := (mem_filter.1 hx).2
    set p := tPath x with hp
    change k ≤ p.length at hk
    set m := p.length - k
    have hmlen : m < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hlen : (φ x).length = k + 1 := by
      dsimp [φ]; rw [← hp, List.length_map, List.length_drop, SimpleGraph.Walk.length_support]; omega
    have hhead : (φ x).head? = some w.1 := by
      dsimp [φ]
      rw [← hp, List.head?_map, List.head?_drop, List.getElem?_eq_getElem hmlen,
          ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      exact congrArg Subtype.val hanc
    have hnd : (φ x).Nodup :=
      List.Nodup.map Subtype.val_injective
        ((htPath x).support_nodup.sublist (List.drop_sublist _ _))
    have hch : (φ x).IsChain G.Adj := by
      have hc1 : (p.support.drop m).IsChain (G.induce B).Adj := p.isChain_adj_support.drop m
      exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hc1
    exact mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨hhead, hnd, hch⟩, hlen⟩
  have hinj : Set.InjOn φ (F : Set B) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hlast : ∀ x ∈ F, (φ x).getLast? = some x.1 := by
      intro x hx
      obtain ⟨hk, _⟩ := (mem_filter.1 hx).2
      dsimp [φ]
      rw [List.getLast?_map, List.getLast?_drop,
        if_neg (by rw [SimpleGraph.Walk.length_support]; omega),
        walk_getLast?_support]
      rfl
    have h1 := hlast x₁ hx₁
    have h2 := hlast x₂ hx₂
    rw [heq] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  have hcard : F.card ≤ Ps.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hPs : (Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ k ≤ ((d : ℝ) + 1) / d := by
    have h := SCPathCount.N1CAAux.sum_pfrom_len_le (G := G) (d := d) (by omega) hdeg w.1 k
    have heq : ∑ ρ ∈ Ps, Walks.wd d ρ = (Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
      calc ∑ ρ ∈ Ps, Walks.wd d ρ
          = ∑ _ρ ∈ Ps, ((d : ℝ)⁻¹) ^ k := sum_congr rfl fun ρ hρ => by
              simp [Walks.wd, (mem_filter.1 hρ).2]
        _ = (Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ k := by rw [sum_const, nsmul_eq_mul]
    rwa [← heq]
  calc (F.card : ℝ) ≤ (Ps.card : ℝ) := by exact_mod_cast hcard
    _ = ((Ps.card : ℝ) * ((d : ℝ)⁻¹) ^ k) * (d : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow, mul_one]
    _ ≤ (((d : ℝ) + 1) / d) * (d : ℝ) ^ k := mul_le_mul_of_nonneg_right hPs (by positivity)

/-- Operator norm of `U_a * U_bᵀ` for partial ancestor maps `φ, ψ : W → Option W` (`levels.md:187`). -/
private lemma ancOpt_kernel_opNorm {W : Type*} [Fintype W] [DecidableEq W]
    (φ ψ : W → Option W) {Ca Cb : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hφ : ∀ w : W, ((univ.filter (fun u => φ u = some w)).card : ℝ) ≤ Ca)
    (hψ : ∀ w : W, ((univ.filter (fun z => ψ z = some w)).card : ℝ) ≤ Cb)
    (f : W → ℝ) :
    ∑ z : W, (∑ u : W, f u * (if ∃ w, φ u = some w ∧ ψ z = some w then (1 : ℝ) else 0)) ^ 2 ≤
      Ca * Cb * ∑ u : W, f u ^ 2 := by
  classical
  set h : W → ℝ := fun w => ∑ u ∈ univ.filter (fun u => φ u = some w), f u
  have h1 : ∀ z : W,
      ∑ u : W, f u * (if ∃ w, φ u = some w ∧ ψ z = some w then (1 : ℝ) else 0) =
        match ψ z with | none => 0 | some w => h w := by
    intro z
    cases hψz : ψ z with
    | none =>
      refine sum_eq_zero fun u _ => ?_
      simp
    | some w =>
      dsimp [h]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext u; simp
  have hsum_z : ∑ z : W, (match ψ z with | none => 0 | some w => h w) ^ 2 ≤
      Cb * ∑ w : W, h w ^ 2 := by
    have hrew : ∑ z : W, (match ψ z with | none => 0 | some w => h w) ^ 2 =
        ∑ w : W, ((univ.filter (fun z => ψ z = some w)).card : ℝ) * h w ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := (univ : Finset (Option W)))
        (fun _ _ => mem_univ _)]
      rw [Fintype.sum_option]
      have hnone : ∑ z ∈ univ.filter (fun z => ψ z = none),
          (match ψ z with | none => (0 : ℝ) | some w => h w) ^ 2 = 0 :=
        sum_eq_zero fun z hz => by rw [(mem_filter.1 hz).2]; simp
      rw [hnone, zero_add]
      refine sum_congr rfl fun w _ => ?_
      calc ∑ z ∈ univ.filter (fun z => ψ z = some w),
              (match ψ z with | none => (0 : ℝ) | some w' => h w') ^ 2
          = ∑ _z ∈ univ.filter (fun z => ψ z = some w), h w ^ 2 :=
            sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
        _ = ((univ.filter (fun z => ψ z = some w)).card : ℝ) * h w ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
    rw [hrew, mul_sum]
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hψ w) (sq_nonneg _)
  have hsum_w : ∑ w : W, h w ^ 2 ≤ Ca * ∑ u : W, f u ^ 2 := by
    have hw : ∀ w : W, h w ^ 2 ≤ Ca * ∑ u ∈ univ.filter (fun u => φ u = some w), f u ^ 2 := by
      intro w
      calc h w ^ 2
          ≤ ((univ.filter (fun u => φ u = some w)).card : ℝ) *
              ∑ u ∈ univ.filter (fun u => φ u = some w), f u ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ Ca * ∑ u ∈ univ.filter (fun u => φ u = some w), f u ^ 2 :=
            mul_le_mul_of_nonneg_right (hφ w) (sum_nonneg fun _ _ => sq_nonneg _)
    calc ∑ w : W, h w ^ 2
        ≤ ∑ w : W, Ca * ∑ u ∈ univ.filter (fun u => φ u = some w), f u ^ 2 :=
          sum_le_sum fun w _ => hw w
      _ = Ca * ∑ w : W, ∑ u ∈ univ.filter (fun u => φ u = some w), f u ^ 2 := (mul_sum _ _ _).symm
      _ ≤ Ca * ∑ u : W, f u ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hCa
          have htot : ∑ u : W, f u ^ 2 =
              (∑ u ∈ univ.filter (fun u => φ u = none), f u ^ 2) +
              ∑ w : W, ∑ u ∈ univ.filter (fun u => φ u = some w), f u ^ 2 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (univ : Finset (Option W)))
              (fun _ _ => mem_univ _), Fintype.sum_option]
          have h0 : 0 ≤ ∑ u ∈ univ.filter (fun u => φ u = none), f u ^ 2 :=
            sum_nonneg fun _ _ => sq_nonneg _
          linarith
  calc ∑ z : W, (∑ u : W, f u * (if ∃ w, φ u = some w ∧ ψ z = some w then (1 : ℝ) else 0)) ^ 2
      = ∑ z : W, (match ψ z with | none => 0 | some w => h w) ^ 2 :=
        sum_congr rfl fun z _ => by rw [h1 z]
    _ ≤ Cb * ∑ w : W, h w ^ 2 := hsum_z
    _ ≤ Cb * (Ca * ∑ u : W, f u ^ 2) := mul_le_mul_of_nonneg_left hsum_w hCb
    _ = Ca * Cb * ∑ u : W, f u ^ 2 := by ring

end TreeBall

/-! ## 5. Piece operator norm (Clause (3)) and unretained norm (Clause (4)) -/

section PieceNorms

variable {V : Type} [Fintype V] [DecidableEq V] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- On a connected subset `I` of `L.prox`, all labels share `(lst, slab, sh)` and center distance
is at most `(|I| - 1) * K₀ * l`. -/
private lemma prox_connected_props (G : SimpleGraph V) {d : ℕ} (L : LabLevel V d Λ)
    (K0 l : ℕ) {I : Finset Λ} (hconn : isConn (L.prox G K0 l) I)
    {α₀ α : Λ} (hα₀ : α₀ ∈ I) (hα : α ∈ I) :
    L.lst α = L.lst α₀ ∧ L.slab α = L.slab α₀ ∧ L.sh α = L.sh α₀ ∧
      G.edist (L.ctr α₀) (L.ctr α) ≤ (((I.card - 1) * (K0 * l) : ℕ) : ℕ∞) := by
  obtain ⟨w0⟩ := hconn.2 α₀ hα₀ α hα
  let p := w0.toPath
  have hwalk : ∀ {x y : (I : Set Λ)} (q : ((L.prox G K0 l).induce (I : Set Λ)).Walk x y),
      L.lst y.1 = L.lst x.1 ∧ L.slab y.1 = L.slab x.1 ∧ L.sh y.1 = L.sh x.1 ∧
        G.edist (L.ctr x.1) (L.ctr y.1) ≤ ((q.length * (K0 * l) : ℕ) : ℕ∞) := by
    intro x y q
    induction q with
    | nil => exact ⟨rfl, rfl, rfl, by simp⟩
    | @cons x y z hxy q' ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨h1.trans hxy.2.1.symm, h2.trans hxy.2.2.1.symm, h3.trans hxy.2.2.2.1.symm, ?_⟩
      calc G.edist (L.ctr x.1) (L.ctr z.1)
          ≤ G.edist (L.ctr x.1) (L.ctr y.1) + G.edist (L.ctr y.1) (L.ctr z.1) :=
            SimpleGraph.edist_triangle
        _ ≤ ((K0 * l : ℕ) : ℕ∞) + ((q'.length * (K0 * l) : ℕ) : ℕ∞) :=
            add_le_add hxy.2.2.2.2 h4
        _ = (((q'.length + 1) * (K0 * l) : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; congr 1; ring
  obtain ⟨h1, h2, h3, h4⟩ := hwalk p.1
  have hlen : p.1.length ≤ I.card - 1 := by
    have hnd : (p.1.support.map Subtype.val).Nodup := p.2.support_nodup.map Subtype.val_injective
    have hsub : (p.1.support.map Subtype.val).toFinset ⊆ I := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact y.2
    have hcard : (p.1.support.map Subtype.val).length ≤ I.card := by
      rw [← List.toFinset_card_of_nodup hnd]; exact card_le_card hsub
    rw [List.length_map, SimpleGraph.Walk.length_support] at hcard
    omega
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  exact_mod_cast Nat.mul_le_mul_right (K0 * l) hlen

/-- Regular-piece `qW` operator norm via tree-ball LCA splitting (`levels.md:187`). -/
private lemma piece_qW_opNorm_reg (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (P : LabGeom) (C2t : ℕ) (hP : P.Ok C2t)
    (l : ℕ) (hl : 1 ≤ l) (Zc : ℝ) (L : LabLevel V d Λ) (hLok : LabLevelOK G d P C2t l Zc L)
    {I : Finset Λ} (hconn : isConn (L.prox G P.K0 l) I)
    (hcard : ∀ α ∈ I, I.card ≤ L.mR P.c0 l α + 1)
    {α₀ : Λ} (hα₀ : α₀ ∈ I) (hreg : L.sh α₀ = false) (y : Λ → ℝ) :
    ∑ z : V, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z) ^ 2 ≤
      4 * (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4 *
        ((d : ℝ)⁻¹) ^ ⌈P.ct * l - P.C0⌉₊ * ∑ α ∈ I, y α ^ 2 := by
  classical
  set c := L.ctr α₀
  set R₀ := L.slab α₀
  set rad := ⌊P.cstar * (R₀ : ℝ)⌋₊
  set B₀ := SC.Phi.Geo3.ballLv G c rad
  set sMin := ⌈P.ct * l - P.C0⌉₊
  set sMax := ⌈P.C1 * l⌉₊
  have hprops : ∀ α ∈ I, L.lst α = L.lst α₀ ∧ L.slab α = R₀ ∧ L.sh α = false ∧
      G.edist c (L.ctr α) ≤ (((I.card - 1) * (P.K0 * l) : ℕ) : ℕ∞) := fun α hα => by
    have := prox_connected_props G L P.K0 l hconn hα₀ hα
    exact ⟨this.1, this.2.1, this.2.2.1.trans hreg, this.2.2.2⟩
  -- Unpack geometry inequalities from `P.Ok C2t`
  rcases hP with ⟨_, _, _, _, _, _, _, hcs, hc0, _, _, _, _, hc0K0, hc0Cs, hC1Cs, _⟩
  have hR₀ : P.Cstar * l ≤ R₀ := hLok.2.2.2.2.2.1 α₀ hreg
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hR₀r : (P.Cstar : ℝ) * (l : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
  have hdiv_ge2 : (2 : ℝ) ≤ P.c0 * (R₀ : ℝ) / (l : ℝ) := by
    rw [le_div_iff₀ hlpos]
    calc 2 * (l : ℝ) ≤ (P.c0 * (P.Cstar : ℝ)) * (l : ℝ) :=
          mul_le_mul_of_nonneg_right hc0Cs (Nat.cast_nonneg _)
      _ = P.c0 * ((P.Cstar : ℝ) * (l : ℝ)) := by ring
      _ ≤ P.c0 * (R₀ : ℝ) := mul_le_mul_of_nonneg_left hR₀r hc0.le
  have hmR_eq : L.mR P.c0 l α₀ = ⌊P.c0 * (R₀ : ℝ) / (l : ℝ)⌋₊ := by
    unfold LabLevel.mR threshM
    rw [hreg]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hge1 : 1 ≤ ⌊P.c0 * (R₀ : ℝ) / (l : ℝ)⌋₊ := Nat.le_floor (by linarith)
    exact max_eq_right hge1
  have hstep_le : (((I.card - 1) * (P.K0 * l) : ℕ) : ℝ) ≤ (P.cstar / 4) * (R₀ : ℝ) := by
    have hIc : I.card - 1 ≤ ⌊P.c0 * (R₀ : ℝ) / (l : ℝ)⌋₊ := by
      have := hcard α₀ hα₀; rw [hmR_eq] at this; omega
    have hIcr : ((I.card - 1 : ℕ) : ℝ) ≤ P.c0 * (R₀ : ℝ) / (l : ℝ) :=
      (by exact_mod_cast hIc : ((I.card - 1 : ℕ) : ℝ) ≤ (⌊P.c0 * (R₀ : ℝ) / (l : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    push_cast
    calc ((I.card - 1 : ℕ) : ℝ) * ((P.K0 : ℝ) * (l : ℝ))
        ≤ (P.c0 * (R₀ : ℝ) / (l : ℝ)) * ((P.K0 : ℝ) * (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hIcr (by positivity)
      _ = (P.c0 * (P.K0 : ℝ)) * (R₀ : ℝ) := by field_simp
      _ ≤ (P.cstar / 4) * (R₀ : ℝ) := mul_le_mul_of_nonneg_right hc0K0 (Nat.cast_nonneg _)
  -- Radius fit: every center and every frontier route vertex lies in `B₀`
  have hfit : ∀ (k : ℕ), (k : ℝ) ≤ P.C1 * l → (I.card - 1) * (P.K0 * l) + k ≤ rad := by
    intro k hk
    apply Nat.le_floor
    have hk' : (k : ℝ) ≤ (P.cstar / 4) * (R₀ : ℝ) := by
      calc (k : ℝ) ≤ P.C1 * (l : ℝ) := hk
        _ ≤ (P.C1 + (C2t : ℝ) + 2) * (l : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) C2t]) (Nat.cast_nonneg _)
        _ ≤ ((P.cstar / 4) * (P.Cstar : ℝ)) * (l : ℝ) :=
            mul_le_mul_of_nonneg_right hC1Cs (Nat.cast_nonneg _)
        _ = (P.cstar / 4) * ((P.Cstar : ℝ) * (l : ℝ)) := by ring
        _ ≤ (P.cstar / 4) * (R₀ : ℝ) := mul_le_mul_of_nonneg_left hR₀r (by positivity)
    push_cast at hstep_le ⊢
    have : 0 ≤ P.cstar * (R₀ : ℝ) := by positivity
    linarith
  have hctr_mem : ∀ α ∈ I, L.ctr α ∈ B₀ := by
    intro α hα
    change G.edist c (L.ctr α) ≤ (rad : ℕ∞)
    exact (hprops α hα).2.2.2.trans (by exact_mod_cast (show (I.card - 1) * (P.K0 * l) ≤ rad by
      simpa using hfit 0 (by simp; positivity)))
  have hroute_mem : ∀ (α : Λ) (hα : α ∈ I) (T : Cut V d),
      IsCutOrPin G d (L.ctr α) (L.aPre α) T →
      LeafWin T (P.ct * l - P.C0) (P.C1 * l) →
      ∀ b ∈ T.P, ∀ v ∈ SCCutsPre.route d T b, v ∈ B₀ := by
    intro α hα T hT hwin b hb v hv
    change G.edist c v ≤ (rad : ℕ∞)
    calc G.edist c v ≤ G.edist c (L.ctr α) + G.edist (L.ctr α) v := SimpleGraph.edist_triangle
      _ ≤ (((I.card - 1) * (P.K0 * l) : ℕ) : ℕ∞) + (b.length : ℕ∞) :=
          add_le_add (hprops α hα).2.2.2 (edist_le_of_mem_route hT hb hv)
      _ = (((I.card - 1) * (P.K0 * l) + b.length : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      _ ≤ (rad : ℕ∞) := by exact_mod_cast hfit b.length (hwin.1 b hb).2
  -- Build tree structure on `B₀`
  have hacyc : (G.induce B₀).IsAcyclic := hLok.2.2.2.2.2.2.1 α₀ hreg
  have hTree : (G.induce B₀).IsTree := isTree_ballLv G c rad hacyc
  let r₀ : B₀ := ⟨c, by change G.edist c c ≤ _; simp⟩
  have hexP : ∀ x : B₀, ∃ p : (G.induce B₀).Walk r₀ x, p.IsPath := fun x =>
    let ⟨p, hp, _⟩ := hTree.existsUnique_path r₀ x; ⟨p, hp⟩
  choose tPath htPath using hexP
  let ancOpt : ℕ → B₀ → Option B₀ := fun k x =>
    if k ≤ (tPath x).length then some ((tPath x).getVert ((tPath x).length - k)) else none
  let K : ℕ → ℕ → B₀ → B₀ → ℝ := fun s a u z =>
    if ∃ w, ancOpt a u = some w ∧ ancOpt (s - a) z = some w then 1 else 0
  -- Single-frontier bound inside `B₀`
  have hfront_le : ∀ (α : Λ) (hα : α ∈ I) (T : Cut V d),
      IsCutOrPin G d (L.ctr α) (L.aPre α) T →
      LeafWin T (P.ct * l - P.C0) (P.C1 * l) →
      ∀ z : B₀, ∑ b ∈ T.P.filter (fun b => T.lab b = z.1), ((d : ℝ)⁻¹) ^ b.length ≤
        ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
          ((d : ℝ)⁻¹) ^ s * K s a ⟨L.ctr α, hctr_mem α hα⟩ z := by
    intro α hα T hT hwin z
    set F := T.P.filter (fun b => T.lab b = z.1)
    by_cases hne : F.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hne
      obtain ⟨hb₀P, hb₀z⟩ := mem_filter.1 hb₀
      -- Build a simple path in `G.induce B₀` from any leaf `b ∈ F`
      have mkPath : ∀ b ∈ F, ∃ p : (G.induce B₀).Walk ⟨L.ctr α, hctr_mem α hα⟩ z,
          p.IsPath ∧ p.length = b.length ∧ p.support.map Subtype.val = SCCutsPre.route d T b := by
        intro b hb
        obtain ⟨hbP, hbz⟩ := mem_filter.1 hb
        obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 (isCutOrPin_route_mem_pfrom hT hbP)
        have hne_r : SCCutsPre.route d T b ≠ [] := by
          intro h; have := SCCutsPre.length_route T b; rw [h] at this; simp at this
        let w0 := SimpleGraph.Walk.ofSupport (SCCutsPre.route d T b) hne_r hch
        have hw0_mem : ∀ v ∈ w0.support, v ∈ B₀ := fun v hv =>
          hroute_mem α hα T hT hwin b hbP v (by simpa [w0] using hv)
        have hstart : (SCCutsPre.route d T b).head hne_r = L.ctr α := by
          rw [List.head?_eq_some_head hne_r] at hhead; exact Option.some.inj hhead
        have hend : (SCCutsPre.route d T b).getLast hne_r = z.1 := by
          have := SCCutsPre.route_getLast? T b
          rw [List.getLast?_eq_some_getLast hne_r, hbz] at this
          exact Option.some.inj this
        let p : (G.induce B₀).Walk ⟨L.ctr α, hctr_mem α hα⟩ z :=
          (w0.induce B₀ hw0_mem).copy (Subtype.ext hstart) (Subtype.ext hend)
        have hsupp : p.support.map Subtype.val = SCCutsPre.route d T b := by
          simp [p, w0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_induce]
        have hp_path : p.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          apply List.Nodup.of_map Subtype.val
          rw [hsupp]; exact hnd
        have hplen : p.length = b.length := by
          have := congrArg List.length hsupp
          rw [List.length_map, SimpleGraph.Walk.length_support, SCCutsPre.length_route] at this
          omega
        exact ⟨p, hp_path, hplen, hsupp⟩
      obtain ⟨p₀, hp₀_path, hp₀_len, hp₀_supp⟩ := mkPath b₀ hb₀
      -- Every `b ∈ F` equals `b₀` by path uniqueness in `G.induce B₀` and `route_injOn`
      have hF_eq : F = {b₀} := by
        ext b; simp only [mem_singleton]
        refine ⟨fun hb => ?_, fun h => h ▸ hb₀⟩
        obtain ⟨pb, hpb_path, _, hpb_supp⟩ := mkPath b hb
        have hpeq : pb = p₀ :=
          congrArg Subtype.val ((hacyc.subsingleton_path _ _).elim ⟨pb, hpb_path⟩ ⟨p₀, hp₀_path⟩)
        have hreq : SCCutsPre.route d T b = SCCutsPre.route d T b₀ := by
          rw [← hpb_supp, hpeq, hp₀_supp]
        exact isCutOrPin_route_injOn hT (mem_filter.1 hb).1 hb₀P hreq
      rw [hF_eq, sum_singleton]
      -- `b₀.length ∈ Icc sMin sMax`, and LCA splits `p₀` at some `a ≤ b₀.length`
      have hs_mem : b₀.length ∈ Icc sMin sMax := by
        obtain ⟨hlo, hhi⟩ := hwin.1 b₀ hb₀P
        refine mem_Icc.2 ⟨Nat.ceil_le.2 hlo, ?_⟩
        exact_mod_cast hhi.trans (Nat.le_ceil _)
      obtain ⟨a, w, ha_le, hau, hanc_u, haz, hanc_z⟩ :=
        tree_lca_split hTree r₀ tPath htPath p₀ hp₀_path
      rw [hp₀_len] at ha_le haz hanc_z
      have ha_mem : a ∈ range (b₀.length + 1) := mem_range.2 (by omega)
      have hK1 : K b₀.length a ⟨L.ctr α, hctr_mem α hα⟩ z = 1 := by
        dsimp [K, ancOpt]
        rw [if_pos ⟨w, by rw [if_pos hau, hanc_u], by rw [if_pos haz, hanc_z]⟩]
      have hnonneg : ∀ s a', 0 ≤ ((d : ℝ)⁻¹) ^ s * K s a' ⟨L.ctr α, hctr_mem α hα⟩ z :=
        fun s a' => mul_nonneg (by positivity) (by dsimp [K]; split_ifs <;> norm_num)
      calc ((d : ℝ)⁻¹) ^ b₀.length
          = ((d : ℝ)⁻¹) ^ b₀.length * K b₀.length a ⟨L.ctr α, hctr_mem α hα⟩ z := by rw [hK1, mul_one]
        _ ≤ ∑ a' ∈ range (b₀.length + 1),
              ((d : ℝ)⁻¹) ^ b₀.length * K b₀.length a' ⟨L.ctr α, hctr_mem α hα⟩ z :=
            Finset.single_le_sum (fun a' _ => hnonneg b₀.length a') ha_mem
        _ ≤ ∑ s ∈ Icc sMin sMax, ∑ a' ∈ range (s + 1),
              ((d : ℝ)⁻¹) ^ s * K s a' ⟨L.ctr α, hctr_mem α hα⟩ z :=
            Finset.single_le_sum
              (f := fun s => ∑ a' ∈ range (s + 1), ((d : ℝ)⁻¹) ^ s * K s a' ⟨L.ctr α, hctr_mem α hα⟩ z)
              (fun s _ => sum_nonneg fun a' _ => hnonneg s a') hs_mem
    · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]
      exact sum_nonneg fun s _ => sum_nonneg fun a _ =>
        mul_nonneg (by positivity) (by dsimp [K]; split_ifs <;> norm_num)
  -- `qW` vanishes outside `B₀`
  have hqW_out : ∀ α ∈ I, ∀ z : V, z ∉ B₀ → qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z = 0 := by
    intro α hα z hz
    unfold qW
    split_ifs
    · rfl
    · have h1 : (L.T₁ α).P.filter (fun b => (L.T₁ α).lab b = z) = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => hz ?_
        obtain ⟨hbP, hbz⟩ := mem_filter.1 hb
        have hT₁ := (hLok.2.2.2.1 α).2.1
        rw [← hLok.2.2.1 α] at hT₁
        exact hroute_mem α hα (L.T₁ α) hT₁ (hLok.2.2.2.1 α).2.2.2.2.2.2.2.1 b hbP z
          (SCCutsPre.mem_route.2 ⟨b, List.prefix_refl b, hbz⟩)
      have h2 : (L.T₂ α).P.filter (fun b => (L.T₂ α).lab b = z) = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => hz ?_
        obtain ⟨hbP, hbz⟩ := mem_filter.1 hb
        have hT₂ := (hLok.2.2.2.1 α).2.2.1
        rw [← hLok.2.2.1 α] at hT₂
        exact hroute_mem α hα (L.T₂ α) (Or.inl hT₂) (hLok.2.2.2.1 α).2.2.2.2.2.2.2.2 b hbP z
          (SCCutsPre.mem_route.2 ⟨b, List.prefix_refl b, hbz⟩)
      rw [h1, h2]; simp
  -- Restrict outer sum over `z : V` to `z : B₀`
  have hrestrict : ∑ z : V, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z) ^ 2 =
      ∑ z : B₀, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1) ^ 2 := by
    rw [← Finset.sum_subtype (univ.filter (fun z : V => z ∈ B₀))
      (fun z => by simp) (fun z => (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z) ^ 2)]
    symm
    refine Finset.sum_subset (subset_univ _) fun z _ hz => ?_
    have hnot : z ∉ B₀ := by simpa using hz
    rw [sum_eq_zero fun α hα => by rw [hqW_out α hα z hnot, mul_zero], zero_pow (by norm_num)]
  rw [hrestrict]
  -- Group `|y α|` by center `u : B₀`
  let f : B₀ → ℝ := fun u => ∑ α ∈ I.filter (fun α => L.ctr α = u.1), |y α|
  have hK_nonneg : ∀ s a u z, 0 ≤ K s a u z := fun _ _ _ _ => by dsimp [K]; split_ifs <;> norm_num
  -- Pointwise bound at each `z : B₀`
  have hpt_z : ∀ z : B₀,
      (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1) ^ 2 ≤
        4 * ((sMax : ℝ) + 1) ^ 2 *
          ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
            (((d : ℝ)⁻¹) ^ s) ^ 2 * (∑ u : B₀, f u * K s a u z) ^ 2 := by
    intro z
    have h1 : |∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1| ≤
        2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
          ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z := by
      calc |∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1|
          ≤ ∑ α ∈ I, |y α| * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1 := by
            calc |∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1|
                ≤ ∑ α ∈ I, |y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ α ∈ I, |y α| * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1 :=
                  sum_congr rfl fun α _ => by rw [abs_mul, abs_of_nonneg (qW_nonneg _ _ _ _ _)]
        _ ≤ ∑ α ∈ I, |y α| * (2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
              ((d : ℝ)⁻¹) ^ s * (if hα : α ∈ I then K s a ⟨L.ctr α, hctr_mem α hα⟩ z else 0)) := by
            refine sum_le_sum fun α hα => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simp_rw [dif_pos hα]
            have hT₁ := (hLok.2.2.2.1 α).2.1; rw [← hLok.2.2.1 α] at hT₁
            have hT₂ := (hLok.2.2.2.1 α).2.2.1; rw [← hLok.2.2.1 α] at hT₂
            have hf1 := hfront_le α hα (L.T₁ α) hT₁ (hLok.2.2.2.1 α).2.2.2.2.2.2.2.1 z
            have hf2 := hfront_le α hα (L.T₂ α) (Or.inl hT₂) (hLok.2.2.2.1 α).2.2.2.2.2.2.2.2 z
            have hqle : qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1 ≤
                (∑ b ∈ (L.T₁ α).P.filter (fun b => (L.T₁ α).lab b = z.1), ((d : ℝ)⁻¹) ^ b.length) +
                ∑ b ∈ (L.T₂ α).P.filter (fun b => (L.T₂ α).lab b = z.1), ((d : ℝ)⁻¹) ^ b.length := by
              unfold qW; split_ifs <;> [positivity; exact le_rfl]
            linarith
        _ = 2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
              ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z := by
            have hgroup : ∀ s a,
                ∑ α ∈ I, |y α| * (if hα : α ∈ I then K s a ⟨L.ctr α, hctr_mem α hα⟩ z else 0) =
                  ∑ u : B₀, f u * K s a u z := by
              intro s a
              have hfib := (Finset.sum_fiberwise_of_maps_to (s := I)
                (f := fun α => |y α| * (if hα : α ∈ I then K s a ⟨L.ctr α, hctr_mem α hα⟩ z else 0))
                (g := fun α => if hα : α ∈ I then (⟨L.ctr α, hctr_mem α hα⟩ : B₀) else r₀)
                (t := (univ : Finset B₀)) (fun _ _ => mem_univ _)).symm
              rw [hfib]
              refine sum_congr rfl fun u _ => ?_
              dsimp [f]; rw [sum_mul]
              refine sum_congr ?_ fun α hα => ?_
              · ext α; simp only [mem_filter]
                refine ⟨fun ⟨hαI, heq⟩ => ⟨hαI, by rw [dif_pos hαI] at heq; exact congrArg Subtype.val heq⟩,
                  fun ⟨hαI, heq⟩ => ⟨hαI, by rw [dif_pos hαI]; exact Subtype.ext heq⟩⟩
              · obtain ⟨hαI, hαu⟩ := mem_filter.1 hα
                rw [dif_pos hαI]; congr 2; exact Subtype.ext hαu
            calc ∑ α ∈ I, |y α| * (2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
                    ((d : ℝ)⁻¹) ^ s * (if hα : α ∈ I then K s a ⟨L.ctr α, hctr_mem α hα⟩ z else 0))
                = ∑ α ∈ I, ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
                    2 * ((d : ℝ)⁻¹) ^ s * (|y α| * (if hα : α ∈ I then K s a ⟨L.ctr α, hctr_mem α hα⟩ z else 0)) := by
                  refine sum_congr rfl fun α _ => ?_
                  rw [← mul_assoc, mul_sum]
                  refine sum_congr rfl fun s _ => ?_
                  rw [mul_sum]
                  exact sum_congr rfl fun a _ => by ring
              _ = ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
                    2 * ((d : ℝ)⁻¹) ^ s * ∑ α ∈ I, |y α| *
                      (if hα : α ∈ I then K s a ⟨L.ctr α, hctr_mem α hα⟩ z else 0) := by
                  rw [sum_comm]
                  refine sum_congr rfl fun s _ => ?_
                  rw [sum_comm]
                  exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
              _ = 2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
                    ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z := by
                  rw [mul_sum]
                  refine sum_congr rfl fun s _ => ?_
                  rw [mul_sum]
                  refine sum_congr rfl fun a _ => ?_
                  rw [hgroup s a]; ring
    have hsq1 : (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1) ^ 2 ≤
        (2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
          ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 := by
      rw [← sq_abs (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs_s : (∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
        ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 ≤
        ((sMax : ℝ) + 1) * ∑ s ∈ Icc sMin sMax,
          (∑ a ∈ range (s + 1), ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 := by
      have hc := sq_sum_le_card_mul_sum_sq (s := Icc sMin sMax)
        (f := fun s => ∑ a ∈ range (s + 1), ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z)
      have hcard_le : ((Icc sMin sMax).card : ℝ) ≤ (sMax : ℝ) + 1 := by
        have : (Icc sMin sMax).card ≤ sMax + 1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      exact hc.trans (mul_le_mul_of_nonneg_right hcard_le (sum_nonneg fun _ _ => sq_nonneg _))
    have hcs_a : ∀ s ∈ Icc sMin sMax,
        (∑ a ∈ range (s + 1), ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 ≤
          ((sMax : ℝ) + 1) * ∑ a ∈ range (s + 1),
            (((d : ℝ)⁻¹) ^ s) ^ 2 * (∑ u : B₀, f u * K s a u z) ^ 2 := by
      intro s hs
      have hc := sq_sum_le_card_mul_sum_sq (s := range (s + 1))
        (f := fun a => ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z)
      have hsle : s ≤ sMax := (mem_Icc.1 hs).2
      have hcard_le : ((range (s + 1)).card : ℝ) ≤ (sMax : ℝ) + 1 := by
        rw [card_range]; exact_mod_cast (show s + 1 ≤ sMax + 1 by omega)
      calc (∑ a ∈ range (s + 1), ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2
          ≤ ((range (s + 1)).card : ℝ) * ∑ a ∈ range (s + 1),
              (((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 := hc
        _ ≤ ((sMax : ℝ) + 1) * ∑ a ∈ range (s + 1),
              (((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (sum_nonneg fun _ _ => sq_nonneg _)
        _ = ((sMax : ℝ) + 1) * ∑ a ∈ range (s + 1),
              (((d : ℝ)⁻¹) ^ s) ^ 2 * (∑ u : B₀, f u * K s a u z) ^ 2 := by
            congr 1; exact sum_congr rfl fun a _ => mul_pow _ _ 2
    calc (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1) ^ 2
        ≤ 4 * (∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
            ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2 := by
          rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq1; exact hsq1
      _ ≤ 4 * (((sMax : ℝ) + 1) * ∑ s ∈ Icc sMin sMax,
            (∑ a ∈ range (s + 1), ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u * K s a u z) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_s (by norm_num)
      _ ≤ 4 * (((sMax : ℝ) + 1) * ∑ s ∈ Icc sMin sMax,
            ((sMax : ℝ) + 1) * ∑ a ∈ range (s + 1),
              (((d : ℝ)⁻¹) ^ s) ^ 2 * (∑ u : B₀, f u * K s a u z) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum hcs_a) (by positivity)) (by norm_num)
      _ = 4 * ((sMax : ℝ) + 1) ^ 2 * ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
            (((d : ℝ)⁻¹) ^ s) ^ 2 * (∑ u : B₀, f u * K s a u z) ^ 2 := by
          rw [← mul_sum]; ring
  -- Bound `∑ u : B₀, f u ^ 2 ≤ P.Mctr * ∑ α ∈ I, y α ^ 2`
  have hf_sq : ∑ u : B₀, f u ^ 2 ≤ (P.Mctr : ℝ) * ∑ α ∈ I, y α ^ 2 := by
    have hpt_u : ∀ u : B₀, f u ^ 2 ≤ (P.Mctr : ℝ) * ∑ α ∈ I.filter (fun α => L.ctr α = u.1), y α ^ 2 := by
      intro u
      have hcard_u : (I.filter (fun α => L.ctr α = u.1)).card ≤ P.Mctr := by
        have hsub : I.filter (fun α => L.ctr α = u.1) ⊆
            univ.filter (fun α => L.lst α = L.lst α₀ ∧ L.slab α = R₀ ∧ L.sh α = false ∧ L.ctr α = u.1) := by
          intro α hα
          obtain ⟨hαI, hαu⟩ := mem_filter.1 hα
          obtain ⟨h1, h2, h3, _⟩ := hprops α hαI
          exact mem_filter.2 ⟨mem_univ _, h1, h2, h3, hαu⟩
        exact (card_le_card hsub).trans (hLok.2.2.2.2.2.2.2.1 (L.lst α₀) R₀ false u.1)
      have hcs := sq_sum_le_card_mul_sum_sq (s := I.filter (fun α => L.ctr α = u.1)) (f := fun α => |y α|)
      calc f u ^ 2
          ≤ ((I.filter (fun α => L.ctr α = u.1)).card : ℝ) *
              ∑ α ∈ I.filter (fun α => L.ctr α = u.1), |y α| ^ 2 := hcs
        _ = ((I.filter (fun α => L.ctr α = u.1)).card : ℝ) *
              ∑ α ∈ I.filter (fun α => L.ctr α = u.1), y α ^ 2 := by
            congr 1; exact sum_congr rfl fun α _ => sq_abs _
        _ ≤ (P.Mctr : ℝ) * ∑ α ∈ I.filter (fun α => L.ctr α = u.1), y α ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_u) (sum_nonneg fun _ _ => sq_nonneg _)
    calc ∑ u : B₀, f u ^ 2
        ≤ ∑ u : B₀, (P.Mctr : ℝ) * ∑ α ∈ I.filter (fun α => L.ctr α = u.1), y α ^ 2 :=
          sum_le_sum fun u _ => hpt_u u
      _ = (P.Mctr : ℝ) * ∑ u : B₀, ∑ α ∈ I.filter (fun α => L.ctr α = u.1), y α ^ 2 :=
          (mul_sum _ _ _).symm
      _ = (P.Mctr : ℝ) * ∑ α ∈ I, y α ^ 2 := by
          congr 1
          calc ∑ u : B₀, ∑ α ∈ I.filter (fun α => L.ctr α = u.1), y α ^ 2
              = ∑ u : B₀, ∑ α ∈ I.filter (fun α =>
                  (if hα : α ∈ I then (⟨L.ctr α, hctr_mem α hα⟩ : B₀) else r₀) = u), y α ^ 2 := by
                refine sum_congr rfl fun u _ => sum_congr ?_ fun _ _ => rfl
                ext α; simp only [mem_filter]
                exact ⟨fun ⟨hαI, heq⟩ => ⟨hαI, by rw [dif_pos hαI]; exact Subtype.ext heq⟩,
                  fun ⟨hαI, heq⟩ => ⟨hαI, by rw [dif_pos hαI] at heq; exact congrArg Subtype.val heq⟩⟩
            _ = ∑ α ∈ I, y α ^ 2 := Finset.sum_fiberwise_of_maps_to (f := fun α => y α ^ 2)
                  (g := fun α => if hα : α ∈ I then (⟨L.ctr α, hctr_mem α hα⟩ : B₀) else r₀)
                  (t := (univ : Finset B₀)) (fun _ _ => mem_univ _)
  -- Apply `ancOpt_kernel_opNorm` to each `(s, a)` pair
  have hfib_anc : ∀ (k : ℕ) (w : B₀),
      ((univ.filter (fun x : B₀ => ancOpt k x = some w)).card : ℝ) ≤
        ((d : ℝ) + 1) / d * (d : ℝ) ^ k := by
    intro k w
    have heq : univ.filter (fun x : B₀ => ancOpt k x = some w) =
        univ.filter (fun x : B₀ => k ≤ (tPath x).length ∧ (tPath x).getVert ((tPath x).length - k) = w) := by
      ext x; simp only [mem_filter, mem_univ, true_and, ancOpt]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [heq]
    exact ancOpt_fiber_card_le G hd hdeg c rad r₀ tPath htPath k w
  have hterm_sa : ∀ s ∈ Icc sMin sMax, ∀ a ∈ range (s + 1),
      (((d : ℝ)⁻¹) ^ s) ^ 2 * ∑ z : B₀, (∑ u : B₀, f u * K s a u z) ^ 2 ≤
        (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ sMin * ∑ u : B₀, f u ^ 2 := by
    intro s hs a ha
    have ha_le : a ≤ s := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have hs_ge : sMin ≤ s := (mem_Icc.1 hs).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hker := ancOpt_kernel_opNorm (ancOpt a) (ancOpt (s - a)) (by positivity) (by positivity)
      (hfib_anc a) (hfib_anc (s - a)) f
    have hpow : (((d : ℝ)⁻¹) ^ s) ^ 2 * ((((d : ℝ) + 1) / d * (d : ℝ) ^ a) *
        (((d : ℝ) + 1) / d * (d : ℝ) ^ (s - a))) =
        (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ s := by
      have hda : (d : ℝ) ^ a * (d : ℝ) ^ (s - a) = (d : ℝ) ^ s := by
        rw [← pow_add, Nat.add_sub_cancel' ha_le]
      have hcancel : ((d : ℝ)⁻¹) ^ s * (d : ℝ) ^ s = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
      calc (((d : ℝ)⁻¹) ^ s) ^ 2 * ((((d : ℝ) + 1) / d * (d : ℝ) ^ a) *
              (((d : ℝ) + 1) / d * (d : ℝ) ^ (s - a)))
          = (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ s * (((d : ℝ)⁻¹) ^ s * ((d : ℝ) ^ a * (d : ℝ) ^ (s - a))) := by
            ring
        _ = (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ s := by rw [hda, hcancel, mul_one]
    have hmono : ((d : ℝ)⁻¹) ^ s ≤ ((d : ℝ)⁻¹) ^ sMin :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))) hs_ge
    calc (((d : ℝ)⁻¹) ^ s) ^ 2 * ∑ z : B₀, (∑ u : B₀, f u * K s a u z) ^ 2
        ≤ (((d : ℝ)⁻¹) ^ s) ^ 2 *
            ((((d : ℝ) + 1) / d * (d : ℝ) ^ a) * (((d : ℝ) + 1) / d * (d : ℝ) ^ (s - a)) *
              ∑ u : B₀, f u ^ 2) := mul_le_mul_of_nonneg_left hker (by positivity)
      _ = (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ s * ∑ u : B₀, f u ^ 2 := by
          rw [← mul_assoc, hpow]
      _ ≤ (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ sMin * ∑ u : B₀, f u ^ 2 := by
          gcongr
  -- Sum over `z : B₀`, swap with `(s, a)`, and count pairs `≤ (sMax + 1)^2`
  calc ∑ z : B₀, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z.1) ^ 2
      ≤ ∑ z : B₀, 4 * ((sMax : ℝ) + 1) ^ 2 *
          ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
            (((d : ℝ)⁻¹) ^ s) ^ 2 * (∑ u : B₀, f u * K s a u z) ^ 2 :=
        sum_le_sum fun z _ => hpt_z z
    _ = 4 * ((sMax : ℝ) + 1) ^ 2 *
          ∑ s ∈ Icc sMin sMax, ∑ a ∈ range (s + 1),
            (((d : ℝ)⁻¹) ^ s) ^ 2 * ∑ z : B₀, (∑ u : B₀, f u * K s a u z) ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1; refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    _ ≤ 4 * ((sMax : ℝ) + 1) ^ 2 *
          ∑ s ∈ Icc sMin sMax, ∑ _a ∈ range (s + 1),
            (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ sMin * ∑ u : B₀, f u ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (sum_le_sum fun s hs => sum_le_sum fun a ha => hterm_sa s hs a ha) (by positivity)
    _ ≤ 4 * ((sMax : ℝ) + 1) ^ 2 *
          (((sMax : ℝ) + 1) ^ 2 *
            ((((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ sMin * ∑ u : B₀, f u ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        set T0 : ℝ := (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ sMin * ∑ u : B₀, f u ^ 2
        have hT0 : 0 ≤ T0 := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
        calc ∑ s ∈ Icc sMin sMax, ∑ _a ∈ range (s + 1), T0
            ≤ ∑ _s ∈ Icc sMin sMax, ((sMax : ℝ) + 1) * T0 := by
              refine sum_le_sum fun s hs => ?_
              rw [sum_const, card_range, nsmul_eq_mul]
              have hsle : s ≤ sMax := (mem_Icc.1 hs).2
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s + 1 ≤ sMax + 1 by omega)) hT0
          _ = ((Icc sMin sMax).card : ℝ) * (((sMax : ℝ) + 1) * T0) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((sMax : ℝ) + 1) * (((sMax : ℝ) + 1) * T0) := by
              have hc : ((Icc sMin sMax).card : ℝ) ≤ (sMax : ℝ) + 1 := by
                have : (Icc sMin sMax).card ≤ sMax + 1 := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hT0)
          _ = ((sMax : ℝ) + 1) ^ 2 * T0 := by ring
    _ ≤ 4 * ((sMax : ℝ) + 1) ^ 2 *
          (((sMax : ℝ) + 1) ^ 2 *
            ((((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ)⁻¹) ^ sMin * ((P.Mctr : ℝ) * ∑ α ∈ I, y α ^ 2))) := by
        gcongr
    _ = 4 * (P.Mctr : ℝ) * (((d : ℝ) + 1) / d) ^ 2 * ((sMax : ℝ) + 1) ^ 4 *
          ((d : ℝ)⁻¹) ^ sMin * ∑ α ∈ I, y α ^ 2 := by ring

/-- Clause (4): unretained-set `B` operator norm from Clause (3) via slab overlap and
inter-component frontier disjointness (`levels.md:211`). -/
private lemma unretained_Bm_opNorm (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (P : LabGeom) (C2t : ℕ) (hP : P.Ok C2t) (l : ℕ) (Zc : ℝ) (L : LabLevel V d Λ)
    (hLok : LabLevelOK G d P C2t l Zc L) (Bm : Λ → V → ℝ)
    (hBm_zero : ∀ α z, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z = 0 → Bm α z = 0)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hpiece : ∀ I : Finset Λ, isConn (L.prox G P.K0 l) I →
      (∀ α ∈ I, I.card ≤ L.mR P.c0 l α + 1) →
      ∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤ M * ∑ α ∈ I, y α ^ 2)
    (j : ℕ) (I : Finset Λ)
    (hI : ∀ α ∈ I, L.lst α = j ∧ L.sh α = false ∧ (compOf (L.prox G P.K0 l) I α).card < L.mR P.c0 l α)
    (y : Λ → ℝ) :
    ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤ ((P.Mslab : ℝ) * M) * ∑ α ∈ I, y α ^ 2 := by
  classical
  set H := L.prox G P.K0 l
  set Rset := I.image L.slab
  -- Step 1: Within a single slab `R`, distinct components have disjoint `Bm` supports
  have hslab : ∀ R ∈ Rset,
      ∑ z, (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 ≤
        M * ∑ α ∈ I.filter (fun α => L.slab α = R), y α ^ 2 := by
    intro R _
    set IR := I.filter (fun α => L.slab α = R)
    set Comps := IR.image (compOf H I)
    have hcomp_sub : ∀ C ∈ Comps, C ⊆ IR := by
      intro C hC
      obtain ⟨α, hαIR, rfl⟩ := mem_image.1 hC
      intro β hβ
      obtain ⟨hαI, hαR⟩ := mem_filter.1 hαIR
      obtain ⟨hβI, hreach⟩ := (mem_compOf_iff hαI).1 hβ
      have hlab_eq : ∀ {x y : (I : Set Λ)} (q : (H.induce (I : Set Λ)).Walk x y),
          L.slab y.1 = L.slab x.1 := by
        intro x y q
        induction q with
        | nil => rfl
        | cons hxy _ ih => exact ih.trans hxy.2.2.1.symm
      obtain ⟨q⟩ := hreach
      exact mem_filter.2 ⟨hβI, (hlab_eq q).trans hαR⟩
    have hpair_disj : (Comps : Set (Finset Λ)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨α₁, hα₁, rfl⟩ := mem_image.1 hC₁
      obtain ⟨α₂, hα₂, rfl⟩ := mem_image.1 hC₂
      exact (compOf_disjoint_or_eq (mem_filter.1 hα₁).1 (mem_filter.1 hα₂).1).resolve_left hne
    have hbiU : Comps.biUnion id = IR := by
      ext β; simp only [mem_biUnion, id_eq]
      refine ⟨fun ⟨C, hC, hβC⟩ => hcomp_sub C hC hβC, fun hβIR =>
        ⟨compOf H I β, mem_image_of_mem _ hβIR, mem_compOf_self (mem_filter.1 hβIR).1⟩⟩
    have hsum_split : ∀ g : Λ → ℝ, ∑ α ∈ IR, g α = ∑ C ∈ Comps, ∑ α ∈ C, g α := fun g => by
      rw [← hbiU, Finset.sum_biUnion hpair_disj]; rfl
    -- Distinct components in `Comps` cannot both be nonzero at the same `z`
    have hdisj_z : ∀ z : V, ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ →
        (∑ α ∈ C₁, y α * Bm α z) = 0 ∨ (∑ α ∈ C₂, y α * Bm α z) = 0 := by
      intro z C₁ hC₁ C₂ hC₂ hne
      by_contra h
      push Not at h
      have hex1 : ∃ α₁ ∈ C₁, Bm α₁ z ≠ 0 := by
        by_contra h1; push Not at h1
        exact h.1 (sum_eq_zero fun α hα => by rw [h1 α hα, mul_zero])
      have hex2 : ∃ α₂ ∈ C₂, Bm α₂ z ≠ 0 := by
        by_contra h2; push Not at h2
        exact h.2 (sum_eq_zero fun α hα => by rw [h2 α hα, mul_zero])
      obtain ⟨α₁, hα₁C, hB₁⟩ := hex1
      obtain ⟨α₂, hα₂C, hB₂⟩ := hex2
      have hα₁IR := hcomp_sub C₁ hC₁ hα₁C
      have hα₂IR := hcomp_sub C₂ hC₂ hα₂C
      have hα₁I := (mem_filter.1 hα₁IR).1
      have hα₂I := (mem_filter.1 hα₂IR).1
      have hne12 : α₁ ≠ α₂ := fun heq =>
        Finset.disjoint_left.1 (hpair_disj hC₁ hC₂ hne) hα₁C (heq ▸ hα₂C)
      obtain ⟨k₁, hk₁, hed₁⟩ := edist_le_of_qW_ne_zero (hLok.2.2.2.1 α₁)
        (fun hq => hB₁ (hBm_zero α₁ z hq))
      obtain ⟨k₂, hk₂, hed₂⟩ := edist_le_of_qW_ne_zero (hLok.2.2.2.1 α₂)
        (fun hq => hB₂ (hBm_zero α₂ z hq))
      have hk1_le : k₁ ≤ ⌈P.C1⌉₊ * l := by
        have : (k₁ : ℝ) ≤ (⌈P.C1⌉₊ : ℝ) * (l : ℝ) :=
          hk₁.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil P.C1) (Nat.cast_nonneg _))
        exact_mod_cast this
      have hk2_le : k₂ ≤ ⌈P.C1⌉₊ * l := by
        have : (k₂ : ℝ) ≤ (⌈P.C1⌉₊ : ℝ) * (l : ℝ) :=
          hk₂.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil P.C1) (Nat.cast_nonneg _))
        exact_mod_cast this
      have hK0 : 2 * (⌈P.C1⌉₊ + 1) < P.K0 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hsum_k : k₁ + k₂ ≤ P.K0 * l := by
        calc k₁ + k₂ ≤ ⌈P.C1⌉₊ * l + ⌈P.C1⌉₊ * l := Nat.add_le_add hk1_le hk2_le
          _ = 2 * ⌈P.C1⌉₊ * l := by ring
          _ ≤ P.K0 * l := Nat.mul_le_mul_right l (by omega)
      have hadj : H.Adj α₁ α₂ := by
        refine ⟨hne12, (hI α₁ hα₁I).1.trans (hI α₂ hα₂I).1.symm,
          (mem_filter.1 hα₁IR).2.trans (mem_filter.1 hα₂IR).2.symm,
          (hI α₁ hα₁I).2.1.trans (hI α₂ hα₂I).2.1.symm, ?_⟩
        rw [hLok.2.2.1 α₁, hLok.2.2.1 α₂]
        calc G.edist ((L.T₂ α₁).lab []) ((L.T₂ α₂).lab [])
            ≤ G.edist ((L.T₂ α₁).lab []) z + G.edist z ((L.T₂ α₂).lab []) := SimpleGraph.edist_triangle
          _ = G.edist ((L.T₂ α₁).lab []) z + G.edist ((L.T₂ α₂).lab []) z := by
              rw [SimpleGraph.edist_comm (u := z)]
          _ ≤ (k₁ : ℕ∞) + (k₂ : ℕ∞) := add_le_add hed₁ hed₂
          _ = ((k₁ + k₂ : ℕ) : ℕ∞) := by rw [Nat.cast_add]
          _ ≤ ((P.K0 * l : ℕ) : ℕ∞) := by exact_mod_cast hsum_k
      -- Hence `α₂ ∈ compOf H I α₁ = C₁`, contradicting `Disjoint C₁ C₂`
      obtain ⟨β₁, hβ₁IR, hC₁eq⟩ := mem_image.1 hC₁
      have hC₁_eq : C₁ = compOf H I α₁ := by
        rw [← hC₁eq] at hα₁C ⊢
        exact (compOf_eq_of_mem (mem_filter.1 hβ₁IR).1 hα₁C).symm
      have hα₂_in_C₁ : α₂ ∈ C₁ := by
        rw [hC₁_eq, mem_compOf_iff hα₁I]
        exact ⟨hα₂I, SimpleGraph.Adj.reachable hadj⟩
      exact Finset.disjoint_left.1 (hpair_disj hC₁ hC₂ hne) hα₂_in_C₁ hα₂C
    -- Apply `sq_sum_eq_sum_sq_of_pairwise_zero` and `hpiece` on each component `C ∈ Comps`
    calc ∑ z, (∑ α ∈ IR, y α * Bm α z) ^ 2
        = ∑ z, (∑ C ∈ Comps, ∑ α ∈ C, y α * Bm α z) ^ 2 :=
          sum_congr rfl fun z _ => by rw [hsum_split]
      _ = ∑ z, ∑ C ∈ Comps, (∑ α ∈ C, y α * Bm α z) ^ 2 :=
          sum_congr rfl fun z _ => sq_sum_eq_sum_sq_of_pairwise_zero Comps _ (hdisj_z z)
      _ = ∑ C ∈ Comps, ∑ z, (∑ α ∈ C, y α * Bm α z) ^ 2 := sum_comm
      _ ≤ ∑ C ∈ Comps, M * ∑ α ∈ C, y α ^ 2 := by
          refine sum_le_sum fun C hC => ?_
          obtain ⟨α, hαIR, rfl⟩ := mem_image.1 hC
          have hαI := (mem_filter.1 hαIR).1
          refine hpiece (compOf H I α) (isConn_compOf hαI) (fun β hβ => ?_) y
          have hβI := compOf_subset H I α hβ
          rw [← compOf_eq_of_mem hαI hβ]
          have := (hI β hβI).2.2
          omega
      _ = M * ∑ α ∈ IR, y α ^ 2 := by rw [← mul_sum, ← hsum_split]
  -- Step 2: At each `z`, at most `P.Mslab` slabs have a nonzero contribution
  have hpt_z : ∀ z : V, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤
      (P.Mslab : ℝ) * ∑ R ∈ Rset, (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 := by
    intro z
    set Ract := (univ.image L.slab).filter (fun R =>
      ∃ α : Λ, L.lst α = j ∧ L.slab α = R ∧ L.sh α = false ∧
        z ∈ SC.Phi.Geo3.ballLv G (L.ctr α) ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊)
    have hsplit : ∑ α ∈ I, y α * Bm α z =
        ∑ R ∈ Rset, ∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z :=
      (Finset.sum_fiberwise_of_maps_to (g := L.slab) (f := fun α => y α * Bm α z)
        (fun α hα => mem_image_of_mem L.slab hα)).symm
    have hzero : ∀ R ∈ Rset, R ∉ Rset ∩ Ract →
        ∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z = 0 := by
      intro R hR hnot
      have hnot' : R ∉ Ract := fun h => hnot (mem_inter.2 ⟨hR, h⟩)
      refine sum_eq_zero fun α hα => ?_
      by_contra hmul
      have hB : Bm α z ≠ 0 := fun h => hmul (by rw [h, mul_zero])
      obtain ⟨hαI, hαR⟩ := mem_filter.1 hα
      obtain ⟨k, hk, hed⟩ := edist_le_of_qW_ne_zero (hLok.2.2.2.1 α) (fun hq => hB (hBm_zero α z hq))
      have hk_le : k ≤ ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊ := by
        have h1 : (k : ℝ) ≤ (P.C1 + (C2t : ℝ)) * (l : ℝ) := by
          have : (0 : ℝ) ≤ (C2t : ℝ) * (l : ℝ) := by positivity
          linarith
        exact_mod_cast h1.trans (Nat.le_ceil _)
      have hball : z ∈ SC.Phi.Geo3.ballLv G (L.ctr α) ⌈(P.C1 + (C2t : ℝ)) * (l : ℝ)⌉₊ := by
        change G.edist (L.ctr α) z ≤ _
        rw [hLok.2.2.1 α]
        exact hed.trans (by exact_mod_cast hk_le)
      exact hnot' (mem_filter.2 ⟨mem_image_of_mem L.slab (mem_univ α) |> (hαR ▸ ·),
        α, (hI α hαI).1, hαR, (hI α hαI).2.1, hball⟩)
    rw [hsplit, ← Finset.sum_subset inter_subset_left hzero]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Rset ∩ Ract)
      (f := fun R => ∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z)
    have hcard_le : ((Rset ∩ Ract).card : ℝ) ≤ (P.Mslab : ℝ) := by
      exact_mod_cast (card_le_card inter_subset_right).trans (hLok.2.2.2.2.2.2.2.2.1 j z)
    calc (∑ R ∈ Rset ∩ Ract, ∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2
        ≤ ((Rset ∩ Ract).card : ℝ) *
            ∑ R ∈ Rset ∩ Ract, (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 := hcs
      _ ≤ (P.Mslab : ℝ) *
            ∑ R ∈ Rset ∩ Ract, (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (P.Mslab : ℝ) *
            ∑ R ∈ Rset, (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
  -- Combine Step 1 and Step 2
  calc ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2
      ≤ ∑ z, (P.Mslab : ℝ) * ∑ R ∈ Rset,
          (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 :=
        sum_le_sum fun z _ => hpt_z z
    _ = (P.Mslab : ℝ) * ∑ R ∈ Rset, ∑ z,
          (∑ α ∈ I.filter (fun α => L.slab α = R), y α * Bm α z) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ (P.Mslab : ℝ) * ∑ R ∈ Rset, M * ∑ α ∈ I.filter (fun α => L.slab α = R), y α ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum hslab) (Nat.cast_nonneg _)
    _ = ((P.Mslab : ℝ) * M) * ∑ α ∈ I, y α ^ 2 := by
        rw [← mul_sum, Finset.sum_fiberwise_of_maps_to (g := L.slab)
          (fun α hα => mem_image_of_mem L.slab hα)]
        ring

/-- Clause (3): piece operator norms for both `Lm` and `Bm` (`levels.md:187`). -/
private lemma piece_opNorm_both (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (P : LabGeom) (C2t : ℕ) (hP : P.Ok C2t)
    (Ce ε Cind : ℝ) (hCe : 0 ≤ Ce) (hε : 0 < ε) (hCind : 0 ≤ Cind)
    (hind : ∀ (a : V) (T₁ T₂ : Cut V d) (r : ℕ), 1 ≤ r →
      TreePairOK G d P.K P.ct P.C0 P.C1 r a T₁ T₂ →
      ∑ z, (Ce * Real.exp (ε * r) * lW G d a T₁ T₂ (C2t * r) z) *
          (Ce * Real.exp (ε * r) * qW d a T₁ T₂ z) +
        (Ce * Real.exp (ε * r) * xiW d T₁) ^ 2 ≤
        Cind * Real.exp (-(c1N9 d P.ct ε) * r))
    (l : ℕ) (hl : 1 ≤ l) (Zc : ℝ) (L : LabLevel V d Λ) (hLok : LabLevelOK G d P C2t l Zc L)
    (I : Finset Λ) (hconn : isConn (L.prox G P.K0 l) I)
    (hcard : ∀ α ∈ I, I.card ≤ L.mR P.c0 l α + 1) :
    let Lm : Λ → V → ℝ := fun α z =>
      Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z
    let Bm : Λ → V → ℝ := fun α z =>
      Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z
    let cT : ℝ := P.ct / 2 * Real.log d - 2 * ε
    let A : ℝ := ((d : ℝ) + 1) / d
    let Cpc_sh : ℝ := 2 * Cind * ((C2t : ℝ) + 1) ^ 2 * (2 / ε + 1) ^ 2
    let Cpc_reg : ℝ := 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 * ((C2t : ℝ) + 1) ^ 2 *
      (P.C1 + 2) ^ 4 * (3 / ε + 1) ^ 6 * Real.exp (P.C0 * Real.log d)
    let Cpc : ℝ := Real.sqrt (max Cpc_sh Cpc_reg)
    (∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Lm α z) ^ 2 ≤
      (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2) ∧
    (∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤
      (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2) := by
  intro Lm Bm cT A Cpc_sh Cpc_reg Cpc
  have hC1 : 1 ≤ P.C1 := hP.2.2.2.1
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hCeE0 : 0 ≤ Ce * Real.exp (ε * l) := mul_nonneg hCe (Real.exp_pos _).le
  have hJ_le : ((C2t * l : ℕ) : ℝ) + 1 ≤ ((C2t : ℝ) + 1) * ((l : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) C2t]
  have hsMax_le : (⌈P.C1 * l⌉₊ : ℝ) + 1 ≤ (P.C1 + 2) * ((l : ℝ) + 1) := by
    have hceil : (⌈P.C1 * l⌉₊ : ℝ) ≤ P.C1 * l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith
  have hLm_of_Bm : ∀ y : Λ → ℝ,
      ∑ z, (∑ α ∈ I, y α * Lm α z) ^ 2 ≤
        (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 := by
    intro y
    have hl' := lW_opNorm_le hd hdeg L I (C2t * l) y
    have h1 : ∀ z, (∑ α ∈ I, y α * Lm α z) ^ 2 =
        (Ce * Real.exp (ε * l)) ^ 2 *
          (∑ α ∈ I, y α * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) ^ 2 := fun z => by
      rw [← mul_pow, mul_sum]; congr 1; exact sum_congr rfl fun α _ => by dsimp [Lm]; ring
    have h2 : ∀ w, (∑ α ∈ I, y α * Bm α w) ^ 2 =
        (Ce * Real.exp (ε * l)) ^ 2 *
          (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) ^ 2 := fun w => by
      rw [← mul_pow, mul_sum]; congr 1; exact sum_congr rfl fun α _ => by dsimp [Bm]; ring
    simp_rw [h1, h2, ← mul_sum]
    calc (Ce * Real.exp (ε * l)) ^ 2 *
            ∑ z, (∑ α ∈ I, y α * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) ^ 2
        ≤ (Ce * Real.exp (ε * l)) ^ 2 *
            ((((C2t * l : ℕ) : ℝ) + 1) ^ 2 *
              ∑ w, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) ^ 2) :=
          mul_le_mul_of_nonneg_left hl' (sq_nonneg _)
      _ = (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((Ce * Real.exp (ε * l)) ^ 2 *
            ∑ w, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) ^ 2) := by ring
  have hboth : ∀ y : Λ → ℝ,
      (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 ≤
        (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2 := by
    intro y
    obtain ⟨α₀, hα₀⟩ := hconn.1
    have hCpc_sq : (Cpc * Real.exp (-cT * l)) ^ 2 =
        max Cpc_sh Cpc_reg * Real.exp (-(P.ct * Real.log d - 4 * ε) * l) := by
      rw [mul_pow, Real.sq_sqrt (le_trans (by dsimp [Cpc_sh]; positivity) (le_max_left _ _)),
        sq (Real.exp (-cT * l)), ← Real.exp_add]
      congr 2; dsimp [cT]; ring
    rw [hCpc_sq]
    cases hsh : L.sh α₀ with
    | true =>
      have hm1 : L.mR P.c0 l α₀ = 1 := by simp [LabLevel.mR, threshM, hsh]
      have hI2 : I.card ≤ 2 := by have := hcard α₀ hα₀; omega
      have hBm_sq : ∀ α ∈ I, ∑ w, Bm α w ^ 2 ≤ Cind * Real.exp (-(c1N9 d P.ct ε) * l) := by
        intro α _
        have hi := hind (L.aPre α) (L.T₁ α) (L.T₂ α) l hl (hLok.2.2.2.1 α)
        have hxi0 : 0 ≤ (Ce * Real.exp (ε * l) * xiW d (L.T₁ α)) ^ 2 := sq_nonneg _
        have hle : ∑ w, Bm α w ^ 2 ≤ ∑ w, Lm α w * Bm α w := by
          refine sum_le_sum fun w _ => ?_
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (qW_le_lW (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) w) hCeE0)
            (mul_nonneg hCeE0 (qW_nonneg _ _ _ _ _))
        linarith
      have hcs_I : ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 ≤
          2 * Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2 := by
        calc ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2
            ≤ ∑ w, (∑ α ∈ I, y α ^ 2) * (∑ α ∈ I, Bm α w ^ 2) :=
              sum_le_sum fun w _ => Finset.sum_mul_sq_le_sq_mul_sq I y (fun α => Bm α w)
          _ = (∑ α ∈ I, y α ^ 2) * ∑ α ∈ I, ∑ w, Bm α w ^ 2 := by
              rw [← mul_sum, sum_comm]
          _ ≤ (∑ α ∈ I, y α ^ 2) * ∑ _α ∈ I, Cind * Real.exp (-(c1N9 d P.ct ε) * l) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hBm_sq) (sum_nonneg fun _ _ => sq_nonneg _)
          _ = (I.card : ℝ) * (Cind * Real.exp (-(c1N9 d P.ct ε) * l)) * ∑ α ∈ I, y α ^ 2 := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2 := by
              have h2 : (I.card : ℝ) ≤ 2 := by exact_mod_cast hI2
              have hnn : 0 ≤ Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2 :=
                mul_nonneg (mul_nonneg hCind (Real.exp_pos _).le) (sum_nonneg fun _ _ => sq_nonneg _)
              calc (I.card : ℝ) * (Cind * Real.exp (-(c1N9 d P.ct ε) * l)) * ∑ α ∈ I, y α ^ 2
                  = (I.card : ℝ) * (Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2) := by ring
                _ ≤ 2 * (Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2) :=
                    mul_le_mul_of_nonneg_right h2 hnn
                _ = 2 * Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2 := by ring
      have hpoly := poly_le_exp (k := 2) (by norm_num) hε l
      simp only [Nat.cast_ofNat] at hpoly
      have hexp_sh : Real.exp (ε * l) * Real.exp (-(c1N9 d P.ct ε) * l) =
          Real.exp (-(P.ct * Real.log d - 4 * ε) * l) := by
        rw [← Real.exp_add]; congr 1; unfold c1N9; ring
      have hy0 : 0 ≤ ∑ α ∈ I, y α ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h1 : (((C2t * l : ℕ) : ℝ) + 1) ^ 2 ≤ ((C2t : ℝ) + 1) ^ 2 * ((l : ℝ) + 1) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hJ_le 2
      have h2 : ((C2t : ℝ) + 1) ^ 2 * ((l : ℝ) + 1) ^ 2 ≤
          ((C2t : ℝ) + 1) ^ 2 * ((2 / ε + 1) ^ 2 * Real.exp (ε * l)) :=
        mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      calc (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2
          ≤ (((C2t : ℝ) + 1) ^ 2 * ((2 / ε + 1) ^ 2 * Real.exp (ε * l))) *
              (2 * Cind * Real.exp (-(c1N9 d P.ct ε) * l) * ∑ α ∈ I, y α ^ 2) :=
            mul_le_mul (h1.trans h2) hcs_I (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = Cpc_sh * (Real.exp (ε * l) * Real.exp (-(c1N9 d P.ct ε) * l)) * ∑ α ∈ I, y α ^ 2 := by
            dsimp [Cpc_sh]; ring
        _ = Cpc_sh * Real.exp (-(P.ct * Real.log d - 4 * ε) * l) * ∑ α ∈ I, y α ^ 2 := by
            rw [hexp_sh]
        _ ≤ max Cpc_sh Cpc_reg * Real.exp (-(P.ct * Real.log d - 4 * ε) * l) * ∑ α ∈ I, y α ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hy0
    | false =>
      have hreg_q := piece_qW_opNorm_reg G hd hdeg P C2t hP l hl Zc L hLok hconn hcard hα₀ hsh y
      have hBm_eq : ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 =
          (Ce * Real.exp (ε * l)) ^ 2 *
            ∑ w, (∑ α ∈ I, y α * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun w _ => ?_
        rw [← mul_pow, mul_sum]; congr 1; exact sum_congr rfl fun α _ => by dsimp [Bm]; ring
      have hpoly := poly_le_exp (k := 6) (by norm_num) (show 0 < 2 * ε by positivity) l
      have hpoly' : ((l : ℝ) + 1) ^ 6 ≤ (3 / ε + 1) ^ 6 * Real.exp (2 * ε * l) := by
        have : ((6 : ℕ) : ℝ) / (2 * ε) = 3 / ε := by push_cast; field_simp; ring
        rw [this] at hpoly; exact hpoly
      have hpow_d := pow_inv_ceil_le_exp hd P.ct P.C0 l
      have hexp_reg : Real.exp (ε * l) ^ 2 * Real.exp (2 * ε * l) *
          Real.exp (-(P.ct * Real.log d) * l) =
          Real.exp (-(P.ct * Real.log d - 4 * ε) * l) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hpoly_prod : (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4 ≤
          ((C2t : ℝ) + 1) ^ 2 * (P.C1 + 2) ^ 4 * ((3 / ε + 1) ^ 6 * Real.exp (2 * ε * l)) := by
        have h1 := pow_le_pow_left₀ (by positivity) hJ_le 2
        have h2 := pow_le_pow_left₀ (by positivity) hsMax_le 4
        calc (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4
            ≤ (((C2t : ℝ) + 1) * ((l : ℝ) + 1)) ^ 2 * ((P.C1 + 2) * ((l : ℝ) + 1)) ^ 4 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((C2t : ℝ) + 1) ^ 2 * (P.C1 + 2) ^ 4 * ((l : ℝ) + 1) ^ 6 := by ring
          _ ≤ ((C2t : ℝ) + 1) ^ 2 * (P.C1 + 2) ^ 4 * ((3 / ε + 1) ^ 6 * Real.exp (2 * ε * l)) :=
              mul_le_mul_of_nonneg_left hpoly' (by positivity)
      have hy0 : 0 ≤ ∑ α ∈ I, y α ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have hfac0 : 0 ≤ 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 := by dsimp [A]; positivity
      have hstep1 : (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 ≤
          4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 *
            ((((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4) *
            Real.exp (ε * l) ^ 2 * ((d : ℝ)⁻¹) ^ ⌈P.ct * l - P.C0⌉₊ * ∑ α ∈ I, y α ^ 2 := by
        rw [hBm_eq]
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hreg_q (sq_nonneg (Ce * Real.exp (ε * l))))
          (sq_nonneg (((C2t * l : ℕ) : ℝ) + 1))
        exact h.trans_eq (by dsimp [A]; ring)
      have hstep2 : 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 *
            ((((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4) *
            Real.exp (ε * l) ^ 2 * ((d : ℝ)⁻¹) ^ ⌈P.ct * l - P.C0⌉₊ * ∑ α ∈ I, y α ^ 2 ≤
          Cpc_reg * Real.exp (-(P.ct * Real.log d - 4 * ε) * l) * ∑ α ∈ I, y α ^ 2 := by
        have hm1 : ((((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4) *
            ((d : ℝ)⁻¹) ^ ⌈P.ct * l - P.C0⌉₊ ≤
            (((C2t : ℝ) + 1) ^ 2 * (P.C1 + 2) ^ 4 * ((3 / ε + 1) ^ 6 * Real.exp (2 * ε * l))) *
            (Real.exp (P.C0 * Real.log d) * Real.exp (-(P.ct * Real.log d) * l)) :=
          mul_le_mul hpoly_prod hpow_d (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm1 (mul_nonneg hfac0 (sq_nonneg (Real.exp (ε * l))))) hy0
        calc 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 *
                ((((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4) *
                Real.exp (ε * l) ^ 2 * ((d : ℝ)⁻¹) ^ ⌈P.ct * l - P.C0⌉₊ * ∑ α ∈ I, y α ^ 2
            = 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 * Real.exp (ε * l) ^ 2 *
                (((((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ((⌈P.C1 * l⌉₊ : ℝ) + 1) ^ 4) *
                  ((d : ℝ)⁻¹) ^ ⌈P.ct * l - P.C0⌉₊) * ∑ α ∈ I, y α ^ 2 := by ring
          _ ≤ 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 * Real.exp (ε * l) ^ 2 *
                ((((C2t : ℝ) + 1) ^ 2 * (P.C1 + 2) ^ 4 * ((3 / ε + 1) ^ 6 * Real.exp (2 * ε * l))) *
                  (Real.exp (P.C0 * Real.log d) * Real.exp (-(P.ct * Real.log d) * l))) *
                ∑ α ∈ I, y α ^ 2 := hm2
          _ = Cpc_reg * (Real.exp (ε * l) ^ 2 * Real.exp (2 * ε * l) *
                Real.exp (-(P.ct * Real.log d) * l)) * ∑ α ∈ I, y α ^ 2 := by
              dsimp [Cpc_reg]; ring
          _ = Cpc_reg * Real.exp (-(P.ct * Real.log d - 4 * ε) * l) * ∑ α ∈ I, y α ^ 2 := by
              rw [hexp_reg]
      exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hy0)
  refine ⟨fun y => (hLm_of_Bm y).trans (hboth y), fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ (((C2t * l : ℕ) : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((C2t * l : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (C2t * l)]
    nlinarith
  calc ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2
      = 1 * ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 := (one_mul _).symm
    _ ≤ (((C2t * l : ℕ) : ℝ) + 1) ^ 2 * ∑ w, (∑ α ∈ I, y α * Bm α w) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2 := hboth y

end PieceNorms

/-! ## 6. Main theorem (`n11_tree_norm_proof`) -/

/-- Node 5 (`levels.md:82, 175, 187, 211`): `(N8)` row/column, tree-ball piece, and unretained norms. -/
theorem n11_tree_norm_proof {d : ℕ} (hd : 2 ≤ d) : N11TreeNormStmt d := by
  intro P C2t hP Ce ε hCe hε
  have hct1 : 1 / 4 ≤ P.ct := hP.1
  have hct2 : P.ct ≤ 1 / 2 := hP.2.1
  have hct0 : 0 < P.ct := by linarith
  have hC0 : 0 ≤ P.C0 := hP.2.2.1
  have hC1 : 1 ≤ P.C1 := hP.2.2.2.1
  -- Reuse root `SCLevels.N.ind` for short-class pieces
  obtain ⟨Cind, hCind, hind⟩ :=
    SCLevels.N.ind hd P.K C2t P.ct P.C0 P.C1 Ce hct0 hct2 hC0 hC1 hCe ε hε
  -- Explicit constants
  let A : ℝ := ((d : ℝ) + 1) / d
  let Crow : ℝ := 2 * Ce * A * ((C2t : ℝ) + 1) * (1 / ε + 1)
  let Ccol0 : ℝ := 2 * Ce * (P.nList : ℝ) * (1 + (P.Mslab : ℝ)) * (P.Mctr : ℝ) * A *
      (P.C1 + 2) * ((C2t : ℝ) + 1)
  let Ccol : ℝ := Ccol0 * (2 / ε + 1) ^ 2
  let Cop : ℝ := Real.sqrt (Crow * Ccol)
  let Cpc_sh : ℝ := 2 * Cind * ((C2t : ℝ) + 1) ^ 2 * (2 / ε + 1) ^ 2
  let Cpc_reg : ℝ := 4 * Ce ^ 2 * (P.Mctr : ℝ) * A ^ 2 * ((C2t : ℝ) + 1) ^ 2 *
      (P.C1 + 2) ^ 4 * (3 / ε + 1) ^ 6 * Real.exp (P.C0 * Real.log d)
  let Cpc : ℝ := Real.sqrt (max Cpc_sh Cpc_reg)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hCrow0 : 0 ≤ Crow := by dsimp [Crow, A]; positivity
  have hCcol0 : 0 ≤ Ccol := by dsimp [Ccol, Ccol0, A]; positivity
  have hCop0 : 0 ≤ Cop := Real.sqrt_nonneg _
  have hCpc0 : 0 ≤ Cpc := Real.sqrt_nonneg _
  refine ⟨Crow, Ccol, Cop, Cpc, hCrow0, hCcol0, hCop0, hCpc0, ?_⟩
  intro V _ _ G _ hdeg l hl Zc hZc Λ _ _ L hLok
  -- Local abbreviations matching the frozen statement
  let Lm : Λ → V → ℝ := fun α z =>
    Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z
  let Bm : Λ → V → ℝ := fun α z =>
    Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z
  let cT : ℝ := P.ct / 2 * Real.log d - 2 * ε
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hCeE0 : 0 ≤ Ce * Real.exp (ε * l) := mul_nonneg hCe (Real.exp_pos _).le
  have hJ_le : ((C2t * l : ℕ) : ℝ) + 1 ≤ ((C2t : ℝ) + 1) * ((l : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) C2t]
  have hsMax_le : (⌈P.C1 * l⌉₊ : ℝ) + 1 ≤ (P.C1 + 2) * ((l : ℝ) + 1) := by
    have hceil : (⌈P.C1 * l⌉₊ : ℝ) ≤ P.C1 * l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith
  have hexp2 : Real.exp (ε * l) * Real.exp (ε * l) = Real.exp (2 * ε * l) := by
    rw [← Real.exp_add]; congr 1; ring
  -- Clause (1a): row `ℓ¹` bound for `Lm`
  have hrowL : ∀ α : Λ, ∑ z, Lm α z ≤ Crow * Real.exp (2 * ε * l) := by
    intro α
    have hq := qW_row_sum_le hd hdeg (hLok.2.2.2.1 α).2.1 (hLok.2.2.2.1 α).2.2.1
    have hq0 : 0 ≤ ∑ w, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w :=
      sum_nonneg fun _ _ => qW_nonneg _ _ _ _ _
    have hlw := lW_row_sum_eq hd hdeg (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l)
    have hpoly := poly_le_exp (k := 1) le_rfl hε l
    simp only [Nat.cast_one, pow_one] at hpoly
    calc ∑ z, Lm α z
        = Ce * Real.exp (ε * l) * ∑ z, lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z :=
          (mul_sum _ _ _).symm
      _ = Ce * Real.exp (ε * l) * (((C2t * l : ℕ) : ℝ) + 1) *
            ∑ w, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w := by rw [hlw]; ring
      _ ≤ Ce * Real.exp (ε * l) * (((C2t : ℝ) + 1) * ((l : ℝ) + 1)) * (2 * A) := by
          gcongr
      _ ≤ Ce * Real.exp (ε * l) * (((C2t : ℝ) + 1) * ((1 / ε + 1) * Real.exp (ε * l))) * (2 * A) := by
          gcongr
      _ = Crow * Real.exp (2 * ε * l) := by
          dsimp [Crow]; rw [← hexp2]; ring
  -- Clause (1b): row `ℓ¹` bound for `Bm`
  have hrowB : ∀ α : Λ, ∑ z, Bm α z ≤ Crow * Real.exp (2 * ε * l) := by
    intro α
    exact (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (qW_le_lW (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) hCeE0).trans (hrowL α)
  -- Clause (2a): full-system column sum for `Lm`
  have hcolL : ∀ z : V, ∑ α, Lm α z ≤ Ccol * Real.exp (2 * ε * l) := by
    intro z
    let CQ : ℝ := (P.nList : ℝ) * (1 + (P.Mslab : ℝ)) *
      (2 * (P.Mctr : ℝ) * A * ((⌈P.C1 * l⌉₊ : ℝ) + 1))
    have hqcol : ∀ w : V, ∑ α : Λ, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w ≤ CQ :=
      full_qW_col_sum_le hd hdeg P C2t l Zc L hLok
    have hlcol : ∑ α : Λ, lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z ≤
        (((C2t * l : ℕ) : ℝ) + 1) * CQ := by
      unfold lW
      rw [sum_comm]
      calc ∑ j ∈ range (C2t * l + 1), ∑ α : Λ, ∑ w : V,
              qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w * |SCTransport.nbMat G d j w z|
          = ∑ j ∈ range (C2t * l + 1), ∑ w : V,
              (∑ α : Λ, qW d (L.aPre α) (L.T₁ α) (L.T₂ α) w) * SCTransport.nbMat G d j w z := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun w _ => ?_
            rw [sum_mul]
            exact sum_congr rfl fun α _ => by
              rw [abs_of_nonneg (SCCutsPre.N.p9_norm_aux.nbMat_nonneg hd hdeg j w z)]
        _ ≤ ∑ j ∈ range (C2t * l + 1), ∑ w : V, CQ * SCTransport.nbMat G d j w z := by
            refine sum_le_sum fun j _ => sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_right (hqcol w) (SCCutsPre.N.p9_norm_aux.nbMat_nonneg hd hdeg j w z)
        _ = (((C2t * l : ℕ) : ℝ) + 1) * CQ := by
            have hc : ∀ j : ℕ, ∑ w : V, CQ * SCTransport.nbMat G d j w z = CQ := fun j => by
              rw [← mul_sum, nbMat_colSum hd hdeg j z, mul_one]
            rw [sum_congr rfl (fun j _ => hc j), sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hCQ0 : 0 ≤ CQ := by dsimp [CQ, A]; positivity
    have hCQ_le : CQ ≤ (P.nList : ℝ) * (1 + (P.Mslab : ℝ)) *
        (2 * (P.Mctr : ℝ) * A * ((P.C1 + 2) * ((l : ℝ) + 1))) := by
      dsimp [CQ]; gcongr
    have hpoly := poly_le_exp (k := 2) (by norm_num) hε l
    simp only [Nat.cast_ofNat] at hpoly
    calc ∑ α : Λ, Lm α z
        = Ce * Real.exp (ε * l) * ∑ α : Λ, lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z :=
          (mul_sum _ _ _).symm
      _ ≤ Ce * Real.exp (ε * l) * ((((C2t * l : ℕ) : ℝ) + 1) * CQ) :=
          mul_le_mul_of_nonneg_left hlcol hCeE0
      _ ≤ Ce * Real.exp (ε * l) * ((((C2t : ℝ) + 1) * ((l : ℝ) + 1)) *
            ((P.nList : ℝ) * (1 + (P.Mslab : ℝ)) *
              (2 * (P.Mctr : ℝ) * A * ((P.C1 + 2) * ((l : ℝ) + 1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hJ_le hCQ_le hCQ0 (by positivity)) hCeE0
      _ = Ccol0 * Real.exp (ε * l) * ((l : ℝ) + 1) ^ 2 := by dsimp [Ccol0]; ring
      _ ≤ Ccol0 * Real.exp (ε * l) * ((2 / ε + 1) ^ 2 * Real.exp (ε * l)) :=
          mul_le_mul_of_nonneg_left hpoly (by dsimp [Ccol0, A]; positivity)
      _ = Ccol * Real.exp (2 * ε * l) := by dsimp [Ccol]; rw [← hexp2]; ring
  -- Clause (2b): full-system `B` operator norm via Schur test
  have hopB : ∀ y : Λ → ℝ, ∑ z, (∑ α, y α * Bm α z) ^ 2 ≤
      (Cop * Real.exp (2 * ε * l)) ^ 2 * ∑ α, y α ^ 2 := by
    intro y
    have hcolB : ∀ z : V, ∑ α, Bm α z ≤ Ccol * Real.exp (2 * ε * l) := fun z =>
      (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
        (qW_le_lW (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z) hCeE0).trans (hcolL z)
    have hsch := opNorm_sq_le_row_mul_col (univ : Finset Λ) Bm
      (fun α z => mul_nonneg hCeE0 (qW_nonneg _ _ _ _ _))
      (mul_nonneg hCcol0 (Real.exp_pos _).le) (fun α _ => hrowB α) hcolB y
    have hconst : Crow * Real.exp (2 * ε * l) * (Ccol * Real.exp (2 * ε * l)) =
        (Cop * Real.exp (2 * ε * l)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hCrow0 hCcol0)]; ring
    exact hsch.trans_eq (by rw [hconst])
  -- Clause (3): piece operator norms for `Lm` and `Bm`
  have hpiece : ∀ I : Finset Λ, isConn (L.prox G P.K0 l) I →
      (∀ α ∈ I, I.card ≤ L.mR P.c0 l α + 1) →
      (∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Lm α z) ^ 2 ≤
        (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2) ∧
      (∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤
        (Cpc * Real.exp (-cT * l)) ^ 2 * ∑ α ∈ I, y α ^ 2) :=
    fun I hconn hcard =>
      piece_opNorm_both G hd hdeg P C2t hP Ce ε Cind hCe hε hCind
        (hind V G hdeg) l hl Zc L hLok I hconn hcard
  -- Clause (4): unretained-set `B` operator norm
  have hunret : ∀ (j : ℕ) (I : Finset Λ),
      (∀ α ∈ I, L.lst α = j ∧ L.sh α = false ∧ (compOf (L.prox G P.K0 l) I α).card < L.mR P.c0 l α) →
      ∀ y : Λ → ℝ, ∑ z, (∑ α ∈ I, y α * Bm α z) ^ 2 ≤
        ((P.Mslab : ℝ) * (Cpc * Real.exp (-cT * l)) ^ 2) * ∑ α ∈ I, y α ^ 2 :=
    fun j I hI y =>
      unretained_Bm_opNorm G P C2t hP l Zc L hLok Bm
        (fun α z hq => by dsimp [Bm]; rw [hq, mul_zero])
        ((Cpc * Real.exp (-cT * l)) ^ 2) (sq_nonneg _)
        (fun I' hc hcd => (hpiece I' hc hcd).2) j I hI y
  exact ⟨hrowL, hrowB, hcolL, hopB, hpiece, hunret⟩

end CritFPTAS.SCLevelsN1518.N
