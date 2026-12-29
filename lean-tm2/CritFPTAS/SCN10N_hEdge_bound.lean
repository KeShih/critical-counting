import CritFPTAS.SCN10Defs

/-!
# SCN10 node `hEdge_bound` (proof)

Proves `hEdge_bound` (`SCN10Nodes.lean:286`, `proof/levels.md:141-143`, `reports/SCN10-design.md` §4, §9.2a).
Imports only the sorry-free module `CritFPTAS.SCN10Defs`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section LowAct

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem hellG_nonneg (a b : ℝ) : 0 ≤ hellG a b := sq_nonneg _

private theorem hellG_symm (a b : ℝ) : hellG a b = hellG b a := by unfold hellG; ring

private theorem hellG_self (a : ℝ) : hellG a a = 0 := by unfold hellG; ring

/-- Joint convexity of `hellG` (`SCN10Nodes.lean:115`). -/
private theorem hellG_mix {p a₁ a₂ b₁ b₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    hellG (p * a₁ + (1 - p) * a₂) (p * b₁ + (1 - p) * b₂) ≤
      p * hellG a₁ b₁ + (1 - p) * hellG a₂ b₂ := by
  have hq : 0 ≤ 1 - p := by linarith
  set x₁ := Real.sqrt a₁; set x₂ := Real.sqrt a₂; set y₁ := Real.sqrt b₁; set y₂ := Real.sqrt b₂
  have hx₁ : x₁ ^ 2 = a₁ := Real.sq_sqrt ha₁
  have hx₂ : x₂ ^ 2 = a₂ := Real.sq_sqrt ha₂
  have hy₁ : y₁ ^ 2 = b₁ := Real.sq_sqrt hb₁
  have hy₂ : y₂ ^ 2 = b₂ := Real.sq_sqrt hb₂
  have hX : 0 ≤ p * a₁ + (1 - p) * a₂ := by positivity
  have hY : 0 ≤ p * b₁ + (1 - p) * b₂ := by positivity
  have hsX := Real.sq_sqrt hX
  have hsY := Real.sq_sqrt hY
  have hcs : p * (x₁ * y₁) + (1 - p) * (x₂ * y₂) ≤
      Real.sqrt (p * a₁ + (1 - p) * a₂) * Real.sqrt (p * b₁ + (1 - p) * b₂) := by
    rw [← Real.sqrt_mul hX]
    apply Real.le_sqrt_of_sq_le
    rw [← hx₁, ← hx₂, ← hy₁, ← hy₂]
    nlinarith [mul_nonneg hp0 hq, sq_nonneg (x₁ * y₂ - x₂ * y₁),
      mul_nonneg (mul_nonneg hp0 hq) (sq_nonneg (x₁ * y₂ - x₂ * y₁))]
  unfold hellG
  nlinarith [hcs, hsX, hsY, hx₁, hx₂, hy₁, hy₂]

/-- Minkowski bound for `hcE` (`SCN10Nodes.lean:153`). -/
private theorem hellG_hcE_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V)
    (φ ψ : Finset V → ℝ) :
    hellG (hcE G b T (fun J => φ J ^ 2)) (hcE G b T (fun J => ψ J ^ 2)) ≤
      hcE G b T (fun J => (φ J - ψ J) ^ 2) := by
  set w : Finset V → ℝ := fun J => (∏ v ∈ J, b v) / Zw G b T
  have hw : ∀ J, 0 ≤ w J := fun J =>
    div_nonneg (prod_nonneg fun v _ => hb v) (Zw_pos (G := G) hb T).le
  have hE : ∀ h : Finset V → ℝ, hcE G b T h = ∑ J ∈ indepSets G T, w J * h J := fun h => by
    unfold hcE
    rw [sum_div]
    refine sum_congr rfl fun J _ => ?_
    simp only [w]
    ring
  set A := hcE G b T (fun J => φ J ^ 2)
  set B := hcE G b T (fun J => ψ J ^ 2)
  set C := hcE G b T (fun J => φ J * ψ J)
  have hA : 0 ≤ A := hcE_nonneg hb fun J _ => sq_nonneg _
  have hB : 0 ≤ B := hcE_nonneg hb fun J _ => sq_nonneg _
  have hdiff : hcE G b T (fun J => (φ J - ψ J) ^ 2) = A + B - 2 * C := by
    simp only [A, B, C, hE]
    have h1 : ∀ J, w J * (φ J - ψ J) ^ 2 =
        w J * φ J ^ 2 + w J * ψ J ^ 2 - 2 * (w J * (φ J * ψ J)) := fun J => by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hcs : C ≤ Real.sqrt A * Real.sqrt B := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (indepSets G T)
      (fun J => Real.sqrt (w J) * φ J) (fun J => Real.sqrt (w J) * ψ J)
    have hC : ∑ J ∈ indepSets G T, (Real.sqrt (w J) * φ J) * (Real.sqrt (w J) * ψ J) = C := by
      simp only [C, hE]
      refine sum_congr rfl fun J _ => ?_
      calc (Real.sqrt (w J) * φ J) * (Real.sqrt (w J) * ψ J)
          = (Real.sqrt (w J) * Real.sqrt (w J)) * (φ J * ψ J) := by ring
        _ = w J * (φ J * ψ J) := by rw [Real.mul_self_sqrt (hw J)]
    have hAs : ∑ J ∈ indepSets G T, (Real.sqrt (w J) * φ J) ^ 2 = A := by
      simp only [A, hE]
      refine sum_congr rfl fun J _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw J)]
    have hBs : ∑ J ∈ indepSets G T, (Real.sqrt (w J) * ψ J) ^ 2 = B := by
      simp only [B, hE]
      refine sum_congr rfl fun J _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw J)]
    rwa [hC, hAs, hBs] at h1
  unfold hellG
  rw [hdiff]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, hcs]

/-- Triangle inequality plus Cauchy-Schwarz for `hellG` along a chain (`SCN10Sub.lean:38`). -/
private theorem hellG_chain_le (k : ℕ) (a : ℝ) (bs : ℕ → ℝ) :
    hellG a (bs 0) ≤
      ((k : ℝ) + 1) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)) := by
  set y := Real.sqrt a
  set x : ℕ → ℝ := fun j => Real.sqrt (bs j)
  have htri : ∀ m : ℕ, |y - x 0| ≤ |y - x m| + ∑ j ∈ range m, |x (j + 1) - x j| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hstep : |y - x m| ≤ |y - x (m + 1)| + |x (m + 1) - x m| :=
        abs_sub_le y (x (m + 1)) (x m)
      linarith
  set g : ℕ → ℝ := fun j => if j < k then |x (j + 1) - x j| else |y - x k|
  have hsum_g : ∑ j ∈ range (k + 1), g j = |y - x k| + ∑ j ∈ range k, |x (j + 1) - x j| := by
    rw [sum_range_succ]
    have h0 : g k = |y - x k| := by simp [g]
    have h1 : ∑ j ∈ range k, g j = ∑ j ∈ range k, |x (j + 1) - x j| :=
      sum_congr rfl fun j hj => by simp [g, mem_range.mp hj]
    rw [h0, h1, add_comm]
  have hsum_g2 : ∑ j ∈ range (k + 1), g j ^ 2 =
      hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j) := by
    rw [sum_range_succ]
    have h0 : g k ^ 2 = hellG a (bs k) := by
      simp only [g, lt_irrefl, ↓reduceIte, sq_abs]
      rfl
    have h1 : ∑ j ∈ range k, g j ^ 2 = ∑ j ∈ range k, hellG (bs (j + 1)) (bs j) :=
      sum_congr rfl fun j hj => by
        simp only [g, mem_range.mp hj, ↓reduceIte, sq_abs]
        rfl
    rw [h0, h1, add_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (k + 1)) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at hcs
  have hle : |y - x 0| ≤ ∑ j ∈ range (k + 1), g j := by rw [hsum_g]; exact htri k
  have hsq : |y - x 0| ^ 2 ≤ (∑ j ∈ range (k + 1), g j) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (y - x 0)]) hle
  calc hellG a (bs 0) = |y - x 0| ^ 2 := by unfold hellG; rw [sq_abs]
    _ ≤ (∑ j ∈ range (k + 1), g j) ^ 2 := hsq
    _ ≤ ((k : ℝ) + 1) * ∑ j ∈ range (k + 1), g j ^ 2 := hcs
    _ = ((k : ℝ) + 1) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)) := by
        rw [hsum_g2]

/-- Single-site expectation split (`SCN10Nodes.lean:160`). -/
private theorem hcE_split {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x : V} (hx : x ∈ T)
    (h : Finset V → ℝ) :
    hcE G b T h = hcOcc G b T x * hcE G b (delN G T x) (fun J => h (insert x J)) +
      (1 - hcOcc G b T x) * hcE G b (T.erase x) h := by
  have hZT := Zw_pos (G := G) hb T
  have hZ1 := Zw_pos (G := G) hb (T.erase x)
  have hZ2 := Zw_pos (G := G) hb (delN G T x)
  have hdel := Zw_delete (G := G) b hx
  have hs := SCGen.sum_split (G := G) b hx h
  have hp : hcOcc G b T x = b x * Zw G b (delN G T x) / Zw G b T := hcOcc_eq hb hx
  have h1p : 1 - hcOcc G b T x = Zw G b (T.erase x) / Zw G b T := by
    rw [hp, eq_div_iff hZT.ne', sub_mul, div_mul_cancel₀ _ hZT.ne']
    linarith
  rw [h1p, hp]
  unfold hcE
  rw [hs]
  field_simp
  ring

/-- Uniform-activity occupancy upper bound (`SCN10Nodes.lean:181`). -/
private theorem hcOcc_le_act {u : ℝ} (hu : 0 ≤ u) (T : Finset V) (x : V) :
    hcOcc G (fun _ => u) T x ≤ u / (1 + u) := by
  by_cases hx : x ∈ T
  · rw [hcOcc_eq (fun _ => hu) hx]
    have hdel := Zw_delete (G := G) (fun _ => u) hx
    have hmono : Zw G (fun _ => u) (delN G T x) ≤ Zw G (fun _ => u) (T.erase x) := by
      rw [Zw_const, Zw_const]; exact Z_mono hu (filter_subset _ _)
    have h2 := Zw_pos (G := G) (fun _ => hu) (delN G T x)
    have h3 := Zw_pos (G := G) (fun _ => hu) (T.erase x)
    rw [hdel, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmono hu]
  · rw [hcOcc_of_notMem _ hx]; positivity

/-- Partition-function ratio bound for subsets (`SCN10Nodes.lean:196`). -/
private theorem Z_le_pow_sdiff {lam : ℝ} (hl : 0 ≤ lam) {T T' : Finset V} (h : T' ⊆ T) :
    Z G lam T ≤ (1 + lam) ^ (T \ T').card * Z G lam T' := by
  induction hn : (T \ T').card generalizing T with
  | zero =>
    have h0 : T \ T' = ∅ := card_eq_zero.mp hn
    have hTT : T = T' := le_antisymm (sdiff_eq_empty_iff_subset.mp h0) h
    subst hTT; simp
  | succ n ih =>
    obtain ⟨v, hv⟩ : (T \ T').Nonempty := card_pos.mp (by omega)
    rw [mem_sdiff] at hv
    have hT'v : T' ⊆ T.erase v := fun y hy => mem_erase.mpr ⟨fun e => hv.2 (e ▸ hy), h hy⟩
    have hcard : ((T.erase v) \ T').card = n := by
      have e : (T.erase v) \ T' = (T \ T').erase v := by
        ext y; simp only [mem_sdiff, mem_erase]; tauto
      rw [e, card_erase_of_mem (mem_sdiff.mpr hv), hn]; rfl
    have h1 := ih hT'v hcard
    have hdel := Z_delete (G := G) lam hv.1
    have hmono : Z G lam (delN G T v) ≤ Z G lam (T.erase v) := Z_mono hl (filter_subset _ _)
    have hZ := Z_pos (G := G) hl T'
    calc Z G lam T = Z G lam (T.erase v) + lam * Z G lam (delN G T v) := hdel
      _ ≤ (1 + lam) * Z G lam (T.erase v) := by nlinarith [mul_le_mul_of_nonneg_left hmono hl]
      _ ≤ (1 + lam) * ((1 + lam) ^ n * Z G lam T') := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 + lam) ^ (n + 1) * Z G lam T' := by ring

/-- Induced-subgraph expectation domination (`SCN10Nodes.lean:221`). -/
private theorem hcE_sub_le {lam : ℝ} (hl : 0 ≤ lam) {T T' : Finset V} (hTT' : T' ⊆ T)
    (h : Finset V → ℝ) (hh : ∀ J ∈ indepSets G T, 0 ≤ h J) :
    hcE G (fun _ => lam) T' h ≤ (1 + lam) ^ (T \ T').card * hcE G (fun _ => lam) T h := by
  have hZ := Z_le_pow_sdiff (G := G) hl hTT'
  have hZ' := Z_pos (G := G) hl T'
  have hZT := Z_pos (G := G) hl T
  have hsub : ∑ J ∈ indepSets G T', (∏ v ∈ J, (fun _ => lam) v) * h J ≤
      ∑ J ∈ indepSets G T, (∏ v ∈ J, (fun _ => lam) v) * h J := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro J hJ; rw [mem_indepSets] at hJ ⊢; exact ⟨hJ.1.trans hTT', hJ.2⟩
    · intro J hJ _; exact mul_nonneg (prod_nonneg fun _ _ => hl) (hh J hJ)
  have hS : 0 ≤ ∑ J ∈ indepSets G T, (∏ v ∈ J, (fun _ => lam) v) * h J :=
    sum_nonneg fun J hJ => mul_nonneg (prod_nonneg fun _ _ => hl) (hh J hJ)
  unfold hcE
  rw [Zw_const, Zw_const]
  calc (∑ J ∈ indepSets G T', (∏ v ∈ J, (fun _ => lam) v) * h J) / Z G lam T'
      ≤ (∑ J ∈ indepSets G T, (∏ v ∈ J, (fun _ => lam) v) * h J) / Z G lam T' :=
        div_le_div_of_nonneg_right hsub hZ'.le
    _ = (Z G lam T / Z G lam T') *
          ((∑ J ∈ indepSets G T, (∏ v ∈ J, (fun _ => lam) v) * h J) / Z G lam T) := by
        field_simp
    _ ≤ (1 + lam) ^ (T \ T').card *
          ((∑ J ∈ indepSets G T, (∏ v ∈ J, (fun _ => lam) v) * h J) / Z G lam T) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hZ').mpr hZ) (div_nonneg hS hZT.le)

/-- One-site peeling bound (`SCN10Nodes.lean:254`). -/
private theorem hellG_peel {u : ℝ} (hu : 0 ≤ u) {T : Finset V} {w : V} (hw : w ∈ T)
    (f : Finset V → ℝ) :
    hellG (hcE G (fun _ => u) (T.erase w) (fun J => f J ^ 2))
        (hcE G (fun _ => u) T (fun J => f J ^ 2)) ≤
      u / (1 + u) * hEdge G u T w f := by
  have hb : ∀ _ : V, (0 : ℝ) ≤ u := fun _ => hu
  set p := hcOcc G (fun _ => u) T w with hp
  set e := hcE G (fun _ => u) (delN G T w) (fun J => f (insert w J) ^ 2)
  set c := hcE G (fun _ => u) (T.erase w) (fun J => f J ^ 2)
  have hp0 : 0 ≤ p := hcE_nonneg hb fun J _ => by unfold occ; split_ifs <;> norm_num
  have hp1 : p ≤ 1 := by
    have := hcE_mono (G := G) hb (T := T) (f := occ w) (f' := fun _ => 1)
      (fun J _ => by unfold occ; split_ifs <;> norm_num)
    rwa [hcE_const hb] at this
  have hpu : p ≤ u / (1 + u) := hcOcc_le_act hu T w
  have he : 0 ≤ e := hcE_nonneg hb fun J _ => sq_nonneg _
  have hc : 0 ≤ c := hcE_nonneg hb fun J _ => sq_nonneg _
  have hsplit : hcE G (fun _ => u) T (fun J => f J ^ 2) = p * e + (1 - p) * c :=
    hcE_split hb hw (fun J => f J ^ 2)
  rw [hsplit]
  have hmix := hellG_mix hp0 hp1 hc hc he hc
  have hc' : p * c + (1 - p) * c = c := by ring
  rw [hc', hellG_self, mul_zero, add_zero] at hmix
  have hE : hEdge G u T w f = hellG e c := rfl
  rw [hE, hellG_symm e c]
  exact le_trans hmix (mul_le_mul_of_nonneg_right hpu (hellG_nonneg _ _))

private theorem hcE_add (b : V → ℝ) (T : Finset V) (h₁ h₂ : Finset V → ℝ) :
    hcE G b T (fun J => h₁ J + h₂ J) = hcE G b T h₁ + hcE G b T h₂ := by
  unfold hcE
  simp_rw [mul_add]
  rw [sum_add_distrib, add_div]

private theorem hcE_sum {ι : Type*} (b : V → ℝ) (T : Finset V) (s : Finset ι)
    (F : ι → Finset V → ℝ) :
    hcE G b T (fun J => ∑ i ∈ s, F i J) = ∑ i ∈ s, hcE G b T (F i) := by
  unfold hcE
  simp_rw [mul_sum]
  rw [sum_comm, sum_div]

/-- Monotonicity of `flipSq` under enlarging the vertex set. -/
private theorem flipSq_mono {T' T : Finset V} (hTT' : T' ⊆ T) (f : Finset V → ℝ)
    (J : Finset V) (z : V) : flipSq G T' f J z ≤ flipSq G T f J z := by
  unfold flipSq
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rw [mem_indepSets] at h1 ⊢
    exact ⟨h1.1.trans hTT', h1.2⟩
  · exact sq_nonneg _
  · exact le_rfl

/-- Adding `x` to an independent set of `delN G T x` is a feasible flip of `G[T]`. -/
private theorem flipSq_delN_eq {T : Finset V} {x : V} (hx : x ∈ T) (f : Finset V → ℝ)
    {J : Finset V} (hJ : J ∈ indepSets G (delN G T x)) :
    (f (insert x J) - f J) ^ 2 = flipSq G T f J x := by
  rw [mem_indepSets] at hJ
  have hxJ : x ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJ.1 h)).1).1 rfl
  have hflip : flipSet J x = insert x J := by unfold flipSet; rw [if_neg hxJ]
  have hfeas : flipSet J x ∈ indepSets G T := by
    rw [hflip, mem_indepSets]
    refine ⟨insert_subset hx (hJ.1.trans ((filter_subset _ _).trans (erase_subset _ _))), ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJ.1 hb')).2
    · exact fun h => (mem_filter.mp (hJ.1 ha')).2 h.symm
    · exact hJ.2 a ha' b hb'
  unfold flipSq
  rw [if_pos hfeas, hflip]
  ring

private theorem list_take_succ {α : Type*} :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), l.take (j + 1) = l.take j ++ [l[j]]
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: t, j + 1, hj => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (a :: ·) (list_take_succ t j (Nat.lt_of_succ_lt_succ hj))

private theorem list_getElem_not_mem_take {α : Type*} :
    ∀ (l : List α), l.Nodup → ∀ (j : ℕ) (hj : j < l.length), l[j] ∉ l.take j
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp
  | a :: t, hl, j + 1, hj => by
    rw [List.nodup_cons] at hl
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.mem_cons, not_or]
    refine ⟨?_, list_getElem_not_mem_take t hl.2 j (Nat.lt_of_succ_lt_succ hj)⟩
    intro heq
    exact hl.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))

/-- Metric coupling bound for the two-point root distance (`SCN10Nodes.lean:286`, `proof/levels.md:141-143`). -/
theorem hEdge_bound_proof {d : ℕ} {u : ℝ} (hu : 0 < u) [Fintype V]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (f : Finset V → ℝ) :
    ∀ (L : ℕ) (T : Finset V), T.card ≤ L + 1 → ∀ x ∈ T,
      hEdge G u T x f ≤ hcE G (fun _ => u) T (fun J =>
        ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z) := by
  have hu0 : 0 ≤ u := hu.le
  have hb : ∀ _ : V, (0 : ℝ) ≤ u := fun _ => hu0
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  have hc0 : 0 ≤ lowC0 d u := by unfold lowC0; positivity
  have hθ : 0 ≤ lowTheta d u := by unfold lowTheta; positivity
  intro L
  induction L with
  | zero =>
    intro T hcard x hx
    have herase : T.erase x = ∅ := by
      have hc : (T.erase x).card = 0 := by rw [card_erase_of_mem hx]; omega
      exact card_eq_zero.mp hc
    have hdel : delN G T x = ∅ := by unfold delN; rw [herase]; rfl
    have hstep1 : hEdge G u T x f ≤
        hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) := by
      unfold hEdge
      rw [herase, ← hdel]
      refine le_trans (hellG_hcE_le hb (delN G T x) (fun J => f (insert x J)) f) ?_
      exact hcE_mono hb fun J hJ => (flipSq_delN_eq hx f hJ).le
    have hdelSub : delN G T x ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
    have hsub := hcE_sub_le (G := G) hu0 hdelSub (fun J => flipSq G T f J x)
      (fun J _ => flipSq_nonneg T f J x)
    have hdiffCard : (T \ delN G T x).card ≤ d + 2 := by
      calc (T \ delN G T x).card ≤ T.card := card_le_card sdiff_subset
        _ ≤ 1 := hcard
        _ ≤ d + 2 := by omega
    have hpow : (1 + u) ^ (T \ delN G T x).card ≤ lowC0 d u := by
      unfold lowC0
      have hp : (1 + u) ^ (T \ delN G T x).card ≤ (1 + u) ^ (d + 2) :=
        pow_le_pow_right₀ h1u hdiffCard
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + u by linarith) (d + 2)]
    have hE0 : 0 ≤ hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
      hcE_nonneg hb fun J _ => flipSq_nonneg T f J x
    have hsum : (fun J => ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) 0 x z) =
        fun J => lowC0 d u * flipSq G T f J x := by
      funext J
      have hite : ∀ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) 0 x z =
          if z = x then flipSq G T f J z * lowC0 d u else 0 := by
        intro z _
        unfold wtRec
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [hzx, Ne.symm hzx]
      rw [sum_congr rfl hite, sum_ite_eq' T x, if_pos hx, mul_comm]
    rw [hsum, hcE_const_mul]
    calc hEdge G u T x f
        ≤ hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) := hstep1
      _ ≤ (1 + u) ^ (T \ delN G T x).card * hcE G (fun _ => u) T (fun J => flipSq G T f J x) := hsub
      _ ≤ lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
          mul_le_mul_of_nonneg_right hpow hE0
  | succ L ih =>
    intro T hcard x hx
    set Nx : Finset V := (T.erase x).filter (G.Adj x) with hNx_def
    set ws : List V := Nx.toList with hws_def
    set k : ℕ := ws.length with hk_def
    have hws_nodup : ws.Nodup := Finset.nodup_toList Nx
    have hws_mem : ∀ w, w ∈ ws ↔ w ∈ Nx := fun w => Finset.mem_toList
    have hk_eq : k = Nx.card := Finset.length_toList Nx
    have hNx_sub_nbr : Nx ⊆ G.neighborFinset x := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.mp hw).2
    have hk_le : k ≤ d + 1 := by
      calc k = Nx.card := hk_eq
        _ ≤ (G.neighborFinset x).card := card_le_card hNx_sub_nbr
        _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
        _ ≤ d + 1 := hdeg x
    have hk1_le : (k : ℝ) + 1 ≤ (d : ℝ) + 2 := by
      have : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hk_le
      linarith
    set Ts : ℕ → Finset V := fun j => (T.erase x) \ (ws.take j).toFinset with hTs_def
    have hTs0 : Ts 0 = T.erase x := by simp [Ts]
    have hTsk : Ts k = delN G T x := by
      ext v
      simp only [Ts, hk_def, List.take_length, List.mem_toFinset, hws_mem, Nx, delN, mem_sdiff,
        mem_filter]
      tauto
    have hTs_sub : ∀ j, Ts j ⊆ T := fun j => sdiff_subset.trans (erase_subset _ _)
    have hTs_card : ∀ j, (Ts j).card ≤ L + 1 := fun j => by
      have h1 : (Ts j).card ≤ (T.erase x).card := card_le_card sdiff_subset
      rw [card_erase_of_mem hx] at h1
      omega
    have hTs_mem : ∀ (j : ℕ) (hj : j < k), ws[j] ∈ Ts j := fun j hj => by
      rw [hTs_def, mem_sdiff, List.mem_toFinset]
      have hmem : ws[j] ∈ Nx := (hws_mem _).mp (List.getElem_mem hj)
      exact ⟨(mem_filter.mp hmem).1, list_getElem_not_mem_take ws hws_nodup j hj⟩
    have hTs_succ : ∀ (j : ℕ) (hj : j < k), Ts (j + 1) = (Ts j).erase ws[j] := fun j hj => by
      ext v
      simp only [Ts, list_take_succ ws j hj, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, mem_sdiff, mem_union, mem_singleton, mem_erase]
      tauto
    set a := hcE G (fun _ => u) (delN G T x) (fun J => f (insert x J) ^ 2)
    set bs : ℕ → ℝ := fun j => hcE G (fun _ => u) (Ts j) (fun J => f J ^ 2)
    have hchain : hEdge G u T x f ≤
        ((k : ℝ) + 1) * hellG a (bs k) +
          ∑ j ∈ range k, ((k : ℝ) + 1) * hellG (bs (j + 1)) (bs j) := by
      have h0 : hEdge G u T x f = hellG a (bs 0) := by
        unfold hEdge
        simp only [a, bs, hTs0]
      rw [h0, ← mul_sum, ← mul_add]
      exact hellG_chain_le k a bs
    -- Link 0: `((k : ℝ) + 1) * hellG a (bs k) ≤ lowC0 d u * hcE T (flipSq · x)`
    have hlink0 : ((k : ℝ) + 1) * hellG a (bs k) ≤
        lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) := by
      have hbsk : bs k = hcE G (fun _ => u) (delN G T x) (fun J => f J ^ 2) := by
        simp only [bs, hTsk]
      have hm : hellG a (bs k) ≤ hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) := by
        rw [hbsk]
        refine le_trans (hellG_hcE_le hb (delN G T x) (fun J => f (insert x J)) f) ?_
        exact hcE_mono hb fun J hJ => (flipSq_delN_eq hx f hJ).le
      have hdelSub : delN G T x ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
      have hsub := hcE_sub_le (G := G) hu0 hdelSub (fun J => flipSq G T f J x)
        (fun J _ => flipSq_nonneg T f J x)
      have hdiff_sub : T \ delN G T x ⊆ insert x Nx := by
        intro v hv
        rw [mem_sdiff, delN, mem_filter, mem_erase] at hv
        by_cases hvx : v = x
        · exact mem_insert.mpr (Or.inl hvx)
        · refine mem_insert_of_mem ?_
          rw [hNx_def, mem_filter, mem_erase]
          refine ⟨⟨hvx, hv.1⟩, ?_⟩
          by_contra hna
          exact hv.2 ⟨⟨hvx, hv.1⟩, hna⟩
      have hdiffCard : (T \ delN G T x).card ≤ d + 2 := by
        calc (T \ delN G T x).card ≤ (insert x Nx).card := card_le_card hdiff_sub
          _ ≤ Nx.card + 1 := card_insert_le x Nx
          _ = k + 1 := by rw [hk_eq]
          _ ≤ d + 2 := by omega
      have hpow : (1 + u) ^ (T \ delN G T x).card ≤ (1 + u) ^ (d + 2) :=
        pow_le_pow_right₀ h1u hdiffCard
      have hE0 : 0 ≤ hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
        hcE_nonneg hb fun J _ => flipSq_nonneg T f J x
      have hcoef : ((k : ℝ) + 1) * (1 + u) ^ (T \ delN G T x).card ≤ lowC0 d u := by
        unfold lowC0
        exact mul_le_mul hk1_le hpow (by positivity) (by positivity)
      calc ((k : ℝ) + 1) * hellG a (bs k)
          ≤ ((k : ℝ) + 1) * ((1 + u) ^ (T \ delN G T x).card *
              hcE G (fun _ => u) T (fun J => flipSq G T f J x)) :=
            mul_le_mul_of_nonneg_left (le_trans hm hsub) (by positivity)
        _ = (((k : ℝ) + 1) * (1 + u) ^ (T \ delN G T x).card) *
              hcE G (fun _ => u) T (fun J => flipSq G T f J x) := by ring
        _ ≤ lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
            mul_le_mul_of_nonneg_right hcoef hE0
    -- Links `j < k`: peeling + IH + subgraph domination
    set H : V → Finset V → ℝ := fun w J =>
      ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L w z
    have hH_nonneg : ∀ w J, 0 ≤ H w J := fun w J =>
      sum_nonneg fun z _ => mul_nonneg (flipSq_nonneg T f J z) (wtRec_nonneg hc0 hθ L w z)
    have hlink_j : ∀ (j : ℕ) (hj : j < k),
        ((k : ℝ) + 1) * hellG (bs (j + 1)) (bs j) ≤
          lowTheta d u * hcE G (fun _ => u) T (H ws[j]) := by
      intro j hj
      have hpeel : hellG (bs (j + 1)) (bs j) ≤ u / (1 + u) * hEdge G u (Ts j) ws[j] f := by
        simp only [bs, hTs_succ j hj]
        exact hellG_peel hu0 (hTs_mem j hj) f
      have hih := ih (Ts j) (hTs_card j) ws[j] (hTs_mem j hj)
      have hmono : hcE G (fun _ => u) (Ts j) (fun J =>
            ∑ z ∈ Ts j, flipSq G (Ts j) f J z * wtRec G (lowC0 d u) (lowTheta d u) L ws[j] z) ≤
          hcE G (fun _ => u) (Ts j) (H ws[j]) := by
        refine hcE_mono hb fun J _ => ?_
        calc ∑ z ∈ Ts j, flipSq G (Ts j) f J z * wtRec G (lowC0 d u) (lowTheta d u) L ws[j] z
            ≤ ∑ z ∈ Ts j, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L ws[j] z :=
              sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right (flipSq_mono (hTs_sub j) f J z)
                  (wtRec_nonneg hc0 hθ L ws[j] z)
          _ ≤ H ws[j] J :=
              sum_le_sum_of_subset_of_nonneg (hTs_sub j) fun z _ _ =>
                mul_nonneg (flipSq_nonneg T f J z) (wtRec_nonneg hc0 hθ L ws[j] z)
      have hsub := hcE_sub_le (G := G) hu0 (hTs_sub j) (H ws[j]) (fun J _ => hH_nonneg ws[j] J)
      have hdiff_sub : T \ Ts j ⊆ insert x (ws.take j).toFinset := by
        intro v hv
        rw [mem_sdiff, hTs_def, mem_sdiff, mem_erase] at hv
        by_cases hvx : v = x
        · exact mem_insert.mpr (Or.inl hvx)
        · refine mem_insert_of_mem ?_
          by_contra hnt
          exact hv.2 ⟨⟨hvx, hv.1⟩, hnt⟩
      have hdiffCard : (T \ Ts j).card ≤ d + 1 := by
        calc (T \ Ts j).card ≤ (insert x (ws.take j).toFinset).card := card_le_card hdiff_sub
          _ ≤ (ws.take j).toFinset.card + 1 := card_insert_le _ _
          _ ≤ (ws.take j).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
          _ ≤ j + 1 := Nat.add_le_add_right (List.length_take_le j ws) 1
          _ ≤ d + 1 := by omega
      have hpow : (1 + u) ^ (T \ Ts j).card ≤ (1 + u) ^ (d + 1) :=
        pow_le_pow_right₀ h1u hdiffCard
      have hu_div : u / (1 + u) ≤ u := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + u)]
        nlinarith
      have hcoef : ((k : ℝ) + 1) * (u / (1 + u) * (1 + u) ^ (T \ Ts j).card) ≤ lowTheta d u := by
        unfold lowTheta
        have h1 : u / (1 + u) * (1 + u) ^ (T \ Ts j).card ≤ u * (1 + u) ^ (d + 1) :=
          mul_le_mul hu_div hpow (by positivity) hu0
        calc ((k : ℝ) + 1) * (u / (1 + u) * (1 + u) ^ (T \ Ts j).card)
            ≤ ((d : ℝ) + 2) * (u * (1 + u) ^ (d + 1)) :=
              mul_le_mul hk1_le h1 (by positivity) (by positivity)
          _ = ((d : ℝ) + 2) * u * (1 + u) ^ (d + 1) := by ring
      have hE0 : 0 ≤ hcE G (fun _ => u) T (H ws[j]) :=
        hcE_nonneg hb fun J _ => hH_nonneg ws[j] J
      have hpeel2 : hellG (bs (j + 1)) (bs j) ≤
          u / (1 + u) * ((1 + u) ^ (T \ Ts j).card * hcE G (fun _ => u) T (H ws[j])) :=
        le_trans hpeel (mul_le_mul_of_nonneg_left (le_trans hih (le_trans hmono hsub))
          (by positivity))
      calc ((k : ℝ) + 1) * hellG (bs (j + 1)) (bs j)
          ≤ ((k : ℝ) + 1) * (u / (1 + u) *
              ((1 + u) ^ (T \ Ts j).card * hcE G (fun _ => u) T (H ws[j]))) :=
            mul_le_mul_of_nonneg_left hpeel2 (by positivity)
        _ = (((k : ℝ) + 1) * (u / (1 + u) * (1 + u) ^ (T \ Ts j).card)) *
              hcE G (fun _ => u) T (H ws[j]) := by ring
        _ ≤ lowTheta d u * hcE G (fun _ => u) T (H ws[j]) :=
            mul_le_mul_of_nonneg_right hcoef hE0
    -- Sum links `j < k` and reindex `range k` to `Nx ⊆ univ.filter (G.Adj x)`
    have hlinks : ∑ j ∈ range k, ((k : ℝ) + 1) * hellG (bs (j + 1)) (bs j) ≤
        lowTheta d u * ∑ w ∈ univ.filter (G.Adj x), hcE G (fun _ => u) T (H w) := by
      have h1 : ∑ j ∈ range k, ((k : ℝ) + 1) * hellG (bs (j + 1)) (bs j) ≤
          ∑ j ∈ range k, if hj : j < k then lowTheta d u * hcE G (fun _ => u) T (H ws[j]) else 0 := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j < k := mem_range.mp hj
        rw [dif_pos hj']
        exact hlink_j j hj'
      have hbij : ∑ j ∈ range k,
            (if hj : j < k then lowTheta d u * hcE G (fun _ => u) T (H ws[j]) else 0) =
          ∑ w ∈ Nx, lowTheta d u * hcE G (fun _ => u) T (H w) := by
        refine Finset.sum_bij (fun j hj => ws[j]'(mem_range.mp hj)) ?_ ?_ ?_ ?_
        · intro j hj
          exact (hws_mem _).mp (List.getElem_mem (mem_range.mp hj))
        · intro j₁ hj₁ j₂ hj₂ heq
          exact (List.Nodup.getElem_inj_iff hws_nodup).mp heq
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hws_mem w).mpr hw)
          exact ⟨j, mem_range.mpr hj, rfl⟩
        · intro j hj
          rw [dif_pos (mem_range.mp hj)]
      have hNx_sub : Nx ⊆ univ.filter (G.Adj x) := by
        intro w hw
        rw [mem_filter]
        exact ⟨mem_univ w, (mem_filter.mp hw).2⟩
      calc ∑ j ∈ range k, ((k : ℝ) + 1) * hellG (bs (j + 1)) (bs j)
          ≤ ∑ w ∈ Nx, lowTheta d u * hcE G (fun _ => u) T (H w) := by rw [← hbij]; exact h1
        _ = lowTheta d u * ∑ w ∈ Nx, hcE G (fun _ => u) T (H w) := (mul_sum _ _ _).symm
        _ ≤ lowTheta d u * ∑ w ∈ univ.filter (G.Adj x), hcE G (fun _ => u) T (H w) := by
            refine mul_le_mul_of_nonneg_left ?_ hθ
            exact sum_le_sum_of_subset_of_nonneg hNx_sub fun w _ _ =>
              hcE_nonneg hb fun J _ => hH_nonneg w J
    -- Reassemble RHS into `wtRec (L + 1)`
    have hrhs : lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) +
        lowTheta d u * ∑ w ∈ univ.filter (G.Adj x), hcE G (fun _ => u) T (H w) =
        hcE G (fun _ => u) T (fun J =>
          ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) (L + 1) x z) := by
      rw [← hcE_sum, ← hcE_const_mul, ← hcE_const_mul, ← hcE_add]
      congr 1
      funext J
      have hsplit : ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) (L + 1) x z =
          (∑ z ∈ T, flipSq G T f J z * (if x = z then lowC0 d u else 0)) +
          (∑ z ∈ T, flipSq G T f J z * (lowTheta d u *
            ∑ w ∈ univ.filter (G.Adj x), wtRec G (lowC0 d u) (lowTheta d u) L w z)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        rw [wtRec]
        ring
      have hfirst : ∑ z ∈ T, flipSq G T f J z * (if x = z then lowC0 d u else 0) =
          lowC0 d u * flipSq G T f J x := by
        have hite : ∀ z ∈ T, flipSq G T f J z * (if x = z then lowC0 d u else 0) =
            if z = x then flipSq G T f J z * lowC0 d u else 0 := by
          intro z _
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [hzx, Ne.symm hzx]
        rw [sum_congr rfl hite, sum_ite_eq' T x, if_pos hx, mul_comm]
      have hsecond : ∑ z ∈ T, flipSq G T f J z * (lowTheta d u *
            ∑ w ∈ univ.filter (G.Adj x), wtRec G (lowC0 d u) (lowTheta d u) L w z) =
          lowTheta d u * ∑ w ∈ univ.filter (G.Adj x), H w J := by
        calc ∑ z ∈ T, flipSq G T f J z * (lowTheta d u *
              ∑ w ∈ univ.filter (G.Adj x), wtRec G (lowC0 d u) (lowTheta d u) L w z)
            = ∑ z ∈ T, lowTheta d u *
                ∑ w ∈ univ.filter (G.Adj x),
                  flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L w z := by
              refine sum_congr rfl fun z _ => ?_
              rw [mul_left_comm, mul_sum]
          _ = lowTheta d u * ∑ z ∈ T, ∑ w ∈ univ.filter (G.Adj x),
                flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L w z :=
              (mul_sum _ _ _).symm
          _ = lowTheta d u * ∑ w ∈ univ.filter (G.Adj x), H w J := by
              rw [sum_comm]
      rw [hsplit, hfirst, hsecond]
    linarith [hchain, hlink0, hlinks, hrhs]

end LowAct

end CritFPTAS.SCN10
