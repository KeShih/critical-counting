import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `ent_bound`

Proves the frozen node `SCN10Nodes.ent_bound` (`proof/levels.md:139-143`,
`SCN10Nodes.lean:310-317`) directly from `CritFPTAS.SCN10Defs`, including an internal
proof of the low-activity edge estimate `SCN10Nodes.hEdge_bound`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section TwoPoint

/-- `SCN10Nodes.lean:45`: `x log x - x log m ≤ x²/m - x` for `x ≥ 0`, `m > 0`. -/
private theorem xlogx_sub_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x * Real.log x - x * Real.log m ≤ x ^ 2 / m - x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have h1 : Real.log (x / m) ≤ x / m - 1 := Real.log_le_sub_one_of_pos (div_pos h hm)
    rw [Real.log_div h.ne' hm.ne'] at h1
    have h2 : x * (Real.log x - Real.log m) ≤ x * (x / m - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (x / m - 1) = x ^ 2 / m - x := by field_simp
    nlinarith [h2, h3]

/-- `SCN10Nodes.lean:58`, `proof/levels.md:141`: two-point entropy bound `binEnt ≤ 2 hellG`. -/
private theorem binEnt_le_hellG {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    binEnt p a b ≤ 2 * hellG a b := by
  have hq : 0 ≤ 1 - p := by linarith
  set m := p * a + (1 - p) * b with hm
  have hm0 : 0 ≤ m := by positivity
  have hG : 0 ≤ hellG a b := sq_nonneg _
  rcases hm0.eq_or_lt with h0 | hpos
  · have hpa : p * a = 0 := by nlinarith [mul_nonneg hp0 ha, mul_nonneg hq hb]
    have hqb : (1 - p) * b = 0 := by nlinarith [mul_nonneg hp0 ha, mul_nonneg hq hb]
    have e : binEnt p a b = (p * a) * Real.log a + ((1 - p) * b) * Real.log b - m * Real.log m := by
      unfold binEnt; rw [← hm]; ring
    rw [e, hpa, hqb, ← h0]; simp; linarith
  · have e1 := xlogx_sub_le ha hpos
    have e2 := xlogx_sub_le hb hpos
    have hbin : binEnt p a b =
        p * (a * Real.log a - a * Real.log m) + (1 - p) * (b * Real.log b - b * Real.log m) := by
      unfold binEnt; rw [← hm]; ring
    have hvar : binEnt p a b ≤ p * (1 - p) * (a - b) ^ 2 / m := by
      rw [hbin]
      have : p * (a ^ 2 / m - a) + (1 - p) * (b ^ 2 / m - b) = p * (1 - p) * (a - b) ^ 2 / m := by
        field_simp
        rw [hm]; ring
      rw [← this]
      exact add_le_add (mul_le_mul_of_nonneg_left e1 hp0) (mul_le_mul_of_nonneg_left e2 hq)
    set x := Real.sqrt a with hx
    set y := Real.sqrt b with hy
    have hxa : x ^ 2 = a := Real.sq_sqrt ha
    have hyb : y ^ 2 = b := Real.sq_sqrt hb
    have hfac : (a - b) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by rw [← hxa, ← hyb]; ring
    have hsum : (x + y) ^ 2 ≤ 2 * (a + b) := by rw [← hxa, ← hyb]; nlinarith [sq_nonneg (x - y)]
    have hpq : p * (1 - p) * (a + b) ≤ m := by
      rw [hm]; nlinarith [mul_nonneg (mul_nonneg hp0 hp0) ha, mul_nonneg (mul_nonneg hq hq) hb]
    have hkey : p * (1 - p) * (a - b) ^ 2 ≤ 2 * hellG a b * m := by
      unfold hellG; rw [← hx, ← hy, hfac]
      have hpq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 hq
      have hd : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      calc p * (1 - p) * ((x - y) ^ 2 * (x + y) ^ 2)
          = (x - y) ^ 2 * (p * (1 - p) * (x + y) ^ 2) := by ring
        _ ≤ (x - y) ^ 2 * (p * (1 - p) * (2 * (a + b))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hpq0) hd
        _ = 2 * (x - y) ^ 2 * (p * (1 - p) * (a + b)) := by ring
        _ ≤ 2 * (x - y) ^ 2 * m := mul_le_mul_of_nonneg_left hpq (by positivity)
    calc binEnt p a b ≤ p * (1 - p) * (a - b) ^ 2 / m := hvar
      _ ≤ 2 * hellG a b * m / m := div_le_div_of_nonneg_right hkey hpos.le
      _ = 2 * hellG a b := by field_simp

private theorem hellG_nonneg (a b : ℝ) : 0 ≤ hellG a b := sq_nonneg _

private theorem hellG_symm (a b : ℝ) : hellG a b = hellG b a := by unfold hellG; ring

private theorem hellG_self (a : ℝ) : hellG a a = 0 := by unfold hellG; ring

/-- `SCN10Nodes.lean:119`, `proof/levels.md:141`: joint convexity of `hellG`. -/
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

/-- `SCN10Sub.lean:38`: triangle inequality plus Cauchy-Schwarz along a chain for `hellG`. -/
private theorem hellG_chain_le (k : ℕ) (a : ℝ) (bs : ℕ → ℝ) :
    hellG a (bs 0) ≤
      ((k : ℝ) + 1) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)) := by
  have htri : ∀ m : ℕ, |Real.sqrt a - Real.sqrt (bs 0)| ≤
      |Real.sqrt a - Real.sqrt (bs m)| +
        ∑ j ∈ range m, |Real.sqrt (bs (j + 1)) - Real.sqrt (bs j)| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h1 := abs_sub_le (Real.sqrt a) (Real.sqrt (bs (m + 1))) (Real.sqrt (bs m))
      linarith
  let c : ℕ → ℝ := fun j =>
    if j < k then |Real.sqrt (bs (j + 1)) - Real.sqrt (bs j)|
    else |Real.sqrt a - Real.sqrt (bs k)|
  have hsum_c : ∑ j ∈ range (k + 1), c j =
      |Real.sqrt a - Real.sqrt (bs k)| +
        ∑ j ∈ range k, |Real.sqrt (bs (j + 1)) - Real.sqrt (bs j)| := by
    rw [sum_range_succ]
    simp only [c, lt_self_iff_false, ↓reduceIte]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
  have hsum_sq : ∑ j ∈ range (k + 1), c j ^ 2 =
      hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j) := by
    rw [sum_range_succ]
    simp only [c, lt_self_iff_false, ↓reduceIte, sq_abs]
    unfold hellG
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (mem_range.mp hj), sq_abs]
  have hcs : (∑ j ∈ range (k + 1), c j) ^ 2 ≤
      ((k : ℝ) + 1) * ∑ j ∈ range (k + 1), c j ^ 2 := by
    have h1 : (∑ j ∈ range (k + 1), c j) ^ 2 ≤
        (∑ _j ∈ range (k + 1), (1 : ℝ)) * (∑ j ∈ range (k + 1), c j ^ 2) :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul (range (k + 1))
        (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hle : |Real.sqrt a - Real.sqrt (bs 0)| ≤ ∑ j ∈ range (k + 1), c j := by
    rw [hsum_c]; exact htri k
  have hsq : hellG a (bs 0) ≤ (∑ j ∈ range (k + 1), c j) ^ 2 := by
    unfold hellG
    rw [← sq_abs (Real.sqrt a - Real.sqrt (bs 0))]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [← hsum_sq]
  exact hsq.trans hcs

end TwoPoint

section LowAct

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem hcE_add (b : V → ℝ) (T : Finset V) (f g : Finset V → ℝ) :
    hcE G b T (fun J => f J + g J) = hcE G b T f + hcE G b T g := by
  unfold hcE
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun J _ => by ring

private theorem hcE_sum {ι : Type*} (b : V → ℝ) (T : Finset V) (s : Finset ι)
    (F : ι → Finset V → ℝ) :
    hcE G b T (fun J => ∑ i ∈ s, F i J) = ∑ i ∈ s, hcE G b T (F i) := by
  unfold hcE
  simp_rw [mul_sum]
  rw [sum_comm, sum_div]

private theorem hcOcc_bounds {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (x : V) :
    0 ≤ hcOcc G b T x ∧ hcOcc G b T x ≤ 1 := by
  constructor
  · exact hcE_nonneg hb fun J _ => by unfold occ; split_ifs <;> norm_num
  · have h := hcE_mono (G := G) hb (T := T) (f := occ x) (f' := fun _ => 1)
      (fun J _ => by unfold occ; split_ifs <;> norm_num)
    rwa [hcE_const hb] at h

/-- `SCN10Nodes.lean:153`, `proof/levels.md:141`: `(√Eφ² - √Eψ²)² ≤ E(φ - ψ)²`. -/
private theorem hellG_hcE_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V)
    (φ ψ : Finset V → ℝ) :
    hellG (hcE G b T (fun J => φ J ^ 2)) (hcE G b T (fun J => ψ J ^ 2)) ≤
      hcE G b T (fun J => (φ J - ψ J) ^ 2) := by
  set a := hcE G b T (fun J => φ J ^ 2)
  set c := hcE G b T (fun J => ψ J ^ 2)
  set p := hcE G b T (fun J => φ J * ψ J)
  have ha : 0 ≤ a := hcE_nonneg hb fun J _ => sq_nonneg _
  have hc : 0 ≤ c := hcE_nonneg hb fun J _ => sq_nonneg _
  have hdiff : hcE G b T (fun J => (φ J - ψ J) ^ 2) = a + c - 2 * p := by
    unfold a c p hcE
    have hsum :
        ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (φ J - ψ J) ^ 2 =
          (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * φ J ^ 2) +
            (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * ψ J ^ 2) -
            2 * (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (φ J * ψ J)) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun J _ => by ring
    rw [hsum]; ring
  have hsq : p ^ 2 ≤ a * c := by
    set w : Finset V → ℝ := fun J => ∏ v ∈ J, b v
    have hw : ∀ J, 0 ≤ w J := fun J => prod_nonneg fun v _ => hb v
    have hcs_sum :
        (∑ J ∈ indepSets G T, w J * (φ J * ψ J)) ^ 2 ≤
          (∑ J ∈ indepSets G T, w J * φ J ^ 2) * (∑ J ∈ indepSets G T, w J * ψ J ^ 2) :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul (indepSets G T)
        (fun J _ => mul_nonneg (hw J) (sq_nonneg _))
        (fun J _ => mul_nonneg (hw J) (sq_nonneg _))
        (fun J _ => le_of_eq (by ring))
    unfold a c p hcE
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
  have hcs : p ≤ Real.sqrt a * Real.sqrt c := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hsq
  unfold hellG
  rw [hdiff]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hc, hcs]

/-- `SCN10Nodes.lean:160`, `proof/levels.md:141`: splitting `hcE` at an exposed site `x ∈ T`. -/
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

/-- `SCN10Nodes.lean:181`, `proof/levels.md:141`: occupancy bound `hcOcc ≤ u/(1+u)`. -/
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

/-- `SCN10Nodes.lean:197`, `proof/levels.md:141`: `Z(T) ≤ (1+λ)^{|T \ T'|} Z(T')`. -/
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

/-- `SCN10Nodes.lean:223`, `proof/levels.md:141`: subgraph domination of `hcE`. -/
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

/-- `SCN10Nodes.lean:254`, `proof/levels.md:141`: peeling one site from `hellG`. -/
private theorem hellG_peel {u : ℝ} (hu : 0 ≤ u) {T : Finset V} {w : V} (hw : w ∈ T)
    (f : Finset V → ℝ) :
    hellG (hcE G (fun _ => u) (T.erase w) (fun J => f J ^ 2))
        (hcE G (fun _ => u) T (fun J => f J ^ 2)) ≤
      u / (1 + u) * hEdge G u T w f := by
  have hb : ∀ _ : V, (0 : ℝ) ≤ u := fun _ => hu
  set p := hcOcc G (fun _ => u) T w
  set e := hcE G (fun _ => u) (delN G T w) (fun J => f (insert w J) ^ 2)
  set c := hcE G (fun _ => u) (T.erase w) (fun J => f J ^ 2)
  have ⟨hp0, hp1⟩ := hcOcc_bounds (G := G) hb T w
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

/-- `SCN10Nodes.lean:296`, `proof/levels.md:141`: one-site entropy chain rule. -/
private theorem ent_split {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x : V} (hx : x ∈ T)
    (g : Finset V → ℝ) :
    hcEnt G b T g =
      binEnt (hcOcc G b T x) (hcE G b (delN G T x) (fun J => g (insert x J)))
          (hcE G b (T.erase x) g) +
        hcOcc G b T x * hcEnt G b (delN G T x) (fun J => g (insert x J)) +
        (1 - hcOcc G b T x) * hcEnt G b (T.erase x) g := by
  have h1 := hcE_split (G := G) hb hx (fun J => g J * Real.log (g J))
  have h2 := hcE_split (G := G) hb hx g
  unfold hcEnt binEnt
  rw [h1, h2]
  ring

private theorem flipSq_mono {T' T : Finset V} (hTT : T' ⊆ T) (f : Finset V → ℝ)
    (J : Finset V) (z : V) :
    flipSq G T' f J z ≤ flipSq G T f J z := by
  unfold flipSq
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rw [mem_indepSets] at h1 ⊢
    exact ⟨h1.1.trans hTT, h1.2⟩
  · exact sq_nonneg _
  · exact le_rfl

private theorem flipSet_insert_of_ne (J : Finset V) {x z : V} (hxz : z ≠ x) :
    flipSet (insert x J) z = insert x (flipSet J z) := by
  unfold flipSet
  by_cases hz : z ∈ J
  · rw [if_pos (mem_insert_of_mem hz), if_pos hz]
    ext y
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨hyz, rfl | hyJ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyz, hyJ⟩
    · rintro (rfl | ⟨hyz, hyJ⟩)
      · exact ⟨hxz.symm, Or.inl rfl⟩
      · exact ⟨hyz, Or.inr hyJ⟩
  · rw [if_neg (by simp [hxz, hz]), if_neg hz, insert_comm]

private theorem insert_mem_indepSets_of_delN {T : Finset V} {x : V} (hx : x ∈ T)
    {K : Finset V} (hK : K ∈ indepSets G (delN G T x)) :
    insert x K ∈ indepSets G T := by
  rw [mem_indepSets] at hK ⊢
  have hsub : ∀ u ∈ K, u ∈ T ∧ u ≠ x ∧ ¬ G.Adj x u := fun u hu => by
    have := hK.1 hu
    unfold delN at this
    rw [mem_filter, mem_erase] at this
    exact ⟨this.1.2, this.1.1, this.2⟩
  refine ⟨insert_subset hx (fun u hu => (hsub u hu).1), ?_⟩
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | haK <;> rcases mem_insert.mp hb with rfl | hbK
  · exact G.loopless.irrefl _
  · exact (hsub b hbK).2.2
  · exact fun h => (hsub a haK).2.2 h.symm
  · exact hK.2 a haK b hbK

private theorem flipSq_delN_le {T : Finset V} {x : V} (hx : x ∈ T) (f : Finset V → ℝ)
    (J : Finset V) {z : V} (hz : z ∈ delN G T x) :
    flipSq G (delN G T x) (fun K => f (insert x K)) J z ≤ flipSq G T f (insert x J) z := by
  have hxz : z ≠ x := by
    unfold delN at hz
    exact (mem_erase.mp (mem_filter.mp hz).1).1
  have hflip := flipSet_insert_of_ne J hxz
  unfold flipSq
  split_ifs with h1 h2
  · rw [hflip]
  · exfalso; apply h2; rw [hflip]
    exact insert_mem_indepSets_of_delN hx h1
  · exact sq_nonneg _
  · exact le_rfl

private theorem flipSq_self_delN {T : Finset V} {x : V} (hx : x ∈ T) (f : Finset V → ℝ)
    {J : Finset V} (hJ : J ∈ indepSets G (delN G T x)) :
    (f (insert x J) - f J) ^ 2 = flipSq G T f J x := by
  have hxJ : x ∉ J := fun h => by
    have := (mem_indepSets.mp hJ).1 h
    unfold delN at this
    exact (mem_erase.mp (mem_filter.mp this).1).1 rfl
  have hflip : flipSet J x = insert x J := by unfold flipSet; rw [if_neg hxJ]
  have hfeas : flipSet J x ∈ indepSets G T := by
    rw [hflip]; exact insert_mem_indepSets_of_delN hx hJ
  unfold flipSq
  rw [if_pos hfeas, hflip]
  ring

/-- `SCN10Nodes.lean:286`, `proof/levels.md:141-143`: low-activity edge bound via `wtRec`. -/
private theorem hEdge_bound_aux {d : ℕ} {u : ℝ} (hu : 0 < u) [Fintype V]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (f : Finset V → ℝ) :
    ∀ (L : ℕ) (T : Finset V), T.card ≤ L + 1 → ∀ x ∈ T,
      hEdge G u T x f ≤ hcE G (fun _ => u) T (fun J =>
        ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z) := by
  have hu0 : 0 ≤ u := hu.le
  have hb : ∀ _ : V, (0 : ℝ) ≤ u := fun _ => hu0
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  have h1upos : (0 : ℝ) < 1 + u := by linarith
  have hc0 : 0 ≤ lowC0 d u := by unfold lowC0; positivity
  have hθ0 : 0 ≤ lowTheta d u := by unfold lowTheta; positivity
  intro L
  induction L with
  | zero =>
    intro T hT x hx
    have hTe : T.erase x = ∅ := by
      have hcard : (T.erase x).card = 0 := by rw [card_erase_of_mem hx]; omega
      exact card_eq_zero.mp hcard
    have hdel : delN G T x = ∅ := by unfold delN; rw [hTe]; simp
    have hEdge_eq : hEdge G u T x f =
        hellG (hcE G (fun _ => u) (delN G T x) (fun J => f (insert x J) ^ 2))
          (hcE G (fun _ => u) (delN G T x) (fun J => f J ^ 2)) := by
      unfold hEdge; rw [hTe, hdel]
    have h1 : hEdge G u T x f ≤
        hcE G (fun _ => u) (delN G T x) (fun J => (f (insert x J) - f J) ^ 2) := by
      rw [hEdge_eq]; exact hellG_hcE_le hb (delN G T x) (fun J => f (insert x J)) f
    have h2 : hcE G (fun _ => u) (delN G T x) (fun J => (f (insert x J) - f J) ^ 2) =
        hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) := by
      unfold hcE
      congr 1
      refine sum_congr rfl fun J hJ => ?_
      dsimp only
      rw [flipSq_self_delN hx f hJ]
    have hsub_del : delN G T x ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
    have h3 : hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) ≤
        (1 + u) ^ (T \ delN G T x).card * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
      hcE_sub_le hu0 hsub_del (fun J => flipSq G T f J x) (fun J _ => flipSq_nonneg T f J x)
    have hcard_sdiff : (T \ delN G T x).card ≤ d + 2 := by
      rw [hdel, sdiff_empty]; omega
    have hpow : (1 + u) ^ (T \ delN G T x).card ≤ lowC0 d u := by
      unfold lowC0
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hp1 : (1 + u) ^ (T \ delN G T x).card ≤ (1 + u) ^ (d + 2) :=
        pow_le_pow_right₀ h1u hcard_sdiff
      nlinarith [pow_nonneg h1upos.le (d + 2)]
    have hEx_nonneg : 0 ≤ hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
      hcE_nonneg hb fun J _ => flipSq_nonneg T f J x
    have h4 : lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) =
        hcE G (fun _ => u) T (fun J =>
          ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) 0 x z) := by
      rw [← hcE_const_mul]
      unfold hcE
      congr 1
      refine sum_congr rfl fun J _ => ?_
      congr 1
      simp only [wtRec, mul_ite, mul_zero, sum_ite_eq, hx, ↓reduceIte]
      ring
    calc hEdge G u T x f
        ≤ (1 + u) ^ (T \ delN G T x).card * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
          h1.trans (h2 ▸ h3)
      _ ≤ lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
          mul_le_mul_of_nonneg_right hpow hEx_nonneg
      _ = _ := h4
  | succ L' ih =>
    intro T hT x hx
    set N : Finset V := (T.erase x).filter (G.Adj x) with hNdef
    set ws : List V := N.toList with hwsdef
    set k : ℕ := ws.length with hkdef
    have hnd : ws.Nodup := nodup_toList N
    have hk_eq : k = N.card := length_toList N
    have hN_sub_nb : N ⊆ G.neighborFinset x := fun w hw => by
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.mp hw).2
    have hk_le : k ≤ d + 1 := by
      rw [hk_eq]
      calc N.card ≤ (G.neighborFinset x).card := card_le_card hN_sub_nb
        _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
        _ ≤ d + 1 := hdeg x
    let Ts : ℕ → Finset V := fun j => (T.erase x) \ (ws.take j).toFinset
    have hTs0 : Ts 0 = T.erase x := by simp [Ts]
    have hTsk : Ts k = delN G T x := by
      ext y
      simp only [Ts, hkdef, List.take_length, hwsdef, List.mem_toFinset, mem_toList, mem_sdiff,
        hNdef, mem_filter, delN]
      tauto
    have hdel_sub_Ts : ∀ j, delN G T x ⊆ Ts j := fun j y hy => by
      unfold delN at hy
      rw [mem_filter] at hy
      rw [mem_sdiff]
      refine ⟨hy.1, ?_⟩
      rw [List.mem_toFinset]
      intro hmem
      have hwN : y ∈ N := mem_toList.mp (List.mem_of_mem_take hmem)
      exact hy.2 (mem_filter.mp hwN).2
    have hTs_sub_T : ∀ j, Ts j ⊆ T := fun j => sdiff_subset.trans (erase_subset _ _)
    have hdel_sdiff_le : (T \ delN G T x).card ≤ d + 2 := by
      have hsub : T \ delN G T x ⊆ insert x (G.neighborFinset x) := by
        intro y hy
        rw [mem_sdiff] at hy
        rw [mem_insert, SimpleGraph.mem_neighborFinset]
        by_cases hyx : y = x
        · exact Or.inl hyx
        · right
          by_contra hadj
          exact hy.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hy.1⟩, hadj⟩)
      calc (T \ delN G T x).card ≤ (insert x (G.neighborFinset x)).card := card_le_card hsub
        _ ≤ (G.neighborFinset x).card + 1 := card_insert_le _ _
        _ = G.degree x + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ d + 2 := by have := hdeg x; omega
    let a : ℝ := hcE G (fun _ => u) (delN G T x) (fun J => f (insert x J) ^ 2)
    let bs : ℕ → ℝ := fun j => hcE G (fun _ => u) (Ts j) (fun J => f J ^ 2)
    have hchain : hEdge G u T x f ≤
        ((d : ℝ) + 2) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)) := by
      have hc1 : hEdge G u T x f ≤
          ((k : ℝ) + 1) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)) := by
        have hEq : hEdge G u T x f = hellG a (bs 0) := by unfold hEdge; simp [a, bs, hTs0]
        rw [hEq]
        exact hellG_chain_le k a bs
      have hsum_nn : 0 ≤ hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j) :=
        add_nonneg (hellG_nonneg _ _) (sum_nonneg fun _ _ => hellG_nonneg _ _)
      have hkd : (k : ℝ) + 1 ≤ (d : ℝ) + 2 := by exact_mod_cast (show k + 1 ≤ d + 2 by omega)
      exact hc1.trans (mul_le_mul_of_nonneg_right hkd hsum_nn)
    -- Link 0: `hellG a (bs k)`
    have hlink0 : hellG a (bs k) ≤
        (1 + u) ^ (d + 2) * hcE G (fun _ => u) T (fun J => flipSq G T f J x) := by
      have h1 : hellG a (bs k) ≤
          hcE G (fun _ => u) (delN G T x) (fun J => (f (insert x J) - f J) ^ 2) := by
        simp only [a, bs, hTsk]
        exact hellG_hcE_le hb (delN G T x) (fun J => f (insert x J)) f
      have h2 : hcE G (fun _ => u) (delN G T x) (fun J => (f (insert x J) - f J) ^ 2) =
          hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) := by
        unfold hcE
        congr 1
        refine sum_congr rfl fun J hJ => ?_
        dsimp only
        rw [flipSq_self_delN hx f hJ]
      have h3 : hcE G (fun _ => u) (delN G T x) (fun J => flipSq G T f J x) ≤
          (1 + u) ^ (T \ delN G T x).card * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
        hcE_sub_le hu0 ((filter_subset _ _).trans (erase_subset _ _))
          (fun J => flipSq G T f J x) (fun J _ => flipSq_nonneg T f J x)
      have hEx_nn : 0 ≤ hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
        hcE_nonneg hb fun J _ => flipSq_nonneg T f J x
      calc hellG a (bs k)
          ≤ (1 + u) ^ (T \ delN G T x).card * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
            h1.trans (h2 ▸ h3)
        _ ≤ (1 + u) ^ (d + 2) * hcE G (fun _ => u) T (fun J => flipSq G T f J x) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1u hdel_sdiff_le) hEx_nn
    -- Links `j < k`
    let Ew : V → ℝ := fun w =>
      hcE G (fun _ => u) T (fun J =>
        ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z)
    have hEw_nn : ∀ w, 0 ≤ Ew w := fun w =>
      hcE_nonneg hb fun J _ => sum_nonneg fun z _ =>
        mul_nonneg (flipSq_nonneg T f J z) (wtRec_nonneg hc0 hθ0 L' w z)
    have hlink_j : ∀ j (hj : j < k),
        hellG (bs (j + 1)) (bs j) ≤ u * (1 + u) ^ (d + 1) * Ew (ws[j]'hj) := by
      intro j hj
      set w := ws[j]'hj
      have hwN : w ∈ N := mem_toList.mp (List.getElem_mem hj)
      have hwTe : w ∈ T.erase x := (mem_filter.mp hwN).1
      have hwTs : w ∈ Ts j := by
        rw [mem_sdiff]
        refine ⟨hwTe, ?_⟩
        rw [List.mem_toFinset]
        intro hmem
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi_len, hi_eq⟩ := hmem
        have hi_lt_j : i < j := by
          have := List.length_take_le j ws
          omega
        have hi_lt_k : i < k := lt_trans hi_lt_j hj
        have hget : ws[i]'hi_lt_k = ws[j]'hj := by
          simpa [List.getElem_take] using hi_eq
        have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hget
        omega
      have hTs_succ : Ts (j + 1) = (Ts j).erase w := by
        ext y
        simp only [Ts, mem_sdiff, mem_erase, List.mem_toFinset,
          List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton]
        tauto
      have hpeel : hellG (bs (j + 1)) (bs j) ≤ u / (1 + u) * hEdge G u (Ts j) w f := by
        simp only [bs, hTs_succ]
        exact hellG_peel hu0 hwTs f
      have hTs_card : (Ts j).card ≤ L' + 1 := by
        have h1 : (Ts j).card ≤ (T.erase x).card := card_le_card sdiff_subset
        rw [card_erase_of_mem hx] at h1
        omega
      have hih := ih (Ts j) hTs_card w hwTs
      have hmono : hcE G (fun _ => u) (Ts j) (fun J =>
            ∑ z ∈ Ts j, flipSq G (Ts j) f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z) ≤
          hcE G (fun _ => u) (Ts j) (fun J =>
            ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z) := by
        refine hcE_mono hb fun J _ => ?_
        calc ∑ z ∈ Ts j, flipSq G (Ts j) f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z
            ≤ ∑ z ∈ Ts j, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
                (flipSq_mono (hTs_sub_T j) f J z) (wtRec_nonneg hc0 hθ0 L' w z)
          _ ≤ ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z :=
              sum_le_sum_of_subset_of_nonneg (hTs_sub_T j) fun z _ _ =>
                mul_nonneg (flipSq_nonneg T f J z) (wtRec_nonneg hc0 hθ0 L' w z)
      have hsub := hcE_sub_le (G := G) hu0 (hTs_sub_T j)
        (fun J => ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z)
        (fun J _ => sum_nonneg fun z _ =>
          mul_nonneg (flipSq_nonneg T f J z) (wtRec_nonneg hc0 hθ0 L' w z))
      have hsdiff_j : (T \ Ts j).card ≤ d + 2 := by
        have hsub' : T \ Ts j ⊆ T \ delN G T x := sdiff_subset_sdiff Subset.rfl (hdel_sub_Ts j)
        exact (card_le_card hsub').trans hdel_sdiff_le
      have hcoef : u / (1 + u) * (1 + u) ^ (T \ Ts j).card ≤ u * (1 + u) ^ (d + 1) := by
        have h1 : (1 + u) ^ (T \ Ts j).card ≤ (1 + u) ^ (d + 2) :=
          pow_le_pow_right₀ h1u hsdiff_j
        have h2 : u / (1 + u) * (1 + u) ^ (d + 2) = u * (1 + u) ^ (d + 1) := by
          rw [pow_succ]; field_simp
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 (div_nonneg hu0 h1upos.le)
      calc hellG (bs (j + 1)) (bs j)
          ≤ u / (1 + u) * ((1 + u) ^ (T \ Ts j).card * Ew w) :=
            hpeel.trans (mul_le_mul_of_nonneg_left (hih.trans (hmono.trans hsub))
              (div_nonneg hu0 h1upos.le))
        _ = (u / (1 + u) * (1 + u) ^ (T \ Ts j).card) * Ew w := by ring
        _ ≤ u * (1 + u) ^ (d + 1) * Ew w := mul_le_mul_of_nonneg_right hcoef (hEw_nn w)
    have hsum_links : ∑ j ∈ range k, hellG (bs (j + 1)) (bs j) ≤
        u * (1 + u) ^ (d + 1) * ∑ w ∈ univ.filter (G.Adj x), Ew w := by
      have h1 : ∑ j ∈ range k, hellG (bs (j + 1)) (bs j) ≤
          ∑ j ∈ range k, u * (1 + u) ^ (d + 1) *
            (if hj : j < k then Ew (ws[j]'hj) else 0) := by
        refine sum_le_sum fun j hj => ?_
        have hjk : j < k := mem_range.mp hj
        rw [dif_pos hjk]
        exact hlink_j j hjk
      have hbij : ∑ j ∈ range k, (if hj : j < k then Ew (ws[j]'hj) else 0) = ∑ w ∈ N, Ew w := by
        refine sum_bij (fun j hj => ws[j]'(mem_range.mp hj)) ?_ ?_ ?_ ?_
        · intro j hj; exact mem_toList.mp (List.getElem_mem (mem_range.mp hj))
        · intro j₁ hj₁ j₂ hj₂ heq
          exact (List.Nodup.getElem_inj_iff hnd).mp heq
        · intro w hw
          have hmem : w ∈ ws := mem_toList.mpr hw
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨j, hj, rfl⟩ := hmem
          exact ⟨j, mem_range.mpr hj, rfl⟩
        · intro j hj; rw [dif_pos (mem_range.mp hj)]
      have hsub_adj : N ⊆ univ.filter (G.Adj x) := fun w hw =>
        mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩
      have h2 : ∑ w ∈ N, Ew w ≤ ∑ w ∈ univ.filter (G.Adj x), Ew w :=
        sum_le_sum_of_subset_of_nonneg hsub_adj fun w _ _ => hEw_nn w
      calc ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)
          ≤ u * (1 + u) ^ (d + 1) * ∑ j ∈ range k, (if hj : j < k then Ew (ws[j]'hj) else 0) := by
            rw [mul_sum]; exact h1
        _ = u * (1 + u) ^ (d + 1) * ∑ w ∈ N, Ew w := by rw [hbij]
        _ ≤ u * (1 + u) ^ (d + 1) * ∑ w ∈ univ.filter (G.Adj x), Ew w :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    -- Combine link 0 and links `j < k` into `wtRec (L' + 1)`
    have hcombine :
        ((d : ℝ) + 2) * ((1 + u) ^ (d + 2) * hcE G (fun _ => u) T (fun J => flipSq G T f J x) +
            u * (1 + u) ^ (d + 1) * ∑ w ∈ univ.filter (G.Adj x), Ew w) =
          hcE G (fun _ => u) T (fun J =>
            ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) (L' + 1) x z) := by
      have hstep :
          ((d : ℝ) + 2) * ((1 + u) ^ (d + 2) * hcE G (fun _ => u) T (fun J => flipSq G T f J x) +
              u * (1 + u) ^ (d + 1) * ∑ w ∈ univ.filter (G.Adj x), Ew w) =
            lowC0 d u * hcE G (fun _ => u) T (fun J => flipSq G T f J x) +
              lowTheta d u * ∑ w ∈ univ.filter (G.Adj x), Ew w := by
        unfold lowC0 lowTheta; ring
      rw [hstep, ← hcE_sum (G := G), ← hcE_const_mul, ← hcE_const_mul, ← hcE_add]
      unfold hcE
      congr 1
      refine sum_congr rfl fun J _ => ?_
      congr 1
      dsimp only
      have hA : lowC0 d u * flipSq G T f J x =
          ∑ z ∈ T, flipSq G T f J z * (if x = z then lowC0 d u else 0) := by
        simp only [mul_ite, mul_zero, sum_ite_eq, hx, ↓reduceIte]; ring
      have hB : lowTheta d u * ∑ w ∈ univ.filter (G.Adj x),
            ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L' w z =
          ∑ z ∈ T, flipSq G T f J z *
            (lowTheta d u * ∑ w ∈ univ.filter (G.Adj x),
              wtRec G (lowC0 d u) (lowTheta d u) L' w z) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum]; ring
      rw [hA, hB, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_add]
      rfl
    have hd2 : (0 : ℝ) ≤ (d : ℝ) + 2 := by positivity
    calc hEdge G u T x f
        ≤ ((d : ℝ) + 2) * (hellG a (bs k) + ∑ j ∈ range k, hellG (bs (j + 1)) (bs j)) := hchain
      _ ≤ ((d : ℝ) + 2) *
            ((1 + u) ^ (d + 2) * hcE G (fun _ => u) T (fun J => flipSq G T f J x) +
              u * (1 + u) ^ (d + 1) * ∑ w ∈ univ.filter (G.Adj x), Ew w) :=
          mul_le_mul_of_nonneg_left (add_le_add hlink0 hsum_links) hd2
      _ = _ := hcombine

/-- `SCN10Nodes.lean:310`, `proof/levels.md:139-143`: entropy bound by weighted Dirichlet form. -/
theorem ent_bound_proof {d : ℕ} {u : ℝ} (hu : 0 < u) [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (f : Finset V → ℝ) :
    ∀ (L : ℕ) (T : Finset V), T.card ≤ L + 1 →
      hcEnt G (fun _ => u) T (fun J => f J ^ 2) ≤
        2 * hcE G (fun _ => u) T (fun J =>
          ∑ z ∈ T, flipSq G T f J z * ∑ x ∈ T, wtRec G (lowC0 d u) (lowTheta d u) L x z) := by
  have hu0 : 0 ≤ u := hu.le
  have hb : ∀ _ : V, (0 : ℝ) ≤ u := fun _ => hu0
  have hc0 : 0 ≤ lowC0 d u := by unfold lowC0; positivity
  have hθ0 : 0 ≤ lowTheta d u := by unfold lowTheta; positivity
  intro L T hT
  revert hT f
  induction T using Finset.strongInduction with
  | H T ih =>
    intro f hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have hind : indepSets G ∅ = {∅} := by
        ext J
        simp only [mem_indepSets, mem_singleton, Finset.subset_empty]
        exact ⟨fun h => h.1, fun h => ⟨h, by subst h; intro a ha; simp at ha⟩⟩
      have hZw : Zw G (fun _ => u) ∅ = 1 := by
        unfold Zw; rw [hind]; simp
      have hE0 : ∀ g : Finset V → ℝ, hcE G (fun _ => u) ∅ g = g ∅ := fun g => by
        unfold hcE; rw [hind, hZw]; simp
      unfold hcEnt
      rw [hE0, hE0, hE0]
      simp
    · set T1 := delN G T x
      set T0 := T.erase x
      set p := hcOcc G (fun _ => u) T x
      have ⟨hp0, hp1⟩ := hcOcc_bounds (G := G) hb T x
      have hq0 : 0 ≤ 1 - p := by linarith
      have hT0_ss : T0 ⊂ T := erase_ssubset hx
      have hT1_sub_T0 : T1 ⊆ T0 := filter_subset _ _
      have hT1_ss : T1 ⊂ T := Finset.ssubset_of_subset_of_ssubset hT1_sub_T0 hT0_ss
      have hT0_sub_T : T0 ⊆ T := erase_subset _ _
      have hT1_sub_T : T1 ⊆ T := hT1_sub_T0.trans hT0_sub_T
      have hT0_card : T0.card ≤ L + 1 := le_trans (card_lt_card hT0_ss).le hT
      have hT1_card : T1.card ≤ L + 1 := le_trans (card_lt_card hT1_ss).le hT
      have hsplit := ent_split (G := G) hb hx (fun J => f J ^ 2)
      -- Term 1: binary step at `x`
      have hbin : binEnt p (hcE G (fun _ => u) T1 (fun J => f (insert x J) ^ 2))
            (hcE G (fun _ => u) T0 (fun J => f J ^ 2)) ≤
          2 * hcE G (fun _ => u) T (fun J =>
            ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z) := by
        have ha1 : 0 ≤ hcE G (fun _ => u) T1 (fun J => f (insert x J) ^ 2) :=
          hcE_nonneg hb fun J _ => sq_nonneg _
        have ha0 : 0 ≤ hcE G (fun _ => u) T0 (fun J => f J ^ 2) :=
          hcE_nonneg hb fun J _ => sq_nonneg _
        have h1 : binEnt p (hcE G (fun _ => u) T1 (fun J => f (insert x J) ^ 2))
            (hcE G (fun _ => u) T0 (fun J => f J ^ 2)) ≤ 2 * hEdge G u T x f :=
          binEnt_le_hellG hp0 hp1 ha1 ha0
        have h2 := hEdge_bound_aux hu hdeg f L T hT x hx
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      -- Common functional `H` for the recursive terms
      let H : Finset V → ℝ := fun K =>
        ∑ z ∈ T, flipSq G T f K z * ∑ y ∈ T0, wtRec G (lowC0 d u) (lowTheta d u) L y z
      -- Term 2: `T1 = delN G T x` with `f ∘ insert x`
      have hterm1 : hcEnt G (fun _ => u) T1 (fun J => f (insert x J) ^ 2) ≤
          2 * hcE G (fun _ => u) T1 (fun J => H (insert x J)) := by
        have hih1 := ih T1 hT1_ss (fun J => f (insert x J)) hT1_card
        refine hih1.trans (mul_le_mul_of_nonneg_left (hcE_mono hb fun J _ => ?_) (by norm_num))
        calc ∑ z ∈ T1, flipSq G T1 (fun K => f (insert x K)) J z *
                ∑ y ∈ T1, wtRec G (lowC0 d u) (lowTheta d u) L y z
            ≤ ∑ z ∈ T1, flipSq G T f (insert x J) z *
                ∑ y ∈ T0, wtRec G (lowC0 d u) (lowTheta d u) L y z := by
              refine sum_le_sum fun z hz => mul_le_mul (flipSq_delN_le hx f J hz)
                (sum_le_sum_of_subset_of_nonneg hT1_sub_T0 fun y _ _ =>
                  wtRec_nonneg hc0 hθ0 L y z)
                (sum_nonneg fun y _ => wtRec_nonneg hc0 hθ0 L y z)
                (flipSq_nonneg T f (insert x J) z)
          _ ≤ H (insert x J) :=
              sum_le_sum_of_subset_of_nonneg hT1_sub_T fun z _ _ =>
                mul_nonneg (flipSq_nonneg T f (insert x J) z)
                  (sum_nonneg fun y _ => wtRec_nonneg hc0 hθ0 L y z)
      -- Term 3: `T0 = T.erase x` with `f`
      have hterm0 : hcEnt G (fun _ => u) T0 (fun J => f J ^ 2) ≤
          2 * hcE G (fun _ => u) T0 H := by
        have hih0 := ih T0 hT0_ss f hT0_card
        refine hih0.trans (mul_le_mul_of_nonneg_left (hcE_mono hb fun J _ => ?_) (by norm_num))
        calc ∑ z ∈ T0, flipSq G T0 f J z *
                ∑ y ∈ T0, wtRec G (lowC0 d u) (lowTheta d u) L y z
            ≤ ∑ z ∈ T0, flipSq G T f J z *
                ∑ y ∈ T0, wtRec G (lowC0 d u) (lowTheta d u) L y z :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
                (flipSq_mono hT0_sub_T f J z)
                (sum_nonneg fun y _ => wtRec_nonneg hc0 hθ0 L y z)
          _ ≤ H J :=
              sum_le_sum_of_subset_of_nonneg hT0_sub_T fun z _ _ =>
                mul_nonneg (flipSq_nonneg T f J z)
                  (sum_nonneg fun y _ => wtRec_nonneg hc0 hθ0 L y z)
      -- Recombine with `hcE_split` and `add_sum_erase`
      have hHsplit : p * hcE G (fun _ => u) T1 (fun J => H (insert x J)) +
          (1 - p) * hcE G (fun _ => u) T0 H = hcE G (fun _ => u) T H :=
        (hcE_split (G := G) hb hx H).symm
      have hsum_eq :
          hcE G (fun _ => u) T (fun J =>
              ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z) +
            hcE G (fun _ => u) T H =
          hcE G (fun _ => u) T (fun J =>
            ∑ z ∈ T, flipSq G T f J z * ∑ y ∈ T, wtRec G (lowC0 d u) (lowTheta d u) L y z) := by
        rw [← hcE_add]
        unfold hcE
        congr 1
        refine sum_congr rfl fun J _ => ?_
        congr 1
        dsimp only [H, T0]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_add, add_sum_erase T (fun y => wtRec G (lowC0 d u) (lowTheta d u) L y z) hx]
      have hrec : p * hcEnt G (fun _ => u) T1 (fun J => f (insert x J) ^ 2) +
          (1 - p) * hcEnt G (fun _ => u) T0 (fun J => f J ^ 2) ≤
          2 * hcE G (fun _ => u) T H := by
        have h1 := mul_le_mul_of_nonneg_left hterm1 hp0
        have h2 := mul_le_mul_of_nonneg_left hterm0 hq0
        linarith [hHsplit]
      calc hcEnt G (fun _ => u) T (fun J => f J ^ 2)
          = binEnt p (hcE G (fun _ => u) T1 (fun J => f (insert x J) ^ 2))
                (hcE G (fun _ => u) T0 (fun J => f J ^ 2)) +
              (p * hcEnt G (fun _ => u) T1 (fun J => f (insert x J) ^ 2) +
                (1 - p) * hcEnt G (fun _ => u) T0 (fun J => f J ^ 2)) := by
            linarith [hsplit]
        _ ≤ 2 * hcE G (fun _ => u) T (fun J =>
              ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z) +
            2 * hcE G (fun _ => u) T H := add_le_add hbin hrec
        _ = 2 * hcE G (fun _ => u) T (fun J =>
              ∑ z ∈ T, flipSq G T f J z * ∑ y ∈ T, wtRec G (lowC0 d u) (lowTheta d u) L y z) := by
            rw [← mul_add, hsum_eq]

end LowAct

end CritFPTAS.SCN10
