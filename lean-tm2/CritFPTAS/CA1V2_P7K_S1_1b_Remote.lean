import CritFPTAS.CA1V2_P7K_S1_1b_Cut

/-!
# CA-1 v2, P7K, Step 1, pieces 1b/1d: the (K4) cut of a remote test leg (S-cut, remote form)

cover.md:56 ("Both legs of a retained trajectory avoid the subtree at the artificial boundary"),
projection.md:81–84 (an occurrence below `a` does not change the recalculated coefficient) and
projection.md:173 (the input edge is the final edge of the tested terminal route).

* `cutAt_promAt_congr`: promotions strictly below `a` do not change the promoted tree cut at `a`.
* `expC_congr`, `k3C_congr`, `z4fAux_congr`, `z4expC_congr`, `z4C_congr`: with an override at a
  reached `a`, the (K3)/(K4) and (Z4) coefficients read the tree only through its cut at `a`.
* `z4K_test_congr`, `z4KOrig_test_congr`: a pin deep on the natural chain does not move the (K4)
  coefficient (cases (b), (d): no such pin; case (c): it lies below `a`).
* `heat_toggle`, `output_mat_zero`, `atGap_zero_test`, `gapProbe_zero_test`.
* **`vanishes_test`**: a directional matrix row on the successor slot with a remote derivative
  whose test leg follows the backbone to within `D_c + 1` of a mark has a vanishing class sum.

Reused: everything of CA1V2_P7K_S1_1b_Cut, `altAgy.promAt_congr`, `altAgy.occEdgeD_props`,
private `SCShort.sub_cutAt_incomp`, `sub_cutAt_prefix` (SCShortN_z6_switch_diff).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.Cut
open Finset SC.Proj Probe2Layout Probe2Layout.PTree AH ReadoutAsm CA2 SC.Phi SC.Words
open private SCShort.z4C_eq_zero_of_ov_prefix SCShort.k3C_eq_zero_of_ov_prefix SCShort.shortAt_false
  SCShort.mem_nodes_of_sub SCShort.length_lt_mx_of_mem_nodes SCShort.mem_nodes_iff_sub
  SCShort.mem_leaves_iff_sub SCShort.length_le_mx_of_mem_leaves SCShort.sub_cutAt_incomp
  SCShort.sub_cutAt_prefix
  from CritFPTAS.SCShortN_z6_switch_diff

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Congr
variable {n : ℕ}

theorem promAt_false : ∀ t : PTree n, promAt t (fun _ => false) = t
  | .leaf => rfl
  | .node c => by
      simp only [promAt]
      rw [if_neg (by simp)]
      congr 1
      funext i
      exact promAt_false (c i)

/-- **Promotions strictly below `a` do not change the tree cut at `a`.** -/
theorem cutAt_promAt_congr : ∀ (t : PTree n) (a : Pos n) (u₁ u₂ : Pos n → Bool),
    (∀ q, ¬ (a <+: q ∧ a ≠ q) → u₁ q = u₂ q) → cutAt (promAt t u₁) a = cutAt (promAt t u₂) a
  | _, [], _, _, _ => by simp [cutAt]
  | .leaf, _ :: _, _, _, _ => by simp [promAt, cutAt]
  | .node c, k :: a, u₁, u₂, hu => by
      have hroot : ∀ i : Fin (n + 1), u₁ [i] = u₂ [i] := fun i => hu [i] (by
        rintro ⟨hp, hne⟩
        cases a with
        | nil =>
          obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hp
          exact hne rfl
        | cons _ _ => have := hp.length_le; simp at this)
      have hex : (∃ i, isLeaf (c i) = true ∧ u₁ [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ u₂ [i] = true) := by
        simp_rw [hroot]
      simp only [promAt]
      by_cases h1 : ∃ i, isLeaf (c i) = true ∧ u₁ [i] = true
      · rw [if_pos h1, if_pos (hex.mp h1)]
      · rw [if_neg h1, if_neg (mt hex.mpr h1)]
        simp only [cutAt]
        congr 1
        funext j
        by_cases hjk : j = k
        · subst hjk
          rw [if_pos rfl, if_pos rfl]
          exact cutAt_promAt_congr (c j) a _ _ fun q hq => hu (j :: q) fun ⟨h1, h2⟩ =>
            hq ⟨(List.cons_prefix_cons.mp h1).2, fun h => h2 (by rw [h])⟩
        · rw [if_neg hjk, if_neg hjk]
          refine CA1V2J.P7.altAgy.promAt_congr (c j) _ _ fun γ _ => ?_
          exact hu (j :: γ) fun ⟨h1, _⟩ => hjk (List.cons_prefix_cons.mp h1).1.symm

/-- With an override at `a`, forward values read the tree only through its cut at `a`. -/
theorem tf_ov_congr {T T' : PTree n} {a : Pos n} (pa : ℝ) (h : cutAt T a = cutAt T' a)
    (σ : Pos n → Bool) : tf T σ (some (a, pa)) = tf T' σ (some (a, pa)) := by
  funext u
  simp only [tf, tvO, h]

theorem nodes_cutAt_iff : ∀ (T : PTree n) (a z : Pos n), ¬ (a <+: z) →
    (z ∈ nodes (cutAt T a) ↔ z ∈ nodes T) := by
  intro T a z haz
  rw [SCShort.mem_nodes_iff_sub, SCShort.mem_nodes_iff_sub]
  by_cases hza : z <+: a
  · cases hs : T.sub z with
    | none =>
      have : (cutAt T a).sub z = none := by
        clear haz
        induction z generalizing T a with
        | nil => rw [sub_nil] at hs; cases hs
        | cons i zs ih =>
          cases T with
          | leaf => cases a <;> simp [cutAt, PTree.sub]
          | node c =>
            cases a with
            | nil => exact absurd hza (by rintro ⟨t, ht⟩; simp at ht)
            | cons j as' =>
              obtain ⟨rfl, hza'⟩ := List.cons_prefix_cons.mp hza
              simp only [cutAt, sub_cons, ↓reduceIte]
              exact ih (c i) as' hza' hs
      rw [this]
    | some s =>
      rw [SCShort.sub_cutAt_prefix T a z s hza hs]
      have hne : a.drop z.length ≠ [] := by
        intro h0
        apply haz
        have hlen : a.length ≤ z.length := by
          have := congrArg List.length h0
          simp at this
          omega
        have := hza.eq_of_length (le_antisymm hza.length_le hlen)
        rw [this]
      obtain ⟨k, p', hkp⟩ := List.exists_cons_of_ne_nil hne
      rw [hkp]
      cases s with
      | leaf => simp [cutAt]
      | node c => simp [cutAt]
  · rw [SCShort.sub_cutAt_incomp T a z hza haz]

/-- The step of the route recursion keeps a root off the subtree of the override. -/
theorem step_off {L : ℕ} {a r z : Pos n} (hLa : L ∣ a.length) (hLr : L ∣ r.length)
    (hra : ¬ (a <+: r)) (hrz : r <+: z) (hlen : ¬ z.length < r.length + L)
    (hne : z.take (r.length + L) ≠ a) :
    ¬ (a <+: z.take (r.length + L)) ∧ L ∣ (z.take (r.length + L)).length := by
  have hl : (z.take (r.length + L)).length = r.length + L := by
    rw [List.length_take]; omega
  refine ⟨fun h => ?_, by rw [hl]; exact Nat.dvd_add hLr dvd_rfl⟩
  have hr' : r <+: z.take (r.length + L) := by
    rw [List.prefix_iff_eq_take, List.take_take, Nat.min_eq_left (by omega)]
    exact List.prefix_iff_eq_take.mp hrz
  rcases List.prefix_or_prefix_of_prefix h hr' with h1 | h1
  · exact hra h1
  · have h2 := h1.length_le
    have h3 := h.length_le
    rw [hl] at h3
    have hlt : r.length < a.length := by
      rcases Nat.lt_or_eq_of_le h2 with h4 | h4
      · exact h4
      · exact absurd (h1.eq_of_length h4 ▸ List.prefix_rfl) hra
    obtain ⟨ka, hka⟩ := hLa
    obtain ⟨kr, hkr⟩ := hLr
    have hL0 : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · rw [h0] at hka hkr; omega
      · exact h0
    have hk1 : kr < ka := by
      rw [hka, hkr] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hk2 : ka ≤ kr + 1 := by
      rw [hka, hkr] at h3
      have : L * ka ≤ L * (kr + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact h3
      exact Nat.le_of_mul_le_mul_left this hL0
    have hk : ka = kr + 1 := by omega
    have : a.length = r.length + L := by rw [hka, hkr, hk, Nat.mul_add, Nat.mul_one]
    exact hne (h.eq_of_length (by rw [hl, this])).symm

/-- On the route to `z`, a root at depth a multiple of `L` that is a strict prefix of a reached
override `a` is regular. -/
theorem reg_of_strict_prefix {L : ℕ} {isReg : Pos n → Bool} {a r : Pos n}
    (hreach : Reach L isReg a) (hLr : L ∣ r.length) (hra : ¬ (a <+: r)) (hp : r <+: a) :
    isReg r = true := by
  obtain ⟨m, hm1, hma, hregm⟩ := hreach
  obtain ⟨kr, hkr⟩ := hLr
  have hlt : r.length < a.length := by
    rcases Nat.lt_or_eq_of_le hp.length_le with h5 | h5
    · exact h5
    · exact absurd (hp.eq_of_length h5 ▸ List.prefix_rfl) hra
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at hma; rw [hma] at hlt; omega
    · exact h0
  have hk : kr < m := by
    rw [hkr, hma, Nat.mul_comm m L] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have htk : a.take (kr * L) = r := by
    rw [Nat.mul_comm, ← hkr]
    exact (List.prefix_iff_eq_take.mp hp).symm
  rw [← htk]
  exact hregm kr hk

/-- **The route coefficient with an override at `a` reads the tree only through its cut at `a`.** -/
theorem expC_congr {L : ℕ} {T T' : PTree n} {isReg : Pos n → Bool} {a : Pos n} {pa : ℝ}
    (hcut : cutAt T a = cutAt T' a) (hreach : Reach L isReg a) (σu : Bool) (σ : Pos n → Bool)
    (z : Pos n) : ∀ f r, L ∣ r.length → ¬ (a <+: r) →
      expC L T isReg (some (a, pa)) σu σ f r z = expC L T' isReg (some (a, pa)) σu σ f r z := by
  have hLa : L ∣ a.length := by
    obtain ⟨m, -, hma, -⟩ := hreach
    exact ⟨m, by rw [hma, Nat.mul_comm]⟩
  intro f
  induction f with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro r hLr hra
    unfold expC
    have htf := tf_ov_congr pa hcut σ
    split_ifs with h1 h2 h3 h4
    · simp only [bC, htf]
    · rfl
    · have hne : z.take (r.length + L) ≠ a := fun h => h4 (by rw [h]; rfl)
      obtain ⟨hoff, hdvd⟩ := step_off hLa hLr hra h1 h3 hne
      simp only [bA, htf]
      rw [ih _ hdvd hoff]
    · have hra' : ¬ (r <+: a) := fun hp => by
        rw [reg_of_strict_prefix hreach hLr hra hp] at h2
        exact h2 rfl
      have e1 := SCShort.sub_cutAt_incomp T a r hra' hra
      have e2 := SCShort.sub_cutAt_incomp T' a r hra' hra
      have hsub : T.sub r = T'.sub r := by rw [← e1, ← e2, hcut]
      simp only [lC, hsub]
    · rfl

/-- **(K3)/(K4) coefficients with an override at a reached `a` read the tree only through its cut
at `a`.** -/
theorem k3C_congr {L : ℕ} (hL : 1 ≤ L) {T T' : PTree n} {isReg : Pos n → Bool} {a : Pos n}
    {pa : ℝ} (hcut : cutAt T a = cutAt T' a) (hreach : Reach L isReg a) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n) :
    k3C L T isReg (some (a, pa)) σu σ z = k3C L T' isReg (some (a, pa)) σu σ z := by
  by_cases haz : a <+: z
  · rw [SCShort.k3C_eq_zero_of_ov_prefix hL hreach haz,
      SCShort.k3C_eq_zero_of_ov_prefix hL hreach haz]
  · have hnil : ¬ (a <+: ([] : Pos n)) := fun h => by
      obtain ⟨m, hm1, hma, -⟩ := hreach
      have h1 := h.length_le
      simp only [List.length_nil, Nat.le_zero] at h1
      rw [h1] at hma
      have : 1 ≤ m * L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    unfold k3C
    have hmem : z ∈ nodes T ↔ z ∈ nodes T' := by
      rw [← nodes_cutAt_iff T a z haz, hcut, nodes_cutAt_iff T' a z haz]
    by_cases hz : z ∈ nodes T
    · rw [if_pos hz, if_pos (hmem.mp hz)]
      exact expC_congr hcut hreach σu σ z _ [] (dvd_zero L) hnil
    · rw [if_neg hz, if_neg (mt hmem.mpr hz)]

end Congr

section Z4Congr
variable {L b : ℕ} {T0 : PTree n} {stopped st₁ st₂ : Pos n → Bool} {a : Pos n} {pa : ℝ}

theorem z4fAux_congr (h1 : cutAt (actT b T0 stopped st₁) a = cutAt (actT b T0 stopped st₂) a)
    (h2 : cutAt (promAt T0 st₁) a = cutAt (promAt T0 st₂) a) (σ : Pos n → Bool) (w : ℂ) :
    ∀ f v, SCShort.z4fAux L b T0 stopped st₁ (some (a, pa)) σ w f v =
      SCShort.z4fAux L b T0 stopped st₂ (some (a, pa)) σ w f v := by
  have e1 := tf_ov_congr pa h1 σ
  have e2 := tf_ov_congr pa h2 σ
  intro f
  induction f with
  | zero => intro v; simp only [SCShort.z4fAux, e1]
  | succ f ih => intro v; simp only [SCShort.z4fAux, e1, e2, ih]

theorem z4f_congr (h1 : cutAt (actT b T0 stopped st₁) a = cutAt (actT b T0 stopped st₂) a)
    (h2 : cutAt (promAt T0 st₁) a = cutAt (promAt T0 st₂) a) (σ : Pos n → Bool) (w : ℂ) :
    SCShort.z4f L b T0 stopped st₁ (some (a, pa)) σ w =
      SCShort.z4f L b T0 stopped st₂ (some (a, pa)) σ w := by
  funext v
  exact z4fAux_congr h1 h2 σ w _ v

theorem z4expC_congr (h1 : cutAt (actT b T0 stopped st₁) a = cutAt (actT b T0 stopped st₂) a)
    (h2 : cutAt (promAt T0 st₁) a = cutAt (promAt T0 st₂) a)
    (hreach : Reach L (isRegOf L b T0 stopped) a) (σu : Bool) (σ : Pos n → Bool) (w : ℂ)
    (z : Pos n) : ∀ f r, L ∣ r.length → ¬ (a <+: r) →
      SCShort.z4expC L b T0 stopped st₁ (some (a, pa)) σu σ w f r z =
        SCShort.z4expC L b T0 stopped st₂ (some (a, pa)) σu σ w f r z := by
  have hLa : L ∣ a.length := by
    obtain ⟨m, -, hma, -⟩ := hreach
    exact ⟨m, by rw [hma, Nat.mul_comm]⟩
  have hf := z4f_congr (L := L) (pa := pa) h1 h2 σ w
  intro f
  induction f with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro r hLr hra
    unfold SCShort.z4expC
    split_ifs with c1 c2 c3 c4
    · simp only [SCShort.z4bC, hf]
    · rfl
    · have hne : z.take (r.length + L) ≠ a := fun h => c4 (by rw [h]; rfl)
      obtain ⟨hoff, hdvd⟩ := step_off hLa hLr hra c1 c3 hne
      simp only [SCShort.z4bA, hf]
      rw [ih _ hdvd hoff]
    · have hra' : ¬ (r <+: a) := fun hp => by
        rw [reg_of_strict_prefix hreach hLr hra hp] at c2
        exact c2 rfl
      have e1 := SCShort.sub_cutAt_incomp (actT b T0 stopped st₁) a r hra' hra
      have e2 := SCShort.sub_cutAt_incomp (actT b T0 stopped st₂) a r hra' hra
      have hsub : (actT b T0 stopped st₁).sub r = (actT b T0 stopped st₂).sub r := by
        rw [← e1, ← e2, h1]
      simp only [lC, hsub]
    · rfl

theorem z4C_congr (hL : 1 ≤ L)
    (h1 : cutAt (actT b T0 stopped st₁) a = cutAt (actT b T0 stopped st₂) a)
    (h2 : cutAt (promAt T0 st₁) a = cutAt (promAt T0 st₂) a)
    (hreach : Reach L (isRegOf L b T0 stopped) a) (σu : Bool) (σ : Pos n → Bool) (w : ℂ)
    (z : Pos n) :
    SCShort.z4C L b T0 stopped st₁ (some (a, pa)) σu σ w z =
      SCShort.z4C L b T0 stopped st₂ (some (a, pa)) σu σ w z := by
  by_cases haz : a <+: z
  · rw [SCShort.z4C_eq_zero_of_ov_prefix hL hreach haz,
      SCShort.z4C_eq_zero_of_ov_prefix hL hreach haz]
  · have hnil : ¬ (a <+: ([] : Pos n)) := fun h => by
      obtain ⟨m, hm1, hma, -⟩ := hreach
      have h0 := h.length_le
      simp only [List.length_nil, Nat.le_zero] at h0
      rw [h0] at hma
      have : 1 ≤ m * L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    unfold SCShort.z4C
    have hmem : z ∈ nodes (actT b T0 stopped st₁) ↔ z ∈ nodes (actT b T0 stopped st₂) := by
      rw [← nodes_cutAt_iff _ a z haz, h1, nodes_cutAt_iff _ a z haz]
    by_cases hz : z ∈ nodes (actT b T0 stopped st₁)
    · rw [if_pos hz, if_pos (hmem.mp hz)]
      exact z4expC_congr h1 h2 hreach σu σ w z _ [] (dvd_zero L) hnil
    · rw [if_neg hz, if_neg (mt hmem.mpr hz)]

end Z4Congr

section K4Test
variable {d : ℕ}

/-- In case (c) a deep position is strictly below the (K4) boundary `a`. -/
theorem below_k4a {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {J : ℕ → Fin (d - 1 + 1)} {γ : Pos (d - 1)}
    (hz : SC.Phi.K4.chainPath J (la L (lamK ω g Bbuf)) <+: γ)
    (hlen : la L (lamK ω g Bbuf) + Blast L b < γ.length) :
    k4a L Bbuf ω g J <+: γ ∧ k4a L Bbuf ω g J ≠ γ := by
  refine ⟨hz, fun h => ?_⟩
  have := congrArg List.length h
  unfold k4a at this
  rw [chainPath_length] at this
  omega

/-- **A deep pin does not move the shortened (K4) coefficient.** -/
theorem z4K_test_congr {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)} (W θ : Pos (d - 1) → ℝ)
    {st₁ st₂ : Pos (d - 1) → Bool} (σu : Bool) (σ : Pos (d - 1) → Bool) (w : ℂ) (z : Pos (d - 1))
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt b T0 (SCShort.stoppedFn L b T0 W θ)))
    (hdeep : Deep L b Bbuf ω g J γ) (hst : ∀ q, q ≠ γ → st₁ q = st₂ q) :
    SCShort.z4K L b Bbuf ω (some g) T0 J (SCShort.stoppedFn L b T0 W θ) st₁ σu σ w z =
      SCShort.z4K L b Bbuf ω (some g) T0 J (SCShort.stoppedFn L b T0 W θ) st₂ σu σ w z := by
  have hstop := ConcreteC.N.stopRootsOK_stoppedFn L b T0 W θ
  have hleaf : γ ∈ leaves (actT b T0 (SCShort.stoppedFn L b T0 W θ) (fun _ => false)) := by
    unfold actT; rw [promAt_false]; exact hγ
  unfold SCShort.z4K
  dsimp only
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J
      (fun p => SCShort.stoppedFn L b T0 W θ p = true) with
  | a => rfl
  | b =>
    exfalso
    rcases hdeep with h0 | ⟨hz, hlen⟩
    · rw [k4case2_a h0] at hc; cases hc
    · exact (deep_not_mem hL hbal hstop (Or.inl hc) hz hlen).2 hleaf
  | d =>
    exfalso
    rcases hdeep with h0 | ⟨hz, hlen⟩
    · rw [k4case2_a h0] at hc; cases hc
    · exact (deep_not_mem hL hbal hstop (Or.inr hc) hz hlen).2 hleaf
  | c =>
    rcases hdeep with h0 | ⟨hz, hlen⟩
    · rw [k4case2_a h0] at hc; cases hc
    · obtain ⟨hpre, hne⟩ := below_k4a hz hlen
      have hoff : ∀ q, ¬ (k4a L Bbuf ω g J <+: q ∧ k4a L Bbuf ω g J ≠ q) → st₁ q = st₂ q :=
        fun q hq => hst q fun hqγ => hq (hqγ ▸ ⟨hpre, hne⟩)
      exact z4C_congr hL (cutAt_promAt_congr _ _ _ _ hoff) (cutAt_promAt_congr _ _ _ _ hoff)
        (SC.Proj.k4c_reach hL hc) σu σ w z

/-- **A deep pin does not move the unshortened (K4) coefficient.** -/
theorem z4KOrig_test_congr {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)}
    {st₁ st₂ : Pos (d - 1) → Bool} (σu : Bool) (σ : Pos (d - 1) → Bool) (z : Pos (d - 1))
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0)
    (hdeep : Deep L b Bbuf ω g J γ) (hst : ∀ q, q ≠ γ → st₁ q = st₂ q) :
    SCShort.z4KOrig L b Bbuf ω (some g) T0 J st₁ σu σ z =
      SCShort.z4KOrig L b Bbuf ω (some g) T0 J st₂ σu σ z := by
  have hF : (fun _ : Pos (d - 1) => False) = (fun p => (fun _ : Pos (d - 1) => false) p = true) :=
    funext fun p => by simp
  have hstop : SCShort.StopRootsOK L b T0 (fun _ => false) := fun r hr => by cases hr
  have hleaf : γ ∈ leaves (actT b T0 (fun _ => false) (fun _ => false)) := by
    unfold actT; rw [promAt_false, SCShort.shortAt_false]; exact hγ
  have hact : ∀ st, promAt T0 st = actT b T0 (fun _ => false) st := fun st => by
    unfold actT; rw [SCShort.shortAt_false]
  unfold SCShort.z4KOrig
  dsimp only
  unfold k4C
  rw [hF]
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => (fun _ : Pos (d - 1) => false) p = true) with
  | a => rfl
  | b =>
    exfalso
    rcases hdeep with h0 | ⟨hz, hlen⟩
    · rw [k4case2_a h0] at hc; cases hc
    · exact (deep_not_mem hL hbal hstop (Or.inl hc) hz hlen).2 hleaf
  | d =>
    exfalso
    rcases hdeep with h0 | ⟨hz, hlen⟩
    · rw [k4case2_a h0] at hc; cases hc
    · exact (deep_not_mem hL hbal hstop (Or.inr hc) hz hlen).2 hleaf
  | c =>
    rcases hdeep with h0 | ⟨hz, hlen⟩
    · rw [k4case2_a h0] at hc; cases hc
    · obtain ⟨hpre, hne⟩ := below_k4a hz hlen
      have hoff : ∀ q, ¬ (k4a L Bbuf ω g J <+: q ∧ k4a L Bbuf ω g J ≠ q) → st₁ q = st₂ q :=
        fun q hq => hst q fun hqγ => hq (hqγ ▸ ⟨hpre, hne⟩)
      rw [k3C_congr hL (cutAt_promAt_congr _ _ _ _ hoff) (SC.Proj.k4c_reach hL hc) σu σ z]

end K4Test

section D8Test
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- **Toggling the status of the edge of a deep pin does not move the heat coefficient.** -/
theorem heat_toggle (K : PhiConst2) (hL : 1 ≤ K.Lblk) (D : D8.SlotD x.V d)
    (hbal : Balanced 4 (D8.T0D D)) (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) → ∃ W θ, sp = SCShort.stoppedFn K.Lblk K.bblk (D8.T0D D) W θ)
    (pins : D8.Mask d) (σ : Finset x.V) (g : ℕ) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (D8.layout x K D e))
    (hdeep : Deep K.Lblk K.bblk K.Bbuf K.omegaK4 g D.J γ) (e' : D8.Dart x)
    (hγe : ∀ q ∈ pins ∪ D8.terminals x K D none, D8.occEdgeD D q = e' → q = γ) (b₁ b₂ : Bool) :
    D8.heat x K D e pins σ (some g) z (Function.update pm e' b₁) =
      D8.heat x K D e pins σ (some g) z (Function.update pm e' b₂) := by
  have hst : ∀ q, q ≠ γ →
      D8.marks x D (pins ∪ D8.terminals x K D none)
        (fun e'' => if e''.2 = D8.zVD D z then false else Function.update pm e' b₁ e'') q =
      D8.marks x D (pins ∪ D8.terminals x K D none)
        (fun e'' => if e''.2 = D8.zVD D z then false else Function.update pm e' b₂ e'') q := by
    intro q hq
    unfold D8.marks
    by_cases hqP : q ∈ pins ∪ D8.terminals x K D none
    · have hne : D8.occEdgeD D q ≠ e' := fun h => hq (hγe q hqP h)
      simp only [hqP, decide_true, Bool.true_and, Function.update_of_ne hne]
    · simp only [hqP, decide_false, Bool.false_and]
  unfold D8.heat
  dsimp only
  cases e with
  | none =>
    rw [z4KOrig_test_congr hL hbal _ _ z hγ hdeep hst]
  | some q =>
    obtain ⟨sp, v⟩ := q
    obtain ⟨W, θ, rfl⟩ := he sp v rfl
    dsimp only
    rw [z4K_test_congr hL hbal W θ _ _ _ z hγ hdeep hst]

/-- **A remote matrix output with an unmoved coefficient vanishes.** -/
theorem output_mat_zero (η : Ω L p x) (r : RowD) (hmat : r.ch = .mat) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : Pos (d - 1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    (hQ : D4.undart x (r.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS (D8.zVD D z))
    (hR : (∃ γ ∈ pins, D8.occEdgeD D γ = D4.undart x (r.matIO.getD (0, 0)).2 ∧
        D8.arm x D γ = r.legs[1]?) →
      R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) true) =
        R (Function.update pm (D4.undart x (r.matIO.getD (0, 0)).2) false)) :
    D8.output L p x η r D pins z pm R = 0 := by
  unfold D8.output
  rw [hmat]
  dsimp only
  rcases hm : r.matIO.getD (0, 0) with ⟨a0, b0⟩
  rw [hm] at hQ hR
  dsimp only at hQ hR ⊢
  rw [if_neg hQ]
  split_ifs with hex
  · rw [hR hex, sub_self]
    simp [SCCube.k8Field]
  · simp

end D8Test

section ProbeTest
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The vertex code at the end of a main leg read at a node of the slot tree. -/
theorem arm_last {D : D8.SlotD x.V d} {z : Pos (d - 1)} {leg : List ℕ}
    (harm : D8.arm x D z = some leg) :
    leg.getLast? = some (ConcreteC.vEnc (D8.zVD D z)) := by
  unfold D8.arm at harm
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp harm
  obtain ⟨hlen, -, hget⟩ := armOf_spec hA
  have h1 := hget z.length le_rfl
  rw [List.take_length] at h1
  have hlast : A.getLast? = A[z.length + 1]? := by
    rw [List.getLast?_eq_getElem?, hlen]
    rfl
  rw [List.getLast?_map, hlast, ← h1]
  unfold D8.zVD
  cases hl : CompT11.layLab D.c z with
  | none =>
    exfalso
    rw [hl] at h1
    have : z.length + 1 < A.length := by omega
    rw [List.getElem?_eq_getElem this] at h1
    cases h1
  | some y => rfl

/-- The `Deep` hypothesis from a natural run of an arm of the slot tree. -/
theorem deep_of_arm {u₀ : x.V} {D : D8.SlotD x.V d} {j : ℕ}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c) (hDu : D.u = D6.vertex x w j)
    (hDJ : D.J = fun k => D8.nextIdx D.c (D6.vertex x w (j + 2 + k))
        (D8.chain D.c (D6.vertex x w) j k))
    {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {γ : Pos (d - 1)} {leg : List ℕ}
    (harm : D8.arm x D γ = some leg)
    (hrun : la L (lamK ω g Bbuf) = 0 ∨
      la L (lamK ω g Bbuf) + Blast L b + 2 ≤ D4.natural x w j leg) :
    Deep L b Bbuf ω g D.J γ := by
  rcases hrun with h0 | hrun
  · exact Or.inl h0
  · right
    unfold D8.arm at harm
    obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp harm
    rw [hDu] at hA hcut
    rw [← hAe, natural_map_vEnc] at hrun
    obtain ⟨hle, hch⟩ := arm_chain x hcut (D6.vertex x w) x.t j hA
    have htake := hch (la L (lamK ω g Bbuf)) (by omega)
    rw [CA1V2J.P7.altAgy.chain_eq_chainPath, ← hDJ] at htake
    refine ⟨?_, by omega⟩
    rw [← htake]
    exact List.take_prefix _ _

/-- **A matrix row whose remote test leg is deep and natural has a vanishing row value at a finite
gap** (the tested terminal lies below the (K4) boundary, or is absent). -/
theorem atGap_zero_test (hd : 2 ≤ d) (hw : x.P.live w) (η : Ω L p x) (i : D6.Index d x.t) {j : ℕ}
    {s : Fin d} (hphys : D6.physical x w i = some (j, s)) (hj : j ≤ x.t) (hL : 1 ≤ L.block.Lblk)
    (r : RowD) (hmat : r.ch = .mat) {test : List ℕ} (htest : r.legs[1]? = some test)
    (hQ : ∀ zs : x.V, (D4.mainLeg r).getLast? = some (ConcreteC.vEnc zs) →
      D4.undart x (r.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS zs)
    (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) → ∃ W θ, sp = SCShort.stoppedFn L.block.Lblk L.block.bblk
        (D8.T0D (D8.slot x w i (D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i)))
          W θ)
    (g : ℕ)
    (hrun : la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) = 0 ∨
      la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) + Blast L.block.Lblk L.block.bblk + 2 ≤
        D4.natural x w j test) :
    P7.atGap L p x w η i r e (some g) = 0 := by
  unfold P7.atGap
  dsimp only
  set T := D8.slot x w i (D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i) with hT
  obtain ⟨hDu, hDJ, hcases⟩ := slot_cases x w hd hw i hphys hj
    (D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i)
  rw [← hT] at hDu hDJ hcases
  refine Finset.sum_eq_zero fun z hz => ?_
  split_ifs with harm
  · rcases hcases with h0 | ⟨u, hcut, hbal⟩
    · have := layout_nodes_sub x (D6.Grid L p x) T e hz
      rw [h0] at this
      simp at this
    · apply output_mat_zero L p x η r hmat
      · exact hQ _ (arm_last x harm)
      · rintro ⟨γ, hγ, hocc, harmγ⟩
        rw [htest] at harmγ
        have hγl : γ ∈ leaves (D8.layout x (D6.Grid L p x) T e) := (mem_filter.mp hγ).1
        have hinj := (CA1V2J.P7.altAgy.occEdgeD_props (K := D6.Grid L p x) hcut e).1
        refine heat_toggle x (D6.Grid L p x) hL T hbal e he _ _ g z _ hγl
          (deep_of_arm x w hcut hDu hDJ harmγ hrun) _ ?_ true false
        intro q hq hqe
        exact hinj hq (mem_union_left _ hγ) (hqe.trans hocc.symm)
  · rfl

/-- **The finite-gap coefficient of a matrix row with a deep natural remote test leg vanishes.** -/
theorem gapProbe_zero_test (hd : 2 ≤ d) (hw : x.P.live w) (η : Ω L p x) (I : IRec2 d)
    (i : D6.Index d x.t) {j : ℕ} {s : Fin d} (hphys : D6.physical x w i = some (j, s))
    (hj : j ≤ x.t) (hL : 1 ≤ L.block.Lblk) (wd : ℕ) (r : RowD) (hmat : r.ch = .mat)
    {test : List ℕ} (htest : r.legs[1]? = some test)
    (hQ : ∀ zs : x.V, (D4.mainLeg r).getLast? = some (ConcreteC.vEnc zs) →
      D4.undart x (r.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS zs)
    (D : D8.Labels x) (v : ℂ) (g : ℕ)
    (hrun : la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) = 0 ∨
      la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) + Blast L.block.Lblk L.block.bblk + 2 ≤
        D4.natural x w j test) :
    P7.gapProbe L p x w η I i wd r D v (some g) = 0 := by
  unfold P7.gapProbe
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [atGap_zero_test L p x w hd hw η i hphys hj hL r hmat htest hQ _ ?_ g hrun, mul_zero]
  intro sp v' he
  split_ifs at he with hp
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨_, _, rfl⟩

end ProbeTest

section VanishTest
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- **S-cut, remote test-leg form (pieces 1b, 1d).** A directional matrix row on the successor
slot with a remote derivative (`legs[1] = test`, the input dart off the stars of the heat-bath
site) whose test leg follows the backbone up to within `D_c + 1` of a mark of the placement has a
vanishing class sum (cover.md:56: "Both legs of a retained trajectory avoid the subtree at the
artificial boundary"; projection.md:81–84). -/
theorem vanishes_test (hd : 2 ≤ d) (hw : x.P.live w) {c : List (Part d x.t)} {a k : ℕ}
    {P : Part d x.t} {q : D4.Inc d} (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hmat : q.1.ch = .mat) (hnm : q.2.nm = none) {test : List ℕ}
    (htest : q.1.legs[1]? = some test)
    (hQ : ∀ zs : x.V, (D4.mainLeg q.1).getLast? = some (ConcreteC.vEnc zs) →
      D4.undart x (q.1.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS zs)
    (hL : 1 ≤ L.block.Lblk) (hω : 0 ≤ L.block.omegaK4)
    (hK : L.block.Dc + Blast L.block.Lblk L.block.bblk ≤ 4 * L.block.Bbuf + 2)
    (hsucc : D8.successor x w (er q.1) = true)
    {m : ℕ} (hm : m ∈ marksOf x w c) (hpm : q.1.pos < m) (hmt : m ≤ x.t)
    (hrun : m ≤ q.1.pos + D4.natural x w q.1.pos test + L.block.Dc + 1) :
    Vanishes L p x w c a k := by
  have hsh : D4.short q.1 = true := by simp [D4.short, hmat]
  refine vanishes_of_firstMark hd hP hq hsh hnm fun s hs η i hi => ?_
  rw [if_pos hsucc]
  obtain ⟨hphys, -⟩ := physical_index (w := w) hnm hs hi
  have hpos : (er q.1).pos = q.1.pos := rfl
  obtain ⟨hg1, hg2⟩ := firstGap_le (pos := q.1.pos) (n := x.t - q.1.pos) hm hpm (by omega)
  unfold SC.KID.kAtFirstMark
  rw [hpos, if_pos hg2]
  refine gapProbe_zero_test L p x w hd hw η P.recd i hphys (by omega) hL _ _ hmat htest hQ _ _ _ ?_
  rcases la_bound (Bbuf := L.block.Bbuf) (g := SC.KID.firstGap q.1.pos (x.t - q.1.pos) (marksOf x w c))
    hL hω with h0 | h1
  · exact Or.inl h0
  · right
    omega

end VanishTest

end CritFPTAS.CA1V2J.P7K.S1.Cut
