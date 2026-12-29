import CritFPTAS.Azuma
import CritFPTAS.OnlineN
import CritFPTAS.OnlineCoreA
import CritFPTAS.OnlineCoreB
import CritFPTAS.OnlineCoreC
import CritFPTAS.OnlineProc
import CritFPTAS.BinMatLemma1
import CritFPTAS.BinMatDecomp

/-!
# Lemma 2 of `intersection.md` (`lem:diagonal`): revealing the diagonal online

Assembly of the proof of `intersection.md` §2 (constants `c = 1/8`, `C = 2071`).

For a run reaching size `k` with final matrix `D` and the block matrix `J` of Lemma 1
(`rank (D − J) ≤ h ≤ 90 s`):
* rank increments (`fInc`, conditional mean `2` or `1/2` at ordinary steps) and the fractions
  `z_j` of extended nonsingular minors (`fZ`, conditional mean `1/2`) concentrate (Azuma), which
  with `rank D + log₂ N(M) = k + s` bounds the number `r₂` of `+2` steps:
  `r₂ ≤ (2/3)(s + (5/2) e + 2δk)`;
* successes (`fS`, conditional probability `≥ 1/4` at every ordinary trial, on the product of the
  coin and an independent color per index) concentrate, so `#ordinary trials ≤ 4 (2h + δk)`
  (`card_succ_le`);
* for at least half of the colorings, at least half of the `m` relevant first block members are
  red, so `m ≤ 2 (#ordinary trials + 2h + e)` (`card_red_firsts_le`);
* `b(D) ≤ m + 3h + r₂` (`bc_le_firsts`).
Outside the three Azuma exceptions (the third one for at least half of the colorings),
`b(D) ≤ 2071 (s + e + δk)`.
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat CritFPTAS.IntersectionBound CritFPTAS.Intersection

section Pad

variable {k : ℕ}

theorem pad_update (ω : Fin k → Bool) (j : Fin k) (b : Bool) :
    pad (Function.update ω j b) = Function.update (pad ω) (j : ℕ) b := by
  funext n
  by_cases hn : n < k
  · by_cases hj : n = (j : ℕ)
    · subst hj
      simp [pad]
    · have hne : (⟨n, hn⟩ : Fin k) ≠ j := fun h => hj (by rw [← h])
      simp [pad, hn, hj, Function.update_of_ne hne]
  · have hj : n ≠ (j : ℕ) := fun h => hn (h ▸ j.isLt)
    simp [pad, hn, hj]

theorem pad_apply (ω : Fin k → Bool) (j : Fin k) : pad ω j = ω j := by
  simp [pad]

theorem pad_eq_of_le {ω ω' : Fin k → Bool} {j : Fin k} (h : ∀ i, i ≤ j → ω i = ω' i) :
    ∀ i ≤ (j : ℕ), pad ω i = pad ω' i := by
  intro i hi
  have hik : i < k := lt_of_le_of_lt hi j.isLt
  simp only [pad, dif_pos hik]
  exact h ⟨i, hik⟩ hi

theorem pad_eq_of_lt {ω ω' : Fin k → Bool} {j : Fin k} (h : ∀ i, i ≤ j → ω i = ω' i) :
    ∀ i < (j : ℕ), pad ω i = pad ω' i :=
  fun i hi => pad_eq_of_le h i hi.le

end Pad

/-! ### The two values of a fresh coin -/

section Flip

variable (σ : Strategy) {k : ℕ}

theorem agree_of_off_diag {X0 X1 : Matrix (Fin k) (Fin k) (ZMod 2)} {j : Fin k}
    (hag : ∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → X0 a b = X1 a b) : AgreeOn j X0 X1 := by
  intro a b ha _
  exact hag a b (Or.inl (fun h => by rw [h] at ha; exact lt_irrefl _ ha))

theorem ordAt_update (ω0 : ℕ → Bool) (j : ℕ) (b : Bool) :
    OrdAt σ (Function.update ω0 j b) j ↔ OrdAt σ ω0 j :=
  ordAt_congr σ (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _)

theorem agree_any (ω0 : ℕ → Bool) (j : Fin k) (hord : OrdAt σ ω0 j) (b b' : Bool) :
    ∀ a c : Fin k, (a ≠ j ∨ c ≠ j) →
      stepMat σ k (Function.update ω0 j b) j a c = stepMat σ k (Function.update ω0 j b') j a c := by
  obtain ⟨hag, -, -⟩ := stepMat_flip σ ω0 j hord
  intro a c hac
  cases b <;> cases b'
  · rfl
  · exact hag a c hac
  · exact (hag a c hac).symm
  · rfl

end Flip

/-! ### The adapted increments -/

section Funs

variable (σ : Strategy) (k : ℕ)

open Classical in
/-- Half the rank increment at an ordinary step (`[0, 1]`-valued). -/
noncomputable def fInc (j : Fin k) (ω : Fin k → Bool) : ℝ :=
  if OrdAt σ (pad ω) j then (inc (stepMat σ k (pad ω) j) j : ℝ) / 2 else 0

open Classical in
/-- The fraction `z_j` of nonsingular minors extended at an ordinary step. -/
noncomputable def fZ (j : Fin k) (ω : Fin k → Bool) : ℝ :=
  if OrdAt σ (pad ω) j then
    (zc (stepMat σ k (pad ω) j) j : ℝ) / Nlead (stepMat σ k (pad ω) j) j else 0

/-- The coins of a (coin, color) sequence. -/
def bits {k : ℕ} (ω2 : Fin k → Bool × Bool) : Fin k → Bool := fun i => (ω2 i).1

/-- The colors of a (coin, color) sequence. -/
def cols {k : ℕ} (ω2 : Fin k → Bool × Bool) : Fin k → Bool := fun i => (ω2 i).2

/-- Pairing coins and colors. -/
def pairUp {k : ℕ} (ω c : Fin k → Bool) : Fin k → Bool × Bool := fun i => (ω i, c i)

open Classical in
/-- Success at an ordinary step. -/
noncomputable def fS (j : Fin k) (ω2 : Fin k → Bool × Bool) : ℝ :=
  if OrdAt σ (pad (bits ω2)) j ∧ IsSucc (stepMat σ k (pad (bits ω2)) j) (cols ω2) j then 1 else 0

variable {σ k}

theorem bits_update (ω2 : Fin k → Bool × Bool) (j : Fin k) (a : Bool × Bool) :
    bits (Function.update ω2 j a) = Function.update (bits ω2) j a.1 := by
  funext i
  by_cases h : i = j
  · subst h; simp [bits]
  · simp [bits, Function.update_of_ne h]

theorem cols_update (ω2 : Fin k → Bool × Bool) (j : Fin k) (a : Bool × Bool) :
    cols (Function.update ω2 j a) = Function.update (cols ω2) j a.2 := by
  funext i
  by_cases h : i = j
  · subst h; simp [cols]
  · simp [cols, Function.update_of_ne h]

theorem fInc_local (j : Fin k) : Azuma.Local j (fInc σ k j) := by
  intro ω ω' h
  have h1 : OrdAt σ (pad ω) j ↔ OrdAt σ (pad ω') j := ordAt_congr σ (pad_eq_of_lt h)
  have h2 : stepMat σ k (pad ω) j = stepMat σ k (pad ω') j := stepMat_congr σ (pad_eq_of_le h)
  unfold fInc
  rw [h2]
  by_cases ho : OrdAt σ (pad ω) j
  · rw [if_pos ho, if_pos (h1.1 ho)]
  · rw [if_neg ho, if_neg (fun h => ho (h1.2 h))]

theorem fZ_local (j : Fin k) : Azuma.Local j (fZ σ k j) := by
  intro ω ω' h
  have h1 : OrdAt σ (pad ω) j ↔ OrdAt σ (pad ω') j := ordAt_congr σ (pad_eq_of_lt h)
  have h2 : stepMat σ k (pad ω) j = stepMat σ k (pad ω') j := stepMat_congr σ (pad_eq_of_le h)
  unfold fZ
  rw [h2]
  by_cases ho : OrdAt σ (pad ω) j
  · rw [if_pos ho, if_pos (h1.1 ho)]
  · rw [if_neg ho, if_neg (fun h => ho (h1.2 h))]

theorem fS_local (j : Fin k) : Azuma.Local j (fS σ k j) := by
  intro ω2 ω2' h
  have hb : ∀ i, i ≤ j → bits ω2 i = bits ω2' i := fun i hi => by simp [bits, h i hi]
  have hc : ∀ i, i ≤ j → cols ω2 i = cols ω2' i := fun i hi => by simp [cols, h i hi]
  have h1 : OrdAt σ (pad (bits ω2)) j ↔ OrdAt σ (pad (bits ω2')) j :=
    ordAt_congr σ (pad_eq_of_lt hb)
  have h2 : stepMat σ k (pad (bits ω2)) j = stepMat σ k (pad (bits ω2')) j :=
    stepMat_congr σ (pad_eq_of_le hb)
  have h3 : IsSucc (stepMat σ k (pad (bits ω2')) j) (cols ω2) j ↔
      IsSucc (stepMat σ k (pad (bits ω2')) j) (cols ω2') j :=
    isSucc_congr (fun _ _ _ _ => rfl) hc
  unfold fS
  rw [h2]
  by_cases ho : OrdAt σ (pad (bits ω2)) j ∧
      IsSucc (stepMat σ k (pad (bits ω2')) j) (cols ω2) j
  · rw [if_pos ho, if_pos ⟨h1.1 ho.1, h3.1 ho.2⟩]
  · rw [if_neg ho, if_neg (fun h => ho ⟨h1.2 h.1, h3.2 h.2⟩)]

theorem fInc_bd (j : Fin k) (ω : Fin k → Bool) : 0 ≤ fInc σ k j ω ∧ fInc σ k j ω ≤ 1 := by
  unfold fInc
  split_ifs
  · have := inc_le_two (stepMat σ k (pad ω) j) j
    have h2 : (inc (stepMat σ k (pad ω) j) j : ℝ) ≤ 2 := by exact_mod_cast this
    constructor <;> [positivity; linarith]
  · exact ⟨le_refl _, zero_le_one⟩

theorem fZ_bd (j : Fin k) (ω : Fin k → Bool) : 0 ≤ fZ σ k j ω ∧ fZ σ k j ω ≤ 1 := by
  unfold fZ
  split_ifs
  · have hN : (0 : ℝ) < Nlead (stepMat σ k (pad ω) j) j := by
      have := one_le_Nlead (stepMat σ k (pad ω) j) j; exact_mod_cast this
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, ?_⟩
    rw [div_le_one hN]; exact_mod_cast zc_le _ _
  · exact ⟨le_refl _, zero_le_one⟩

theorem fS_bd (j : Fin k) (ω2 : Fin k → Bool × Bool) : 0 ≤ fS σ k j ω2 ∧ fS σ k j ω2 ≤ 1 := by
  unfold fS
  split_ifs <;> norm_num

/-- The conditional mean of the halved increment: `1` if the increment is `2`, else `≥ 1/4`. -/
theorem avg_fInc_ge (j : Fin k) (ω : Fin k → Bool) (hord : OrdAt σ (pad ω) j) :
    (if inc (stepMat σ k (pad ω) j) j = 2 then (1 : ℝ) else 1 / 4) ≤
      Azuma.avg j (fInc σ k j) ω := by
  obtain ⟨hag, h0, h1⟩ := stepMat_flip σ (pad ω) j hord
  have hs : ∀ b, (stepMat σ k (Function.update (pad ω) j b) j).IsSymm :=
    fun b => stepMat_symm σ k _ _
  have hval : ∀ b, fInc σ k j (Function.update ω j b) =
      (inc (stepMat σ k (Function.update (pad ω) j b) j) j : ℝ) / 2 := by
    intro b
    unfold fInc
    rw [pad_update, if_pos ((ordAt_update σ (pad ω) j b).2 hord)]
  have hself : stepMat σ k (pad ω) j = stepMat σ k (Function.update (pad ω) j (ω j)) j := by
    rw [← pad_apply ω j, Function.update_eq_self]
  unfold Azuma.avg
  rw [Fintype.sum_bool, hval, hval, Fintype.card_bool]
  rcases inc_dichotomy _ _ (hs false) (hs true) j hag h0 h1 with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩
  · rw [ha, hb]; split_ifs <;> norm_num
  · have hle : ∀ b : Bool, inc (stepMat σ k (Function.update (pad ω) j b) j) j ≤ 1 := by
      intro b; cases b
      · exact ha
      · exact hb
    have hne : inc (stepMat σ k (pad ω) j) j ≠ 2 := by
      rw [hself]; have := hle (ω j); omega
    rw [if_neg hne]
    have : (1 : ℝ) ≤ (inc (stepMat σ k (Function.update (pad ω) j false) j) j : ℝ) +
        inc (stepMat σ k (Function.update (pad ω) j true) j) j := by exact_mod_cast hc
    norm_num
    linarith

theorem avg_fInc_nonord (j : Fin k) (ω : Fin k → Bool) (hord : ¬ OrdAt σ (pad ω) j) :
    Azuma.avg j (fInc σ k j) ω = 0 := by
  unfold Azuma.avg fInc
  have : ∀ b, ¬ OrdAt σ (pad (Function.update ω j b)) j := fun b => by
    rw [pad_update, ordAt_update]; exact hord
  simp [this]

/-- The conditional mean of `z_j` is `1/2`. -/
theorem avg_fZ (j : Fin k) (ω : Fin k → Bool) (hord : OrdAt σ (pad ω) j) :
    Azuma.avg j (fZ σ k j) ω = 1 / 2 := by
  obtain ⟨hag, h0, h1⟩ := stepMat_flip σ (pad ω) j hord
  have hval : ∀ b, fZ σ k j (Function.update ω j b) =
      (zc (stepMat σ k (Function.update (pad ω) j b) j) j : ℝ) /
        Nlead (stepMat σ k (Function.update (pad ω) j b) j) j := by
    intro b
    unfold fZ
    rw [pad_update, if_pos ((ordAt_update σ (pad ω) j b).2 hord)]
  unfold Azuma.avg
  rw [Fintype.sum_bool, hval, hval, Fintype.card_bool]
  have hN : Nlead (stepMat σ k (Function.update (pad ω) j false) j) j =
      Nlead (stepMat σ k (Function.update (pad ω) j true) j) j :=
    Nlead_congr (agree_of_off_diag hag)
  have hz := zc_add _ _ j hag h0 h1
  have hpos : (0 : ℝ) < Nlead (stepMat σ k (Function.update (pad ω) j false) j) j := by
    have := one_le_Nlead (stepMat σ k (Function.update (pad ω) j false) j) j; exact_mod_cast this
  rw [← hN]
  have hz' : (zc (stepMat σ k (Function.update (pad ω) j false) j) j : ℝ) +
      zc (stepMat σ k (Function.update (pad ω) j true) j) j =
      Nlead (stepMat σ k (Function.update (pad ω) j false) j) j := by exact_mod_cast hz
  rw [← add_div, add_comm, hz', div_self hpos.ne']
  norm_num

theorem avg_fZ_nonord (j : Fin k) (ω : Fin k → Bool) (hord : ¬ OrdAt σ (pad ω) j) :
    Azuma.avg j (fZ σ k j) ω = 0 := by
  unfold Azuma.avg fZ
  have : ∀ b, ¬ OrdAt σ (pad (Function.update ω j b)) j := fun b => by
    rw [pad_update, ordAt_update]; exact hord
  simp [this]

/-- At an ordinary trial, the conditional probability of a success is at least `1/4`. -/
theorem avg_fS_ge (j : Fin k) (ω2 : Fin k → Bool × Bool) (hord : OrdAt σ (pad (bits ω2)) j)
    (htr : IsTrial (stepMat σ k (pad (bits ω2)) j) (cols ω2) j) :
    1 / 4 ≤ Azuma.avg j (fS σ k j) ω2 := by
  obtain ⟨hag, h0, h1⟩ := stepMat_flip σ (pad (bits ω2)) j hord
  have hs : ∀ b, (stepMat σ k (Function.update (pad (bits ω2)) j b) j).IsSymm :=
    fun b => stepMat_symm σ k _ _
  obtain ⟨b, hb⟩ : ∃ b : Bool,
      1 ≤ inc (stepMat σ k (Function.update (pad (bits ω2)) j b) j) j := by
    rcases inc_dichotomy _ _ (hs false) (hs true) j hag h0 h1 with ⟨ha, -⟩ | ⟨-, -, hc⟩
    · exact ⟨false, by omega⟩
    · by_cases h : 1 ≤ inc (stepMat σ k (Function.update (pad (bits ω2)) j false) j) j
      · exact ⟨false, h⟩
      · exact ⟨true, by omega⟩
  have hself : stepMat σ k (pad (bits ω2)) j =
      stepMat σ k (Function.update (pad (bits ω2)) j (bits ω2 j)) j := by
    rw [← pad_apply (bits ω2) j, Function.update_eq_self]
  have hagb := agree_any σ (pad (bits ω2)) j hord b (bits ω2 j)
  have htr' : IsTrial (stepMat σ k (Function.update (pad (bits ω2)) j b) j)
      (Function.update (cols ω2) j false) j := by
    rw [hself] at htr
    refine (isTrial_congr ?_ ?_ ?_).2 htr
    · intro a c ha _
      exact hagb a c (Or.inl (fun h => by rw [h] at ha; exact lt_irrefl _ ha))
    · intro r hr
      exact hagb j r (Or.inr (ne_of_lt hr))
    · intro i hi
      exact Function.update_of_ne (ne_of_lt hi) _ _
  have hterm : fS σ k j (Function.update ω2 j (b, false)) = 1 := by
    unfold fS
    rw [bits_update, cols_update, pad_update, if_pos]
    refine ⟨(ordAt_update σ _ j b).2 hord, htr', (mem_acc_succ_iff (hs b) j).2 hb, ?_⟩
    simp
  have hnn : ∀ a, 0 ≤ fS σ k j (Function.update ω2 j a) := fun a => (fS_bd j _).1
  have hsum := Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ (b, false))
  rw [hterm] at hsum
  unfold Azuma.avg
  rw [Fintype.card_prod, Fintype.card_bool]
  norm_num
  linarith

end Funs

/-! ### Colorings -/

/-- For at least half of the colorings, at least half of `F` is red. -/
theorem half_colorings {k : ℕ} (F : Finset (Fin k)) :
    2 ^ k ≤ 2 * (univ.filter (fun c : Fin k → Bool =>
      F.card ≤ 2 * (F.filter (fun f => c f = true)).card)).card := by
  classical
  set G := univ.filter (fun c : Fin k → Bool => F.card ≤ 2 * (F.filter (fun f => c f = true)).card)
  set Gc := univ.filter (fun c : Fin k → Bool =>
    ¬ F.card ≤ 2 * (F.filter (fun f => c f = true)).card)
  have htot : G.card + Gc.card = 2 ^ k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hflip : ∀ c : Fin k → Bool, (F.filter (fun f => (fun i => !c i) f = true)).card =
      F.card - (F.filter (fun f => c f = true)).card := by
    intro c
    have := Finset.card_filter_add_card_filter_not (s := F) (fun f => c f = true)
    have e : F.filter (fun f => (fun i => !c i) f = true) = F.filter (fun f => ¬ c f = true) := by
      apply Finset.filter_congr; intro f _; simp
    rw [e]; omega
  have hinj : Gc.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn (fun c i => !c i)
    · intro c hc
      simp only [Gc, G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
      rw [hflip]
      have := Finset.card_filter_le F (fun f => c f = true)
      omega
    · intro c _ c' _ h
      funext i
      have := congrFun h i
      simpa using this
  omega

/-! ### Lemma 2 -/

/-- The bad event of Lemma 2, as in `IntersectionBound.Lemma2Bad`. -/
def Bad (σ : Strategy) (k e : ℕ) (δ C : ℝ) (ω : Fin k → Bool) : Prop :=
  ∃ A ex, runOnline σ (pad ω) k = some (A, ex) ∧ ex ≤ e ∧
    (bc (toMat A k) : ℝ) > C * ((Real.logb 2 (Npm (toMat A k + 1)) -
      nullity (toMat A k + 1 + 1)) + e + δ * k)

/-! ### Sums along a run that reaches size `k` -/

section Reach

variable {σ : Strategy} {k : ℕ} {ω : Fin k → Bool} {A : ℕ → ℕ → ZMod 2} {ex : ℕ}

open Classical in
theorem sum_fInc_le (hrun : runOnline σ (pad ω) k = some (A, ex)) :
    ∑ j, fInc σ k j ω ≤ ((toMat A k).rank : ℝ) / 2 := by
  have hterm : ∀ j : Fin k, fInc σ k j ω ≤ (inc (toMat A k) j : ℝ) / 2 := by
    intro j
    unfold fInc
    split_ifs
    · rw [inc_congr (reach_agree σ hrun j)]
    · positivity
  calc ∑ j, fInc σ k j ω ≤ ∑ j : Fin k, (inc (toMat A k) j : ℝ) / 2 :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = ((toMat A k).rank : ℝ) / 2 := by
        rw [← Finset.sum_div]
        congr 1
        exact_mod_cast sum_inc (toMat A k)

open Classical in
theorem sum_avg_fInc_ge (hrun : runOnline σ (pad ω) k = some (A, ex)) :
    ((univ.filter (fun j : Fin k => OrdAt σ (pad ω) j)).card : ℝ) / 4 +
      3 / 4 * ((univ.filter (fun j : Fin k => OrdAt σ (pad ω) j ∧
        inc (toMat A k) j = 2)).card : ℝ) ≤ ∑ j, Azuma.avg j (fInc σ k j) ω := by
  have hterm : ∀ j : Fin k,
      (if OrdAt σ (pad ω) j then (1 / 4 : ℝ) else 0) +
        (if OrdAt σ (pad ω) j ∧ inc (toMat A k) j = 2 then (3 / 4 : ℝ) else 0) ≤
      Azuma.avg j (fInc σ k j) ω := by
    intro j
    by_cases ho : OrdAt σ (pad ω) j
    · have h := avg_fInc_ge j ω ho
      rw [inc_congr (reach_agree σ hrun j)] at h
      rw [if_pos ho]
      by_cases h2 : inc (toMat A k) j = 2
      · rw [if_pos ⟨ho, h2⟩]; rw [if_pos h2] at h; linarith
      · rw [if_neg (fun h' => h2 h'.2)]; rw [if_neg h2] at h; linarith
    · rw [if_neg ho, if_neg (fun h' => ho h'.1), avg_fInc_nonord j ω ho]; norm_num
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun j _ => hterm j))
  rw [Finset.sum_add_distrib]
  have e1 : ∑ j : Fin k, (if OrdAt σ (pad ω) j then (1 / 4 : ℝ) else 0) =
      ((univ.filter (fun j : Fin k => OrdAt σ (pad ω) j)).card : ℝ) * (1 / 4) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ j : Fin k, (if OrdAt σ (pad ω) j ∧ inc (toMat A k) j = 2 then (3 / 4 : ℝ) else 0) =
      ((univ.filter (fun j : Fin k => OrdAt σ (pad ω) j ∧ inc (toMat A k) j = 2)).card : ℝ) *
        (3 / 4) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2]
  ring

open Classical in
theorem sum_fZ_le (hrun : runOnline σ (pad ω) k = some (A, ex)) :
    ∑ j, fZ σ k j ω ≤ Real.logb 2 (Npm (toMat A k + 1)) := by
  have hterm : ∀ j : Fin k, fZ σ k j ω =
      if j ∈ univ.filter (fun j : Fin k => OrdAt σ (pad ω) j) then
        (zc (toMat A k) j : ℝ) / Nlead (toMat A k) j else 0 := by
    intro j
    unfold fZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    · rw [zc_congr (reach_agree σ hrun j), Nlead_congr ((reach_agree σ hrun j).mono (Nat.le_succ _))]
    · rfl
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_filter]
  exact sum_z_le_logb (toMat A k) _

open Classical in
theorem sum_avg_fZ :
    ∑ j, Azuma.avg j (fZ σ k j) ω =
      ((univ.filter (fun j : Fin k => OrdAt σ (pad ω) j)).card : ℝ) / 2 := by
  have hterm : ∀ j : Fin k, Azuma.avg j (fZ σ k j) ω =
      if OrdAt σ (pad ω) j then (1 / 2 : ℝ) else 0 := by
    intro j
    split_ifs with ho
    · exact avg_fZ j ω ho
    · exact avg_fZ_nonord j ω ho
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem bits_pairUp (ω c : Fin k → Bool) : bits (pairUp ω c) = ω := rfl

theorem cols_pairUp (ω c : Fin k → Bool) : cols (pairUp ω c) = c := rfl

open Classical in
theorem sum_fS_le (hrun : runOnline σ (pad ω) k = some (A, ex)) (c : Fin k → Bool) :
    ∑ j, fS σ k j (pairUp ω c) ≤ ((univ.filter (fun j : Fin k => IsSucc (toMat A k) c j)).card : ℝ) := by
  have hterm : ∀ j : Fin k, fS σ k j (pairUp ω c) ≤
      if IsSucc (toMat A k) c j then (1 : ℝ) else 0 := by
    intro j
    unfold fS
    rw [bits_pairUp, cols_pairUp]
    split_ifs with h1 h2
    · exact le_refl _
    · exact absurd ((isSucc_congr (reach_agree σ hrun j) (fun _ _ => rfl)).1 h1.2) h2
    · norm_num
    · exact le_refl _
  refine le_trans (Finset.sum_le_sum (fun j _ => hterm j)) (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

open Classical in
theorem sum_avg_fS_ge (hrun : runOnline σ (pad ω) k = some (A, ex)) (c : Fin k → Bool) :
    ((univ.filter (fun j : Fin k => OrdAt σ (pad ω) j ∧ IsTrial (toMat A k) c j)).card : ℝ) / 4 ≤
      ∑ j, Azuma.avg j (fS σ k j) (pairUp ω c) := by
  have hterm : ∀ j : Fin k,
      (if OrdAt σ (pad ω) j ∧ IsTrial (toMat A k) c j then (1 / 4 : ℝ) else 0) ≤
        Azuma.avg j (fS σ k j) (pairUp ω c) := by
    intro j
    split_ifs with h
    · have hagree := reach_agree σ hrun j
      have htr : IsTrial (stepMat σ k (pad (bits (pairUp ω c))) j) (cols (pairUp ω c)) j := by
        rw [bits_pairUp, cols_pairUp]
        refine (isTrial_congr (hagree.mono (Nat.le_succ _)) ?_ (fun _ _ => rfl)).2 h.2
        intro r hr
        exact hagree j r (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hr)
      exact avg_fS_ge j (pairUp ω c) (by rw [bits_pairUp]; exact h.1) htr
    · unfold Azuma.avg
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg (fun a _ => (fS_bd j _).1)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun j _ => hterm j))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

end Reach

/-! ### The main estimate -/

theorem exp_arg_eq (δ : ℝ) (k : ℕ) (a : ℝ) (ha : 0 < a) :
    -(δ * k / a) ^ 2 / (2 * k) = -(δ ^ 2 * k / (2 * a ^ 2)) := by
  rcases eq_or_ne (k : ℝ) 0 with h | h
  · simp [h]
  · field_simp

open Classical in
/-- **Lemma 2** (`lem:diagonal`) with `c = 1/8`, `C = 2071`, in the notation of this file. -/
theorem lemma2_gen : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (σ : Strategy) (k e : ℕ) (δ : ℝ), 0 < δ →
    δ < 1 → (Nat.card {ω : Fin k → Bool // Bad σ k e δ C ω} : ℝ) ≤
      C * Real.exp (-c * δ ^ 2 * k) * 2 ^ k := by
  refine ⟨1 / 8, 2071, by norm_num, by norm_num, fun σ k e δ hδ hδ1 => ?_⟩
  set BX := univ.filter (fun ω : Fin k → Bool =>
    ∑ j, fInc σ k j ω + δ * k / 2 ≤ ∑ j, Azuma.avg j (fInc σ k j) ω) with hBX
  set BY := univ.filter (fun ω : Fin k → Bool =>
    ∑ j, fZ σ k j ω + δ * k / 1 ≤ ∑ j, Azuma.avg j (fZ σ k j) ω) with hBY
  set BT := univ.filter (fun ω2 : Fin k → Bool × Bool =>
    ∑ j, fS σ k j ω2 + δ * k / 1 ≤ ∑ j, Azuma.avg j (fS σ k j) ω2) with hBT
  have hδk : 0 ≤ δ * k := by positivity
  set E8 := Real.exp (-(δ ^ 2 * k / 8)) with hE8
  have hE2 : Real.exp (-(δ ^ 2 * k / 2)) ≤ E8 := by
    apply Real.exp_le_exp.2
    have : 0 ≤ δ ^ 2 * k := by positivity
    linarith
  have cBX : (BX.card : ℝ) ≤ 2 ^ k * E8 := by
    have := Azuma.azuma_lower (α := Bool) (fun j => fInc σ k j) (fun j => fInc_local j)
      (fun j ω => fInc_bd j ω) (δ * k / 2) (by positivity)
    rw [Fintype.card_bool, exp_arg_eq δ k 2 (by norm_num)] at this
    convert this using 3 <;> norm_num
  have cBY : (BY.card : ℝ) ≤ 2 ^ k * E8 := by
    have := Azuma.azuma_lower (α := Bool) (fun j => fZ σ k j) (fun j => fZ_local j)
      (fun j ω => fZ_bd j ω) (δ * k / 1) (by positivity)
    rw [Fintype.card_bool, exp_arg_eq δ k 1 (by norm_num)] at this
    refine le_trans this (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hE2) (by positivity))
    norm_num
  have cBT : (BT.card : ℝ) ≤ 4 ^ k * E8 := by
    have := Azuma.azuma_lower (α := Bool × Bool) (fun j => fS σ k j) (fun j => fS_local j)
      (fun j ω => fS_bd j ω) (δ * k / 1) (by positivity)
    rw [Fintype.card_prod, Fintype.card_bool, exp_arg_eq δ k 1 (by norm_num)] at this
    refine le_trans this ?_
    have h4 : ((2 * 2 : ℕ) : ℝ) ^ k = 4 ^ k := by norm_num
    rw [h4]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hE2) (by positivity)
    norm_num
  -- colorings that fail the success estimate
  set G := univ.filter (fun ω : Fin k → Bool =>
    2 ^ k ≤ 2 * (univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card) with hG
  have cG : (G.card : ℝ) * 2 ^ k ≤ 2 * BT.card := by
    have h1 : (G.card : ℝ) * 2 ^ k ≤
        ∑ ω ∈ G, 2 * ((univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun ω hω => ?_)
      have := (Finset.mem_filter.1 hω).2
      exact_mod_cast this
    have h2 : ∑ ω ∈ G, 2 * ((univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card : ℝ) ≤
        ∑ ω : Fin k → Bool,
          2 * ((univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have h3 : ∑ ω : Fin k → Bool, ((univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card : ℝ)
        = BT.card := by
      have e : ∀ ω : Fin k → Bool, ((univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card : ℝ)
          = ∑ c : Fin k → Bool, if pairUp ω c ∈ BT then (1 : ℝ) else 0 := by
        intro ω; rw [Finset.sum_boole]
      simp_rw [e]
      rw [← Fintype.sum_prod_type' (fun ω c => if pairUp ω c ∈ BT then (1 : ℝ) else 0)]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Fintype.sum_equiv
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool) (fun _ => Bool)).symm _ _ ?_
      intro p
      simp only [hBT, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    calc (G.card : ℝ) * 2 ^ k ≤ _ := h1
      _ ≤ _ := h2
      _ = 2 * ∑ ω : Fin k → Bool,
          ((univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT)).card : ℝ) := by
        rw [Finset.mul_sum]
      _ = 2 * BT.card := by rw [h3]
  -- the deterministic core
  have hsub : univ.filter (fun ω => Bad σ k e δ 2071 ω) ⊆ BX ∪ BY ∪ G := by
    intro ω hω
    obtain ⟨A, ex, hrun, hex, hbad⟩ := (Finset.mem_filter.1 hω).2
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨hnX, hnY⟩, hnG⟩ := hnot
    simp only [hBX, hBY, hG, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnX hnY hnG
    set D := toMat A k with hDdef
    have hD : D.IsSymm := reach_symm σ hrun
    have h11 : D + 1 + 1 = D := by
      have : (1 : Matrix (Fin k) (Fin k) (ZMod 2)) + 1 = 0 := by
        ext a b; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
        split_ifs <;> decide
      rw [add_assoc, this, add_zero]
    have hM : (D + 1).IsSymm := by
      show (D + 1)ᵀ = D + 1
      rw [Matrix.transpose_add, Matrix.transpose_one, hD.eq]
    obtain ⟨-, J, ⟨blk, hJ⟩, hJr⟩ := lemma1_gen (D + 1) hM
    rw [h11] at hJr hbad
    have hJblk : IsBlk J blk := hJ
    set h := (D - J).rank with hhdef
    set s := Real.logb 2 (Npm (D + 1)) - nullity D with hsdef
    have hh : (h : ℝ) ≤ 90 * s := hJr
    have hs0 : 0 ≤ s := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      linarith
    -- ordinary steps
    set O := univ.filter (fun j : Fin k => OrdAt σ (pad ω) j) with hO
    set Ex := univ.filter (fun j : Fin k => ¬ OrdAt σ (pad ω) j) with hExdef
    have hEx : Ex.card = ex := reach_card_not_ord σ hrun
    have hOEx : O.card + Ex.card = k := by
      rw [hO, hExdef, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    set r2 := (univ.filter (fun j : Fin k => inc D j = 2)).card with hr2
    set r2O := (univ.filter (fun j : Fin k => OrdAt σ (pad ω) j ∧ inc D j = 2)).card with hr2O
    have hr2le : r2 ≤ r2O + Ex.card := by
      have e1 := Finset.card_filter_add_card_filter_not
        (s := univ.filter (fun j : Fin k => inc D j = 2)) (fun j => OrdAt σ (pad ω) j)
      rw [Finset.filter_filter, Finset.filter_filter] at e1
      have e2 : (univ.filter (fun j : Fin k => inc D j = 2 ∧ OrdAt σ (pad ω) j)).card = r2O := by
        rw [hr2O]; congr 1; ext j; simp [and_comm]
      have e3 : (univ.filter (fun j : Fin k => inc D j = 2 ∧ ¬ OrdAt σ (pad ω) j)).card ≤
          Ex.card := by
        apply Finset.card_le_card; intro j; simp [hExdef]
      omega
    -- rank and `log N`
    have hXs := sum_fInc_le hrun
    have hXa := sum_avg_fInc_ge hrun
    have hYs := sum_fZ_le hrun
    have hYa : ∑ j, Azuma.avg j (fZ σ k j) ω = (O.card : ℝ) / 2 := sum_avg_fZ
    have hrn := rank_add_nullity D
    rw [Fintype.card_fin] at hrn
    have hrnR : (D.rank : ℝ) + nullity D = k := by exact_mod_cast hrn
    -- blocks
    set F := (firsts blk).filter (fun f : Fin k => 1 ≤ inc D f) with hF
    have hbcD := bc_le_firsts hD hJblk (le_refl h)
    -- a good coloring
    obtain ⟨c, hcF, hcT⟩ : ∃ c : Fin k → Bool,
        F.card ≤ 2 * (F.filter (fun f => c f = true)).card ∧ pairUp ω c ∉ BT := by
      by_contra hall
      push Not at hall
      have hsub2 : univ.filter (fun c : Fin k → Bool =>
          F.card ≤ 2 * (F.filter (fun f => c f = true)).card) ⊆
          univ.filter (fun c : Fin k → Bool => pairUp ω c ∈ BT) := by
        intro c hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hall c (Finset.mem_filter.1 hc).2⟩
      have := Finset.card_le_card hsub2
      have hhalf := half_colorings F
      omega
    have hnT : ∑ j, Azuma.avg j (fS σ k j) (pairUp ω c) < ∑ j, fS σ k j (pairUp ω c) + δ * k / 1 := by
      simpa [hBT] using hcT
    have hSs := sum_fS_le hrun c
    have hSa := sum_avg_fS_ge hrun c
    have hsucc := card_succ_le hD hJblk (le_refl h) c
    have hred := card_red_firsts_le hD hJblk (le_refl h) Ex c
    have hT : (univ.filter (fun j : Fin k => j ∉ Ex ∧ IsTrial D c j)).card =
        (univ.filter (fun j : Fin k => OrdAt σ (pad ω) j ∧ IsTrial D c j)).card := by
      congr 1; ext j; simp [hExdef]
    have hmred : (F.filter (fun f => c f = true)).card =
        ((firsts blk).filter (fun f : Fin k => 1 ≤ inc D f ∧ c f = true)).card := by
      rw [hF, Finset.filter_filter]
    -- cast everything to `ℝ`
    have hbcR : (bc D : ℝ) ≤ F.card + 3 * h + r2 := by exact_mod_cast hbcD
    have hr2R : (r2 : ℝ) ≤ r2O + Ex.card := by exact_mod_cast hr2le
    have hOExR : (O.card : ℝ) + Ex.card = k := by exact_mod_cast hOEx
    have hExe : (Ex.card : ℝ) ≤ e := by rw [hEx]; exact_mod_cast hex
    have hcFR : (F.card : ℝ) ≤ 2 * (F.filter (fun f => c f = true)).card := by exact_mod_cast hcF
    have hredR : ((F.filter (fun f => c f = true)).card : ℝ) ≤
        (univ.filter (fun j : Fin k => OrdAt σ (pad ω) j ∧ IsTrial D c j)).card + 2 * h +
          Ex.card := by
      rw [hmred, ← hT]; exact_mod_cast hred
    have hsuccR : ((univ.filter (fun j : Fin k => IsSucc D c j)).card : ℝ) ≤ 2 * h := by
      exact_mod_cast hsucc
    have hOr2 : (O.card : ℝ) = (univ.filter (fun j : Fin k => OrdAt σ (pad ω) j)).card := rfl
    have hsdef' : s = Real.logb 2 (Npm (D + 1)) - nullity D := rfl
    simp only [div_one] at hnY hnT
    have hbad' : (bc D : ℝ) > 2071 * (s + e + δ * k) := hbad
    nlinarith [hXs, hXa, hYs, hYa, hnX, hnY, hnT, hSs, hSa]
  -- counting
  have hcard : (Nat.card {ω : Fin k → Bool // Bad σ k e δ 2071 ω} : ℝ) ≤
      BX.card + BY.card + G.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (BX ∪ BY) G
    have h3 := Finset.card_union_le BX BY
    exact_mod_cast (le_trans this (le_trans h2 (by omega)))
  have hGb : (G.card : ℝ) ≤ 2 * 2 ^ k * E8 := by
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [h4] at cBT
    have := le_trans cG (mul_le_mul_of_nonneg_left cBT (by norm_num))
    nlinarith
  have hE8 : Real.exp (-(1 / 8) * δ ^ 2 * k) = E8 := by rw [hE8]; congr 1; ring
  rw [hE8]
  have hE8pos : 0 < E8 := Real.exp_pos _
  nlinarith [cBX, cBY, hGb, hcard]

end CritFPTAS.Online
