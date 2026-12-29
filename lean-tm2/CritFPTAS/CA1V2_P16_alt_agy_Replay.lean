import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P3_Initial
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P7_Init
import CritFPTAS.CA1V2_P7_Frontier
import CritFPTAS.CA1V2_P12_alt_codex_Stage
import CritFPTAS.CA1V2_P12_alt_codex_Input
import CritFPTAS.CA1V2_P16_Outer
import CritFPTAS.CA1V2_P16_Replay
import CritFPTAS.CA1V2_P16_alt_agy_Sources

/-!
# P16 (altAgy). General placement replay bounds (including `.wall` / frozen parts)

Extends `P12.altCodex.replay_cap` from isolated implicit parts (`finals ∅`,
`[I] ∈ split a`) to arbitrary placements `c ∈ D8.placements L₀ p x w` (arbitrary
`permanents x.P w`, all part kinds `.D`, `.O`, `.P`, and `.wall`, and arbitrary
frozen spans `I.hist.fixed`).

Every step preserves `P12.altCodex.Good l` on active words and bounds both free
and wall-frozen factors by powers of `replayUnit d = 3 * stagePrice d ^ 2`,
explicitly isolating the `w4C d` constant carried inside `P12.altCodex.stagePrice d`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 ConcreteCA1.L
open SC.Phi.N.lemmaB_inj_aux P3 P12 P12.altCodex P16

open private P12.altCodex.envelope P12.altCodex.env_mul P12.altCodex.env_nn
  P12.altCodex.abs_list P12.altCodex.forward_cap P12.altCodex.env_le P12.altCodex.expose_le
  P12.altCodex.env_primary P12.altCodex.price_le
  from CritFPTAS.CA1V2_P12_alt_codex_Stage
open private P12.altCodex.armBound P12.altCodex.sideRowBound P12.altCodex.armBound_nonneg
  P12.altCodex.sideRowBound_nonneg P12.altCodex.armWeight_le P12.altCodex.sideProduct_le
  P12.altCodex.side_cap P12.altCodex.arm_cap
  from CritFPTAS.CA1V2_P12_alt_codex_Input
open private P5.Shape P5.Shape.cost P5.Shape.degree P5.Shape.intrinsic
  P5.shape_of_frame P5.in_product
  from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-! ## 1. Replay unit price and elementary bounds -/

section ReplayUnit
variable {d : ℕ}

/-- Total intrinsic degree sum of an `A3` triple. -/
def degTotal (a : A3) : ℕ := a.1 + a.2.1 + a.2.2

/-- Per-degree replay price for general placements (explicitly isolating
`P12.altCodex.stagePrice d = 2048 * stageBase d`, hence `w4C d`). -/
def replayUnit (d : ℕ) : ℝ := 3 * stagePrice d ^ 2

theorem replayUnit_one (d : ℕ) : 1 ≤ replayUnit d := by
  have h1 := stagePrice_one d
  unfold replayUnit
  nlinarith [one_le_pow₀ (n := 2) h1]

theorem replayUnit_pos (d : ℕ) : 0 < replayUnit d :=
  lt_of_lt_of_le zero_lt_one (replayUnit_one d)

theorem thetaW_le_one (hd : 2 ≤ d) : thetaW d ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 / 2 ≤ qd d := qd_ge_half hd
  have hq0 := qd_pos hd
  have hr := one_lt_rhoW hd
  unfold thetaW
  rw [div_le_one (by positivity)]
  have h1 : (1 / (d : ℝ)) / qd d ≤ 1 := by
    rw [div_le_one hq0, div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 0 ≤ (rhoW d - 1) * qd d ^ (d - 1) := mul_nonneg (by linarith) (by positivity)
  linarith

private lemma capWord_le_unit (hd : 2 ≤ d) {w : WWord d} (hw : 1 ≤ w.deg) :
    capWord w ≤ replayUnit d ^ w.deg := by
  have hs := stagePrice_one d
  have hst : stages w ≤ 2 * w.deg := by unfold stages; split <;> omega
  unfold capWord P12.altCodex.scale replayUnit
  rw [mul_pow, ← pow_mul]
  calc 3 ^ w.deg * stagePrice d ^ stages w * thetaW d ^ w.l
      ≤ 3 ^ w.deg * stagePrice d ^ (2 * w.deg) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hst) (by positivity))
          (pow_le_one₀ (thetaW_pos hd).le (thetaW_le_one hd)) (pow_nonneg (thetaW_pos hd).le _)
          (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hs) _))
    _ = 3 ^ w.deg * stagePrice d ^ (2 * w.deg) := mul_one _

private lemma capItem_le_unit (hd : 2 ≤ d) {i : Item d} (h : ∀ y, i = .wd y → 1 ≤ y.deg)
    (j : Bool) : capItem j i ≤ replayUnit d ^ prepaid (·.deg) j i := by
  have hs := stagePrice_one d
  have hst : prepaid stages j i ≤ 2 * prepaid (·.deg) j i := by
    cases j
    · simp [prepaid]
    cases i with
    | ob => simp [prepaid]
    | wd y =>
      have := h y rfl
      simp only [prepaid, stages]
      split <;> omega
  unfold capItem P12.altCodex.scale replayUnit
  rw [mul_pow, ← pow_mul]
  calc 3 ^ prepaid (·.deg) j i * stagePrice d ^ prepaid stages j i * thetaW d ^ prepaid (·.l) j i
      ≤ 3 ^ prepaid (·.deg) j i * stagePrice d ^ (2 * prepaid (·.deg) j i) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hst) (by positivity))
          (pow_le_one₀ (thetaW_pos hd).le (thetaW_le_one hd)) (pow_nonneg (thetaW_pos hd).le _)
          (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hs) _))
    _ = 3 ^ prepaid (·.deg) j i * stagePrice d ^ (2 * prepaid (·.deg) j i) := mul_one _

end ReplayUnit

/-! ## 2. Step invariant for `D4.localMove` (free words AND frozen wall products) -/

section StepInv
variable {d : ℕ}

private def wdeg (ws : List (Item d)) : ℕ := ((words ws).map (·.deg)).sum

private def frozenProd (l : Layer d) (σ : Spins d) : ℝ := (l.frozen.map fun z => z.2 σ).prod

private lemma eval_le_env (hd : 2 ≤ d) {σ : Spins d} (hs : UnitSpins σ) (f : D3.Factor d) :
    |f.eval σ| ≤ P12.altCodex.envelope σ f := by
  have hsides := P12.altCodex.abs_list σ.side (fun y => y_le hd (hs.1 y.piv) (hs.2 y.piv y.lab))
    f.sides
  rw [one_pow] at hsides
  have hf := P12.altCodex.abs_list σ.forward (P12.altCodex.forward_cap hd hs) f.forward
  simp only [D3.Factor.eval, abs_mul]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hsides) hf (abs_nonneg _) (abs_nonneg _)

private lemma neighbor_le_env (hd : 2 ≤ d) {l : Layer d} (h : Good l) (j : Bool) (i : Item d)
    (hi : ∀ y, i = .wd y → Item.wd y ∈ l.work) {σ : Spins d} (hs : UnitSpins σ) :
    P12.altCodex.envelope σ (l.neighbor j i) ≤ capItem j i * (2 * (d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  cases j <;> cases i
  all_goals try exact P12.altCodex.expose_le hd _ ((h _ (hi _ rfl)).2 σ hs)
  all_goals simp [Layer.neighbor, P12.altCodex.envelope, capItem, P12.altCodex.scale, prepaid]; linarith

private lemma credit_good {l : Layer d} (h : Good l) (j : Bool) (i : Item d)
    (hi : ∀ y, i = .wd y → Item.wd y ∈ l.work) (hj : j = true → ∃ y, i = .wd y) :
    prepaid stages j i + j.toNat ≤ 2 * prepaid (·.deg) j i := by
  cases j
  · simp [prepaid]
  obtain ⟨y, rfl⟩ := hj rfl
  have := (h y (hi y rfl)).1
  simp only [prepaid, Bool.toNat_true, stages]
  split <;> omega

private lemma env_product_le (hd : 2 ≤ d) {l : Layer d} (h : Good l) {m : Move d}
    (hv : Item.wd m.word ∈ l.work)
    (hL : ∀ y, m.left = .wd y → Item.wd y ∈ l.work)
    (hR : ∀ y, m.right = .wd y → Item.wd y ∈ l.work)
    (htwo : m.runs.length ≤ 2) {σ : Spins d} (hs : UnitSpins σ) :
    P12.altCodex.envelope σ (l.product m) ≤
      stagePrice d * capWord m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
        capItem (jRE m.events) m.right * capItem (jLE m.events) m.left := by
  have hp := P12.altCodex.env_primary hd hs m.word (h _ hv).2 m.events
  have hr : P12.altCodex.envelope σ (runProduct m.runs) ≤
      81 * thetaW d ^ (m.runs.map D3.Run.len).sum := by
    simpa [P12.altCodex.envelope, runProduct] using pair_run_cap hd m.runs htwo σ hs
  have h₁ := neighbor_le_env hd h (jRE m.events) _ hR hs
  have h₂ := neighbor_le_env hd h (jLE m.events) _ hL hs
  have ht := mul_le_mul hp hr (P12.altCodex.env_nn _) ((P12.altCodex.env_nn _).trans hp)
  have ht' := mul_le_mul ht h₁ (P12.altCodex.env_nn _)
    ((mul_nonneg (P12.altCodex.env_nn _) (P12.altCodex.env_nn _)).trans ht)
  have ht'' := mul_le_mul ht' h₂ (P12.altCodex.env_nn _)
    ((mul_nonneg (mul_nonneg (P12.altCodex.env_nn _) (P12.altCodex.env_nn _))
      (P12.altCodex.env_nn _)).trans ht')
  rw [Layer.product, P12.altCodex.env_mul, P12.altCodex.env_mul, P12.altCodex.env_mul]
  refine ht''.trans ?_
  have hnn : 0 ≤ capWord m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
      capItem (jRE m.events) m.right * capItem (jLE m.events) m.left :=
    mul_nonneg (mul_nonneg (mul_nonneg (scale_nn hd _ _ _) (pow_nonneg (thetaW_pos hd).le _))
      (scale_nn hd _ _ _)) (scale_nn hd _ _ _)
  convert mul_le_mul_of_nonneg_right (P12.altCodex.price_le hd) hnn using 1 <;> ring

private lemma neighbour_wd {f : Tape} {i : ℕ} {b : Item d} {y : WWord d}
    (h : D4.neighbour f i b = .wd y) : b = .wd y := by
  cases b <;> simp_all [D4.neighbour]

private lemma neighbour_unf (f : Tape) (i : ℕ) (b : Item d) :
    (D4.neighbour f i b).isUnf = b.isUnf := by
  cases b <;> rfl

private lemma focus_three_aux (l r : Item d) (w : WWord d) (h : w.st.unfinished = true)
    (hr : r.isUnf = false) :
    focus [l, .wd w, r] = some ([], l, w, r, []) := by
  have hw : (Item.wd w).isUnf = true := h
  unfold focus
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.findIdx?_cons, hr, hw, Bool.false_eq_true, if_false, if_true]
  rfl

private lemma decode_localMove {g : ℕ} {work : List (Item d)} {s : Step} {m : Move d}
    (h : D4.localMove g work s = some m) :
    ∃ pre left w right post, focus work = some (pre, left, w, right, post) ∧
      ∃ b ∈ moves g [D4.neighbour (D4.frontier s) 0 left, .wd w,
        D4.neighbour (D4.frontier s) 3 right], m = { b with pre := pre, post := post } := by
  unfold D4.localMove at h
  cases hf : focus work with
  | none => simp [hf] at h
  | some q =>
    obtain ⟨pre, left, w, right, post⟩ := q
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨pre, left, w, right, post, rfl, b, List.mem_of_find?_eq_some hb,
      (Option.some.inj he).symm⟩

private lemma runs_le_two {g : ℕ} {ws : List (Item d)} {b : Move d} (hb : b ∈ moves g ws) :
    b.runs.length ≤ 2 := by
  have hn := (P3.Coordinates.move_focus (l := ⟨ws, fun _ _ => 0, []⟩) hb).2.2
  unfold Move.runs
  unfold nw at hn
  cases hB : brOf b.word b.events with
  | none => simp
  | some B =>
    rw [hB] at hn
    cases B with
    | pair es wi sides rl rr E =>
      simp only [Option.bind_some, nwBr] at hn
      have hE : E.length ≤ 2 := by
        unfold nwPair at hn
        split at hn <;> simp_all
      exact (List.length_filterMap_le _ _).trans hE
    | _ => simp

private lemma wdeg_append (xs ys : List (Item d)) : wdeg (xs ++ ys) = wdeg xs + wdeg ys := by
  simp [wdeg, words, List.filterMap_append]

private lemma wdeg_cons (x : Item d) (ys : List (Item d)) : wdeg (x :: ys) = wdeg [x] + wdeg ys := by
  rw [show x :: ys = [x] ++ ys from rfl, wdeg_append]

private lemma wdeg_neighbour (f : Tape) (i : ℕ) (x : Item d) :
    wdeg [D4.neighbour f i x] = wdeg [x] := by
  cases x <;> rfl

private lemma wdeg_wrap (l r y : Item d) (jl jr : Bool) :
    wdeg (wrap l r jl jr y) + prepaid (·.deg) jl l + prepaid (·.deg) jr r =
      wdeg [l] + wdeg [y] + wdeg [r] := by
  unfold wrap
  cases jl <;> cases jr <;> cases l <;> cases r <;> cases y <;>
    simp [wdeg, words, prepaid] <;> ring

private lemma words_wrap {l r y : Item d} {jl jr : Bool} {v : WWord d}
    (h : Item.wd v ∈ wrap l r jl jr y) : Item.wd v = l ∨ Item.wd v = y ∨ Item.wd v = r := by
  unfold wrap at h
  cases jl <;> cases jr <;> (simp_all; try tauto)

private lemma wdeg_five (xs ys : List (Item d)) (a b c : Item d) :
    wdeg (xs ++ a :: b :: c :: ys) = wdeg xs + wdeg [a] + wdeg [b] + wdeg [c] + wdeg ys := by
  cases a <;> cases b <;> cases c <;> simp [wdeg, words, List.filterMap_append] <;> ring

private lemma step_inv (hd : 2 ≤ d) {g : ℕ} {l : Layer d} {s : Step} {m : Move d}
    (hg : Good l) (hm : D4.localMove g l.work s = some m) :
    Good (l.applyMove m) ∧
      wdeg (l.applyMove m).work + (if isOb m.result then
        m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
          prepaid (·.deg) (jRE m.events) m.right else 0) = wdeg l.work ∧
      ∀ σ, UnitSpins σ → |frozenProd (l.applyMove m) σ| ≤
        (if isOb m.result then replayUnit d ^ (m.word.deg +
          prepaid (·.deg) (jLE m.events) m.left +
          prepaid (·.deg) (jRE m.events) m.right) else 1) * |frozenProd l σ| := by
  obtain ⟨pre, left, w, right, post, hf, b, hb, rfl⟩ := decode_localMove hm
  obtain ⟨he, hu, hr⟩ := focus_spec hf
  have h3 := focus_three_aux (D4.neighbour (D4.frontier s) 0 left)
    (D4.neighbour (D4.frontier s) 3 right) w hu
    (by rw [neighbour_unf]; exact hr _ List.mem_cons_self)
  have hmf := (P3.Coordinates.move_focus
    (l := ⟨[D4.neighbour (D4.frontier s) 0 left, .wd w,
      D4.neighbour (D4.frontier s) 3 right], fun _ _ => 0, []⟩) hb).1
  rw [h3] at hmf
  simp only [Option.some.injEq, Prod.mk.injEq] at hmf
  have hbl : b.left = D4.neighbour (D4.frontier s) 0 left := hmf.2.1.symm
  have hbw : b.word = w := hmf.2.2.1.symm
  have hbr : b.right = D4.neighbour (D4.frontier s) 3 right := hmf.2.2.2.1.symm
  let m : Move d := { b with pre := pre, post := post }
  have hb_in : b ∈ moves g [m.left, .wd m.word, m.right] := by
    change b ∈ moves g [b.left, .wd b.word, b.right]
    rw [hbl, hbw, hbr]; exact hb
  have hmem : Item.wd m.word ∈ l.work := by change Item.wd b.word ∈ l.work; rw [hbw, he]; simp
  have hL : ∀ y, m.left = .wd y → Item.wd y ∈ l.work := by
    intro y hy; change b.left = .wd y at hy; rw [hbl] at hy; rw [he, neighbour_wd hy]; simp
  have hR : ∀ y, m.right = .wd y → Item.wd y ∈ l.work := by
    intro y hy; change b.right = .wd y at hy; rw [hbr] at hy; rw [he, neighbour_wd hy]; simp
  have hpp : ∀ z ∈ pre ++ post, z ∈ l.work := by
    intro z hz; rw [he]; rcases List.mem_append.mp hz with h | h <;> simp [h]
  have hdeg : wdeg l.work = wdeg pre + wdeg [m.left] + m.word.deg + wdeg [m.right] + wdeg post := by
    change wdeg l.work = wdeg pre + wdeg [b.left] + b.word.deg + wdeg [b.right] + wdeg post
    rw [he, wdeg_five, hbl, hbr, hbw, wdeg_neighbour, wdeg_neighbour]
    have : wdeg [Item.wd w] = w.deg := by simp [wdeg, words]
    rw [this]
  have htwo : m.runs.length ≤ 2 := by change b.runs.length ≤ 2; exact runs_le_two hb_in
  have hw_unf : m.word.st.unfinished = true := by change b.word.st.unfinished = true; rw [hbw]; exact hu
  have hwrap := wdeg_wrap m.left m.right m.result (jLE m.events) (jRE m.events)
  have hwork : wdeg m.work + prepaid (·.deg) (jLE m.events) m.left +
      prepaid (·.deg) (jRE m.events) m.right =
      wdeg pre + wdeg [m.left] + wdeg [m.result] + wdeg [m.right] + wdeg post := by
    change wdeg (pre ++ wrap m.left m.right (jLE m.events) (jRE m.events) m.result ++ post) + _ + _ = _
    rw [wdeg_append, wdeg_append]
    omega
  cases hres : b.result with
  | wd u =>
    have hres' : m.result = .wd u := hres
    have hsd := step_data hb_in hres
    have hfin := finishes_without_join hb_in hres
    have hdu : u.deg = m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
        prepaid (·.deg) (jRE m.events) m.right := hsd.deg
    have h1w : 1 ≤ m.word.deg := (hg _ hmem).1
    have h1u : 1 ≤ u.deg := by omega
    have hbound : Bounded ((l.product m).multiplier u.st) (capWord u) := by
      have he' : stages m.word = 2 * (m.word.deg - 1) := by simp [stages, hw_unf]
      cases hc : u.st.cdPiv.isSome with
      | true =>
        obtain ⟨hl, hr', hrun, hsc⟩ := hsd.bare hc
        have hl' := hsd.len
        have hdu' : u.deg = m.word.deg := by rw [hdu, hl, hr']; simp [prepaid]
        have hlu' : u.l = m.word.l := by
          change u.l = b.word.l + (b.runs.map D3.Run.len).sum +
            prepaid (·.l) (jLE b.events) b.left + prepaid (·.l) (jRE b.events) b.right at hl'
          rw [hl, hr', hrun] at hl'
          simpa [prepaid] using hl'
        have ht : capWord u = capWord m.word := by
          unfold capWord
          rw [he', hdu', hlu']
          simp [stages, hc, hdu']
        rw [ht]
        exact bare_bound hd (hg _ hmem).2 hl hr' hrun hsc
      | false =>
        have hcost : 1 + stages m.word + prepaid stages (jLE m.events) m.left +
            prepaid stages (jRE m.events) m.right ≤ stages u := by
          have h₁ := credit_good hg (jLE m.events) m.left hL hsd.left
          have h₂ := credit_good hg (jRE m.events) m.right hR hsd.right
          rw [he']
          conv_rhs => unfold stages
          rw [hc, Bool.or_false]
          cases h1 : jLE m.events <;> cases h2 : jRE m.events <;>
            simp only [h1, h2, Bool.toNat_true, Bool.toNat_false] at hdu h₁ h₂ <;>
            first | (rw [hfin h1 h2]; simp; omega) | (split <;> omega)
        intro σ hσ
        refine (P12.altCodex.env_le hd hσ _ u.st).trans ?_
        refine (env_product_le hd hg hmem hL hR htwo hσ).trans ?_
        have hsc_mono : P12.altCodex.scale d u.deg (1 + stages m.word + prepaid stages (jLE m.events) m.left +
            prepaid stages (jRE m.events) m.right) u.l ≤ capWord u := by
          unfold capWord P12.altCodex.scale
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (stagePrice_one d) hcost) (by positivity))
            (pow_nonneg (thetaW_pos hd).le _)
        refine le_trans ?_ hsc_mono
        unfold capWord capItem P12.altCodex.scale
        rw [hdu, hsd.len, show m.runs = b.runs from rfl]
        dsimp only [m]
        simp only [pow_add, pow_one]
        exact le_of_eq (by ring)
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [Layer.applyMove] at hv ⊢
      by_cases hvu : v = u
      · subst hvu; rw [Function.update_self]; exact ⟨h1u, hbound⟩
      · rw [Function.update_of_ne hvu]
        change Item.wd v ∈ pre ++ wrap m.left m.right (jLE m.events) (jRE m.events) (.wd u) ++ post at hv
        simp only [List.mem_append] at hv
        have hv_old : Item.wd v ∈ l.work := by
          rcases hv with (hv | hv) | hv
          · exact hpp _ (List.mem_append_left _ hv)
          · rcases words_wrap hv with h1 | h1 | h1
            · exact hL v h1.symm
            · exact (hvu (Item.wd.inj h1)).elim
            · exact hR v h1.symm
          · exact hpp _ (List.mem_append_right _ hv)
        exact hg v hv_old
    · have hwu : wdeg [Item.wd u] = u.deg := by simp [wdeg, words]
      simp only [Layer.applyMove, isOb, Bool.false_eq_true, if_false, add_zero]
      rw [hres', hwu] at hwork
      dsimp only [m] at hdeg hwork hdu
      rw [hres] at hwork
      omega
    · intro σ _
      simp [Layer.applyMove, isOb, frozenProd]
  | ob lo hi att =>
    have hres' : m.result = .ob lo hi att := hres
    let Δ := m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
      prepaid (·.deg) (jRE m.events) m.right
    have h1w : 1 ≤ m.word.deg := (hg _ hmem).1
    have hst_w : 1 + stages m.word ≤ 2 * m.word.deg := by
      have : stages m.word = 2 * (m.word.deg - 1) := by simp [stages, hw_unf]
      omega
    have hst_i (j : Bool) (it : Item d) (hi' : ∀ y, it = .wd y → Item.wd y ∈ l.work) :
        prepaid stages j it ≤ 2 * prepaid (·.deg) j it := by
      cases j
      · simp [prepaid]
      cases it with
      | ob => simp [prepaid]
      | wd y =>
        have := (hg y (hi' y rfl)).1
        simp only [prepaid, stages]
        split <;> omega
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [Layer.applyMove] at hv ⊢
      change Item.wd v ∈ pre ++ wrap m.left m.right (jLE m.events) (jRE m.events)
        (.ob lo hi att) ++ post at hv
      simp only [List.mem_append] at hv
      have hv_old : Item.wd v ∈ l.work := by
        rcases hv with (hv | hv) | hv
        · exact hpp _ (List.mem_append_left _ hv)
        · rcases words_wrap hv with h1 | h1 | h1
          · exact hL v h1.symm
          · cases h1
          · exact hR v h1.symm
        · exact hpp _ (List.mem_append_right _ hv)
      exact hg v hv_old
    · have hwo : wdeg [Item.ob lo hi att] = 0 := by simp [wdeg, words]
      simp only [Layer.applyMove, isOb, if_true]
      rw [hres', hwo] at hwork
      dsimp only [m] at hdeg hwork
      rw [hres] at hwork
      omega
    · intro σ hσ
      simp only [Layer.applyMove, isOb, if_true, frozenProd, List.map_cons,
        List.prod_cons, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (eval_le_env hd hσ _).trans ((env_product_le hd hg hmem hL hR htwo hσ).trans ?_)
      have hs1 := stagePrice_one d
      have hth0 := (thetaW_pos hd).le
      have hth1 := thetaW_le_one hd
      have hL_st := hst_i (jLE m.events) m.left hL
      have hR_st := hst_i (jRE m.events) m.right hR
      have hpow_st : 1 + stages m.word + prepaid stages (jRE m.events) m.right +
          prepaid stages (jLE m.events) m.left ≤ 2 * Δ := by
        dsimp only [Δ]; omega
      unfold capWord capItem P12.altCodex.scale replayUnit
      rw [mul_pow, ← pow_mul]
      have htheta : thetaW d ^ m.word.l * thetaW d ^ (m.runs.map D3.Run.len).sum *
          thetaW d ^ prepaid (·.l) (jRE m.events) m.right *
          thetaW d ^ prepaid (·.l) (jLE m.events) m.left ≤ 1 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact pow_le_one₀ hth0 hth1
      have h3 : (3 : ℝ) ^ m.word.deg * 3 ^ prepaid (·.deg) (jRE m.events) m.right *
          3 ^ prepaid (·.deg) (jLE m.events) m.left = 3 ^ Δ := by
        rw [← pow_add, ← pow_add]; congr 1; dsimp only [Δ]; omega
      have hsp : stagePrice d * stagePrice d ^ stages m.word *
          stagePrice d ^ prepaid stages (jRE m.events) m.right *
          stagePrice d ^ prepaid stages (jLE m.events) m.left ≤ stagePrice d ^ (2 * Δ) := by
        calc _ = stagePrice d ^ (1 + stages m.word + prepaid stages (jRE m.events) m.right +
              prepaid stages (jLE m.events) m.left) := by
                rw [pow_add, pow_add, pow_add, pow_one]
          _ ≤ stagePrice d ^ (2 * Δ) := pow_le_pow_right₀ hs1 hpow_st
      calc stagePrice d * (3 ^ m.word.deg * stagePrice d ^ stages m.word * thetaW d ^ m.word.l) *
            thetaW d ^ (m.runs.map D3.Run.len).sum *
            (3 ^ prepaid (·.deg) (jRE m.events) m.right *
              stagePrice d ^ prepaid stages (jRE m.events) m.right *
              thetaW d ^ prepaid (·.l) (jRE m.events) m.right) *
            (3 ^ prepaid (·.deg) (jLE m.events) m.left *
              stagePrice d ^ prepaid stages (jLE m.events) m.left *
              thetaW d ^ prepaid (·.l) (jLE m.events) m.left)
          = (3 ^ m.word.deg * 3 ^ prepaid (·.deg) (jRE m.events) m.right *
              3 ^ prepaid (·.deg) (jLE m.events) m.left) *
            (stagePrice d * stagePrice d ^ stages m.word *
              stagePrice d ^ prepaid stages (jRE m.events) m.right *
              stagePrice d ^ prepaid stages (jLE m.events) m.left) *
            (thetaW d ^ m.word.l * thetaW d ^ (m.runs.map D3.Run.len).sum *
              thetaW d ^ prepaid (·.l) (jRE m.events) m.right *
              thetaW d ^ prepaid (·.l) (jLE m.events) m.left) := by ring
        _ ≤ 3 ^ Δ * stagePrice d ^ (2 * Δ) * 1 := by
            rw [h3]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsp (by positivity)) htheta
              (by positivity) (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hs1) _))
        _ = 3 ^ Δ * stagePrice d ^ (2 * Δ) := mul_one _

private lemma fold_inv (hd : 2 ≤ d) {g : ℕ} (D : ℕ) (F0 : ℝ)
    (ss : List Step) (l₀ l : Layer d)
    (hgood : Good l₀) (hwd : wdeg l₀.work ≤ D)
    (hfz : ∀ σ, UnitSpins σ → |frozenProd l₀ σ| ≤ F0 * replayUnit d ^ (D - wdeg l₀.work))
    (hl : ss.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l₀ = some l) :
    Good l ∧ wdeg l.work ≤ D ∧
      ∀ σ, UnitSpins σ → |frozenProd l σ| ≤ F0 * replayUnit d ^ (D - wdeg l.work) := by
  induction ss generalizing l₀ with
  | nil =>
    cases Option.some.inj hl
    exact ⟨hgood, hwd, hfz⟩
  | cons s ss ih =>
    simp only [List.foldlM_cons] at hl
    cases hmv : D4.localMove g l₀.work s with
    | none => simp [hmv] at hl
    | some m =>
      simp only [hmv, Option.map_some, Option.bind_eq_bind, Option.bind_some] at hl
      obtain ⟨hgood', hwd', hfz'⟩ := step_inv hd hgood hmv
      refine ih (l₀.applyMove m) hgood' (by omega) (fun σ hσ => ?_) hl
      refine (hfz' σ hσ).trans ?_
      split_ifs at hwd' ⊢ with hob
      · refine (mul_le_mul_of_nonneg_left (hfz σ hσ)
          (pow_nonneg (replayUnit_pos d).le _)).trans ?_
        rw [← mul_assoc, mul_comm (replayUnit d ^ _) F0, mul_assoc, ← pow_add]
        exact le_of_eq (by congr 2; omega)
      · rw [one_mul]
        have heq : wdeg (l₀.applyMove m).work = wdeg l₀.work := by omega
        rw [heq]
        exact hfz σ hσ

end StepInv

/-! ## 3. Initial `D9.spinTable` bounds (free words AND fixed spans, including `z.1 = 0`) -/

section InitialLayer
variable {d t : ℕ}

private lemma fixed_transitions_le {R : ℕ} {s : Source d t} (hr : 1 ≤ R)
    (hs : s ∈ D2.sources d t) (z : D2.Span) :
    (if z.1 = 0 ∧ s.initial = true then 1 else 0) +
      ((univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2).filter fun k =>
        s.transition k = some 0).card ≤ (D2.degreeAt R s z).1 := by
  classical
  obtain ⟨pin, f, e, v, C, _, _, _, rfl⟩ := mem_sources_iff.mp hs
  let S := (univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2).filter fun k =>
    (D2.source pin f e v C).transition k = some 0
  let A := S.image (fun k : Fin t => k.val + R)
  let T := (D2.raw R (D2.source pin f e v C)).filter fun q => q - R ∈ Icc z.1 z.2
  have hAcard : A.card = S.card :=
    card_image_of_injective S fun _ _ he => Fin.ext (Nat.add_right_cancel he)
  have hAsub : A ⊆ T := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    obtain ⟨hkI, h0⟩ := mem_filter.mp hk
    have hkneed : k.val + 1 ∈ (D2.source pin f e v C).need :=
      mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, by
        change f k = some 0 at h0
        simp [h0, D2.armNeed]⟩))
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k.val + 1, hkneed,
      mem_Ico.mpr ⟨by omega, by omega⟩⟩,
      by simpa only [Nat.add_sub_cancel] using (mem_filter.mp hkI).2⟩
  have h0notA : 0 ∉ A := by
    intro h0
    obtain ⟨k, _, hk⟩ := mem_image.mp h0
    omega
  change _ + S.card ≤ T.card
  by_cases hz : z.1 = 0 ∧ (D2.source pin f e v C).initial = true
  · rw [if_pos hz]
    have hpin : pin = true := hz.2
    have h0need : 0 ∈ (D2.source pin f e v C).need :=
      mem_union_left _ (mem_union_left _ (by simp [D2.optional, hpin]))
    have h0T : 0 ∈ T := mem_filter.mpr ⟨mem_biUnion.mpr ⟨0, h0need, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩,
      by simp [hz.1]⟩
    have hins : insert 0 A ⊆ T := insert_subset h0T hAsub
    have hcard := card_le_card hins
    rw [card_insert_of_notMem h0notA, hAcard] at hcard
    omega
  · rw [if_neg hz, zero_add, ← hAcard]
    exact card_le_card hAsub

private lemma fixed_spinTable_norm (hd : 2 ≤ d) {R : ℕ} (hr : 1 ≤ R)
    {s : Source d t} (hs : s ∈ D2.sources d t) (z : D2.Span) :
    Bounded (D9.spinTable s z [] []) (3 ^ degTotal (D2.degreeAt R s z)) := by
  intro σ hσ
  let S := univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2
  have hinit : |if z.1 = 0 then D2.initialVal d (σ.a 0) s.initial else 1| ≤
      (3 : ℝ) ^ (if z.1 = 0 ∧ s.initial = true then 1 else 0) := by
    by_cases hz0 : z.1 = 0
    · rw [if_pos hz0]
      have h0 := initialVal_abs_le hd (hσ.1 0) s.initial
      cases hsi : s.initial <;> simp [hz0, hsi] at h0 ⊢ <;> linarith
    · simp [hz0]
  have harm : ∏ k ∈ S, |D3.armWeight s [] σ k| ≤
      (3 : ℝ) ^ (S.filter fun k => s.transition k = some 0).card := by
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun k _ => (P12.altCodex.armWeight_le hd s [] hσ k).trans
        (P12.altCodex.arm_cap hd s k))).trans ?_
    rw [← prod_filter, prod_const]
  have hside : ∏ k ∈ S, |D9.sideProduct s [] σ k| ≤
      (3 : ℝ) ^ (D2.degreeAt R s z).2.1 * 3 ^ (D2.degreeAt R s z).2.2 := by
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun k _ => (P12.altCodex.sideProduct_le hd s [] hσ k (fun _ hx => by cases hx)).trans
        (P12.altCodex.side_cap hd (D2.row s k)))).trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    exact le_rfl
  unfold D9.spinTable
  rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have h12 := mul_le_mul hinit harm (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have h123 := mul_le_mul h12 hside (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine h123.trans ?_
  rw [← pow_add, ← pow_add, ← pow_add, ← add_assoc]
  have htr := fixed_transitions_le hr hs z
  exact pow_le_pow_right₀ (by norm_num) (by dsimp only [S]; unfold degTotal; omega)

private lemma wdeg_items (R : ℕ) (s : Source d t) (P : Finset ℕ) (zs : List D2.Span) :
    wdeg (zs.map (D2.item R s P)) ≤ (zs.map fun z => degTotal (D2.degreeAt R s z)).sum := by
  induction zs with
  | nil => simp [wdeg, words]
  | cons z zs ih =>
    rw [List.map_cons, wdeg_cons, List.map_cons, List.sum_cons]
    have : wdeg [D2.item R s P z] ≤ degTotal (D2.degreeAt R s z) := by
      unfold D2.item
      split
      · simp [wdeg, words, D2.freeWord, degTotal]
      · simp [wdeg, words]
    omega

private lemma card_disjoint_filter_sum {α : Type} [DecidableEq α] (A : Finset α) (f : α → ℕ)
    (zs : List D2.Span) (hp : zs.Pairwise fun a b => a.2 < b.1) :
    (zs.map fun z => (A.filter fun a => f a ∈ Icc z.1 z.2).card).sum ≤ A.card := by
  classical
  have hsub : ∀ zs : List D2.Span, zs.Pairwise (fun a b => a.2 < b.1) →
      (zs.map fun z => (A.filter fun a => f a ∈ Icc z.1 z.2).card).sum =
      (A.filter fun a => ∃ z ∈ zs, f a ∈ Icc z.1 z.2).card := by
    intro zs hp
    induction zs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
      rw [List.map_cons, List.sum_cons, ih h2]
      have hdis : Disjoint (A.filter fun a => f a ∈ Icc z.1 z.2)
          (A.filter fun a => ∃ u ∈ zs, f a ∈ Icc u.1 u.2) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨_, ha'⟩ := mem_filter.mp ha
        obtain ⟨_, u, hu, hb'⟩ := mem_filter.mp hb
        have hlt := h1 u hu
        have := (mem_Icc.mp ha').2
        have := (mem_Icc.mp hb').1
        omega
      rw [← card_union_of_disjoint hdis]
      congr 1
      ext a
      simp only [mem_union, mem_filter, List.mem_cons]
      constructor
      · rintro (⟨hA, hz⟩ | ⟨hA, u, hu, hu'⟩)
        · exact ⟨hA, z, Or.inl rfl, hz⟩
        · exact ⟨hA, u, Or.inr hu, hu'⟩
      · rintro ⟨hA, u, rfl | hu, hu'⟩
        · exact Or.inl ⟨hA, hu'⟩
        · exact Or.inr ⟨hA, u, hu, hu'⟩
  rw [hsub zs hp]
  exact card_filter_le _ _

private lemma sum_disjoint_filter_sum {α : Type} [DecidableEq α] (A : Finset α) (f g : α → ℕ)
    (zs : List D2.Span) (hp : zs.Pairwise fun a b => a.2 < b.1) :
    (zs.map fun z => ∑ a ∈ A.filter (fun a => f a ∈ Icc z.1 z.2), g a).sum ≤ ∑ a ∈ A, g a := by
  classical
  have hsub : ∀ zs : List D2.Span, zs.Pairwise (fun a b => a.2 < b.1) →
      (zs.map fun z => ∑ a ∈ A.filter (fun a => f a ∈ Icc z.1 z.2), g a).sum =
      ∑ a ∈ A.filter (fun a => ∃ z ∈ zs, f a ∈ Icc z.1 z.2), g a := by
    intro zs hp
    induction zs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
      rw [List.map_cons, List.sum_cons, ih h2]
      have hdis : Disjoint (A.filter fun a => f a ∈ Icc z.1 z.2)
          (A.filter fun a => ∃ u ∈ zs, f a ∈ Icc u.1 u.2) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨_, ha'⟩ := mem_filter.mp ha
        obtain ⟨_, u, hu, hb'⟩ := mem_filter.mp hb
        have hlt := h1 u hu
        have := (mem_Icc.mp ha').2
        have := (mem_Icc.mp hb').1
        omega
      rw [← sum_union hdis]
      congr 1
      ext a
      simp only [mem_union, mem_filter, List.mem_cons]
      constructor
      · rintro (⟨hA, hz⟩ | ⟨hA, u, hu, hu'⟩)
        · exact ⟨hA, z, Or.inl rfl, hz⟩
        · exact ⟨hA, u, Or.inr hu, hu'⟩
      · rintro ⟨hA, u, rfl | hu, hu'⟩
        · exact Or.inl ⟨hA, hu'⟩
        · exact Or.inr ⟨hA, u, hu, hu'⟩
  rw [hsub zs hp]
  exact sum_le_sum_of_subset (filter_subset _ _)

private lemma degree_sum {R : ℕ} {s : Source d t} (hs : s ∈ D2.sources d t)
    (zs : List D2.Span) (hp : zs.Pairwise fun a b => a.2 < b.1) :
    (zs.map fun z => degTotal (D2.degreeAt R s z)).sum ≤ degTotal (s.degree R) := by
  obtain ⟨pin, f, e, v, C, _, _, _, rfl⟩ := mem_sources_iff.mp hs
  have h1 := card_disjoint_filter_sum (D2.raw R (D2.source pin f e v C)) (fun q => q - R) zs hp
  have h2 := sum_disjoint_filter_sum (univ : Finset (Fin t)) Fin.val
    (fun k => (D2.axisLabels (D2.row (D2.source pin f e v C) k) false).card) zs hp
  have h3 := sum_disjoint_filter_sum (univ : Finset (Fin t)) Fin.val
    (fun k => (D2.axisLabels (D2.row (D2.source pin f e v C) k) true).card) zs hp
  have hsplit : (zs.map fun z => degTotal (D2.degreeAt R (D2.source pin f e v C) z)).sum =
      (zs.map fun z => (D2.degreeAt R (D2.source pin f e v C) z).1).sum +
      (zs.map fun z => (D2.degreeAt R (D2.source pin f e v C) z).2.1).sum +
      (zs.map fun z => (D2.degreeAt R (D2.source pin f e v C) z).2.2).sum := by
    clear hp h1 h2 h3
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih]
      unfold degTotal
      omega
  rw [hsplit]
  have hx : ∑ k : Fin t, (D2.axisLabels (D2.row (D2.source pin f e v C) k) false).card =
      (D2.source pin f e v C).xdegree := by
    simp_rw [D2.row_source]; rfl
  have hw : ∑ k : Fin t, (D2.axisLabels (D2.row (D2.source pin f e v C) k) true).card =
      (D2.source pin f e v C).wdegree := by
    simp_rw [D2.row_source]; rfl
  unfold degTotal Source.degree
  change _ + _ + _ ≤ (D2.raw R (D2.source pin f e v C)).card +
    (D2.source pin f e v C).xdegree + (D2.source pin f e v C).wdegree
  rw [← hx, ← hw]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

private lemma restrict_mem {s : Source d t} (hs : s ∈ D2.sources d t) (z : D2.Span) :
    D4.restrictSource s z ∈ D2.sources d t := by
  classical
  obtain ⟨pin, f, e, v, C, hf, he, hC, rfl⟩ := mem_sources_iff.mp hs
  rw [mem_sources_iff]
  let pin' := pin && D4.inside z 0
  let f' : D2.Transitions t := fun k => if D4.inside z k.val then f k else none
  let e' : Fin t → D2.Ends := fun k => if D4.inside z k.val then e k else (false, false)
  let v' : D2.Sides d t := fun k => if D4.inside z k.val then v k else fun _ => (false, none)
  let C' : Finset (Fin t) := C.filter fun k => D4.inside z k.val
  refine ⟨pin', f', e', v', C', ?_, ?_, ?_, ?_⟩
  · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
    · dsimp only [f']
      split_ifs
      · exact Fintype.mem_piFinset.mp (mem_filter.mp hf).1 k
      · unfold D2.selOpts; split_ifs <;> simp
    · intro i j hij hi hj
      have hi' : D4.inside z i.val = true := by
        by_contra h; simp [f', h, D2.isLong] at hi
      have hj' : D4.inside z j.val = true := by
        by_contra h; simp [f', h, D2.isLong] at hj
      simpa [f', hi', hj'] using (mem_filter.mp hf).2 i j hij
        (by simpa [f', hi'] using hi) (by simpa [f', hj'] using hj)
  · intro k
    dsimp only [f', e']
    split_ifs
    · exact he k
    · simp [D2.endOpts]
  · intro k hk
    obtain ⟨hkC, hkin⟩ := mem_filter.mp hk
    obtain ⟨j, hj⟩ := (mem_filter.mp (hC hkC)).2
    exact mem_filter.mpr ⟨mem_univ _, j, by simpa [v', hkin] using hj⟩
  · unfold D4.restrictSource
    congr 1
    · funext k
      by_cases hk : D4.inside z k.val = true
      · simp only [hk, if_true, e', D2.source, D2.branch, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.some.injEq]
        have hbool : ∀ b : Bool, decide (b.toNat = 1) = b := fun b => by cases b <;> rfl
        exact Prod.ext (hbool _) (hbool _)
      · simp [hk, e']
    · funext k
      simp [v', D2.row_source]

/-- General bound on `D9.evaluate` for any restricted replay `r` whose `D9.layer` succeeds
and covers `words r.work` (handles arbitrary blockers, walls, and frozen spans). -/
theorem d9_layer_bound (hd : 2 ≤ d) (L : Plan d) (p : Par) (hg : 1 ≤ L.block.g) (hr : 1 ≤ p.R)
    (r : Replay d t) (hs : r.src ∈ D2.sources d t)
    (hP : ∀ i ∈ D4.blockers r, i ≤ t) (hfix : r.fixed.Pairwise fun a b => a.2 < b.1)
    {l : Layer d} (hl : D9.layer L p r = some l)
    (hsub : (words r.work).Sublist (words l.work)) {σ : Spins d} (hσ : UnitSpins σ) :
    |D9.evaluate r l σ| ≤ (3 * replayUnit d) ^ degTotal (r.src.degree p.R) := by
  let s := r.src
  let D := degTotal (s.degree p.R)
  let P := insert 0 (insert t (D4.blockers r))
  let b := D2.beginReplay L.block.g p.R (D4.blockers r) s
  let l₀ : Layer d :=
    { work := b.work
      free := fun u => D9.spinTable s (u.s, u.e) (keptSides u.st) (keptForward u.st)
      frozen := r.fixed.map fun z => (z, D9.spinTable s z [] []) }
  have hP' : ∀ i ∈ P, i ≤ t := by
    intro i hi
    simp only [P, mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hP i hi
  have h0 : 0 ∈ P := mem_insert_self _ _
  have hu : ∀ i ∈ D2.support p.R s ∪ P, i ≤ t :=
    fun i hi => (mem_union.mp hi).elim (P3.support_bound hs i) (hP' i)
  have hsep := P3.spans_separated (R := p.R) (s := s) (P := P) hu L.block.g
  have hw0 : l₀.work = (D2.spans L.block.g t (D2.support p.R s ∪ P)).map (D2.item p.R s P) := rfl
  have hgood : Good l₀ := by
    intro v hv
    rw [hw0] at hv
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hv
    unfold D2.item at he
    split at he
    · rename_i hdis
      cases Item.wd.inj he
      have hi := P3.mem_spans.mp hz
      have hn := P3.free_degree hs hr hg hP' h0 hi hdis
      have hz0 : z.1 ≠ 0 := fun h0z =>
        disjoint_left.mp hdis h0 (mem_Icc.mpr ⟨h0z.le, Nat.zero_le _⟩)
      refine ⟨hn, ?_⟩
      intro θ hθ
      refine (P12.altCodex.initial_norm hd hr hs z hz0 θ hθ).trans ?_
      change (3 : ℝ) ^ (D2.freeWord p.R s z).deg ≤
        3 ^ (D2.freeWord p.R s z).deg * stagePrice d ^ stages (D2.freeWord p.R s z) * thetaW d ^ 0
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (stagePrice_one d))
    · cases he
  have hwd : wdeg l₀.work ≤ D := by
    rw [hw0]
    refine (wdeg_items p.R s P _).trans (degree_sum hs _ ?_)
    exact hsep.imp fun h => by omega
  have hfz : ∀ θ, UnitSpins θ → |frozenProd l₀ θ| ≤ 3 ^ D * replayUnit d ^ (D - wdeg l₀.work) := by
    intro θ hθ
    have hfl : frozenProd l₀ θ = (r.fixed.map fun z => D9.spinTable s z [] [] θ).prod := by
      simp [frozenProd, l₀, Function.comp_def]
    rw [hfl]
    have hprod : ∀ zs : List D2.Span,
        |(zs.map fun z => D9.spinTable s z [] [] θ).prod| ≤
          3 ^ (zs.map fun z => degTotal (D2.degreeAt p.R s z)).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
        exact mul_le_mul (fixed_spinTable_norm hd hr hs z θ hθ) ih (abs_nonneg _) (by positivity)
    refine (hprod r.fixed).trans ?_
    refine (pow_le_pow_right₀ (by norm_num) (degree_sum hs _ hfix)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (replayUnit_one d))
  have hfold : r.steps.foldlM (fun l s => (D4.localMove L.block.g l.work s).map l.applyMove) l₀ =
      some l := hl
  obtain ⟨hgood', hwd', hfz'⟩ := fold_inv hd D (3 ^ D) r.steps l₀ l
    hgood hwd hfz hfold
  have hu1 := replayUnit_one d
  have hu0 := zero_le_one.trans hu1
  have hw : ∀ ws : List (WWord d), (∀ u ∈ ws, Item.wd u ∈ l.work) →
      |(ws.map fun u => l.free u σ).prod| ≤ replayUnit d ^ (ws.map (·.deg)).sum := by
    intro ws hws
    induction ws with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
      have hg' := hgood' u (hws u List.mem_cons_self)
      exact mul_le_mul ((hg'.2 σ hσ).trans (capWord_le_unit hd hg'.1))
        (ih fun v hv => hws v (List.mem_cons_of_mem _ hv)) (abs_nonneg _) (pow_nonneg hu0 _)
  have hmem : ∀ u ∈ words r.work, Item.wd u ∈ l.work := by
    intro u hu'
    obtain ⟨y, hy, hyu⟩ := List.mem_filterMap.mp (hsub.subset hu')
    cases y <;> simp at hyu
    exact hyu ▸ hy
  have hsum : ((words r.work).map (·.deg)).sum ≤ wdeg l.work :=
    (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  unfold D9.evaluate
  rw [abs_mul]
  change |((words r.work).map fun u => l.free u σ).prod| * |frozenProd l σ| ≤ _
  calc _ ≤ replayUnit d ^ wdeg l.work * (3 ^ D * replayUnit d ^ (D - wdeg l.work)) :=
        mul_le_mul ((hw _ hmem).trans (pow_le_pow_right₀ hu1 hsum)) (hfz' σ hσ) (abs_nonneg _)
          (pow_nonneg hu0 _)
    _ = 3 ^ D * replayUnit d ^ D := by
        rw [mul_left_comm, ← pow_add]
        congr 2
        omega
    _ = (3 * replayUnit d) ^ D := (mul_pow 3 (replayUnit d) D).symm

end InitialLayer

/-! ## 4. General placement extraction and `Outer.table` / `Outer.weight` / `Outer.price` bounds -/

section Placements
variable {d m : ℕ}

private lemma frame_hist {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) : F.hist = h := by
  obtain ⟨_, _, hh⟩ := List.mem_flatMap.mp hF
  obtain ⟨_, _, hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hh
  rfl

private lemma extract_placement {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) :
    ∃ a ∈ finals L p x (permanents x.P w), ∃ bs ∈ D4.group L.block.g a a.work [], ∃ B ∈ bs,
      I.hist = D4.restrictTo L.block.g p.R a B ∧ I.cost = I.recd.base.cost L.block.toV1 ∧
      I.intrinsic = (D4.restrictSource a.src B.span).degree p.R := by
  classical
  have hc' : c ∈ (finals L p x (permanents x.P w)).flatMap (split L p x) :=
    (List.mem_filter.mp hc).1
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc'
  refine ⟨a, ha, ?_⟩
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hI
  obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs, hfs, hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  obtain ⟨wired, hwire, he⟩ := List.mem_filterMap.mp hv
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
    obtain ⟨F, hF, hG⟩ := P5.in_product hwire hG
    obtain ⟨a', ha', hF⟩ := P5.in_product hfs hF
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs, _, rfl⟩ := List.mem_map.mp hG
    have hs := P5.shape_of_frame p x L v a B qs (D4.matrix wired) hF
    exact ⟨bs, hbs, B, hB, frame_hist hF, P5.Shape.cost hs,
      (P5.Shape.intrinsic hs).trans (P5.Shape.degree hs)⟩
  · contradiction

open P7.Shuffle P7.Shuffle.Sequence

private lemma push_filterMap {α : Type} (x : Option α) (zs : List (Option α)) :
    (push x zs).filterMap id = (x :: zs).filterMap id := by
  rcases zs with _ | ⟨_ | y, ys⟩ <;> cases x <;> rfl

private lemma pack_filterMap {α : Type} (xs : List (Option α)) :
    (pack xs).filterMap id = xs.filterMap id := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack_cons, push_filterMap]
    cases x <;> simpa using ih

private lemma words_face (ys : List (Item d)) : (ys.map face).filterMap id = words ys := by
  rw [List.filterMap_map]
  unfold words
  apply List.filterMap_congr rfl
  intro i _
  cases i <;> rfl

private lemma visible_words (b : Block d) (xs : List (Item d)) :
    (xs.map (visible b)).filterMap id = (words xs).filter fun u => D4.inside b.span u.s := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob => simp_all [words, visible, face, jw]
    | wd u =>
      simp only [List.map_cons, words, List.filterMap_cons] at ih ⊢
      rw [List.filter_cons, ← ih]
      by_cases hi : D4.inside b.span u.s = true <;> simp [visible, Item.lo, face, jw, hi]

private lemma words_tracks {b : Block d} {xs ys : List (Item d)} (h : Tracks b xs ys) :
    words ys = (words xs).filter fun u => D4.inside b.span u.s := by
  rw [← words_face, ← visible_words, ← pack_filterMap, ← pack_filterMap (xs.map _)]
  unfold Tracks at h
  rw [h]

private lemma sub_flatMap {α β : Type} (f : α → List β) {xs : List α} {a : α} (ha : a ∈ xs) :
    (f a).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

private lemma layer_fixed {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {n : ℕ}
    {a : Replay d x.t} (ha : a ∈ P3.layer L p x w n) :
    a.fixed = D2.fixedSpans L.block.g x.t (insert 0 (insert x.t (permanents x.P w)))
      (D2.support p.R a.src) := by
  induction n generalizing a with
  | zero => obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha; rfl
  | succ n ih =>
    rw [P3.layer_succ] at ha
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r, j⟩, _, rfl⟩ := List.mem_map.mp h; have := ih hb; exact this
    · rw [List.mem_singleton.mp h]; have := ih hb; exact this

private lemma quadrature_nonempty (Q : Quadrature d m) : Nonempty (Fin m) := by
  by_contra h
  have h0 := Q.exact 0 (Nat.zero_le _)
  rw [show (∑ l : Fin m, Q.mass l * Q.node l ^ 0) = 0 from
    Finset.sum_eq_zero fun l _ => (h ⟨l⟩).elim] at h0
  norm_num at h0

/-- For every placement `c ∈ D8.placements L p x w` (all kinds including `.wall`) and every
part `I ∈ c`, `Outer.table L p x w σ I.hist β` is bounded by `(3 * replayUnit d) ^ degTotal I.intrinsic`. -/
theorem placement_table_le (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (β : D3.Beta d x.t) :
    |Outer.table L p x w σ I.hist β| ≤ (3 * replayUnit d) ^ degTotal I.intrinsic := by
  obtain ⟨m0⟩ := quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => m0
  obtain ⟨a, ha, bs, hbs, B, hB, hh, _, hint⟩ := extract_placement hc hI
  obtain ⟨l₁, _, he, _, hblk⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) a ha
  have hal := allocate hd hr hg Q ρ ha he hbs
  have hcv := hal.covers_work hd hr hg ha hbs
  have ha' : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
  obtain ⟨ys, hy, ht⟩ := follows_induction hd hr hg hal.sorted hB
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hB hs hcs) ha' hcv
  obtain ⟨_, k, _, _, hk, hkw, _⟩ := hy.layers Q (D3.draw w ρ)
  let r := D4.restrictTo L.block.g p.R a B
  have hboth := ReplayScale.layers Q L p r (D3.draw w ρ)
  unfold Outer.table
  rw [hh]
  cases hl : D9.layer L p r with
  | none =>
    rw [abs_zero]
    exact pow_nonneg (by linarith [replayUnit_pos d]) _
  | some l =>
    rw [hk, hl] at hboth
    have hlw : l.work = ys := hboth.work.symm.trans hkw
    have hs : r.src ∈ D2.sources d x.t := restrict_mem hal.source_mem _
    have hP : ∀ i ∈ D4.blockers r, i ≤ x.t := by
      intro i hi
      rw [P7.Shuffle.blockers_restrict, hblk] at hi
      have hi' := (mem_filter.mp hi).1
      simp only [mem_insert] at hi'
      rcases hi' with rfl | rfl | hi'
      · exact Nat.zero_le _
      · exact le_rfl
      · exact P3.perm_bound x w i hi'
    have hfix : r.fixed.Pairwise fun a b => a.2 < b.1 := by
      have hf := layer_fixed ha'
      have hu : ∀ i ∈ D2.support p.R a.src ∪ insert 0 (insert x.t ∅), i ≤ x.t := by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact P3.support_bound hal.source_mem i hi
        · simp only [mem_insert] at hi
          rcases hi with rfl | rfl | hi
          · exact Nat.zero_le _
          · exact le_rfl
          · simp at hi
      have hsep := P3.spans_separated hu L.block.g
      have heq : D2.support p.R a.src ∪ insert 0 (insert x.t ∅) =
          insert 0 (insert x.t (D2.support p.R a.src)) := by
        ext i; simp only [mem_union, mem_insert, Finset.notMem_empty, or_false]; tauto
      rw [heq] at hsep
      have h1 : r.fixed.Sublist a.fixed := List.filter_sublist
      rw [hf] at h1
      exact (hsep.sublist (h1.trans List.filter_sublist)).imp fun h => by omega
    have hsub : (words r.work).Sublist (words l.work) := by
      rw [hlw, words_tracks ht]
      have hw1 : (words B.work).Sublist (words a.work) := by
        rw [← hal.full, ← hal.free]
        exact (sub_flatMap Block.work hB).filterMap _
      have hin : ∀ u ∈ words B.work, D4.inside B.span u.s = true := by
        intro u hu
        obtain ⟨y, hy, hyu⟩ := List.mem_filterMap.mp hu
        cases y <;> simp at hyu
        subst hyu
        obtain ⟨h1, h2⟩ := hal.inside B hB _ hy
        have hlo := hal.inv.lohi _ (by
          rw [hal.full]
          obtain ⟨z, hz, hzu⟩ := List.mem_filterMap.mp (hw1.subset hu)
          cases z <;> simp at hzu
          exact hzu ▸ hz)
        simp only [Item.lo, Item.hi] at h1 h2 hlo
        exact decide_eq_true ⟨h1, hlo.trans h2⟩
      change (words B.work).Sublist _
      have := hw1.filter (fun u => D4.inside B.span u.s)
      rwa [List.filter_eq_self.mpr hin] at this
    have hb := d9_layer_bound hd L p (by omega) hr r hs hP hfix hl hsub
      (P12.unit_physical x w r.src β σ)
    simpa [r, D4.restrictTo, hint] using hb

/-- Total resolved-slot weight bound for every part `I ∈ c ∈ D8.placements L p x w`. -/
theorem outer_weight_sum_le (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (A : Finset (List (Option ℕ))) :
    ∑ a ∈ A, Outer.weight L p x w σ I.hist a ≤ (3 * replayUnit d) ^ degTotal I.intrinsic := by
  refine (Outer.total L p x w σ I.hist A).trans ?_
  have hcard : (0 : ℝ) < (Fintype.card (D3.Beta d x.t) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc ∑ β : D3.Beta d x.t, |Outer.table L p x w σ I.hist β|
      ≤ ∑ _β : D3.Beta d x.t, (3 * replayUnit d) ^ degTotal I.intrinsic :=
        sum_le_sum fun β _ => placement_table_le hd Q L p x w hr hg hc hI σ β
    _ = (3 * replayUnit d) ^ degTotal I.intrinsic * (Fintype.card (D3.Beta d x.t) : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- Pointwise `Outer.weight` bound for every part `I ∈ c ∈ D8.placements L p x w`. -/
theorem outer_weight_le (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (a : List (Option ℕ)) :
    Outer.weight L p x w σ I.hist a ≤ (3 * replayUnit d) ^ degTotal I.intrinsic := by
  simpa using outer_weight_sum_le hd Q L p x w hr hg hc hI σ {a}

/-- Full `Outer.price` bound for every part `I ∈ c ∈ D8.placements L p x w`, separating the
`w4C d`-dependent replay factor `(3 * replayUnit d) ^ degTotal I.intrinsic` from the cover
demand/volume factor. -/
theorem outer_price_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements (plan hd Q ε h) p x w)
    {I : Part d x.t} (hI : I ∈ c) (σ : Finset x.V) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    Outer.price L₀ p x w σ I ≤
      (3 * replayUnit d) ^ degTotal I.intrinsic *
        ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
          Real.exp ((K₀).ε0 * Outer.volume L₀ x w I)) := by
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have he := Outer.eps_pos hd Q ε h p x
  have hc1 := zero_le_one.trans (SCAn.A20.one_le_a20C he)
  unfold Outer.price
  exact mul_le_mul_of_nonneg_right
    (outer_weight_le hd Q (plan hd Q ε h) p x w hr hg hc hI σ _)
    (mul_nonneg (pow_nonneg hc1 _) (Real.exp_pos _).le)

/-- Product `Outer.price` bound over an entire placement `c ∈ D8.placements L₀ p x w`. -/
theorem outer_price_prod_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements (plan hd Q ε h) p x w) (σ : Finset x.V) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    (c.map (Outer.price L₀ p x w σ)).prod ≤
      (3 * replayUnit d) ^ (degTotal (D8.uGrade c)) *
        ((SCAn.A20.a20C (K₀).ε0) ^ (c.map (Outer.demands L₀ x w)).sum *
          Real.exp ((K₀).ε0 * (c.map (Outer.volume L₀ x w)).sum)) := by
  dsimp only
  let L₀ := plan hd Q ε h
  let K₀ := D6.Grid L₀ p x
  have he := Outer.eps_pos hd Q ε h p x
  have hc1 := zero_le_one.trans (SCAn.A20.one_le_a20C he)
  have hu0 : 0 ≤ 3 * replayUnit d := by linarith [replayUnit_pos d]
  have haux : ∀ xs : List (Part d x.t), (∀ I ∈ xs, I ∈ c) →
      (xs.map (Outer.price L₀ p x w σ)).prod ≤
        (3 * replayUnit d) ^ (degTotal (D8.uGrade xs)) *
          ((SCAn.A20.a20C (K₀).ε0) ^ (xs.map (Outer.demands L₀ x w)).sum *
            Real.exp ((K₀).ε0 * (xs.map (Outer.volume L₀ x w)).sum)) := by
    intro xs hxs
    induction xs with
    | nil => simp [D8.uGrade, degTotal]
    | cons I xs ih =>
      have hI := outer_price_le hd Q ε h p x w hr hc (hxs I List.mem_cons_self) σ
      have hrest := ih (fun J hJ => hxs J (List.mem_cons_of_mem _ hJ))
      have hnn1 : 0 ≤ (xs.map (Outer.price L₀ p x w σ)).prod :=
        List.prod_nonneg fun r hr' => by
          obtain ⟨J, _, rfl⟩ := List.mem_map.mp hr'
          exact mul_nonneg (Outer.nonneg ..) (mul_nonneg (pow_nonneg hc1 _) (Real.exp_pos _).le)
      have hnn2 : 0 ≤ (3 * replayUnit d) ^ degTotal I.intrinsic *
          ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
            Real.exp ((K₀).ε0 * Outer.volume L₀ x w I)) :=
        mul_nonneg (pow_nonneg hu0 _) (mul_nonneg (pow_nonneg hc1 _) (Real.exp_pos _).le)
      have hdeg : degTotal (D8.uGrade (I :: xs)) =
          degTotal I.intrinsic + degTotal (D8.uGrade xs) := by
        simp [D8.uGrade, degTotal]; omega
      simp only [List.map_cons, List.prod_cons, List.sum_cons, hdeg, Nat.cast_add, pow_add,
        mul_add, Real.exp_add]
      exact (mul_le_mul hI hrest hnn1 hnn2).trans (le_of_eq (by ring))
  exact haux c fun _ hI => hI

end Placements

end CritFPTAS.CA1V2J.P16.altAgy
end
