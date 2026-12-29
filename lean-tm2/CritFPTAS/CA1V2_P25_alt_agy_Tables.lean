import CritFPTAS.CA1V2_P25_alt_agy_TablesBase

/-!
# CA-1 v2, P25 (altAgy). Local table replay norm bound

Proves `P25.Budget.Tables hd Q ε h p x` (for `1 ≤ p.R`): for every recorded
placement `c ∈ recorded L₀ p x w`, part `I ∈ c`, priority draw `ρ`, and
local layer `l` produced by `D4.localLayer`, the real evaluation
`|D9.evaluate I.hist l σ|` is bounded by `W₀ ^ I.cost` on all `UnitSpins σ`.

We maintain an inductive invariant along `I.hist.steps.foldlM` bounding every
active word `u ∈ words l.work`, every updated free table `l.free u` (by
`capWord u`), and the frozen product `l.frozen` (by `F₀ * B₀^(2*usedDeg) *
S^(3*usedDeg)`). This directly bounds `D9.evaluate I.hist l σ` without needing
a global-to-local replay correspondence.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy

open Finset AH AH.N.RD8S ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Cut P3.Barrier
open ConcreteCA1.L SCAn.Poisson SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open P25 (UnitSpins)

open private P4.final_data P4.accounts P4.Slices P4.Slices.sep P4.Slices.ord
  P4.grouped_slices P4.piece_gap P4.apart_spans P4.Apart from CritFPTAS.CA1V2_P4
open private P5.total from CritFPTAS.CA1V2_P5
open private Budget.base Budget.base_ge Budget.base_one Budget.eighteen Budget.fees
  from CritFPTAS.CA1V2_P25_Budget

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Tables
open Classical

/-! ## 6. Layer fold invariant on `D4.localLayer` -/

private def stages {d : ℕ} (w : WWord d) : ℕ :=
  2 * (w.deg - 1) + if w.st.unfinished || w.st.cdPiv.isSome then 0 else 1

private def capWord {d : ℕ} (w : WWord d) : ℝ :=
  B0 d ^ (2 * w.deg) * stepCap d ^ (stages w)

private def capItem {d : ℕ} (j : Bool) (i : Item d) : ℝ :=
  B0 d ^ (2 * prepaid (·.deg) j i) * stepCap d ^ (prepaid stages j i)

private structure InvL {d : ℕ} (init : D3.Layer d) (F0 : ℝ) (l : D3.Layer d) (usedDeg : ℕ) : Prop where
  active : ∀ w, Item.wd w ∈ l.work → 1 ≤ w.deg ∧ Bounded (l.free w) (capWord w)
  allFree : ∀ w : WWord d, Bounded (l.free w) (capWord w) ∨ l.free w = init.free w
  degSum : usedDeg + ((words l.work).map (·.deg)).sum ≤ ((words init.work).map (·.deg)).sum
  froz : ∀ σ, UnitSpins σ →
    |(l.frozen.map fun z => z.2 σ).prod| ≤ F0 * B0 d ^ (2 * usedDeg) * stepCap d ^ (3 * usedDeg)

private theorem neighbor_env {d : ℕ} (hd : 2 ≤ d) {init l : D3.Layer d} {F0 : ℝ} {ud : ℕ}
    (h : InvL init F0 l ud) (j : Bool) (i : Item d) (hi : i ∈ l.work)
    {σ : Spins d} (hs : UnitSpins σ) :
    envelope σ (l.neighbor j i) ≤ capItem j i * (2 * (d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  cases j <;> cases i
  all_goals try exact expose_le hd _ ((h.active _ hi).2 σ hs)
  all_goals simp [Layer.neighbor, envelope, capItem, prepaid]; linarith

private theorem product_env {d : ℕ} (hd : 2 ≤ d) {init l : D3.Layer d} {F0 : ℝ} {ud : ℕ}
    (h : InvL init F0 l ud) {m : Move d}
    (hL : m.left ∈ l.work ∨ isOb m.left = true)
    (hR : m.right ∈ l.work ∨ isOb m.right = true)
    (hv : Item.wd m.word ∈ l.work) (htwo : m.runs.length ≤ 2)
    {σ : Spins d} (hs : UnitSpins σ) :
    envelope σ (l.product m) ≤
      stepCap d * capWord m.word * capItem (jRE m.events) m.right * capItem (jLE m.events) m.left := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := env_primary hd hs m.word (h.active _ hv).2 m.events
  have hr : envelope σ (runProduct m.runs) ≤ 81 := by
    simpa [envelope, runProduct] using pair_run_cap hd m.runs htwo σ hs
  have hnb : ∀ (j : Bool) (it : Item d), (it ∈ l.work ∨ isOb it = true) →
      envelope σ (l.neighbor j it) ≤ capItem j it * (2 * (d : ℝ)) := by
    intro j it hit
    rcases hit with hm | hob
    · exact neighbor_env hd h j it hm hs
    · cases it with
      | wd _ => simp [isOb] at hob
      | ob _ _ _ => cases j <;> (simp [Layer.neighbor, envelope, capItem, prepaid]; linarith)
  have h₁ := hnb (jRE m.events) m.right hR
  have h₂ := hnb (jLE m.events) m.left hL
  have ht := mul_le_mul hp hr (env_nn _ _) ((env_nn _ _).trans hp)
  have ht' := mul_le_mul ht h₁ (env_nn _ _) ((mul_nonneg (env_nn _ _) (env_nn _ _)).trans ht)
  have ht'' := mul_le_mul ht' h₂ (env_nn _ _)
    ((mul_nonneg (mul_nonneg (env_nn _ _) (env_nn _ _)) (env_nn _ _)).trans ht')
  rw [Layer.product, env_mul, env_mul, env_mul]
  refine ht''.trans ?_
  have hcoef : primaryPrice d * 81 * (2 * (d : ℝ)) * (2 * (d : ℝ)) = stepCap d := by
    unfold primaryPrice stepCap; ring
  rw [← hcoef]
  exact le_of_eq (by ring)

private theorem words_append {d : ℕ} (xs ys : List (Item d)) :
    words (xs ++ ys) = words xs ++ words ys := List.filterMap_append

private theorem neighbour_words {d : ℕ} (f : Tape) (i : ℕ) (x : Item d) :
    words [D4.neighbour f i x] = words [x] ∧
    (∀ w, D4.neighbour f i x = .wd w ↔ x = .wd w) ∧
    isOb (D4.neighbour f i x) = isOb x := by
  cases x with
  | ob a b att => simp [D4.neighbour, words, isOb]
  | wd w => simp [D4.neighbour, words, isOb]

private theorem invL_localMove {d g : ℕ} (hd : 2 ≤ d) {init l : D3.Layer d} {F0 : ℝ}
    (hF0 : 0 ≤ F0) {ud : ℕ} (h : InvL init F0 l ud) {s : Step} {b : Move d}
    (hb : D4.localMove g l.work s = some b) :
    ∃ ud', InvL init F0 (l.applyMove b) ud' := by
  unfold D4.localMove at hb
  cases hfc : focus l.work with
  | none => simp [hfc] at hb
  | some q =>
    rcases q with ⟨pre, left, w, right, post⟩
    obtain ⟨q', hq', hb⟩ := Option.bind_eq_some_iff.mp hb
    rw [hfc, Option.some.injEq] at hq'
    subst hq'
    obtain ⟨b0, hfind, hb_eq⟩ := Option.bind_eq_some_iff.mp hb
    simp only [Option.pure_def, Option.some.injEq] at hb_eq
    subst hb_eq
    have hb0_mem : b0 ∈ D3.moves g [D4.neighbour (D4.frontier s) 0 left, .wd w,
        D4.neighbour (D4.frontier s) 3 right] := List.mem_of_find?_eq_some hfind
    obtain ⟨hfc_eq, hw_unf, _⟩ := focus_spec hfc
    have hb0_fc := (Coordinates.move_focus (l := ⟨[D4.neighbour (D4.frontier s) 0 left, .wd w,
        D4.neighbour (D4.frontier s) 3 right], fun _ _ => 1, []⟩) hb0_mem).1
    have hfc3 : focus [D4.neighbour (D4.frontier s) 0 left, .wd w,
        D4.neighbour (D4.frontier s) 3 right] =
        some ([], D4.neighbour (D4.frontier s) 0 left, w, D4.neighbour (D4.frontier s) 3 right, []) := by
      have hR_fin : (D4.neighbour (D4.frontier s) 3 right).isUnf = false := by
        cases hR : D4.neighbour (D4.frontier s) 3 right with
        | ob _ _ _ => rfl
        | wd u =>
          have hu_eq : right = .wd u := ((neighbour_words _ 3 right).2.1 u).mp hR
          have := (focus_spec hfc).2.2 (.wd u) (by rw [hu_eq]; exact List.mem_cons_self)
          simpa [Item.isUnf] using this
      unfold focus
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.findIdx?_cons, hR_fin, Bool.false_eq_true, ↓reduceIte]
      simp [Item.isUnf, hw_unf]
    rw [hfc3, Option.some.injEq] at hb0_fc
    obtain ⟨-, hL_eq, hW_eq, hR_eq, -⟩ :
        b0.pre = [] ∧ b0.left = D4.neighbour (D4.frontier s) 0 left ∧
        b0.word = w ∧ b0.right = D4.neighbour (D4.frontier s) 3 right ∧ b0.post = [] := by
      simpa [Prod.mk.injEq] using hb0_fc.symm
    let b : Move d := { b0 with pre := pre, post := post }
    have hL_ok : b.left ∈ l.work ∨ isOb b.left = true := by
      change b0.left ∈ l.work ∨ isOb b0.left = true
      rw [hL_eq]
      cases left with
      | ob _ _ _ => exact Or.inr (by simp [D4.neighbour, isOb])
      | wd u => exact Or.inl (by rw [hfc_eq]; simp [D4.neighbour])
    have hR_ok : b.right ∈ l.work ∨ isOb b.right = true := by
      change b0.right ∈ l.work ∨ isOb b0.right = true
      rw [hR_eq]
      cases right with
      | ob _ _ _ => exact Or.inr (by simp [D4.neighbour, isOb])
      | wd u => exact Or.inl (by rw [hfc_eq]; simp [D4.neighbour])
    have hw_mem : Item.wd b.word ∈ l.work := by
      change Item.wd b0.word ∈ l.work; rw [hW_eq, hfc_eq]; simp
    have htwo : b.runs.length ≤ 2 := by
      change b0.runs.length ≤ 2
      exact move_runs_le_two hb0_mem
    have hdeg_split : ((words l.work).map (·.deg)).sum =
        ((words pre).map (·.deg)).sum + ((words [b.left]).map (·.deg)).sum +
        b.word.deg + ((words [b.right]).map (·.deg)).sum + ((words post).map (·.deg)).sum := by
      rw [hfc_eq, show pre ++ left :: Item.wd w :: right :: post =
        pre ++ [left] ++ [.wd w] ++ [right] ++ post by simp,
        words_append, words_append, words_append, words_append]
      have hLw : words [b.left] = words [left] := by
        change words [b0.left] = _; rw [hL_eq]; exact (neighbour_words _ 0 left).1
      have hRw : words [b.right] = words [right] := by
        change words [b0.right] = _; rw [hR_eq]; exact (neighbour_words _ 3 right).1
      rw [hLw, hRw, show b.word = w from hW_eq]
      simp [words]; omega
    have hprepaid_sub : ∀ (j : Bool) (it : Item d),
        ((words (if j then [] else [it])).map (·.deg)).sum + prepaid (·.deg) j it =
        ((words [it]).map (·.deg)).sum := fun j it => by
      cases j <;> cases it <;> simp [words, prepaid]
    cases hres : b0.result with
    | wd u =>
      refine ⟨ud, ?_⟩
      have hbeq : (⟨pre, b0.left, b0.word, b0.right, post, b0.events, Item.wd u⟩ : Move d) = b := by
        dsimp only [b]; rw [← hres]
      rw [hbeq]
      have hinfo := move_step_info hb0_mem hres
      have hfin := finishes_without_join hb0_mem hres
      have hdeg_u : u.deg = b.word.deg + prepaid (·.deg) (jLE b.events) b.left +
          prepaid (·.deg) (jRE b.events) b.right := hinfo.deg
      have h1_w : 1 ≤ b.word.deg := (h.active _ hw_mem).1
      have h1_u : 1 ≤ u.deg := by omega
      have hcredit : ∀ (j : Bool) (it : Item d), (it ∈ l.work ∨ isOb it = true) →
          (j = true → ∃ y, it = .wd y) →
          prepaid stages j it + j.toNat ≤ 2 * prepaid (·.deg) j it := by
        intro j it hit hj
        cases j
        · simp [prepaid]
        · obtain ⟨y, rfl⟩ := hj rfl
          have hy_mem : Item.wd y ∈ l.work := hit.resolve_right (by simp [isOb])
          have := (h.active y hy_mem).1
          simp only [prepaid, Bool.toNat_true, stages]
          split <;> omega
      have hbound_u : Bounded ((l.product b).multiplier u.st) (capWord u) := by
        cases hcd : u.st.cdPiv.isSome with
        | true =>
          obtain ⟨hl, hr, hrun, hsc⟩ := hinfo.bare hcd
          have hdu : u.deg = b.word.deg := by
            rw [hdeg_u, hl, hr]; simp [prepaid]
          have hst_eq : stages u = stages b.word := by
            unfold stages
            rw [hdu, hcd, show b.word.st.unfinished = true by rw [show b.word = w from hW_eq]; exact hw_unf]
            simp
          have hcap : capWord u = capWord b.word := by unfold capWord; rw [hdu, hst_eq]
          rw [hcap]
          exact bare_bound hd (h.active _ hw_mem).2 hl hr hrun hsc
        | false =>
          have hst_le : 1 + stages b.word + prepaid stages (jLE b.events) b.left +
              prepaid stages (jRE b.events) b.right ≤ stages u := by
            have h1 := hcredit (jLE b.events) b.left hL_ok hinfo.left
            have h2 := hcredit (jRE b.events) b.right hR_ok hinfo.right
            have hw_st : stages b.word = 2 * (b.word.deg - 1) := by
              simp [stages, show b.word = w from hW_eq, hw_unf]
            rw [hw_st]
            conv_rhs => unfold stages
            rw [hcd, Bool.or_false]
            cases h1e : jLE b.events <;> cases h2e : jRE b.events <;>
              simp only [h1e, h2e, Bool.toNat_true, Bool.toNat_false] at hdeg_u h1 h2 ⊢
            · rw [hfin h1e h2e]; simp; omega
            · split <;> omega
            · split <;> omega
            · split <;> omega
          intro σ hσ
          refine (env_le hd hσ (l.product b) u.st).trans ?_
          refine (product_env hd h hL_ok hR_ok hw_mem htwo hσ).trans ?_
          have hB0_nn : 0 ≤ B0 d := zero_le_one.trans (B0_ge_one d)
          have hS1 := stepCap_one hd
          unfold capWord capItem
          have hpowB : B0 d ^ (2 * b.word.deg) * B0 d ^ (2 * prepaid (·.deg) (jRE b.events) b.right) *
              B0 d ^ (2 * prepaid (·.deg) (jLE b.events) b.left) = B0 d ^ (2 * u.deg) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hpowS : stepCap d * stepCap d ^ stages b.word *
              stepCap d ^ prepaid stages (jRE b.events) b.right *
              stepCap d ^ prepaid stages (jLE b.events) b.left ≤ stepCap d ^ stages u := by
            calc _ = stepCap d ^ (1 + stages b.word + prepaid stages (jLE b.events) b.left +
                    prepaid stages (jRE b.events) b.right) := by
                  rw [pow_add, pow_add, pow_add, pow_one]; ring
              _ ≤ stepCap d ^ stages u := pow_le_pow_right₀ hS1 hst_le
          calc stepCap d * (B0 d ^ (2 * b.word.deg) * stepCap d ^ stages b.word) *
                (B0 d ^ (2 * prepaid (·.deg) (jRE b.events) b.right) *
                  stepCap d ^ prepaid stages (jRE b.events) b.right) *
                (B0 d ^ (2 * prepaid (·.deg) (jLE b.events) b.left) *
                  stepCap d ^ prepaid stages (jLE b.events) b.left)
              = (B0 d ^ (2 * b.word.deg) * B0 d ^ (2 * prepaid (·.deg) (jRE b.events) b.right) *
                  B0 d ^ (2 * prepaid (·.deg) (jLE b.events) b.left)) *
                (stepCap d * stepCap d ^ stages b.word *
                  stepCap d ^ prepaid stages (jRE b.events) b.right *
                  stepCap d ^ prepaid stages (jLE b.events) b.left) := by ring
            _ ≤ B0 d ^ (2 * u.deg) * stepCap d ^ stages u := by
                rw [hpowB]; exact mul_le_mul_of_nonneg_left hpowS (pow_nonneg hB0_nn _)
      have hwork_eq : (l.applyMove b).work =
          pre ++ wrap b.left b.right (jLE b.events) (jRE b.events) (.wd u) ++ post := by
        rw [Layer.applyMove]; dsimp only [b]; rw [hres]; rfl
      have hfree_eq : (l.applyMove b).free = Function.update l.free u ((l.product b).multiplier u.st) := by
        rw [Layer.applyMove]; dsimp only [b]; rw [hres]
      have hfroz_eq : (l.applyMove b).frozen = l.frozen := by
        rw [Layer.applyMove]; dsimp only [b]; rw [hres]
      refine ⟨?_, ?_, ?_, by rw [hfroz_eq]; exact h.froz⟩
      · intro v hv
        rw [hfree_eq]
        by_cases hvu : v = u
        · subst hvu; rw [Function.update_self]; exact ⟨h1_u, hbound_u⟩
        · rw [Function.update_of_ne hvu]
          rw [hwork_eq] at hv
          simp only [List.mem_append, wrap, List.mem_singleton] at hv
          have hv_old : Item.wd v ∈ l.work := by
            rcases hv with (hv | ((hv | hv) | hv)) | hv
            · rw [hfc_eq]; simp [hv]
            · split at hv
              · simp at hv
              · rw [List.mem_singleton] at hv
                rw [hv]; exact hL_ok.resolve_right (by rw [← hv]; simp [isOb])
            · exact False.elim (hvu (Item.wd.inj hv))
            · split at hv
              · simp at hv
              · rw [List.mem_singleton] at hv
                rw [hv]; exact hR_ok.resolve_right (by rw [← hv]; simp [isOb])
            · rw [hfc_eq]; simp [hv]
          exact h.active v hv_old
      · intro v
        rw [hfree_eq]
        by_cases hvu : v = u
        · subst hvu; rw [Function.update_self]; exact Or.inl hbound_u
        · rw [Function.update_of_ne hvu]; exact h.allFree v
      · rw [hwork_eq, words_append, words_append, wrap, words_append, words_append]
        simp only [List.map_append, List.sum_append, words, List.filterMap_cons, List.filterMap_nil,
          List.map_singleton, List.sum_singleton]
        have hL_s := hprepaid_sub (jLE b.events) b.left
        have hR_s := hprepaid_sub (jRE b.events) b.right
        have hd_eq : ((words pre).map (·.deg)).sum +
            (((words (if jLE b.events = true then [] else [b.left])).map (·.deg)).sum + u.deg +
              ((words (if jRE b.events = true then [] else [b.right])).map (·.deg)).sum) +
            ((words post).map (·.deg)).sum = ((words l.work).map (·.deg)).sum := by
          omega
        exact (Nat.add_le_add_left (le_of_eq hd_eq) ud).trans h.degSum
    | ob a' b' att' =>
      let Δ := b.word.deg + prepaid (·.deg) (jLE b.events) b.left +
        prepaid (·.deg) (jRE b.events) b.right
      refine ⟨ud + Δ, ?_⟩
      have hbeq : (⟨pre, b0.left, b0.word, b0.right, post, b0.events, Item.ob a' b' att'⟩ : Move d) = b := by
        dsimp only [b]; rw [← hres]
      rw [hbeq]
      have hwork_eq : (l.applyMove b).work =
          pre ++ wrap b.left b.right (jLE b.events) (jRE b.events) (.ob a' b' att') ++ post := by
        rw [Layer.applyMove]; dsimp only [b]; rw [hres]; rfl
      have hfree_eq : (l.applyMove b).free = l.free := by
        rw [Layer.applyMove]; dsimp only [b]; rw [hres]
      have hfroz_eq : (l.applyMove b).frozen = (b.hull, (l.product b).eval) :: l.frozen := by
        rw [Layer.applyMove]; dsimp only [b]; rw [hres]
      refine ⟨?_, by rw [hfree_eq]; exact h.allFree, ?_, ?_⟩
      · intro v hv
        rw [hfree_eq]
        rw [hwork_eq] at hv
        simp only [List.mem_append, wrap, List.mem_singleton] at hv
        have hv_old : Item.wd v ∈ l.work := by
          rcases hv with (hv | ((hv | hv) | hv)) | hv
          · rw [hfc_eq]; simp [hv]
          · split at hv
            · simp at hv
            · rw [List.mem_singleton] at hv
              have : b.left = .wd v := hv.symm
              rw [← this]; exact hL_ok.resolve_right (by rw [this]; simp [isOb])
          · cases hv
          · split at hv
            · simp at hv
            · rw [List.mem_singleton] at hv
              have : b.right = .wd v := hv.symm
              rw [← this]; exact hR_ok.resolve_right (by rw [this]; simp [isOb])
          · rw [hfc_eq]; simp [hv]
        exact h.active v hv_old
      · rw [hwork_eq, words_append, words_append, wrap, words_append, words_append,
          show words [.ob a' b' att'] = [] from rfl]
        simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
        have hL_s := hprepaid_sub (jLE b.events) b.left
        have hR_s := hprepaid_sub (jRE b.events) b.right
        have hsum_eq : Δ + (((words pre).map (·.deg)).sum +
            (((words (if jLE b.events = true then [] else [b.left])).map (·.deg)).sum +
              ((words (if jRE b.events = true then [] else [b.right])).map (·.deg)).sum) +
            ((words post).map (·.deg)).sum) = ((words l.work).map (·.deg)).sum := by
          dsimp only [Δ]; omega
        have hdeg_s := h.degSum
        omega
      · intro σ hσ
        rw [hfroz_eq, List.map_cons, List.prod_cons, abs_mul]
        have heval : |(l.product b).eval σ| ≤ B0 d ^ (2 * Δ) * stepCap d ^ (3 * Δ) := by
          refine (eval_le_env hd hσ (l.product b)).trans ?_
          refine (product_env hd h hL_ok hR_ok hw_mem htwo hσ).trans ?_
          have h1_w : 1 ≤ b.word.deg := (h.active _ hw_mem).1
          have hst_bound : ∀ (j : Bool) (it : Item d), (it ∈ l.work ∨ isOb it = true) →
              prepaid stages j it ≤ 2 * prepaid (·.deg) j it := by
            intro j it hit
            cases j
            · simp [prepaid]
            · cases it with
              | ob _ _ _ => simp [prepaid]
              | wd y =>
                have hy1 := (h.active y (hit.resolve_right (by simp [isOb]))).1
                simp only [prepaid, stages]; split <;> omega
          have hst_sum : 1 + stages b.word + prepaid stages (jRE b.events) b.right +
              prepaid stages (jLE b.events) b.left ≤ 3 * Δ := by
            have hL' := hst_bound (jLE b.events) b.left hL_ok
            have hR' := hst_bound (jRE b.events) b.right hR_ok
            have hw' : stages b.word ≤ 2 * b.word.deg := by unfold stages; split <;> omega
            dsimp only [Δ]; omega
          have hB0_nn : 0 ≤ B0 d := zero_le_one.trans (B0_ge_one d)
          have hS1 := stepCap_one hd
          unfold capWord capItem
          calc stepCap d * (B0 d ^ (2 * b.word.deg) * stepCap d ^ stages b.word) *
                (B0 d ^ (2 * prepaid (·.deg) (jRE b.events) b.right) *
                  stepCap d ^ prepaid stages (jRE b.events) b.right) *
                (B0 d ^ (2 * prepaid (·.deg) (jLE b.events) b.left) *
                  stepCap d ^ prepaid stages (jLE b.events) b.left)
              = B0 d ^ (2 * b.word.deg + 2 * prepaid (·.deg) (jRE b.events) b.right +
                  2 * prepaid (·.deg) (jLE b.events) b.left) *
                stepCap d ^ (1 + stages b.word + prepaid stages (jRE b.events) b.right +
                  prepaid stages (jLE b.events) b.left) := by
                simp only [pow_add, pow_one]; ring
            _ ≤ B0 d ^ (2 * Δ) * stepCap d ^ (3 * Δ) := by
                rw [show 2 * b.word.deg + 2 * prepaid (·.deg) (jRE b.events) b.right +
                  2 * prepaid (·.deg) (jLE b.events) b.left = 2 * Δ by dsimp only [Δ]; omega]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 hst_sum)
                  (pow_nonneg hB0_nn _)
        have hB0_nn : 0 ≤ B0 d := zero_le_one.trans (B0_ge_one d)
        have hS_nn : 0 ≤ stepCap d := zero_le_one.trans (stepCap_one hd)
        refine (mul_le_mul heval (h.froz σ hσ) (abs_nonneg _) (by positivity)).trans ?_
        exact le_of_eq (by simp only [Nat.mul_add, pow_add]; ring)

private theorem invL_fold {d g : ℕ} (hd : 2 ≤ d) {init l₀ l : D3.Layer d} {F0 : ℝ}
    (hF0 : 0 ≤ F0) {ud₀ : ℕ} (h₀ : InvL init F0 l₀ ud₀) {steps : List Step}
    (hfold : steps.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l₀ = some l) :
    ∃ ud, InvL init F0 l ud := by
  induction steps generalizing l₀ ud₀ with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfold
    exact ⟨ud₀, hfold ▸ h₀⟩
  | cons s steps ih =>
    simp only [List.foldlM_cons] at hfold
    obtain ⟨l₁, hl₁, hrest⟩ := Option.bind_eq_some_iff.mp hfold
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl₁
    obtain ⟨ud₁, h₁⟩ := invL_localMove hd hF0 h₀ hb
    exact ih h₁ hrest

/-! ## 7. Constant comparison and main `Tables` theorem -/

section
attribute [local irreducible] Budget.base D0.tube D0.variation D0.envelope D0.fibrePrice

private theorem stepCap_le_base_pow {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    stepCap d ≤ Budget.base hd ε h ^ 7 := by
  have hA18 : 18 ≤ Budget.base hd ε h := Budget.eighteen hd ε h
  have hA1 : 1 ≤ Budget.base hd ε h := Budget.base_one hd ε h
  have hA0 : 0 ≤ Budget.base hd ε h := zero_le_one.trans hA1
  have hd_le_A : (d : ℝ) ≤ Budget.base hd ε h := by
    have := Budget.base_ge hd ε h
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1296 : (1296 : ℝ) ≤ Budget.base hd ε h ^ 3 :=
    (by norm_num : (1296 : ℝ) ≤ 18 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hA18 3)
  have hw4_le_A : max 1 (w4C d) ≤ Budget.base hd ε h := by
    have hw_half := halfW4 hd
    have hw_max : max 1 (w4C d) ≤ 2 * w4C d := max_le (by linarith) (by linarith)
    have hK1 : 1 ≤ (D0.words hd ε).choose := (D0.words hd ε).choose_spec.1
    have hsm_pos : 0 < D0.small hd ε := D0.small_pos hd h
    have hsm_le1 : D0.small hd ε ≤ 1 := by
      have hb : D0.early hd ε ≤ loss d ε := min_le_left _ _
      have hc : loss d ε ≤ 1 / 64 := (min_le_left _ _).trans (min_le_right _ _)
      exact (D0.small_le_early hd h).trans (hb.trans (hc.trans (by norm_num)))
    have hK_div : 1 ≤ (D0.words hd ε).choose / D0.small hd ε ^ 5 := by
      rw [le_div_iff₀ (pow_pos hsm_pos 5), one_mul]
      exact (pow_le_one₀ hsm_pos.le hsm_le1).trans hK1
    have hprod_ge : 2 * w4C d ≤ w4C d * ((d : ℝ) + 2) * (2 * (d : ℝ)) ^ 2 * KrunT ^ 4 := by
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hw0 : 0 ≤ w4C d := (by norm_num : (0:ℝ) ≤ 1/2).trans hw_half
      rw [show KrunT = 1 from rfl, one_pow, mul_one]
      have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith only [hd']
      rw [mul_comm 2 (w4C d)]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg d)) hw0).trans
        (le_mul_of_one_le_right (mul_nonneg hw0 (by positivity)) (one_le_pow₀ h2d))
    have hfib_ge : 2 * w4C d ≤ D0.fibrePrice hd ε := by
      unfold D0.fibrePrice RD12L.w3CW
      exact hprod_ge.trans ((le_max_right _ _).trans
        (le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) hK_div))
    have hfib_A : |D0.fibrePrice hd ε| ≤ Budget.base hd ε h := by
      have hfees : |D0.fibrePrice hd ε| ≤ Budget.fees hd ε h := by
        unfold Budget.fees
        refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
        iterate 5 refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
        exact le_add_of_nonneg_left (D0.envelope_pos hd ε h).le
      have hbase : Budget.fees hd ε h ≤ Budget.base hd ε h := by
        unfold Budget.base
        exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
      exact hfees.trans hbase
    exact hw_max.trans (hfib_ge.trans ((le_abs_self _).trans hfib_A))
  unfold stepCap
  calc (1296 : ℝ) * (d : ℝ) ^ 3 * max 1 (w4C d)
      ≤ Budget.base hd ε h ^ 3 * Budget.base hd ε h ^ 3 * Budget.base hd ε h :=
        mul_le_mul (mul_le_mul h1296 (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_A 3)
          (by positivity) (by positivity)) hw4_le_A (zero_le_one.trans (le_max_left _ _))
          (by positivity)
    _ = Budget.base hd ε h ^ 7 := by ring

end

private theorem contour_ge_tables {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    9 * d + 52 ≤ D0.contour hd ε / 4 := by
  have hD : 1 ≤ (D0.layout hd ε).Dstar d := one_le_pow₀ (by omega)
  have hr : 2 ≤ D0.radius hd ε := by
    unfold D0.radius
    exact le_trans (by decide : 2 ≤ 2 * 1 * 1)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_pos _)) (Nat.succ_pos _))
  have hsl : 4 * (d + 2) ≤ (d + 2) * (D0.roles d + 1) * (D0.layout hd ε).Dstar d := by
    unfold D0.roles
    calc 4 * (d + 2) = (d + 2) * 4 * 1 := by ring
      _ ≤ (d + 2) * (4 * (d + 2) + 1) * (D0.layout hd ε).Dstar d :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hD
  have hst : 12 * (d + 2) + 3 ≤ (D0.radius hd ε + 1) *
      ((d + 2) * (D0.roles d + 1) * (D0.layout hd ε).Dstar d + 1) := by
    calc 12 * (d + 2) + 3 = 3 * (4 * (d + 2) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.add_le_add_right hsl 1)
  have hpl : 1 ≤ (D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hN : 8 * (2 * (12 * (d + 2) + 3) + 1) * 3 ≤ D0.contour hd ε := by
    unfold D0.contour
    dsimp only
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hst) 1)) (by omega)) (Nat.le_succ _)
  omega

/-- Main local replay norm bound: discharges `P25.Budget.Tables`. -/
theorem tables {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) :
    P25.Budget.Tables hd Q ε h p x := by
  let L₀ := plan hd Q ε h
  let g := L₀.block.g
  have hg : 2 ≤ g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  intro w _ c hc I hI ρ l hloc σ hσ
  -- 1. Extract the replay `a ∈ finals` and block `B ∈ bs` behind `I ∈ c ∈ recorded`.
  have hc_pl : c ∈ D8.placements L₀ p x w := (List.mem_filter.mp hc).1
  have hc_flat : c ∈ (finals L₀ p x (permanents x.P w)).flatMap (split L₀ p x) :=
    (List.mem_filter.mp hc_pl).1
  obtain ⟨a, ha, hc_sp⟩ := List.mem_flatMap.mp hc_flat
  have ha_src : a.src ∈ D2.sources d x.t :=
    (P3.layer_reach p x L₀ w (n := rounds L₀ p x (permanents x.P w)) ha).1
  have hfrom : I.recd.base.FromFinal I.hist.work :=
    (P4.final_data hd L₀ p x w hr hg ha hc_sp).2 I hI
  have hc_ne : c ≠ [] := List.ne_nil_of_mem hI
  unfold split at hc_sp
  split at hc_sp
  · simp at hc_sp
  split at hc_sp
  · exact False.elim (hc_ne (List.mem_singleton.mp hc_sp))
  obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hc_sp
  obtain ⟨v', -, hv'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  have hc_dec : c ∈ D4.decorate L₀ p x v' (bs.map (D4.restrictTo g p.R a)) :=
    List.mem_toFinset.mp hv'
  have hpart_orig : ∃ B ∈ bs, I.hist = D4.restrictTo g p.R a B ∧
      I.recd.base.udeg = I.hist.src.degree p.R ∧
      I.recd.base.str = (D4.stretch I.hist).map WWord.toRec ∧
      I.recd.base.term = D4.termRec p.R I.hist.src (D4.terminal I.hist) ∧
      I.cost = I.recd.base.cost L₀.block.toV1 := by
    unfold D4.decorate at hc_dec
    obtain ⟨fs, hfs, hc_dec⟩ := List.mem_flatMap.mp hc_dec
    obtain ⟨gs, hgs, he⟩ := List.mem_filterMap.mp hc_dec
    dsimp only at he
    split at he
    swap
    · contradiction
    cases he
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
    have prod_mem : ∀ {α β : Type} {xs : List α} {ys : List β} {f : α → List β} {y : β},
        ys ∈ D4.product (xs.map f) → y ∈ ys → ∃ a ∈ xs, y ∈ f a := by
      intro α β xs ys f y hprod hy
      induction xs generalizing ys with
      | nil => simp [D4.product] at hprod; subst hprod; simp at hy
      | cons x₀ xs ih =>
        rw [List.map_cons, D4.product] at hprod
        obtain ⟨b₀, hb₀, hprod⟩ := List.mem_flatMap.mp hprod
        obtain ⟨tl, htl, rfl⟩ := List.mem_map.mp hprod
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x₀, List.mem_cons_self, hb₀⟩
        · obtain ⟨a₀, ha₀, hy₀⟩ := ih htl hy
          exact ⟨a₀, List.mem_cons_of_mem _ ha₀, hy₀⟩
    obtain ⟨F, hF, hGF⟩ := prod_mem hgs hG
    obtain ⟨r_loc, hr_loc, hFr⟩ := prod_mem hfs hF
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hr_loc
    obtain ⟨us, -, rfl⟩ := List.mem_map.mp hGF
    obtain ⟨s₀, -, hs₀⟩ := List.mem_flatMap.mp hFr
    obtain ⟨front, -, hs₀⟩ := List.mem_flatMap.mp hs₀
    obtain ⟨back, -, rfl⟩ := List.mem_map.mp hs₀
    exact ⟨B, hB, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨B, hB, hI_hist, hI_udeg, hI_str, hI_term, hI_cost⟩ := hpart_orig
  let s' := I.hist.src
  have hs'_eq : s' = D4.restrictSource a.src B.span := by simp [s', hI_hist, D4.restrictTo]
  obtain ⟨hcen, hlong, hneed⟩ := hs'_eq ▸ restrictSource_props ha_src B.span
  -- 2. Degree and disjointness properties of `I.hist`, `initialLayer`, and `I.hist.work`.
  let D_src := P5.total (s'.degree p.R)
  have hD_src_le : D_src ≤ I.cost := by
    change P5.total (I.hist.src.degree p.R) ≤ I.cost
    rw [hI_cost, ← hI_udeg]; unfold P5.total IRec.cost; omega
  have hused_le : (univ.filter fun k : Fin x.t => Used s' k).card ≤ 2 * D_src := by
    simpa [s', D_src, hs'_eq] using used_count_le_two_deg ha_src hr B.span
  have ha_fixed_pw : a.fixed.Pairwise (fun u v => u.2 < v.1) := by
    have hfix_eq : a.fixed = (D2.beginReplay g p.R (permanents x.P w) a.src).fixed := by
      have haux : ∀ n {a' : Replay d x.t}, a' ∈ layer L₀ p x w n →
          a'.fixed = (D2.beginReplay g p.R (permanents x.P w) a'.src).fixed := by
        intro n; induction n with
        | zero =>
          intro a' ha'; obtain ⟨s₀, -, rfl⟩ := List.mem_map.mp ha'; rfl
        | succ n ih =>
          intro a' ha'
          rw [layer_succ] at ha'
          obtain ⟨old, hold, hred⟩ := List.mem_flatMap.mp ha'
          unfold reduce at hred
          split at hred
          · obtain ⟨⟨b₀, idx⟩, -, rfl⟩ := List.mem_map.mp hred
            change old.fixed = (D2.beginReplay g p.R (permanents x.P w) old.src).fixed
            exact ih hold
          · rw [List.mem_singleton.mp hred]; exact ih hold
      exact haux _ ha
    rw [hfix_eq]
    change (D2.fixedSpans g x.t _ _).Pairwise _
    unfold D2.fixedSpans
    have hU_le : ∀ j ∈ insert 0 (insert x.t (D2.support p.R a.src)), j ≤ x.t := by
      simp only [mem_insert]
      rintro j (rfl | rfl | hj)
      · exact Nat.zero_le _
      · exact le_rfl
      · exact support_bound ha_src j hj
    exact ((P4.apart_spans g x.t _ hU_le).filter _).imp fun h' => by unfold P4.Apart at h'; omega
  have hI_fixed_pw : I.hist.fixed.Pairwise (fun u v => u.2 < v.1) := by
    rw [hI_hist]; exact ha_fixed_pw.filter _
  let initR := D2.beginReplay g p.R (D4.blockers I.hist) s'
  let initL := D3.initial Q (D3.draw w ρ) { initR with fixed := I.hist.fixed }
  have hinv_a := (P3.layer_valid p x L₀ w hr hg ha).1
  have hp_a := all_gaps hinv_a.gap hinv_a.lohi
  have hht_a : ∀ y ∈ a.work, y.hi ≤ x.t := by
    obtain ⟨z₀, hz₀, -, hze₀⟩ := (layer_protected p x L₀ w hr hg ha).last
    obtain ⟨lst, hlst⟩ := List.getLast?_eq_some_iff.mp hz₀
    have hzl := hinv_a.lohi z₀ (by rw [hlst]; simp)
    intro y hy
    rw [hlst] at hy hp_a
    rcases List.mem_append.mp hy with hy | hy
    · have := (List.pairwise_append.mp hp_a).2.2 y hy z₀ List.mem_cons_self; omega
    · rw [List.mem_singleton.mp hy, hze₀]
  have hacc := P4.accounts hd p x L₀ w hr hg ha
  obtain ⟨hcut, -⟩ := P4.grouped_slices (by omega : 1 ≤ g) hinv_a hht_a hacc
    (ws := []) (xs := a.work) (by simp) (by simp) hp_a hbs
  have hB_pw : B.work.Pairwise (fun x y => x.hi + g < y.lo) :=
    P4.piece_gap (P4.Slices.sep hcut) hB
  have hI_words_pw : ((words I.hist.work).map fun u => (u.s, u.e)).Pairwise (fun u v => u.2 < v.1) := by
    rw [hI_hist]
    change ((words B.work).map fun u => (u.s, u.e)).Pairwise _
    rw [List.pairwise_map]
    have haux : ∀ {xs : List (Item d)}, xs.Pairwise (fun x y => x.hi + g < y.lo) →
        (words xs).Pairwise (fun u v => u.e < v.s) := by
      intro xs hpw
      induction xs with
      | nil => simp [words]
      | cons it xs ih =>
        rw [List.pairwise_cons] at hpw
        cases it with
        | ob _ _ _ => simp only [words, List.filterMap_cons]; exact ih hpw.2
        | wd u =>
          simp only [words, List.filterMap_cons, List.pairwise_cons]
          refine ⟨fun v0 hv0 => ?_, ih hpw.2⟩
          obtain ⟨it', hit', hveq⟩ := List.mem_filterMap.mp hv0
          cases it' with
          | ob _ _ _ => simp at hveq
          | wd v1 =>
            simp only [Option.some.injEq] at hveq
            rcases hveq with rfl
            have := hpw.1 (.wd v1) hit'; simp only [Item.hi, Item.lo] at this; omega
    exact haux hB_pw
  have hI_words_deg_sum : ((words I.hist.work).map (·.deg)).sum ≤ D_src := by
    have hkDeg : D_src = I.recd.base.kDeg := by
      change P5.total (s'.degree p.R) = _
      rw [← hI_udeg]; exact hfrom.1
    rw [hkDeg]
    have hstretch : D4.stretch I.hist = B.stretch := by
      rw [hI_hist]
      change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
      rw [List.dropLast_concat]; unfold SC.Phi.words; simp [List.filterMap_map]
    have hterm_eq : D4.terminal I.hist = B.terminal := by
      rw [hI_hist]; change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _; simp
    have hwords_eq : words I.hist.work =
        B.stretch ++ (match B.terminal with | .wd u => [u] | .ob _ _ _ => []) := by
      rw [hI_hist]
      change words (B.stretch.map Item.wd ++ [B.terminal]) = _
      rw [words_append]; unfold words; cases B.terminal <;> simp [List.filterMap_map]
    rw [hwords_eq, IRec.kDeg, hI_str, hI_term, hstretch, hterm_eq, List.map_append, List.sum_append,
      List.map_map]
    cases B.terminal with
    | wd u => simp [D4.termRec, Function.comp_def]
    | ob _ _ _ => simp [D4.termRec, Function.comp_def]
  have hI_words_len : (words I.hist.work).length ≤ I.cost := by
    have hrow_ge : (words I.hist.work).length ≤ I.recd.base.rows.length := by
      unfold D4.decorate at hc_dec
      obtain ⟨fs, hfs, hc_dec⟩ := List.mem_flatMap.mp hc_dec
      obtain ⟨gs, hgs, he⟩ := List.mem_filterMap.mp hc_dec
      dsimp only at he
      split at he
      swap
      · contradiction
      cases he
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
      have prod_mem : ∀ {α β : Type} {xs : List α} {ys : List β} {f : α → List β} {y : β},
          ys ∈ D4.product (xs.map f) → y ∈ ys → ∃ a ∈ xs, y ∈ f a := by
        intro α β xs ys f y hprod hy
        induction xs generalizing ys with
        | nil => simp [D4.product] at hprod; subst hprod; simp at hy
        | cons x₀ xs ih =>
          rw [List.map_cons, D4.product] at hprod
          obtain ⟨b₀, hb₀, hprod⟩ := List.mem_flatMap.mp hprod
          obtain ⟨tl, htl, rfl⟩ := List.mem_map.mp hprod
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨x₀, List.mem_cons_self, hb₀⟩
          · obtain ⟨a₀, ha₀, hy₀⟩ := ih htl hy
            exact ⟨a₀, List.mem_cons_of_mem _ ha₀, hy₀⟩
      have plen : ∀ {α : Type} {xs : List (List α)} {ys : List α},
          ys ∈ D4.product xs → ys.length = xs.length := by
        intro α xs ys hp
        induction xs generalizing ys with
        | nil => simp [D4.product] at hp; simp [hp]
        | cons a xs ih =>
          rw [D4.product] at hp
          obtain ⟨u, -, hp⟩ := List.mem_flatMap.mp hp
          obtain ⟨us, hus, rfl⟩ := List.mem_map.mp hp
          simp [ih hus]
      obtain ⟨F, hF, hGF⟩ := prod_mem hgs hG
      obtain ⟨r_loc, hr_loc, hFr⟩ := prod_mem hfs hF
      obtain ⟨B', -, rfl⟩ := List.mem_map.mp hr_loc
      obtain ⟨us, hus, rfl⟩ := List.mem_map.mp hGF
      obtain ⟨s₀, -, hs₀⟩ := List.mem_flatMap.mp hFr
      obtain ⟨front, hfront, hs₀⟩ := List.mem_flatMap.mp hs₀
      obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hs₀
      have hlen_us : us.length = (front ++ back).length := by
        have h1 := plen hus
        simp only [List.length_map, D4.rows, D4.project] at h1
        have hzip : ((front ++ back).map Prod.fst).zip ((front ++ back).map Prod.snd) = front ++ back := by
          induction (front ++ back) with
          | nil => rfl
          | cons q qs ih => simp [ih]
        rw [hzip] at h1
        exact h1
      have hfront_len : front.length = B'.stretch.length := by
        rw [plen hfront, D4.stopMenus, List.length_map, List.length_zip]
        have hstr' : D4.stretch (D4.restrictTo g p.R a B') = B'.stretch := by
          change SC.Phi.words (B'.stretch.map Item.wd ++ [B'.terminal]).dropLast = _
          rw [List.dropLast_concat]; unfold SC.Phi.words; simp [List.filterMap_map]
        simp only [D4.skeleton, List.length_map, hstr', List.length_append, List.length_tail,
          List.length_singleton]
        omega
      have hback_len : (match B'.terminal with | .wd _ => 1 | .ob _ _ _ => 0) ≤ back.length := by
        have hterm' : D4.terminal (D4.restrictTo g p.R a B') = B'.terminal := by
          change (B'.stretch.map Item.wd ++ [B'.terminal]).getLast?.getD _ = _; simp
        unfold D4.terminalRows at hback
        rw [hterm'] at hback
        cases ht : B'.terminal with
        | ob _ _ _ => simp
        | wd u =>
          rw [ht] at hback
          dsimp only at hback
          split at hback
          · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hback; simp
          · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hback; simp
          · obtain ⟨q, -, hback⟩ := List.mem_flatMap.mp hback
            obtain ⟨v, -, he'⟩ := List.mem_filterMap.mp hback
            split at he'
            · cases he'; simp
            · contradiction
          · contradiction
      have hwords_B' : (words (D4.restrictTo g p.R a B').work).length =
          B'.stretch.length + match B'.terminal with | .wd _ => 1 | .ob _ _ _ => 0 := by
        change (words (B'.stretch.map Item.wd ++ [B'.terminal])).length = _
        rw [words_append]; unfold words; cases B'.terminal <;> simp [List.filterMap_map]
      change (words (D4.restrictTo g p.R a B').work).length ≤ (us.map Prod.fst).length
      rw [hwords_B', List.length_map, hlen_us, List.length_append, hfront_len]
      omega
    rw [hI_cost]; unfold IRec.cost; omega
  -- 3. Bound initial layer `initL` and apply `invL_fold` to `hloc`.
  let P_loc := insert 0 (insert x.t (D4.blockers I.hist))
  have hP_loc_le : ∀ j ∈ D2.support p.R s' ∪ P_loc, j ≤ x.t := by
    intro j hj
    rcases mem_union.mp hj with hjU | hjP
    · have hU_sub : D2.support p.R s' ⊆ D2.support p.R a.src := by
        rw [hs'_eq]
        intro y hy
        have hneed_sub : (D4.restrictSource a.src B.span).need ⊆ a.src.need := by
          obtain ⟨pin, f, e, v, C, ha_eq, -, -⟩ := source_mem ha_src
          intro i hi
          rw [ha_eq] at hi ⊢
          simp only [D4.restrictSource, D2.row_source] at hi
          simp only [D2.source, D2.requested, mem_union, mem_biUnion, mem_univ, true_and] at hi ⊢
          rcases hi with (h0 | ⟨k, hk⟩) | ⟨k, hk⟩
          · left; left; unfold D2.optional at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
          · left; right; refine ⟨k, ?_⟩
            split_ifs at hk with hin
            · have hbe : (decide ((D2.branch (e k) (v k))[0]? = some 1),
                  decide ((D2.branch (e k) (v k))[1]? = some 1)) = e k := by
                rcases e k with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
              simpa [D2.branch, hbe] using hk
            · simp [D2.armNeed] at hk
          · right; refine ⟨k, ?_⟩
            split_ifs at hk with hin
            · exact hk
            · simp [D2.sideNeed] at hk
        have hraw_sub : D2.raw p.R (D4.restrictSource a.src B.span) ⊆ D2.raw p.R a.src := by
          intro q hq
          obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hq
          exact mem_biUnion.mpr ⟨i, hneed_sub hi, hqi⟩
        simp only [D2.support, mem_union] at hy ⊢
        rcases hy with ((h0 | hraw) | harm) | hside
        · left; left; left
          simp only [D4.restrictSource, D2.source, D2.optional] at h0 ⊢
          split_ifs at h0 ⊢ <;> simp_all
        · left; left; right
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hraw
          exact mem_image_of_mem _ (hraw_sub hq)
        · left; right
          obtain ⟨k, -, hk⟩ := mem_biUnion.mp harm
          simp only [D4.restrictSource, D2.source] at hk
          split_ifs at hk with hin
          · exact mem_biUnion.mpr ⟨k, mem_univ _, hk⟩
          · simp [D2.armSites] at hk
        · right
          obtain ⟨k, -, hk⟩ := mem_biUnion.mp hside
          simp only [D4.restrictSource, D2.row_source] at hk
          by_cases hin : D4.inside B.span k.val = true
          · simp only [hin, ↓reduceIte] at hk
            exact mem_biUnion.mpr ⟨k, mem_univ _, hk⟩
          · simp [hin, D2.labels, D2.selected] at hk
      exact support_bound ha_src j (hU_sub hjU)
    · simp only [P_loc, mem_insert] at hjP
      rcases hjP with rfl | rfl | hjB
      · exact Nat.zero_le _
      · exact le_rfl
      · rw [hI_hist] at hjB
        have hbl_sub : D4.blockers (D4.restrictTo g p.R a B) =
            (D4.blockers a).filter fun i => D4.inside B.span i := by
          generalize hPsub : ((D4.blockers a).filter fun i => D4.inside B.span i) = P_sub
          have hlen_card : P_sub.sort.length = P_sub.card := Finset.length_sort _
          change (((D4.boundary g (D4.blockers a) B.span _ x.t).drop 3).take
            ((D4.boundary g (D4.blockers a) B.span _ x.t)[2]?.getD 0)).toFinset = P_sub
          unfold D4.boundary
          dsimp only
          rw [hPsub]
          simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.append_assoc]
          rw [List.take_left' hlen_card]
          ext i; simp
        rw [hbl_sub, mem_filter] at hjB
        have hba : D4.blockers a = insert 0 (insert x.t (permanents x.P w)) := by
          have haux : ∀ n {a' : Replay d x.t}, a' ∈ layer L₀ p x w n →
              a'.boundary = (D2.beginReplay g p.R (permanents x.P w) a'.src).boundary := by
            intro n; induction n with
            | zero => intro a' ha'; obtain ⟨s₀, -, rfl⟩ := List.mem_map.mp ha'; rfl
            | succ n ih =>
              intro a' ha'; rw [layer_succ] at ha'
              obtain ⟨old, hold, hred⟩ := List.mem_flatMap.mp ha'
              unfold reduce at hred; split at hred
              · obtain ⟨⟨b₀, idx⟩, -, rfl⟩ := List.mem_map.mp hred
                change old.boundary = (D2.beginReplay g p.R (permanents x.P w) old.src).boundary
                exact ih hold
              · rw [List.mem_singleton.mp hred]; exact ih hold
          have hbd := haux _ ha
          unfold D4.blockers
          rw [hbd]
          let P₀ := insert 0 (insert x.t (permanents x.P w))
          change ((([0, x.t, P₀.card] ++ P₀.sort ++ _).drop 3).take
            (([0, x.t, P₀.card] ++ P₀.sort ++ _)[2]?.getD 0)).toFinset = P₀
          simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.append_assoc]
          rw [List.take_left' (Finset.length_sort _)]
          ext i; simp
        have hjP0 := hjB.1
        rw [hba, mem_insert, mem_insert] at hjP0
        rcases hjP0 with rfl | rfl | hjP0
        · exact Nat.zero_le _
        · exact le_rfl
        · exact P3.perm_bound x w j hjP0
  have hD_init_le : ((words initL.work).map (·.deg)).sum ≤ D_src := by
    let sp := D2.spans g x.t (D2.support p.R s' ∪ P_loc)
    have hpw_sp : sp.Pairwise (fun u v => u.2 < v.1) :=
      (P4.apart_spans g x.t _ hP_loc_le).imp fun h' => by unfold P4.Apart at h'; omega
    have hpw_ws_aux : ∀ (sp' : List D2.Span), sp'.Pairwise (fun u v => u.2 < v.1) →
        ((words (sp'.map (D2.item p.R s' P_loc))).map fun u => (u.s, u.e)).Pairwise (fun u v => u.2 < v.1) := by
      intro sp' hpw_sp'
      induction sp' with
      | nil => simp [words]
      | cons z sp' ih =>
        rw [List.pairwise_cons] at hpw_sp'
        simp only [List.map_cons]
        unfold D2.item
        split_ifs with hd_z
        · simp only [words, List.filterMap_cons, List.map_cons, List.pairwise_cons]
          refine ⟨fun q hq => ?_, ih hpw_sp'.2⟩
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
          obtain ⟨it, hit, hueq⟩ := List.mem_filterMap.mp hu
          obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hit
          split_ifs at hueq with hd_z'
          simp only [Option.some.injEq] at hueq; subst hueq
          exact hpw_sp'.1 z' hz'
        · simp only [words, List.filterMap_cons]; exact ih hpw_sp'.2
    have hpw_ws : ((words initL.work).map fun u => (u.s, u.e)).Pairwise (fun u v => u.2 < v.1) :=
      hpw_ws_aux sp hpw_sp
    have hdeg_eq : ∀ u ∈ words initL.work,
        u.deg = ((D2.raw p.R s').filter (fun q => q - p.R ∈ Icc u.s u.e)).card +
          ∑ k ∈ univ.filter (fun k : Fin x.t => k.val ∈ Icc u.s u.e), (D2.axisLabels (D2.row s' k) false).card +
          ∑ k ∈ univ.filter (fun k : Fin x.t => k.val ∈ Icc u.s u.e), (D2.axisLabels (D2.row s' k) true).card := by
      intro u hu
      obtain ⟨it, hit, hueq⟩ := List.mem_filterMap.mp hu
      obtain ⟨z', -, rfl⟩ := List.mem_map.mp hit
      unfold D2.item at hueq
      split_ifs at hueq
      simp only [Option.some.injEq] at hueq; subst hueq; rfl
    have hadd3 : ∀ (l' : List (WWord d)) (f₁ f₂ f₃ : WWord d → ℕ),
        (l'.map fun u => f₁ u + f₂ u + f₃ u).sum = (l'.map f₁).sum + (l'.map f₂).sum + (l'.map f₃).sum := by
      intro l' f₁ f₂ f₃; induction l' <;> simp_all <;> omega
    have hsplit : ((words initL.work).map (·.deg)).sum =
        (((words initL.work).map fun u => (u.s, u.e)).map fun z =>
          ∑ _q ∈ (D2.raw p.R s').filter (fun q => q - p.R ∈ Icc z.1 z.2), 1).sum +
        (((words initL.work).map fun u => (u.s, u.e)).map fun z =>
          ∑ k ∈ univ.filter (fun k : Fin x.t => k.val ∈ Icc z.1 z.2),
            (D2.axisLabels (D2.row s' k) false).card).sum +
        (((words initL.work).map fun u => (u.s, u.e)).map fun z =>
          ∑ k ∈ univ.filter (fun k : Fin x.t => k.val ∈ Icc z.1 z.2),
            (D2.axisLabels (D2.row s' k) true).card).sum := by
      rw [List.map_congr_left hdeg_eq, hadd3]
      simp only [List.map_map, Function.comp_def, sum_const, smul_eq_mul, mul_one]
    rw [hsplit]
    have h1 := sum_disjoint_filter_le hpw_ws (D2.raw p.R s') (fun q => q - p.R) (fun _ => 1)
    have h2 := sum_disjoint_filter_le hpw_ws (univ : Finset (Fin x.t)) Fin.val
      (fun k => (D2.axisLabels (D2.row s' k) false).card)
    have h3 := sum_disjoint_filter_le hpw_ws (univ : Finset (Fin x.t)) Fin.val
      (fun k => (D2.axisLabels (D2.row s' k) true).card)
    have h1' : (((words initL.work).map fun u => (u.s, u.e)).map fun z =>
        ∑ _q ∈ (D2.raw p.R s').filter (fun q => q - p.R ∈ Icc z.1 z.2), 1).sum ≤
        (D2.raw p.R s').card := by simpa [sum_const] using h1
    have h2' : (((words initL.work).map fun u => (u.s, u.e)).map fun z =>
        ∑ k ∈ univ.filter (fun k : Fin x.t => k.val ∈ Icc z.1 z.2),
          (D2.axisLabels (D2.row s' k) false).card).sum ≤ s'.xdegree := by
      refine h2.trans (le_of_eq ?_)
      simp only [s', hs'_eq, D4.restrictSource, D2.row_source]; rfl
    have h3' : (((words initL.work).map fun u => (u.s, u.e)).map fun z =>
        ∑ k ∈ univ.filter (fun k : Fin x.t => k.val ∈ Icc z.1 z.2),
          (D2.axisLabels (D2.row s' k) true).card).sum ≤ s'.wdegree := by
      refine h3.trans (le_of_eq ?_)
      simp only [s', hs'_eq, D4.restrictSource, D2.row_source]; rfl
    change _ ≤ (D2.raw p.R s').card + s'.xdegree + s'.wdegree
    omega
  let F0 : ℝ := (if s'.initial = true then 2 else 1) * (4 : ℝ) ^ (d * (2 * D_src))
  have hF0_nn : 0 ≤ F0 := by unfold F0; split_ifs <;> positivity
  have hinit_inv : InvL initL F0 initL 0 := by
    refine ⟨?_, fun _ => Or.inr rfl, by simp, ?_⟩
    · intro u hu
      obtain ⟨a₀, ha₀, hiteq⟩ := List.mem_map.mp hu
      unfold D2.item at hiteq
      split_ifs at hiteq with hdisj
      obtain rfl := Item.wd.inj hiteq
      obtain ⟨hdeg_pos, ha1_ne0, hused_a₀⟩ :=
        freeWord_deg_pos_and_used ha_src hr B.span P_loc (mem_insert_self ..) (hs'_eq ▸ ha₀) hdisj
      refine ⟨by simpa [s', hs'_eq] using hdeg_pos, fun σ' hσ' => ?_⟩
      have htab := initialTable_le hd Q s' hcen (D3.draw w ρ) a₀
        (keptSides (D2.freeWord p.R s' a₀).st) (keptForward (D2.freeWord p.R s' a₀).st) hσ'
      have h0 : ¬ (a₀.1 = 0 ∧ s'.initial = true) := fun h' => ha1_ne0 h'.1
      rw [if_neg h0, one_mul] at htab
      have hks_len : (keptSides (D2.freeWord p.R s' a₀).st).length ≤ 1 := by
        unfold D2.freeWord D2.lastState
        dsimp only
        split_ifs <;> simp [keptSides]
      have h4 : (4 : ℝ) ^ (keptSides (D2.freeWord p.R s' a₀).st).length *
          (4 : ℝ) ^ (d * (univ.filter fun k : Fin x.t => k.val ∈ Icc a₀.1 a₀.2 ∧ Used s' k).card) ≤
          B0 d ^ (2 * (D2.freeWord p.R s' a₀).deg) := by
        unfold B0
        rw [← pow_add, ← pow_mul]
        refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) ?_
        have hused_a₀' : (univ.filter fun k : Fin x.t => k.val ∈ Icc a₀.1 a₀.2 ∧ Used s' k).card ≤
            2 * (D2.freeWord p.R s' a₀).deg := by simpa [s', hs'_eq] using hused_a₀
        have : d * (univ.filter fun k : Fin x.t => k.val ∈ Icc a₀.1 a₀.2 ∧ Used s' k).card ≤
            d * (2 * (D2.freeWord p.R s' a₀).deg) := Nat.mul_le_mul_left d hused_a₀'
        have h1d : 1 ≤ (D2.freeWord p.R s' a₀).deg := by simpa [s', hs'_eq] using hdeg_pos
        nlinarith
      refine htab.trans (h4.trans ?_)
      exact le_mul_of_one_le_right (by have := zero_le_one.trans (B0_ge_one d); positivity)
        (one_le_pow₀ (stepCap_one hd))
    · intro σ' hσ'
      simp only [Nat.mul_zero, pow_zero, mul_one]
      have hpw_f : ((I.hist.fixed.map fun z => (z, ([] : List (Side d)), ([] : List (ℕ × FM)))).map Prod.fst).Pairwise
          (fun u v => u.2 < v.1) := by
        rw [List.map_map]
        simpa [Function.comp_def] using hI_fixed_pw
      have hf := prod_disjoint_initialTable_le hd Q s' hcen (D3.draw w ρ)
        (I.hist.fixed.map fun z => (z, [], [])) hpw_f hσ'
      have hmap : (initL.frozen.map fun z => z.2 σ') =
          ((I.hist.fixed.map fun z => (z, [], [])).map fun q =>
            initialTable Q s' (D3.draw w ρ) q.1 q.2.1 q.2.2 σ') := by
        simp only [initL, D3.initial, initR, D2.beginReplay, List.map_map]; rfl
      rw [hmap]
      refine hf.trans ?_
      have hlen0 : ((I.hist.fixed.map fun z => (z, ([] : List (Side d)), ([] : List (ℕ × FM)))).map
          fun q => q.2.1.length).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; obtain ⟨_, h', rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'; rfl
      rw [hlen0, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
        (Nat.mul_le_mul_left d hused_le)) (by split_ifs <;> norm_num)
  obtain ⟨ud, hInv⟩ := invL_fold hd hF0_nn hinit_inv hloc
  have hud_le : ud ≤ D_src := (Nat.le_add_right ud _).trans (hInv.degSum.trans hD_init_le)
  -- 4. Bound `D9.evaluate I.hist l σ`.
  by_cases hcost0 : I.cost = 0
  · have hD0 : D_src = 0 := by omega
    have hud0 : ud = 0 := by omega
    have hlen0 : (words I.hist.work).length = 0 := by omega
    have hwords_nil : words I.hist.work = [] := List.eq_nil_of_length_eq_zero hlen0
    have hinit_false : s'.initial = false := by
      by_contra htr
      have htr' : s'.initial = true := by simpa using htr
      have h0need : 0 ∈ s'.need := by
        simp only [s', hs'_eq, D4.restrictSource, D2.source, D2.requested, D2.optional] at htr' ⊢
        exact mem_union_left _ (mem_union_left _ (by rw [if_pos htr']; exact mem_singleton_self 0))
      have hraw_pos : 1 ≤ (D2.raw p.R s').card :=
        card_pos.mpr ⟨0, mem_biUnion.mpr ⟨0, h0need, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩⟩
      have : 1 ≤ D_src := by
        change 1 ≤ (D2.raw p.R s').card + s'.xdegree + s'.wdegree
        omega
      omega
    rw [hcost0, pow_zero]
    unfold D9.evaluate
    rw [hwords_nil, List.map_nil, List.prod_nil, one_mul]
    have hf := hInv.froz σ hσ
    simp only [hud0, F0, hD0, hinit_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero,
      pow_zero, mul_one] at hf
    exact hf
  · have hcost_pos : 1 ≤ I.cost := by omega
    have hB0_1 := B0_ge_one d
    have hB0_0 : 0 ≤ B0 d := zero_le_one.trans hB0_1
    have hS1 := stepCap_one hd
    have hS0 : 0 ≤ stepCap d := zero_le_one.trans hS1
    let kept := (words I.hist.work).filter fun u => decide (Bounded (l.free u) (capWord u))
    let orig := (words I.hist.work).filter fun u => !decide (Bounded (l.free u) (capWord u))
    have hsplit_prod : |((words I.hist.work).map fun u => l.free u σ).prod| =
        |(kept.map fun u => l.free u σ).prod| * |(orig.map fun u => l.free u σ).prod| := by
      have haux : ∀ (ws : List (WWord d)) (p_b : WWord d → Bool),
          |(ws.map fun u => l.free u σ).prod| =
          |((ws.filter p_b).map fun u => l.free u σ).prod| *
          |((ws.filter fun u => !p_b u).map fun u => l.free u σ).prod| := by
        intro ws p_b
        induction ws with
        | nil => simp
        | cons u ws ih =>
          cases hp : p_b u <;> simp [hp, ih, abs_mul] <;> ring
      exact haux (words I.hist.work) _
    have hkept_le : |(kept.map fun u => l.free u σ).prod| ≤
        B0 d ^ (2 * D_src) * stepCap d ^ (2 * D_src + I.cost) := by
      have hdeg_k : (kept.map (·.deg)).sum ≤ D_src :=
        (List.Sublist.sum_le_sum ((List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)).trans
          hI_words_deg_sum
      have hlen_k : kept.length ≤ I.cost := (List.filter_sublist.length_le).trans hI_words_len
      have hall_k : ∀ u ∈ kept, |l.free u σ| ≤ B0 d ^ (2 * u.deg) * stepCap d ^ (2 * u.deg + 1) := by
        intro u hu
        have hb : Bounded (l.free u) (capWord u) := of_decide_eq_true (List.mem_filter.mp hu).2
        refine (hb σ hσ).trans ?_
        unfold capWord
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 ?_) (pow_nonneg hB0_0 _)
        unfold stages; split <;> omega
      have hprod_aux : ∀ (ws : List (WWord d)),
          (∀ u ∈ ws, |l.free u σ| ≤ B0 d ^ (2 * u.deg) * stepCap d ^ (2 * u.deg + 1)) →
          |(ws.map fun u => l.free u σ).prod| ≤
            B0 d ^ (2 * (ws.map (·.deg)).sum) * stepCap d ^ (2 * (ws.map (·.deg)).sum + ws.length) := by
        intro ws hws
        induction ws with
        | nil => simp
        | cons u us ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, abs_mul]
          have h1 := hws u List.mem_cons_self
          have h2 := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
          refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
          rw [show 2 * (u.deg + (us.map (·.deg)).sum) + (us.length + 1) =
              (2 * u.deg + 1) + (2 * (us.map (·.deg)).sum + us.length) by omega,
            show 2 * (u.deg + (us.map (·.deg)).sum) = 2 * u.deg + 2 * (us.map (·.deg)).sum by omega,
            pow_add, pow_add]
          ring
      exact (hprod_aux kept hall_k).trans (mul_le_mul (pow_le_pow_right₀ hB0_1 (Nat.mul_le_mul_left 2 hdeg_k))
        (pow_le_pow_right₀ hS1 (by omega)) (by positivity) (by positivity))
    have horig_le : |(orig.map fun u => l.free u σ).prod| ≤
        2 * (4 : ℝ) ^ (2 * I.cost) * (4 : ℝ) ^ (d * (2 * D_src)) := by
      have hmap_orig : orig.map (fun u => l.free u σ) =
          (orig.map fun u => ((u.s, u.e), keptSides u.st, keptForward u.st)).map fun q =>
            initialTable Q s' (D3.draw w ρ) q.1 q.2.1 q.2.2 σ := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        have hnb : ¬ Bounded (l.free u) (capWord u) := by
          have := (List.mem_filter.mp hu).2; simpa using this
        have heq := (hInv.allFree u).resolve_left hnb
        rw [heq]; rfl
      have hpw_orig : ((orig.map fun u => ((u.s, u.e), keptSides u.st, keptForward u.st)).map Prod.fst).Pairwise
          (fun u v => u.2 < v.1) := by
        rw [List.map_map]
        exact hI_words_pw.sublist ((List.filter_sublist).map _)
      rw [hmap_orig]
      refine (prod_disjoint_initialTable_le hd Q s' hcen (D3.draw w ρ) _ hpw_orig hσ).trans ?_
      have h2_if : (if s'.initial = true then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
      have hks_sum : ((orig.map fun u => ((u.s, u.e), keptSides u.st, keptForward u.st)).map
          fun q => q.2.1.length).sum ≤ 2 * I.cost := by
        rw [List.map_map]
        have hle2 : ∀ u : WWord d, (keptSides u.st).length ≤ 2 := fun u => by
          cases u.st <;> simp [keptSides]
        have hsum_le : (orig.map fun u => (keptSides u.st).length).sum ≤ 2 * orig.length := by
          clear hmap_orig hpw_orig
          induction orig with
          | nil => simp
          | cons u us ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have := hle2 u; omega
        exact hsum_le.trans (Nat.mul_le_mul_left 2 ((List.filter_sublist.length_le).trans hI_words_len))
      exact mul_le_mul (mul_le_mul h2_if (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hks_sum)
        (by positivity) (by norm_num))
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.mul_le_mul_left d hused_le))
        (by positivity) (by positivity)
    have hfroz_le : |(l.frozen.map fun z => z.2 σ).prod| ≤
        2 * (4 : ℝ) ^ (d * (2 * D_src)) * B0 d ^ (2 * D_src) * stepCap d ^ (3 * D_src) := by
      refine (hInv.froz σ hσ).trans ?_
      have hF0_le : F0 ≤ 2 * (4 : ℝ) ^ (d * (2 * D_src)) := by
        unfold F0; exact mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
      exact mul_le_mul (mul_le_mul hF0_le (pow_le_pow_right₀ hB0_1 (Nat.mul_le_mul_left 2 hud_le))
        (by positivity) (by positivity))
        (pow_le_pow_right₀ hS1 (Nat.mul_le_mul_left 3 hud_le)) (by positivity) (by positivity)
    have h4_le_B0 : (4 : ℝ) ^ (2 * I.cost) * (4 : ℝ) ^ (d * (2 * D_src)) * (4 : ℝ) ^ (d * (2 * D_src)) ≤
        B0 d ^ (5 * I.cost) := by
      unfold B0
      rw [← pow_add, ← pow_add, ← pow_mul]
      refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) ?_
      have : d * (2 * D_src) ≤ d * (2 * I.cost) := Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2 hD_src_le)
      nlinarith
    have heval_le : |D9.evaluate I.hist l σ| ≤ (4 * B0 d ^ 9 * stepCap d ^ 6) ^ I.cost := by
      unfold D9.evaluate
      rw [abs_mul, hsplit_prod]
      have h1 := mul_le_mul (mul_le_mul hkept_le horig_le (abs_nonneg _) (by positivity))
        hfroz_le (abs_nonneg _) (by positivity)
      have hrearr : (B0 d ^ (2 * D_src) * stepCap d ^ (2 * D_src + I.cost)) *
          (2 * (4 : ℝ) ^ (2 * I.cost) * (4 : ℝ) ^ (d * (2 * D_src))) *
          (2 * (4 : ℝ) ^ (d * (2 * D_src)) * B0 d ^ (2 * D_src) * stepCap d ^ (3 * D_src)) =
          4 * ((4 : ℝ) ^ (2 * I.cost) * (4 : ℝ) ^ (d * (2 * D_src)) * (4 : ℝ) ^ (d * (2 * D_src))) *
            B0 d ^ (4 * D_src) * stepCap d ^ (5 * D_src + I.cost) := by
        rw [show 4 * D_src = 2 * D_src + 2 * D_src by omega,
          show 5 * D_src + I.cost = (2 * D_src + I.cost) + 3 * D_src by omega, pow_add, pow_add]; ring
      rw [hrearr] at h1
      have h2 : 4 * ((4 : ℝ) ^ (2 * I.cost) * (4 : ℝ) ^ (d * (2 * D_src)) * (4 : ℝ) ^ (d * (2 * D_src))) *
          B0 d ^ (4 * D_src) * stepCap d ^ (5 * D_src + I.cost) ≤
          4 * B0 d ^ (9 * I.cost) * stepCap d ^ (6 * I.cost) := by
        have hB4 : B0 d ^ (4 * D_src) ≤ B0 d ^ (4 * I.cost) :=
          pow_le_pow_right₀ hB0_1 (Nat.mul_le_mul_left 4 hD_src_le)
        have hS6 : stepCap d ^ (5 * D_src + I.cost) ≤ stepCap d ^ (6 * I.cost) :=
          pow_le_pow_right₀ hS1 (by omega)
        calc _ ≤ 4 * B0 d ^ (5 * I.cost) * B0 d ^ (4 * I.cost) * stepCap d ^ (6 * I.cost) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h4_le_B0 (by norm_num)) hB4
                (by positivity) (by positivity)) hS6 (by positivity) (by positivity)
          _ = 4 * B0 d ^ (9 * I.cost) * stepCap d ^ (6 * I.cost) := by
              rw [show 9 * I.cost = 5 * I.cost + 4 * I.cost by omega, pow_add]; ring
      refine h1.trans (h2.trans ?_)
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) (by positivity)) (by positivity)
    refine heval_le.trans (pow_le_pow_left₀ (by positivity) ?_ I.cost)
    have hA18 : 18 ≤ Budget.base hd ε h := Budget.eighteen hd ε h
    have hA1 : 1 ≤ Budget.base hd ε h := Budget.base_one hd ε h
    have hA0 : 0 ≤ Budget.base hd ε h := zero_le_one.trans hA1
    have h4A : (4 : ℝ) ≤ Budget.base hd ε h := by linarith
    have hB0_A : B0 d ≤ Budget.base hd ε h ^ (d + 1) :=
      pow_le_pow_left₀ (by norm_num) h4A (d + 1)
    have hS_A : stepCap d ≤ Budget.base hd ε h ^ 7 := stepCap_le_base_pow hd ε h
    calc (4 : ℝ) * B0 d ^ 9 * stepCap d ^ 6
        ≤ Budget.base hd ε h * (Budget.base hd ε h ^ (d + 1)) ^ 9 * (Budget.base hd ε h ^ 7) ^ 6 :=
          mul_le_mul (mul_le_mul h4A (pow_le_pow_left₀ hB0_0 hB0_A 9) (by positivity) hA0)
            (pow_le_pow_left₀ hS0 hS_A 6) (by positivity) (by positivity)
      _ = Budget.base hd ε h ^ (9 * d + 52) := by
          rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ Budget.allowance hd ε h := by
          unfold Budget.allowance
          exact pow_le_pow_right₀ hA1 (contour_ge_tables hd ε)

end Tables
end CritFPTAS.CA1V2J.P25.altAgy
end
