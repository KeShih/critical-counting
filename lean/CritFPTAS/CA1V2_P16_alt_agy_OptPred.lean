import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P16_Forecast
import CritFPTAS.CA1V2_P21_ClassD
import CritFPTAS.CA1V2_P16_alt_agyR2_Rows

/-!
# CA-1 v2, P16 (`altAgy`). Zero-Drift Predictable Policy for the Optional Gas (`OptPred`)

Constructs the exact zero-drift predictable policy `rPred : Predict.Input hd Q ε h p x` on
single-part predictable optional placements (`finals L₀ p x ∅`) and establishes:

1. **Prefix & view congruence** (`history_slotL_eq`, `bareVtx_congr_of_slots`,
   `observed_reference_view`, `multiplier_eq_slotMul`, `linear_eq_sum_slotMul`):
   `Predict.history` agrees with `w` on slots `< j` and `bareVtx` up to `j`;
   `D6.observed (Predict.reference (Score.view η)) = D6.observed η` identically; and
   `D8.multiplier` on directional `.CD j` terminals equals `SCB25.slotMul` verbatim.
2. **Predictable optional parts (`isPredRow`, `isPredPart`) and exact structure**:
   - `copies_scalar_of_isOpt`: `Copies.scalar` on any optional placement is independent of `w, θ`.
   - `replay_empty_classD_const`: `D9.replay` on single-block `.D` parts from `finals L₀ p x ∅`
     is constant in `w` and `η` (via `CA1V2_P21_ClassD`).
   - Exact row decomposition (`pred_part_structure`), `rawExactNoMul` multiplier factorization,
     and prefix-locality of `D4.decorate`, `D8.coverFactor`, `.fore` `.static`/`.n16A`
     `unitBefore`, and `.stop` `.static` `unitBefore`.
3. **Zero-drift predictor `rPred` and exact permanent-collision discrepancy**
   (`emptyPredPlaced`, `rPred`, `linear_rPred_eq`, `predOptComps_sub_linear_rPred`):
   - `P16.linear (rPred (Score.view η) a u z v) w = (∑ xI ∈ emptyPredPlaced w, rawExact [xI.2]).re`.
   - `(∑ γ ∈ predOptComps, cutOptW γ).re - P16.linear (rPred ...) w` equals minus the real part
     of the sum over `emptyPredPlaced w` failing `D4.obstacles (permanents x.P w)` (zero drift,
     zero sample-view discrepancy).
4. **4-way partition of `CutOptComp`** (`optComp_sum_partition`):
   splits `∑ γ : CutOptComp, cutOptW γ` into `predOptComps`, `n16EOptComps`, `u4EOptComps`,
   and `shortOrMultiOptComps`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Prefix geometry, `Predict.history`, `Score.view`, and `linIncB` / `slotMul` -/

section PrefixAndLinear
variable {d m t : ℕ}

lemma slotL_eq_rawSlot (ℓ : Letter d) : slotL ℓ = rawSlot ℓ := rfl

lemma history_slotL_eq (hd : 2 ≤ d) (w : Word d t) (j : ℕ) (hj : j ≤ t)
    (k : Fin t) (hk : k.val < j) :
    slotL (letterAt (Predict.history hd t (((wordToList w).take j).map rawSlot)) k) =
      slotL (letterAt w k) := by
  have hlen : (((wordToList w).take j).map rawSlot).length = j := by
    rw [List.length_map, List.length_take, wordToList_length, min_eq_left hj]
  have hk_lt : k.val < (((wordToList w).take j).map rawSlot).length := by omega
  unfold letterAt Predict.history
  simp only [Fin.rev_rev]
  rw [List.getElem?_eq_getElem hk_lt]
  simp only [Option.getD_some, List.getElem_map, List.getElem_take, slotL, Equiv.refl_apply]
  simp only [wordToList, List.getElem_map, List.getElem_finRange]
  rfl

lemma bareStep_congr_slot {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (bs : BareState V) {ℓ₁ ℓ₂ : Letter d} (h : slotL ℓ₁ = slotL ℓ₂) :
    P.bareStep bs ℓ₁ = P.bareStep bs ℓ₂ := by
  have h' : ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2 := h
  unfold DirectedProblem.bareStep
  rw [h']

lemma bareRun_wordPref_congr {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {w w' : Word d t} {n : ℕ} (hn : n ≤ t)
    (h : ∀ k : Fin t, k.val < n → slotL (letterAt w k) = slotL (letterAt w' k)) :
    ∀ m (hm : m ≤ n),
      P.bareRun (SCB25.wordPref w m (hm.trans hn)) =
        P.bareRun (SCB25.wordPref w' m (hm.trans hn)) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [SCB25.wordPref_zero, SCB25.wordPref_zero]
  | succ m ih =>
    intro hm
    have hm' : m + 1 ≤ t := hm.trans hn
    rw [SCB25.wordPref_succ w m hm', SCB25.wordPref_succ w' m hm']
    simp only [DirectedProblem.bareRun]
    have htail : ∀ u : Word d t,
        Fin.tail (ext (SCB25.wordPref u m (by omega)) (letterAt u ⟨m, by omega⟩)) =
          SCB25.wordPref u m (by omega) := fun _ => by funext i; rfl
    have hhead : ∀ u : Word d t,
        ext (SCB25.wordPref u m (by omega)) (letterAt u ⟨m, by omega⟩) 0 =
          letterAt u ⟨m, by omega⟩ := fun _ => rfl
    rw [htail w, htail w', hhead w, hhead w', ih (Nat.le_of_succ_le hm)]
    cases P.bareRun (SCB25.wordPref w' m (by omega)) with
    | none => rfl
    | some bs =>
      simp only [Option.bind_some]
      exact bareStep_congr_slot P bs (h ⟨m, by omega⟩ (by dsimp only; omega))

lemma bareVtx_congr_of_slots {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {w w' : Word d t} {n : ℕ} (hn : n ≤ t)
    (h : ∀ k : Fin t, k.val < n → slotL (letterAt w k) = slotL (letterAt w' k)) :
    ∀ m ≤ n, SCB25.bareVtx P w m = SCB25.bareVtx P w' m := by
  intro m hm
  have hmt : m ≤ t := hm.trans hn
  unfold SCB25.bareVtx
  rw [dif_pos hmt, dif_pos hmt, bareRun_wordPref_congr P hn h m hm]

lemma observed_reference_view (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (η : D6.Sample (plan hd Q ε h) p x) :
    D6.observed x (plan hd Q ε h) p
        (Predict.reference hd Q ε h p x (Score.view hd Q ε h p x η)) =
      D6.observed x (plan hd Q ε h) p η := rfl

lemma multiplier_eq_slotMul (x : Instc d) (w : Word d x.t) (q : D4.Inc d)
    (j : Fin x.t) (s : Fin d)
    (hnm : q.2.nm = none) (hpos : q.1.pos = j.val) (hslot : q.1.slot = some s.val) :
    D8.multiplier x w q = SCB25.slotMul d (rawSlot (letterAt w j)) s := by
  unfold D8.multiplier D8.successor SCB25.slotMul
  have hsc : slotChron w q.1.pos = some (slotL (letterAt w j)) := by
    rw [hpos]; unfold slotChron; rw [dif_pos j.isLt]; rfl
  rw [hnm, Option.isNone_none, Bool.true_and, hsc, hslot]
  simp only [Option.map_some, Option.some.injEq, Fin.val_eq_val]
  change (if decide (rawSlot (letterAt w j) = s) = true then (1 : ℂ) - (d : ℂ) else 1) =
    1 - (d : ℂ) * if rawSlot (letterAt w j) = s then 1 else 0
  by_cases heq : rawSlot (letterAt w j) = s <;> simp [heq]

private lemma pathSum_eq_fin_sum {α : Type*} [Fintype α] (f : List α → α → ℝ) (l : List α) :
    SCProb.pathSum f l = ∑ j : Fin l.length, f (l.take j.val) (l.get j) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [SCProb.pathSum_concat, ih]
    have hlen : (l ++ [a]).length = l.length + 1 := by simp
    have hcast : ∑ j : Fin (l ++ [a]).length, f ((l ++ [a]).take j.val) ((l ++ [a]).get j) =
        ∑ j : Fin (l.length + 1), f ((l ++ [a]).take j.val)
          ((l ++ [a]).get (Fin.cast hlen.symm j)) :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun j => by simp
    rw [hcast, Fin.sum_univ_castSucc]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      have hget : (l ++ [a]).get (Fin.cast hlen.symm j.castSucc) = l.get j := by
        simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc,
          List.getElem_append_left j.isLt]
      rw [hget]
      simp only [Fin.val_castSucc, List.take_append_of_le_length j.isLt.le]
    · have hget : (l ++ [a]).get (Fin.cast hlen.symm (Fin.last l.length)) = a := by
        simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_last,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [hget]
      simp only [Fin.val_last, List.take_left]

lemma linear_eq_sum_slotMul (lp : Predict.Policy d) (w : Word d t) :
    P16.linear lp w =
      ∑ j : Fin t,
        (∑ s : Fin d,
          SCB25.slotMul d (rawSlot (letterAt w j)) s * lp ((wordToList w).take j.val) s).re := by
  unfold P16.linear
  rw [pathSum_eq_fin_sum]
  refine Fintype.sum_equiv (finCongr (wordToList_length w)) _ _ fun j => ?_
  have hget : (wordToList w).get j = letterAt w (finCongr (wordToList_length w) j) := by
    rw [List.get_eq_getElem]
    simp only [wordToList, List.getElem_map, List.getElem_finRange]
    rfl
  simp only [finCongr_apply, Fin.val_cast, hget, SCB25.ReL, SCB25.frozen, ↓reduceIte,
    SCB25.linIncB]

end PrefixAndLinear

/-! ## 2. Predictable optional parts (`isPredRow`, `isPredPart`) and exact structure -/

section PredStructure
variable {d m : ℕ}

/-- A row admissible in the zero-drift predictable first-order sum:
un-named, un-alternated, and either `.fore` (`.static` or `.n16A r`) or `.stop` `.static`. -/
def isPredRow (q : D4.Inc d) : Prop :=
  q.2.nm = none ∧ q.1.alt = none ∧
    ((q.1.ch = .fore ∧ (q.1.term = .static ∨ ∃ r, q.1.term = .n16A r)) ∨
      (q.1.ch = .stop ∧ q.1.term = .static))

/-- A part admissible in the zero-drift predictable first-order sum:
an optional part (`isOptPart`) all of whose rows satisfy `isPredRow`. -/
def isPredPart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  isOptPart L p x I ∧ ∀ q ∈ D4.rows I.recd, isPredRow q

lemma isPredRow_no_mat {q : D4.Inc d} (h : isPredRow q) : q.1.ch ≠ .mat := by
  rcases h.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> decide

lemma isPredRow_not_demand {q : D4.Inc d} (h : isPredRow q) : D4.demand q.1 = false := by
  rcases h.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> simp [D4.demand, hc]

lemma isPredRow_arrows_eq {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q : D4.Inc d} (h : isPredRow q) :
    D4.arrows x w ds rs q = [q] := by
  unfold D4.arrows
  rw [if_neg (isPredRow_no_mat h), if_neg (by rw [isPredRow_not_demand h]; decide)]

lemma isPredPart_of_partEquiv {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : altAgy.PartEquiv L p x w I J) :
    isPredPart L p x I ↔ isPredPart L p x J := by
  unfold isPredPart
  rw [h.isOptPart_iff, h.recd]

/-- On any optional placement (`isOpt`), `Copies.scalar` is independent of `w` and `θ`. -/
theorem copies_scalar_of_isOpt (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (θ : Fin x.t → Fin m)
    {c : List (Part d x.t)} (hopt : isOpt L p x c) :
    Copies.scalar Q L p x.P w θ c =
      ∏ k : Fin x.t, Copies.fixed Q (ReplayScale.owners L p c k) := by
  have hunm : Fibre.unmarked L p c := ((isOpt_iff L p x c).mp hopt).2.1
  unfold Copies.scalar
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  simp only [Fin.revPerm_apply]
  have hkeep : Copies.keep (ReplayScale.owners L p c (Fin.rev j)) = [] := hunm (Fin.rev j)
  by_cases hj : (Fin.rev j).val ∈ permBare x.P w
  · rw [if_pos hj]
    have hfalse : ∀ a ∈ ReplayScale.owners L p c (Fin.rev j), a.1 = false := by
      intro a ha
      cases hb : a.1 with
      | false => rfl
      | true =>
        exfalso
        have hmem : a.2 ∈ Copies.keep (ReplayScale.owners L p c (Fin.rev j)) := by
          unfold Copies.keep
          exact List.mem_filterMap.mpr ⟨a, ha, by simp [hb]⟩
        rw [hkeep] at hmem; cases hmem
    unfold Copies.fixed
    clear hkeep hunm hopt hj
    generalize hls : ReplayScale.owners L p c (Fin.rev j) = ls at hfalse ⊢
    clear hls
    induction ls with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul]
      rw [ih (fun b hb => hfalse b (List.mem_cons_of_mem _ hb))]
      simp [ReplayScale.evalLabel, hfalse a List.mem_cons_self]
  · rw [if_neg hj]

private lemma gaps_words_of_pairwise {g : ℕ} {ys : List (Item d)}
    (hp : ys.Pairwise (fun a b => a.hi + g < b.lo)) :
    (SC.Phi.words ys).Pairwise (fun a b => a.e < b.s) := by
  induction ys with
  | nil => simp [SC.Phi.words]
  | cons y ys ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hp
    cases y with
    | ob => exact ih ht
    | wd u =>
      refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
      intro v hv
      obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hv
      cases z <;> simp at hz'
      subst v
      exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz)

/-- On any single-block `.D` placement from `finals L p x ∅`, `D9.replay` at `dir = false`
equals `D9.replay` at `dir = true` (hence is completely independent of `w` and `η`). -/
theorem replay_empty_classD_const (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (htk : I.recd.base.tkind = .D) (w : Word d x.t) (η : Ω L p x) :
    D9.replay L p x w η false I = D9.replay L p x w η true I := by
  symm
  let a := P21.Path.replayAt L p x ∅ idx
  have ha : a ∈ finals L p x ∅ := P21.Slice.final_mem hidx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
    (fun n hn => by simp at hn) hidx hsp
  have hlen : bs.length = 1 := by
    have := congrArg List.length hlay
    simp only [List.length_map, List.length_singleton] at this
    exact this.symm
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hhist : I.hist = D4.restrictTo L.block.g p.R a b := (List.cons.inj hlay).1
  have htk_b : D4.kind b.terminal = .D := by
    have hnw : I.recd.base.tkind ≠ .wall := by rw [htk]; decide
    -- `I` comes from `frames` on `I.hist`, whose `terminal` is `b.terminal`.
    classical
    unfold split at hsp
    split at hsp
    · contradiction
    split at hsp
    · simp at hsp
    obtain ⟨bs', _, hm⟩ := List.mem_flatMap.mp hsp
    obtain ⟨w', _, hw'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
    obtain ⟨fs, hfs, hw'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw')
    obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hw'
    by_cases hcyc : D4.cyclesOK (D4.matrix wired)
    · simp only [hcyc, ↓reduceIte, Option.some.injEq] at he
      have hImem : I ∈ wired.map (D4.emit L x w' (D4.matrix wired)) := by
        rw [he]; exact List.mem_cons_self
      obtain ⟨G, hG, hGI⟩ := List.mem_map.mp hImem
      obtain ⟨wl, hwl, hGw⟩ := RiskD9.product_mem hwired G hG
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hwl
      obtain ⟨fl, hfl, hFf⟩ := RiskD9.product_mem hfs F hF
      obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hfl
      obtain ⟨qs, _, rfl⟩ := List.mem_map.mp hGw
      obtain ⟨s, _, hF1⟩ := List.mem_flatMap.mp hFf
      obtain ⟨front, _, hF2⟩ := List.mem_flatMap.mp hF1
      obtain ⟨back, _, rfl⟩ := List.mem_map.mp hF2
      have hterm : D4.terminal I.hist = b.terminal := by
        rw [hhist]; exact RiskD9.terminal_restrict _ _ _ _
      rw [← hGI] at htk hterm
      simpa [D4.emit, D4.signed, D4.project, D4.skeleton] using hterm ▸ htk
    · simp only [hcyc, ↓reduceIte, reduceCtorEq] at he
  cases hbt : b.terminal with
  | ob lo hi att => rw [hbt] at htk_b; cases htk_b
  | wd v =>
    have hvcd : v.st.cdPiv.isSome = true := by
      rw [hbt] at htk_b
      cases hst : v.st <;> simp [D4.kind, kindOf, hst, WSt.cdPiv] at htk_b ⊢
    have hterm_I : D4.terminal I.hist = .wd v := by
      rw [hhist, RiskD9.terminal_restrict, hbt]
    obtain ⟨hres, hsides⟩ := RiskD9.resolved_split L p x hsp List.mem_cons_self hterm_I hvcd
    obtain ⟨hwords, hstr, hclean, hcov⟩ := P23.single_free hd L p x hr hg ha hbs hbt
    refine RiskD9.replay_true_eq_false L p x w η I hsides hres ?_
    have ha_s : a ∈ P23.sentinel L p x (rounds L p x ∅) := ha
    have hv' := (P23.sentinel_valid L p x hr hg ha_s).1
    have hp := gaps_words_of_pairwise (P3.Barrier.all_gaps hv'.gap hv'.lohi)
    rw [hwords] at hp
    have hin : ∀ u ∈ SC.Phi.words a.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
      have hlast := (List.pairwise_append.mp hp).2.2
      have ho : ∀ u ∈ b.stretch ++ [v], u.s ≤ u.e := by
        rw [← hwords]
        intro u hu
        obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hu
        cases z <;> simp at hz'
        subst u
        exact hv'.lohi _ hz
      rw [hwords]
      intro u hu
      refine ⟨?_, ?_⟩
      · unfold D4.Block.span
        rw [hbt]
        cases he : b.stretch with
        | nil =>
          rw [he] at hu; simp at hu; subst hu; simp [Item.lo]
        | cons z zs =>
          rw [he, List.cons_append] at hp ho hu
          change z.s ≤ u.s
          rcases List.mem_cons.mp hu with rfl | h'
          · exact le_rfl
          · exact (ho z List.mem_cons_self).trans ((List.pairwise_cons.mp hp).1 u h').le
      · unfold D4.Block.span
        rw [hbt]
        change u.e ≤ v.e
        rcases List.mem_append.mp hu with h' | h'
        · exact (hlast _ h' _ List.mem_cons_self).le.trans (ho v (by simp))
        · rw [List.mem_singleton.mp h']
    have hleq := P23.RiskD9.layer_restrict L p x hd hr hg ha hclean hcov b hin
    intro l hl σ τ
    rw [hhist, hleq] at hl
    have hconst := RiskD9.single_constCD hd L p x hr hg ha_s hclean l hl
    obtain ⟨_, l', hl', hw', hf', _⟩ := P23.local_clean L p x hd hr hg ha_s hclean
    cases Option.some.inj (hl.symm.trans hl')
    have hIw : SC.Phi.words I.hist.work = b.stretch ++ [v] := by
      rw [hhist]
      change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]) = _
      simp [SC.Phi.words, hbt, List.filterMap_map]
    unfold D9.evaluate
    rw [hf']
    simp only [List.map_nil, List.prod_nil, mul_one]
    congr 1
    apply List.map_congr_left
    intro u hu
    rw [hIw] at hu
    have hcd : u.st.cdPiv.isSome := by
      rcases List.mem_append.mp hu with h' | h'
      · exact hstr u h'
      · rw [List.mem_singleton.mp h']; exact hvcd
    have hmem : Item.wd u ∈ l.work := by
      rw [hw']
      rw [← hwords] at hu
      obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hu
      cases z <;> simp at hz'
      subst u
      exact hz
    exact hconst u hmem hcd σ τ

lemma replay_true_congr (L : Plan d) (p : Par) (x : Instc d)
    (w w' : Word d x.t) (η η' : Ω L p x) (I : Part d x.t) :
    D9.replay L p x w η true I = D9.replay L p x w' η' true I := rfl

/-- Exact single-block `.CD` bounds on a sentinel replay `a ∈ finals L p x ∅`:
`b.stretch` pivots and `v.st.cdPiv` are strictly increasing and lie in `(0, x.t)`. -/
lemma empty_single_cd_pivots (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {b : D4.Block d} (hb : [b] ∈ D4.group L.block.g (P21.Path.replayAt L p x ∅ idx)
      (P21.Path.replayAt L p x ∅ idx).work [])
    {v : WWord d} (hbt : b.terminal = .wd v) {j : ℕ} (hvst : v.st = .CD j) :
    let h := D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx) b
    let sk := D4.skeleton p.R h ⟨0, by omega⟩
    0 < j ∧ j < x.t ∧ sk.tmark = j ∧
      (sk.strPiv ++ [j]).Pairwise (· < ·) ∧
      ∀ r ∈ sk.strPiv, 0 < r ∧ r < j := by
  let a := P21.Path.replayAt L p x ∅ idx
  have ha : a ∈ finals L p x ∅ := P21.Slice.final_mem hidx
  have ha_s : a ∈ P23.sentinel L p x (rounds L p x ∅) := ha
  have hv := (P23.sentinel_valid L p x hr hg ha_s).1
  have hprot := P23.sentinel_protected L p x hr hg ha_s
  obtain ⟨hwords, hstr, _, _⟩ := P23.single_free hd L p x hr hg ha hb hbt
  have hgap := gaps_words_of_pairwise (P3.Barrier.all_gaps hv.gap hv.lohi)
  rw [hwords] at hgap
  have hwd_pos : ∀ u ∈ b.stretch ++ [v], 0 < u.s ∧ u.s ≤ u.st.cdPiv.getD 0 ∧
      u.st.cdPiv.getD 0 ≤ u.e ∧ u.e < x.t := by
    intro u hu
    have hu_mem : Item.wd u ∈ a.work := by
      rw [← hwords] at hu
      obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hu
      cases z <;> simp at hz'
      subst u; exact hz
    have hcd : u.st.cdPiv.isSome := by
      rcases List.mem_append.mp hu with h' | h'
      · exact hstr u h'
      · rw [List.mem_singleton.mp h', hvst]; rfl
    obtain ⟨k, hk⟩ : ∃ k, u.st = .CD k := by
      cases hst : u.st <;> simp [hst, WSt.cdPiv] at hcd ⊢
    have hstpos := (hv.pos u (by rw [hwords]; exact hu)).2
    unfold WWord.StPos at hstpos
    rw [hk] at hstpos
    have h0 := hprot.holds 0 (by simp)
    have ht := hprot.holds x.t (by simp)
    have hsep := P3.separated hv.gap hv.lohi
    have h0_lt : 0 < u.s := by
      obtain ⟨z, hz, hcz⟩ := h0
      cases z with
      | wd w0 => exact False.elim hcz
      | ob lo hi att =>
        have hlo : lo ≤ 0 ∧ 0 ≤ hi := hcz
        have hne : Item.ob lo hi att ≠ Item.wd u := fun hc => by cases hc
        have hord := List.pairwise_iff_getElem.mp hsep
        obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp hz
        obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp hu_mem
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hord i₁ i₂ hi₁ hi₂ hlt; rw [h1, h2] at this; change hi + L.block.g < u.s at this; omega
        · exact (hne (h1.symm.trans h2)).elim
        · have := hord i₂ i₁ hi₂ hi₁ hgt; rw [h1, h2] at this; change u.e + L.block.g < lo at this; omega
    have hu_lt : u.e < x.t := by
      obtain ⟨z, hz, hcz⟩ := ht
      cases z with
      | wd w0 => exact False.elim hcz
      | ob lo hi att =>
        have hhi : lo ≤ x.t ∧ x.t ≤ hi := hcz
        have hne : Item.ob lo hi att ≠ Item.wd u := fun hc => by cases hc
        have hord := List.pairwise_iff_getElem.mp hsep
        obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp hz
        obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp hu_mem
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hord i₁ i₂ hi₁ hi₂ hlt; rw [h1, h2] at this; change hi + L.block.g < u.s at this
          have := P23.time_bound L p x hr hg ha_s (.wd u) hu_mem; change u.e ≤ x.t at this
          have := hv.lohi (.wd u) hu_mem; change u.s ≤ u.e at this; omega
        · exact (hne (h1.symm.trans h2)).elim
        · have := hord i₂ i₁ hi₂ hi₁ hgt; rw [h1, h2] at this; change u.e + L.block.g < lo at this; omega
    rw [hk]
    exact ⟨h0_lt, hstpos.1, hstpos.2, hu_lt⟩
  have hstretch : D4.stretch (D4.restrictTo L.block.g p.R a b) = b.stretch := by
    unfold D4.stretch D4.restrictTo D4.Block.work
    dsimp only
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    clear hgap hwd_pos hwords hstr hv hprot ha ha_s hb hbt hvst
    induction b.stretch with
    | nil => rfl
    | cons u us ih => simp [SC.Phi.words]
  have hterm : D4.terminal (D4.restrictTo L.block.g p.R a b) = .wd v := by
    rw [RiskD9.terminal_restrict, hbt]
  have hsk_tmark : (D4.skeleton p.R (D4.restrictTo L.block.g p.R a b) ⟨0, by omega⟩).tmark = j := by
    simp [D4.skeleton, hterm, D4.mark, hvst, WSt.cdPiv]
  have hsk_strPiv : (D4.skeleton p.R (D4.restrictTo L.block.g p.R a b) ⟨0, by omega⟩).strPiv =
      b.stretch.map fun u => u.st.cdPiv.getD 0 := by
    simp [D4.skeleton, hstretch]
  have hv_pos := hwd_pos v (by simp)
  rw [hvst] at hv_pos
  simp only [WSt.cdPiv, Option.getD_some] at hv_pos
  have hj0 : 0 < j := by omega
  have hjt : j < x.t := by omega
  have hpw_map : ((b.stretch ++ [v]).map fun u => u.st.cdPiv.getD 0).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have hsub : ∀ u ∈ b.stretch ++ [v], u.s ≤ u.st.cdPiv.getD 0 ∧ u.st.cdPiv.getD 0 ≤ u.e :=
      fun u hu => ⟨(hwd_pos u hu).2.1, (hwd_pos u hu).2.2.1⟩
    clear hsk_tmark hsk_strPiv hstretch hterm hv_pos hj0 hjt hwd_pos hwords hstr hv hprot ha ha_s hb hbt hvst
    generalize hxs : b.stretch ++ [v] = xs at hgap hsub
    clear hxs
    induction xs with
    | nil => exact .nil
    | cons u us ih =>
      obtain ⟨hu1, hus⟩ := List.pairwise_cons.mp hgap
      refine List.pairwise_cons.mpr ⟨fun w hw => ?_, ih hus (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
      have hu_b := hsub u List.mem_cons_self
      have hw_b := hsub w (List.mem_cons_of_mem _ hw)
      have hlt := hu1 w hw
      omega
  have hmap_eq : (b.stretch ++ [v]).map (fun u => u.st.cdPiv.getD 0) =
      (b.stretch.map fun u => u.st.cdPiv.getD 0) ++ [j] := by
    simp [hvst, WSt.cdPiv]
  rw [hmap_eq] at hpw_map
  refine ⟨hj0, hjt, hsk_tmark, ?_, ?_⟩
  · change ((D4.skeleton p.R (D4.restrictTo L.block.g p.R a b) ⟨0, by omega⟩).strPiv ++ [j]).Pairwise (· < ·)
    rw [hsk_strPiv]
    exact hpw_map
  · intro r hr_mem
    rw [hsk_strPiv] at hr_mem
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr_mem
    have hub := hwd_pos u (List.mem_append_left _ hu)
    have hlt : u.st.cdPiv.getD 0 < j :=
      (List.pairwise_append.mp hpw_map).2.2 _ (List.mem_map_of_mem hu) j List.mem_cons_self
    exact ⟨by omega, hlt⟩

/-- On a strictly increasing list `xs ++ [j]`, `D5.stopGap` at any entry `a` of `xs` recovers the
exact gap `b - a` to its immediate successor `b ≤ j`. -/
lemma stopGap_of_pairwise {I : IRec d} {a b : ℕ}
    (hpw : (I.strPiv ++ [I.tmark]).Pairwise (· < ·))
    (hab : (a, b) ∈ I.strPiv.zip (I.strPiv.tail ++ [I.tmark])) :
    D5.stopGap I a = b - a ∧ a < b ∧ b ≤ I.tmark := by
  have hlinks : ∀ (xs : List ℕ) (j : ℕ), (xs ++ [j]).Pairwise (· < ·) →
      ∀ (a b : ℕ), (a, b) ∈ xs.zip (xs.tail ++ [j]) →
        ((xs.zip (xs.tail ++ [j])).find? (fun p => p.1 == a) = some (a, b)) ∧ a < b ∧ b ≤ j := by
    intro xs j
    induction xs with
    | nil => intro _ _ _ h; simp at h
    | cons x xs ih =>
      intro hp a b hab
      obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp hp
      cases xs with
      | nil =>
        simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        exact ⟨by simp, hx_lt b List.mem_cons_self, le_rfl⟩
      | cons y ys =>
        simp only [List.tail_cons, List.cons_append, List.zip_cons_cons] at hab ⊢
        rcases List.mem_cons.mp hab with h1 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          have hxy : a < b := hx_lt b (List.mem_append_left _ List.mem_cons_self)
          have hyj : b ≤ j := by
            have := (List.pairwise_cons.mp hxs).1 j (by simp)
            omega
          exact ⟨by simp, hxy, hyj⟩
        · have hfind := ih hxs a b h2
          have hxa : x ≠ a := by
            have ha_mem : a ∈ y :: ys := (List.of_mem_zip h2).1
            have := hx_lt a (List.mem_append_left _ ha_mem)
            omega
          have hbeq : (x == a) = false := beq_false_of_ne hxa
          simp only [List.find?_cons, hbeq]
          exact hfind
  obtain ⟨hf, h1, h2⟩ := hlinks I.strPiv I.tmark hpw a b hab
  unfold D5.stopGap
  dsimp only
  rw [hf]
  exact ⟨rfl, h1, h2⟩

end PredStructure

/-! ## 3. Prefix-locality of `D4.decorate`, `D8.coverFactor`, `.fore`, and `.stop .static` -/

section PrefixLocality
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)

private lemma slotRoot_congr {w w' : Word d x.t} {i : ℕ} (s : Fin d)
    (h1 : SCB25.bareVtx x.P w i = SCB25.bareVtx x.P w' i)
    (h2 : SCB25.bareVtx x.P w (i - 1) = SCB25.bareVtx x.P w' (i - 1)) :
    D4.slotRoot x w i s = D4.slotRoot x w' i s := by
  unfold D4.slotRoot
  dsimp only
  rw [h1, h2]

private lemma depth_congr {w w' : Word d x.t} {i : ℕ} (s : Fin d)
    (h1 : SCB25.bareVtx x.P w i = SCB25.bareVtx x.P w' i)
    (h2 : SCB25.bareVtx x.P w (i - 1) = SCB25.bareVtx x.P w' (i - 1)) :
    D4.depth x w i s = D4.depth x w' i s := by
  unfold D4.depth
  rw [slotRoot_congr x s h1 h2]

/-- Prefix-locality of `D6.baseline` and `D6.incrementA` at directional index `.inr (j, s)`. -/
theorem fore_dir_pred_congr {w w' : Word d x.t} {η η' : D6.Sample L₀ p x}
    (j : Fin (x.t + 1)) (s : Fin d)
    (hv : ∀ m ≤ j.val, SCB25.bareVtx x.P w m = SCB25.bareVtx x.P w' m)
    (hobs : D6.observed x L₀ p η = D6.observed x L₀ p η') :
    let draw := D6.observed x L₀ p η
    let draw' := D6.observed x L₀ p η'
    let i : D6.Index d x.t := .inr (j, s)
    D6.baseline x w L₀ draw i = D6.baseline x w' L₀ draw' i ∧
    ∀ r : ℕ, D6.incrementA x w L₀ draw i r = D6.incrementA x w' L₀ draw' i r := by
  dsimp only
  rw [← hobs]
  set draw := D6.observed x L₀ p η
  let i : D6.Index d x.t := .inr (j, s)
  have hvj : D6.vertex x w j.val = D6.vertex x w' j.val := hv j.val le_rfl
  have hvp : D6.vertex x w (j.val - 1) = D6.vertex x w' (j.val - 1) := hv (j.val - 1) (Nat.sub_le _ _)
  have hr : D4.slotRoot x w j.val s = D4.slotRoot x w' j.val s := slotRoot_congr x s hvj hvp
  have hw : D6.weight x w i (some (j.val, s)) = D6.weight x w' i (some (j.val, s)) := by
    simp only [D6.weight, i, hr]
  have hc : D6.cut x w i (some (j.val, s)) = D6.cut x w' i (some (j.val, s)) := by
    simp only [D6.cut, hw, hvj, hr, i, D6.tree]
  have he : D6.previous x w j.val = D6.previous x w' j.val := by
    simp only [D6.previous, hvp]
  have hm : D6.promote x w draw.status (some (j.val, s)) =
      D6.promote x w' draw.status (some (j.val, s)) := by
    simp only [D6.promote, hvj, he]
  have hhi : D6.physical x w i = some (j.val, s) := rfl
  have hhi' : D6.physical x w' i = some (j.val, s) := rfl
  have htest : D6.testAt x w hd (D6.physical x w) draw.status i (ConcreteD.bv draw.redraw) =
      D6.testAt x w' hd (D6.physical x w') draw.status i (ConcreteD.bv draw.redraw) := by
    funext r
    simp only [D6.testAt, SCLevels.rowS, SCLevels.LvRows.apre, D6.frame, hhi, hhi', D6.site,
      hc, hm, if_true, Option.map_some, Option.getD_some, hvj, he]
  have hfirst : D6.first x w hd (D6.physical x w) draw.status i (ConcreteD.bv draw.redraw) =
      D6.first x w' hd (D6.physical x w') draw.status i (ConcreteD.bv draw.redraw) := by
    simp only [D6.first, htest, SCLevels.LvRows.R, D6.frame, hhi, hhi', hw]
  have hell : ConcreteD.ellC (D6.actual x w L₀ draw.status) i (ConcreteD.bv draw.redraw) =
      ConcreteD.ellC (D6.actual x w' L₀ draw.status) i (ConcreteD.bv draw.redraw) := by
    simp only [ConcreteD.ellC, D6.actual, D6.represent, dif_pos hd, hfirst, SCLevels.LvRows.R,
      D6.frame, hhi, hhi', hw]
  have hR : (D6.actual x w L₀ draw.status).F.R i = (D6.actual x w' L₀ draw.status).F.R i := by
    simp only [D6.actual, D6.represent, SCLevels.LvRows.R, D6.frame, hhi, hhi', hw]
  have hflat : (D6.actual x w L₀ draw.status).flat i = (D6.actual x w' L₀ draw.status).flat i := by
    simp only [ConcreteD.RowRep.flat, D6.actual, D6.represent, D6.short, hhi, hhi', hw, i]
  change D6.baseline x w L₀ draw i = D6.baseline x w' L₀ draw i ∧
    ∀ r : ℕ, D6.incrementA x w L₀ draw i r = D6.incrementA x w' L₀ draw i r
  constructor
  · have hxj : ∀ u : Word d x.t, D6.explicitJ x (D6.actual x u L₀ draw.status) i = false := fun _ => rfl
    unfold D6.baseline
    dsimp only
    rw [hxj w, hxj w', if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, hell]
    simp only [D6.atDepth, D6.actual, D6.represent, SCLevels.rowT, SCLevels.LvRows.apre,
      D6.frame, hhi, hhi', hw, hc, hm, if_true, Option.map_some, Option.getD_some,
      D6.direct, hvj, hr]
  · intro r
    unfold D6.incrementA
    dsimp only
    rw [hflat]
    split_ifs with hf
    · rfl
    · have hcap : SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm
          ((D6.actual x w L₀ draw.status).F.pos i) =
        SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w') (L₀).Cm
          ((D6.actual x w' L₀ draw.status).F.pos i) := by
        have hpos1 : (D6.actual x w L₀ draw.status).F.pos i = j.val := rfl
        have hpos2 : (D6.actual x w' L₀ draw.status).F.pos i = j.val := rfl
        rw [hpos1, hpos2]
        exact SC.Phi.Geo3.capHi_congr x.P.GS (L₀).Cm hv
      have hrowS : ∀ k : Fin 3,
          SCLevels.rowS x.P.GS (D6.vertex x w) (D6.actual x w L₀ draw.status).F r (i, k)
            (ConcreteD.bv draw.redraw) =
          SCLevels.rowS x.P.GS (D6.vertex x w') (D6.actual x w' L₀ draw.status).F r (i, k)
            (ConcreteD.bv draw.redraw) := fun k => by
        simp only [SCLevels.rowS, SCLevels.LvRows.apre, D6.actual, D6.represent, D6.frame,
          hhi, hhi', hc, hm, hvj, if_true, Option.map_some, Option.getD_some]
      unfold SCLevels.rowA Probe3LEVELS.Aval Probe3LEVELS.Dlev
      dsimp only
      rw [hR, hcap, hell]
      congr 1
      exact sum_congr rfl fun k _ => hrowS k

private lemma la_le_sub_two {L Bbuf g : ℕ} {ω : ℝ} (hω : 0 ≤ ω) (hL : 1 ≤ L)
    (hpos : 0 < Probe2Layout.la L (Probe2Layout.lamK ω g Bbuf)) :
    Probe2Layout.la L (Probe2Layout.lamK ω g Bbuf) + 2 ≤ g := by
  unfold Probe2Layout.la Probe2Layout.lamK at hpos ⊢
  set fl := ⌊((1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1) / (L : ℝ)⌋₊
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hfl_pos : 0 < fl := by
    by_contra h0
    have : fl = 0 := by omega
    rw [this, mul_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hnum_pos : 0 ≤ ((1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1) / (L : ℝ) := by
    by_contra hneg
    push Not at hneg
    have : fl = 0 := Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)
    omega
  have hle_r : (fl : ℝ) ≤ ((1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1) / (L : ℝ) :=
    Nat.floor_le hnum_pos
  have hmul : ((L * fl : ℕ) : ℝ) ≤ (1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hle_r hLpos.le).trans (by rw [mul_div_cancel₀ _ hLpos.ne'])
  have hωg : (1 - ω) * (g : ℝ) ≤ (g : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) g]
  have hB : (0 : ℝ) ≤ 4 * (Bbuf : ℝ) := by positivity
  have hfinal : ((L * fl + 2 : ℕ) : ℝ) ≤ (g : ℝ) := by
    push_cast at hmul ⊢; linarith
  exact_mod_cast hfinal

private lemma chainPath_congr {n : ℕ} {J₁ J₂ : ℕ → Fin (n + 1)} {k : ℕ}
    (h : ∀ m < k, J₁ m = J₂ m) :
    SC.Phi.K4.chainPath J₁ k = SC.Phi.K4.chainPath J₂ k := by
  unfold SC.Phi.K4.chainPath
  refine List.map_congr_left fun m hm => h m (List.mem_range.mp hm)

private lemma k4U_congr {n L b Bbuf g : ℕ} {ω : ℝ} {T0 : Probe2Layout.PTree n}
    {J₁ J₂ : ℕ → Fin (n + 1)} {stopped : SC.Proj.Pos n → Prop}
    {T : Probe2Layout.PTree n} {isReg : SC.Proj.Pos n → Bool}
    {σu : Bool} {σ : SC.Proj.Pos n → Bool}
    (hJ : ∀ m < Probe2Layout.la L (Probe2Layout.lamK ω g Bbuf), J₁ m = J₂ m) :
    SC.Proj.k4U L b Bbuf ω g T0 J₁ stopped T isReg σu σ =
      SC.Proj.k4U L b Bbuf ω g T0 J₂ stopped T isReg σu σ := by
  have hka : SC.Proj.k4a L Bbuf ω g J₁ = SC.Proj.k4a L Bbuf ω g J₂ :=
    chainPath_congr hJ
  have hcase : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J₁ stopped =
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J₂ stopped := by
    unfold SC.Phi.K4.k4case2
    dsimp only
    set lA := Probe2Layout.la L (Probe2Layout.lamK ω g Bbuf)
    by_cases h0 : lA = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      have hnr : ∀ k ≤ lA / L, SC.Phi.K4.notRegAt L b T0 J₁ k ↔ SC.Phi.K4.notRegAt L b T0 J₂ k := by
        intro k hk
        have hkl : k * L ≤ lA := Nat.mul_le_of_le_div L k lA hk
        simp only [SC.Phi.K4.notRegAt, chainPath_congr (fun m hm => hJ m (hm.trans_le hkl))]
      have hex : ∀ j ≤ lA, SC.Phi.K4.exitsAt T0 J₁ j ↔ SC.Phi.K4.exitsAt T0 J₂ j := by
        intro j hj
        simp only [SC.Phi.K4.exitsAt, chainPath_congr (fun m hm => hJ m (hm.trans_le hj))]
      have hst : ∀ k ≤ lA / L, stopped (SC.Phi.K4.chainPath J₁ (k * L)) ↔
          stopped (SC.Phi.K4.chainPath J₂ (k * L)) := by
        intro k hk
        have hkl : k * L ≤ lA := Nat.mul_le_of_le_div L k lA hk
        rw [chainPath_congr (fun m hm => hJ m (hm.trans_le hkl))]
      have hiff1 : ((∃ k ≤ lA / L, SC.Phi.K4.notRegAt L b T0 J₁ k) ∨
            (∃ j ≤ lA, SC.Phi.K4.exitsAt T0 J₁ j)) ↔
          ((∃ k ≤ lA / L, SC.Phi.K4.notRegAt L b T0 J₂ k) ∨
            (∃ j ≤ lA, SC.Phi.K4.exitsAt T0 J₂ j)) :=
        or_congr (exists_congr fun k => and_congr_right (hnr k))
          (exists_congr fun j => and_congr_right (hex j))
      have hiff2 : (∃ k ≤ lA / L, stopped (SC.Phi.K4.chainPath J₁ (k * L))) ↔
          (∃ k ≤ lA / L, stopped (SC.Phi.K4.chainPath J₂ (k * L))) :=
        exists_congr fun k => and_congr_right (hst k)
      by_cases h1 : (∃ k ≤ lA / L, SC.Phi.K4.notRegAt L b T0 J₁ k) ∨
          (∃ j ≤ lA, SC.Phi.K4.exitsAt T0 J₁ j)
      · rw [if_pos h1, if_pos (hiff1.mp h1)]
      · rw [if_neg h1, if_neg (fun h' => h1 (hiff1.mpr h'))]
        by_cases h2 : ∃ k ≤ lA / L, stopped (SC.Phi.K4.chainPath J₁ (k * L))
        · rw [if_pos h2, if_pos (hiff2.mp h2)]
        · rw [if_neg h2, if_neg (fun h' => h2 (hiff2.mpr h'))]
  unfold SC.Proj.k4U
  rw [hcase, hka]

/-- Prefix-locality of `unitBefore` on `.stop` `.static` rows:
if `r.pos + gap ≤ j` and `w, w'` agree on `bareVtx` up to `j` while `η, η'` have the same
`D6.observed`, then `unitBefore` on `.stop .static` agrees identically. -/
theorem stop_static_pred_congr {w w' : Word d x.t} {η η' : D6.Sample L₀ p x}
    (I : IRec2 d) (r : RowD) (iPos : Fin (x.t + 1)) (s : Fin d) (j : ℕ)
    (hch : r.ch = .stop) (hterm : r.term = .static)
    (hpos : r.pos = iPos.val) (hgap_le : iPos.val + D5.stopGap I.base r.pos ≤ j)
    (hv : ∀ m ≤ j, SCB25.bareVtx x.P w m = SCB25.bareVtx x.P w' m)
    (hobs : D6.observed x L₀ p η = D6.observed x L₀ p η') :
    altAgy.unitBefore L₀ p x w η I r (.inr (iPos, s)) =
      altAgy.unitBefore L₀ p x w' η' I r (.inr (iPos, s)) := by
  let idx : D6.Index d x.t := .inr (iPos, s)
  have hi_le : iPos.val ≤ j := by omega
  have hvi : D6.vertex x w iPos.val = D6.vertex x w' iPos.val := hv iPos.val hi_le
  have hvp : D6.vertex x w (iPos.val - 1) = D6.vertex x w' (iPos.val - 1) :=
    hv (iPos.val - 1) (by omega)
  have hsr : D4.slotRoot x w iPos.val s = D4.slotRoot x w' iPos.val s := slotRoot_congr x s hvi hvp
  have hw : D6.weight x w idx (some (iPos.val, s)) = D6.weight x w' idx (some (iPos.val, s)) := by
    simp only [D6.weight, idx, hsr]
  have hcut : D6.cut x w idx (some (iPos.val, s)) = D6.cut x w' idx (some (iPos.val, s)) := by
    simp only [D6.cut, hw, hvi, hsr, idx, D6.tree]
  have hprev : D6.previous x w iPos.val = D6.previous x w' iPos.val := by
    simp only [D6.previous, hvp]
  have hdraw_st : (D6.observed x L₀ p η).status = (D6.observed x L₀ p η').status :=
    congrArg D6.Draw.status hobs
  have hdraw_rd : (D6.observed x L₀ p η).redraw = (D6.observed x L₀ p η').redraw :=
    congrArg D6.Draw.redraw hobs
  have hdraw_sp : (D6.observed x L₀ p η).spin = (D6.observed x L₀ p η').spin :=
    congrArg D6.Draw.spin hobs
  have hprom : D6.promote x w (D6.observed x L₀ p η).status (some (iPos.val, s)) =
      D6.promote x w' (D6.observed x L₀ p η').status (some (iPos.val, s)) := by
    simp only [D6.promote, hdraw_st, hvi, hprev]
  -- Equality of `D8.first` (hence `ℓ`)
  have hR : (D6.actual x w L₀ (D6.observed x L₀ p η).status).F.R idx =
      (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.R idx := by
    simp only [D6.actual, D6.represent, SCLevels.LvRows.R, D6.frame,
      show D6.physical x w idx = some (iPos.val, s) from rfl,
      show D6.physical x w' idx = some (iPos.val, s) from rfl, hw]
  have hret : ∀ reach r',
      D8.retained L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) hd idx reach r' =
      D8.retained L₀ p x w' (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)) hd idx reach r' := by
    intro reach r'
    have hobs1 : D6.observed x L₀ p (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)).1 =
        D6.observed x L₀ p η := rfl
    have hobs2 : D6.observed x L₀ p (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)).1 =
        D6.observed x L₀ p η' := rfl
    unfold D8.retained
    rw [hobs1, hobs2]
    change (let σ := ConcreteD4.restrictS4 x.P.S (ConcreteD.bv (D6.observed x L₀ p η).redraw); _) =
      (let σ := ConcreteD4.restrictS4 x.P.S (ConcreteD.bv (D6.observed x L₀ p η').redraw); _)
    have hsite : D6.site x w (iPos.val, s) = D6.site x w' (iPos.val, s) := by
      simp only [D6.site, hvi, hprev]
    have hFT : (D6.actual x w L₀ (D6.observed x L₀ p η).status).F.T idx =
        (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.T idx := hcut
    have hFpm : (D6.actual x w L₀ (D6.observed x L₀ p η).status).F.pm idx =
        (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.pm idx := hprom
    have hFapre : ∀ y,
        ({ (D6.actual x w L₀ (D6.observed x L₀ p η).status).F with y := fun _ => y }).apre
          (D6.vertex x w) idx =
        ({ (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F with y := fun _ => y }).apre
          (D6.vertex x w') idx := fun y => by
      simp only [SCLevels.LvRows.apre, hFT,
        show (D6.actual x w L₀ (D6.observed x L₀ p η).status).F.pos idx = iPos.val from rfl,
        show (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.pos idx = iPos.val from rfl, hvi]
    simp only [show D6.physical x w idx = some (iPos.val, s) from rfl,
      show D6.physical x w' idx = some (iPos.val, s) from rfl,
      hdraw_st, hdraw_rd, hsite]
    congr 1
    exact propext (exists_congr fun y => by
      have hFT' : (D6.actual x w L₀ (D6.observed x L₀ p η').status).F.T idx =
          (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.T idx := by
        simpa only [hdraw_st] using hFT
      rw [hFT']
      exact and_congr_right fun _ => exists_congr fun k => by
        have hFapre' : ({ (D6.actual x w L₀ (D6.observed x L₀ p η').status).F with y := fun _ => y }).apre
            (D6.vertex x w) idx =
          ({ (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F with y := fun _ => y }).apre
            (D6.vertex x w') idx := by simpa only [hdraw_st] using hFapre y
        have hFpm' : (D6.actual x w L₀ (D6.observed x L₀ p η').status).F.pm idx =
            (D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.pm idx := by
          simpa only [hdraw_st] using hFpm
        simp only [SCLevels.rowS, hFapre', hFT', hFpm'])
  have hℓ : D8.first L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) idx
        (D5.stopGap I.base r.pos) ((D6.actual x w L₀ (D6.observed x L₀ p η).status).F.R idx)
        (D5.stopGap I.base r.pos) =
      D8.first L₀ p x w' (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)) idx
        (D5.stopGap I.base r.pos) ((D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.R idx)
        (D5.stopGap I.base r.pos) := by
    unfold D8.first
    rw [dif_pos hd, dif_pos hd, hR]
    congr 1
    funext r'
    exact hret _ r'
  unfold altAgy.unitBefore
  simp only [hch, hterm, SC.KID.RowSplitKind.termVal]
  rw [hℓ]
  set ℓ := D8.first L₀ p x w' (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)) idx
    (D5.stopGap I.base r.pos) ((D6.actual x w' L₀ (D6.observed x L₀ p η').status).F.R idx)
    (D5.stopGap I.base r.pos)
  unfold altAgy.unitAtDepth D8.link SCShort.z4UOrig
  simp only [hch]
  have hD_u : (D8.slot x w idx ℓ).u = (D8.slot x w' idx ℓ).u := hvi
  have hD_c : (D8.slot x w idx ℓ).c = (D8.slot x w' idx ℓ).c := by
    simp only [D8.slot, show D6.physical x w idx = some (iPos.val, s) from rfl,
      show D6.physical x w' idx = some (iPos.val, s) from rfl, hcut]
  have hT0 : D8.T0D (D8.slot x w idx ℓ) = D8.T0D (D8.slot x w' idx ℓ) := by
    unfold D8.T0D; rw [hD_c]
  have hsig : D8.sigTD (D8.slot x w idx ℓ) (D6.observed x L₀ p η).spin =
      D8.sigTD (D8.slot x w' idx ℓ) (D6.observed x L₀ p η').spin := by
    unfold D8.sigTD; rw [hD_c, hdraw_sp]
  have hst : D8.marks x (D8.slot x w idx ℓ)
        (D8.terminals x (D6.Grid L₀ p x) (D8.slot x w idx ℓ) none ∪
          D8.terminals x (D6.Grid L₀ p x) (D8.slot x w idx ℓ) none)
        (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) idx) =
      D8.marks x (D8.slot x w' idx ℓ)
        (D8.terminals x (D6.Grid L₀ p x) (D8.slot x w' idx ℓ) none ∪
          D8.terminals x (D6.Grid L₀ p x) (D8.slot x w' idx ℓ) none)
        (D8.status L₀ p x w' (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)) idx) := by
    have hstat : D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) idx =
        D8.status L₀ p x w' (P7.Matrix.env L₀ p x η' (P7.Matrix.initial L₀ p x)) idx := by
      funext e
      unfold D8.status
      change D6.promote x w (D6.observed x L₀ p η).status (some (iPos.val, s)) e.1 e.2 =
        D6.promote x w' (D6.observed x L₀ p η').status (some (iPos.val, s)) e.1 e.2
      rw [hprom]
    funext γ
    simp only [D8.marks, D8.terminals, D8.layout, D8.occEdgeD, D8.zVD, hT0, hD_c, hD_u, hstat]
    rfl
  have hb_eq : decide ((D8.slot x w idx ℓ).u ∈ (D6.observed x L₀ p η).spin) =
      decide ((D8.slot x w' idx ℓ).u ∈ (D6.observed x L₀ p η').spin) := by
    rw [hD_u, hdraw_sp]
  congr 1
  rw [hT0, hst, hb_eq, hsig]
  -- Now only `D.J` differs; apply `k4U_congr` using `la + 2 ≤ stopGap`.
  have hgrid := (P6.grid hd Q ε h p x).2.1
  have hLblk : 1 ≤ (D6.Grid L₀ p x).Lblk := hgrid.2.1
  have hω0 : 0 ≤ (D6.Grid L₀ p x).omegaK4 := by
    linarith [hgrid.2.2.2.1.pos, hgrid.2.2.2.1.two_le]
  refine k4U_congr fun m hm => ?_
  have hla_pos : 0 < Probe2Layout.la (D6.Grid L₀ p x).Lblk
      (Probe2Layout.lamK (D6.Grid L₀ p x).omegaK4 (D5.stopGap I.base r.pos) (D6.Grid L₀ p x).Bbuf) :=
    Nat.lt_of_le_of_lt (Nat.zero_le m) hm
  have hla_le := la_le_sub_two hω0 hLblk hla_pos
  have hchain : ∀ k ≤ m,
      D8.chain (D8.slot x w idx ℓ).c (D6.vertex x w) iPos.val k =
        D8.chain (D8.slot x w' idx ℓ).c (D6.vertex x w') iPos.val k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      unfold D8.chain
      dsimp only
      rw [ih (by omega), hD_c, show D6.vertex x w (iPos.val + 2 + k) =
        D6.vertex x w' (iPos.val + 2 + k) from hv (iPos.val + 2 + k) (by omega)]
  change D8.nextIdx (D8.slot x w idx ℓ).c (D6.vertex x w (iPos.val + 2 + m))
      (D8.chain (D8.slot x w idx ℓ).c (D6.vertex x w) iPos.val m) =
    D8.nextIdx (D8.slot x w' idx ℓ).c (D6.vertex x w' (iPos.val + 2 + m))
      (D8.chain (D8.slot x w' idx ℓ).c (D6.vertex x w') iPos.val m)
  rw [hchain m le_rfl, hD_c, show D6.vertex x w (iPos.val + 2 + m) =
    D6.vertex x w' (iPos.val + 2 + m) from hv (iPos.val + 2 + m) (by omega)]

/-- Prefix-locality of `D4.declarations` and `D8.coverFactor` for a predictable `.D` part. -/
theorem coverFactor_pred_congr {w w' : Word d x.t} {y y' : Ω L₀ p x}
    {I : Part d x.t} (hI : isPredPart L₀ p x I) (ha : y.2.1 = y'.2.1)
    (hterm : ∃ u, D4.terminal I.hist = .wd u)
    (hstr : ∀ i ∈ I.recd.base.strPiv, i ≤ I.recd.base.tmark)
    (hpos : ∀ q ∈ D4.rows I.recd, q.1.ch = .fore → q.1.pos = I.recd.base.tmark)
    (hv : ∀ m ≤ I.recd.base.tmark, SCB25.bareVtx x.P w m = SCB25.bareVtx x.P w' m) :
    D4.declarations L₀ x w I.hist I.recd = D4.declarations L₀ x w' I.hist I.recd ∧
    D8.coverFactor L₀ p x w y I = D8.coverFactor L₀ p x w' y' I := by
  have hdecl : D4.declarations L₀ x w I.hist I.recd = D4.declarations L₀ x w' I.hist I.recd := by
    obtain ⟨u, hu⟩ := hterm
    have htf : D4.terminalFaces L₀ x w I.recd = D4.terminalFaces L₀ x w' I.recd := by
      unfold D4.terminalFaces
      dsimp only
      rw [hI.1.1]
      congr 1
      refine List.flatMap_congr fun q hq => ?_
      unfold D4.rowFaces
      dsimp only
      rcases (hI.2 q hq).2.2 with ⟨hfore, _⟩ | ⟨hstop, _⟩
      · have hqp := hpos q hq hfore
        simp only [hfore, hqp, hv I.recd.base.tmark le_rfl]
      · simp only [hstop]
    have hsf : ∀ i ∈ I.recd.base.strPiv, ∀ rcv,
        D4.stretchFaces L₀ x w rcv i I.recd.base.tmark =
          D4.stretchFaces L₀ x w' rcv i I.recd.base.tmark := fun i hi_mem rcv => by
      have hi : i ≤ I.recd.base.tmark := hstr i hi_mem
      unfold D4.stretchFaces
      dsimp only
      congr 1
      · refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range'.mp hk
        have hkle : k ≤ I.recd.base.tmark := by omega
        simp only [hv k hkle]
      · refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range'.mp hk
        have hkle : k ≤ I.recd.base.tmark := by omega
        have hk1 : k + 1 ≤ I.recd.base.tmark := by omega
        have hss : SC.Cover.strSet x.P.GS ((L₀).block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1) =
            SC.Cover.strSet x.P.GS ((L₀).block.Dc - 1) (SCB25.bareVtx x.P w') k (k + 1) := by
          unfold SC.Cover.strSet
          congr 1
          · congr 1
            refine List.map_congr_left fun m hm => ?_
            have hm' := List.mem_range'.mp hm
            exact hv m (by omega)
          · refine Finset.biUnion_congr rfl fun m hm => ?_
            have hm' := Finset.mem_Ico.mp hm
            have hmeq : m = k := by omega
            subst hmeq
            have h1 := hv m hkle
            have h2 := hv (m + 1) hk1
            have h3 := hv (m - 1) (by omega)
            rw [h1, h2, h3]
        rw [hss]
    unfold D4.declarations
    dsimp only
    rw [hu, htf]
    cases hsp : I.recd.base.strPiv with
    | nil => rfl
    | cons i rest =>
      dsimp only
      rw [hsf i (hsp ▸ List.mem_cons_self)]
  refine ⟨hdecl, ?_⟩
  unfold D8.coverFactor tags D4.tagSets
  rw [hdecl]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  have htv : ∀ b a, D8.tagValue L₀ p x y b a = D8.tagValue L₀ p x y' b a := fun b a => by
    unfold D8.tagValue D7.cover
    simp only [ha]
  simp only [htv]

end PrefixLocality

/-! ## 4. Exact structure of predictable `.D` parts, `rPred`, and 4-way partition of `CutOptComp` -/

section ZeroDriftPredictor
variable {d m : ℕ}

private lemma mem_product_iff_forall₂ {α : Type} {ls : List (List α)} {xs : List α} :
    xs ∈ D4.product ls ↔ List.Forall₂ (· ∈ ·) xs ls := by
  induction ls generalizing xs with
  | nil =>
    simp [D4.product]
  | cons a rest ih =>
    simp only [D4.product, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, ys, hys, rfl⟩
      exact .cons hu (ih.mp hys)
    · intro h
      cases h with
      | cons hu hrest =>
        exact ⟨_, hu, _, ih.mpr hrest, rfl⟩

private lemma rows_project_eq (I : IRec d) (rs : List (D4.Inc d)) :
    D4.rows (D4.project I rs) = rs := by
  unfold D4.rows D4.project
  dsimp only
  induction rs with
  | nil => rfl
  | cons p rs ih => simp [ih]

private lemma rows_signed_eq (ms : List (D4.Inc d)) (I : IRec2 d) :
    D4.rows (D4.signed ms I) = D4.rows I := rfl

private lemma parity_nil_eq_false (q : D4.Inc d) : D4.parity ([] : List (D4.Inc d)) q = false := by
  unfold D4.parity
  split_ifs <;> rfl

private lemma signed_nil_eq (I : IRec2 d) : D4.signed ([] : List (D4.Inc d)) I = I := by
  unfold D4.signed
  have hfold : ∀ (l : List (D4.Inc d)) (b : Bool),
      l.foldl (fun acc q => acc ^^ D4.parity [] q) b = b := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons q l ih => intro b; simp [parity_nil_eq_false]
  rw [hfold]

private lemma emit_nil_indep_w (L : Plan d) (x : Instc d) (w w' : Word d x.t)
    (F : D4.Frame d x.t) {v : WWord d} (hterm : D4.terminal F.hist = .wd v) :
    D4.emit L x w [] F = D4.emit L x w' [] F := by
  unfold D4.emit
  dsimp only
  congr 1
  unfold D4.declarations
  dsimp only
  rw [hterm]
  cases (D4.signed [] F.recd).base.strPiv <;> rfl

private lemma outputs_ch_ne (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d)
    {r : RowD} (hr : r ∈ D4.outputs x w i s) : r.ch ≠ .fore ∧ r.ch ≠ .stop := by
  unfold D4.outputs at hr
  obtain ⟨path, _, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · simp [D4.vacant]
  · obtain ⟨q, _, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · obtain ⟨⟨e, test⟩, _, hr⟩ := List.mem_filterMap.mp hr
      dsimp only at hr
      by_cases hqe : q = e
      · simp [hqe] at hr
      · simp only [hqe, ↓reduceIte, Option.some.injEq] at hr
        rw [← hr]; simp

private lemma alternatives_ch (N : ℕ) (dir : Bool) {r r' : RowD}
    (h : r' ∈ D4.alternatives N dir r) : r'.ch = r.ch := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · split_ifs at h with hds
    · obtain ⟨h', _, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rcases List.mem_singleton.mp h with rfl; rfl
    · cases h

private lemma terms_ch (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) {r r' : RowD} (h : r' ∈ D4.terms L x w s dir gap r) :
    r'.ch = r.ch := by
  unfold D4.terms at h
  dsimp only at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · rcases List.mem_append.mp h with hc | hch
    · cases hrc : r.ch <;> simp only [hrc] at hc
      · rcases List.mem_append.mp hc with h1 | h2
        · split_ifs at h1
          · cases h1
          · rcases List.mem_singleton.mp h1 with rfl; rfl
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · rcases List.mem_singleton.mp hj with rfl; rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch; rfl

private lemma stopped_mem_pred_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    {ij : D4.Span} (hi : ij.1 < x.t) (q : D4.Inc d) :
    (q ∈ D4.stopped L x w ij ∧ isPredRow q) ↔
      q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop) := by
  unfold D4.stopped
  rw [dif_pos hi]
  set s := slotL (letterAt w ⟨ij.1, hi⟩)
  set v0 := D4.vacant ij.1 s .stop
  have hv0_traj : ({ v0 with traj := legsEdgeCount v0 } : RowD) = v0 := rfl
  constructor
  · rintro ⟨hq, hpred⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    unfold D4.terms at hr
    dsimp only at hr
    rw [hv0_traj] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · exfalso
      rcases List.mem_append.mp hr with hc | hch
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        rcases hpred.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch
        rcases hpred.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
  · rintro rfl
    refine ⟨List.mem_map.mpr ⟨v0, ?_, rfl⟩, ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    unfold D4.terms
    dsimp only
    rw [hv0_traj]
    exact List.mem_cons_self

private lemma atSlot_mem_pred_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    (j : ℕ) (s : Fin d) (q : D4.Inc d) :
    (q ∈ D4.atSlot L x w j j none s ∧ isPredRow q) ↔
      (q = D4.annotate j none (D4.vacant j s .fore) ∨
        ∃ r < D4.depth x w j s,
          q = D4.annotate j none { D4.vacant j s .fore with term := .n16A r }) := by
  set v0 := D4.vacant j s .fore
  have hv0_traj : ({ v0 with traj := legsEdgeCount v0 } : RowD) = v0 := rfl
  have hv0_alt : D4.alternatives x.t true v0 = [v0] := rfl
  constructor
  · rintro ⟨hq, hpred⟩
    unfold D4.atSlot at hq
    dsimp only at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
    obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
    have hch : r.ch = r₀.ch := (terms_ch L x w s true 0 hr₂).trans (alternatives_ch x.t true hr₁)
    rcases List.mem_cons.mp hr₀ with rfl | hr₀_out
    · simp only [Option.isNone_none] at hr₁ hr₂
      rw [hv0_alt] at hr₁
      rcases List.mem_singleton.mp hr₁ with rfl
      unfold D4.terms at hr₂
      dsimp only at hr₂
      rw [hv0_traj] at hr₂
      rcases List.mem_cons.mp hr₂ with rfl | hr₂
      · exact Or.inl rfl
      · rcases List.mem_append.mp hr₂ with hc | hch'
        · have hch0 : v0.ch = .fore := rfl
          have hpos0 : v0.pos = j := rfl
          simp only [hch0, hpos0, ↓reduceIte, List.nil_append, List.mem_flatMap,
            List.mem_range] at hc
          obtain ⟨k, hk, hmem⟩ := hc
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact Or.inr ⟨k, hk, rfl⟩
          · rcases List.mem_singleton.mp hmem with rfl
            exfalso
            rcases hpred.2.2 with ⟨_, h1 | ⟨k', h2⟩⟩ | ⟨h3, _⟩
            · cases h1
            · cases h2
            · cases h3
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch'
          exfalso
          rcases hpred.2.2 with ⟨_, h1 | ⟨k', h2⟩⟩ | ⟨h3, _⟩
          · cases h1
          · cases h2
          · cases h3
    · exfalso
      have hne := outputs_ch_ne x w j s hr₀_out
      rcases hpred.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact hne.1 (hch.symm.trans hc)
      · exact hne.2 (hch.symm.trans hc)
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨?_, ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
      unfold D4.atSlot
      dsimp only
      simp only [Option.isNone_none]
      refine List.mem_map.mpr ⟨v0, List.mem_flatMap.mpr ⟨v0, ?_, ?_⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨v0, List.mem_cons_self, by rw [hv0_alt]; exact List.mem_cons_self⟩
      · unfold D4.terms; dsimp only; rw [hv0_traj]; exact List.mem_cons_self
    · refine ⟨?_, ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr ⟨k, rfl⟩⟩⟩⟩
      unfold D4.atSlot
      dsimp only
      simp only [Option.isNone_none]
      refine List.mem_map.mpr ⟨{ v0 with term := .n16A k }, List.mem_flatMap.mpr ⟨v0, ?_, ?_⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨v0, List.mem_cons_self, by rw [hv0_alt]; exact List.mem_cons_self⟩
      · unfold D4.terms; dsimp only; rw [hv0_traj]
        refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        have hch0 : v0.ch = .fore := rfl
        have hpos0 : v0.pos = j := rfl
        have htr0 : legsEdgeCount v0 = v0.traj := rfl
        simp only [hch0, hpos0, htr0, ↓reduceIte, List.nil_append, List.mem_flatMap, List.mem_range]
        exact ⟨k, hk, List.mem_cons_self⟩

private lemma project_rows_eq {sk : IRec d} {rs : List (D4.Inc d)} :
    D4.project (D4.project sk rs).base rs = D4.project sk rs := rfl

private lemma wire_single_pred_iff (x : Instc d) (w : Word d x.t)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (F G : D4.Frame d x.t) (hproj : ∃ sk rs0, F.recd = D4.project sk rs0)
    (hG : ∀ q ∈ D4.rows G.recd, isPredRow q) :
    G ∈ D4.wire x w ds rs F ↔ (G = F ∧ ∀ q ∈ D4.rows F.recd, isPredRow q) := by
  have harrows_ch : ∀ q q', q' ∈ D4.arrows x w ds rs q → q'.1.ch = q.1.ch := by
    intro q q' hq'
    unfold D4.arrows at hq'
    split_ifs at hq' with h1 h2
    · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq'
      unfold D4.matchInput at hy
      cases hq1 : q.1.matIO with
      | none => simp [hq1] at hy
      | some pe =>
        cases hy1 : y.1.matIO with
        | none => simp [hq1, hy1] at hy
        | some pa =>
          by_cases hg : q.2.wd ≠ y.2.wd ∧ pe.2 = pa.1
          · simp [hq1, hy1, hg] at hy
            rw [← hy]
          · simp [hq1, hy1, hg] at hy
    · cases ht : D4.tagOf x q.1 with
      | none => simp [ht] at hq'
      | some a =>
        simp only [ht] at hq'
        obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp hq'
        unfold D4.land at hD
        simp only [Option.bind_eq_bind, guard, Option.pure_def] at hD
        by_cases hg : q.2.wd ≠ D.owner ∨ D.str = true
        · simp only [hg, ↓reduceIte, Option.bind_some] at hD
          cases hf : D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags) with
          | none => simp [hf] at hD
          | some fn =>
            simp only [hf, Option.bind_some, Option.some.injEq] at hD
            rw [← hD]
        · simp [hg] at hD
    · rcases List.mem_singleton.mp hq' with rfl; rfl
  have hprod_single : ∀ l : List (D4.Inc d),
      (∀ q ∈ l, isPredRow q) →
      D4.product (l.map (D4.arrows x w ds rs)) = [l] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [List.map_cons, D4.product, isPredRow_arrows_eq (hl q List.mem_cons_self),
        ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)), List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_cons, List.map_nil]
  obtain ⟨sk, rs0, hFrec⟩ := hproj
  have hFrows : D4.rows F.recd = rs0 := hFrec ▸ rows_project_eq sk rs0
  constructor
  · intro hmem
    unfold D4.wire at hmem
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hmem
    have hqs_eq : D4.rows (D4.project F.recd.base qs) = qs := rows_project_eq _ _
    rw [hqs_eq] at hG
    have hfa : List.Forall₂ (fun q' q => q' ∈ D4.arrows x w ds rs q) qs (D4.rows F.recd) := by
      have := mem_product_iff_forall₂.mp hqs
      rwa [List.forall₂_map_right_iff] at this
    have hpredF : ∀ q ∈ D4.rows F.recd, isPredRow q := by
      intro q hq
      obtain ⟨q', hq', hq'in⟩ := forall2_mem_right hfa hq
      have hch := harrows_ch q q' hq'in
      have hq'p := hG q' hq'
      have hnomat : q.1.ch ≠ .mat := by rw [← hch]; exact isPredRow_no_mat hq'p
      have hnodem : D4.demand q.1 = false := by
        unfold D4.demand
        rw [← hch]
        exact isPredRow_not_demand hq'p
      unfold D4.arrows at hq'in
      rw [if_neg hnomat, if_neg (by rw [hnodem]; decide)] at hq'in
      rcases List.mem_singleton.mp hq'in with rfl
      exact hq'p
    rw [hprod_single _ hpredF] at hqs
    rcases List.mem_singleton.mp hqs with rfl
    refine ⟨?_, hpredF⟩
    rcases F with ⟨Fh, Fr⟩
    dsimp only at hFrec hFrows ⊢
    subst hFrec
    rw [hFrows]
    rfl
  · rintro ⟨hGF, hpredF⟩
    rw [hGF]
    unfold D4.wire
    rw [hprod_single _ hpredF]
    refine List.mem_map.mpr ⟨D4.rows F.recd, List.mem_singleton_self _, ?_⟩
    rcases F with ⟨Fh, Fr⟩
    dsimp only at hFrec hFrows ⊢
    subst hFrec
    rw [hFrows]
    rfl

private lemma cyclesOK_nil : D4.cyclesOK ([] : List (D4.Inc d)) :=
  ⟨List.nodup_nil, List.nodup_nil, fun _ h => by cases h⟩

private lemma matrix_single_pred_nil {t : ℕ} (F : D4.Frame d t)
    (hpred : ∀ q ∈ D4.rows F.recd, isPredRow q) :
    D4.matrix [F] = [] := by
  unfold D4.matrix
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_eq_nil_iff,
    beq_iff_eq]
  intro q hq
  exact isPredRow_no_mat (hpred q hq)

private lemma decorate_single_pred_iff (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) (I : Part d x.t) (hpred : ∀ q ∈ D4.rows I.recd, isPredRow q) :
    [I] ∈ D4.decorate L p x w [h] ↔
      ∃ F ∈ D4.frames L p x w h, I = D4.emit L x w [] F := by
  classical
  have hprod1 : ∀ {α : Type} (l : List α) (xs : List α),
      xs ∈ D4.product [l] ↔ ∃ a ∈ l, xs = [a] := by
    intro α l xs
    simp [D4.product]
  constructor
  · intro hdec
    unfold D4.decorate at hdec
    obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
    obtain ⟨F, hF, rfl⟩ := (hprod1 _ fs).mp (by simpa using hfs)
    obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
    obtain ⟨G, hG, rfl⟩ := (hprod1 _ wired).mp (by simpa using hwired)
    dsimp only at he
    by_cases hcyc : D4.cyclesOK (D4.matrix [G])
    · rw [if_pos hcyc] at he
      have hGI : D4.emit L x w (D4.matrix [G]) G = I :=
        (List.cons.inj (Option.some.inj he)).1
      have hGpred : ∀ q ∈ D4.rows G.recd, isPredRow q := by
        intro q hq
        apply hpred q
        rw [← hGI]
        exact hq
      have hFproj : ∃ sk rs0, F.recd = D4.project sk rs0 := by
        unfold D4.frames at hF
        obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨front, _, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨back, _, rfl⟩ := List.mem_map.mp hF
        exact ⟨_, _, rfl⟩
      have ⟨hGF, _⟩ := (wire_single_pred_iff x w _ _ F G hFproj hGpred).mp hG
      subst hGF
      have hms : D4.matrix [G] = [] := matrix_single_pred_nil G hGpred
      rw [hms] at hGI
      exact ⟨G, hF, hGI.symm⟩
    · rw [if_neg hcyc] at he; cases he
  · rintro ⟨F, hF, rfl⟩
    have hFpred : ∀ q ∈ D4.rows F.recd, isPredRow q := hpred
    have hFproj : ∃ sk rs0, F.recd = D4.project sk rs0 := by
      unfold D4.frames at hF
      obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
      obtain ⟨front, _, hF⟩ := List.mem_flatMap.mp hF
      obtain ⟨back, _, rfl⟩ := List.mem_map.mp hF
      exact ⟨_, _, rfl⟩
    unfold D4.decorate
    refine List.mem_flatMap.mpr ⟨[F], (hprod1 _ [F]).mpr ⟨F, hF, rfl⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨[F], (hprod1 _ [F]).mpr
      ⟨F, (wire_single_pred_iff x w _ _ F F hFproj hFpred).mpr ⟨rfl, hFpred⟩, rfl⟩, ?_⟩
    dsimp only
    rw [matrix_single_pred_nil F hFpred, if_pos cyclesOK_nil]
    rfl

/-- Exact decomposition of a single-part predictable `.D` placement from `finals L p x ∅`. -/
theorem pred_part_structure (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist]) (hpred : isPredPart L p x I) :
    ∃ (b : D4.Block d) (v : WWord d) (j : ℕ) (front : List (D4.Inc d)) (q_back : D4.Inc d),
      [b] ∈ D4.group L.block.g (P21.Path.replayAt L p x ∅ idx)
        (P21.Path.replayAt L p x ∅ idx).work [] ∧
      I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx) b ∧
      b.terminal = .wd v ∧ v.st = .CD j ∧ D4.terminal I.hist = .wd v ∧
      0 < j ∧ j < x.t ∧ I.recd.base.tmark = j ∧
      (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) ∧
      D4.rows I.recd = front ++ [q_back] ∧
      (∀ q ∈ front, q.1.ch = .stop ∧ q.1.term = .static ∧ q.2.nm = none ∧ q.1.tgt = none ∧
        q.1.pos ∈ I.recd.base.strPiv ∧
        ∃ hi : q.1.pos < x.t, q.1.slot = some (slotL (letterAt w ⟨q.1.pos, hi⟩)).val) ∧
      (q_back.1.ch = .fore ∧
        (q_back.1.term = .static ∨ ∃ r < D4.depth x w j I.recd.base.tslot, q_back.1.term = .n16A r) ∧
        q_back.2.nm = none ∧ q_back.1.tgt = none ∧ q_back.1.pos = j ∧
        q_back.1.slot = some I.recd.base.tslot.val) ∧
      I = D4.emit L x w [] ⟨I.hist, I.recd⟩ := by
  let a := P21.Path.replayAt L p x ∅ idx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
    (fun n hn => by simp at hn) hidx hsp
  have hlen : bs.length = 1 := by
    have := congrArg List.length hlay
    simp only [List.length_map, List.length_singleton] at this
    exact this.symm
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hhist : I.hist = D4.restrictTo L.block.g p.R a b := (List.cons.inj hlay).1
  obtain ⟨F, hF, hIeq⟩ := (decorate_single_pred_iff L p x w I.hist I hpred.2).mp hdec
  unfold D4.frames at hF
  obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF
  have hIrec : I.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ back) := by
    rw [hIeq]; exact signed_nil_eq _
  have hIrows : D4.rows I.recd = front ++ back := hIrec ▸ rows_project_eq _ _
  have hterm_eq : D4.terminal I.hist = b.terminal := by
    rw [hhist]; exact RiskD9.terminal_restrict _ _ _ _
  have htk_b : D4.kind b.terminal = .D := by
    have htk := hpred.1.1
    rw [hIrec] at htk
    simpa [D4.project, D4.skeleton, hterm_eq] using htk
  cases hbt : b.terminal with
  | ob lo hi att => rw [hbt] at htk_b; cases htk_b
  | wd v =>
    have hterm_I : D4.terminal I.hist = .wd v := hterm_eq.trans hbt
    have hvcd : ∃ j, v.st = .CD j := by
      rw [hbt] at htk_b
      cases hst : v.st <;> simp [D4.kind, kindOf, hst] at htk_b ⊢
    obtain ⟨j, hvst⟩ := hvcd
    have hpiv := empty_single_cd_pivots hd L p x hr hg hidx hbs hbt hvst
    dsimp only at hpiv
    have hsk_tmark : (D4.skeleton p.R I.hist s).tmark = j := by
      rw [hhist]; exact hpiv.2.2.1
    have hsk_strPiv : (D4.skeleton p.R I.hist s).strPiv =
        (D4.skeleton p.R (D4.restrictTo L.block.g p.R a b) ⟨0, by omega⟩).strPiv := by
      rw [hhist]; rfl
    have hItmark : I.recd.base.tmark = j := by rw [hIrec]; exact hsk_tmark
    have hItslot : I.recd.base.tslot = s := by rw [hIrec]; rfl
    have hIstrPiv : I.recd.base.strPiv = (D4.skeleton p.R I.hist s).strPiv := by rw [hIrec]; rfl
    have hpw : (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) := by
      rw [hIstrPiv, hsk_strPiv]; exact hpiv.2.2.2.1
    have hstr_lt : ∀ r ∈ (D4.skeleton p.R I.hist s).strPiv, 0 < r ∧ r < j := by
      rw [hsk_strPiv]; exact hpiv.2.2.2.2
    -- Analyze `back`
    unfold D4.terminalRows at hback
    rw [hterm_I] at hback
    dsimp only at hback
    rw [hvst] at hback
    obtain ⟨q_back, hqb_mem, rfl⟩ := List.mem_map.mp hback
    have hqb_pred : isPredRow q_back := hpred.2 q_back (by rw [hIrows]; simp)
    have hqb_spec := (atSlot_mem_pred_iff L x w j s q_back).mp ⟨hqb_mem, hqb_pred⟩
    -- Analyze `front`
    have hfa_front : List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) front
        ((D4.skeleton p.R I.hist s).strPiv.zip
          ((D4.skeleton p.R I.hist s).strPiv.tail ++ [(D4.skeleton p.R I.hist s).tmark])) := by
      have := mem_product_iff_forall₂.mp hfront
      unfold D4.stopMenus at this
      rwa [List.forall₂_map_right_iff] at this
    refine ⟨b, v, j, front, q_back, hbs, hhist, hbt, hvst, hterm_I, hpiv.1, hpiv.2.1, hItmark, hpw,
      hIrows, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨ij, hij_zip, hq_stop⟩ := forall2_mem_left hfa_front hq
      have hij_mem : ij.1 ∈ (D4.skeleton p.R I.hist s).strPiv := (List.of_mem_zip hij_zip).1
      have hij_lt : ij.1 < x.t := lt_trans (hstr_lt ij.1 hij_mem).2 hpiv.2.1
      have hq_pred : isPredRow q := hpred.2 q (by rw [hIrows]; exact List.mem_append_left _ hq)
      have hq_eq := (stopped_mem_pred_iff L x w hij_lt q).mp ⟨hq_stop, hq_pred⟩
      subst hq_eq
      refine ⟨rfl, rfl, rfl, rfl, hIstrPiv ▸ hij_mem, hij_lt, rfl⟩
    · rw [hItslot]
      rcases hqb_spec with rfl | ⟨r, hr_lt, rfl⟩
      · exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, Or.inr ⟨r, hr_lt, rfl⟩, rfl, rfl, rfl, rfl⟩
    · rw [hIrec]
      exact hIeq

/-- Prefix-locality of single-part predictable decoration `[I] ∈ D4.decorate L p x w [I.hist]`. -/
theorem pred_decorate_single_iff (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {w w' : Word d x.t}
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hpred : isPredPart L p x I)
    (hslots : ∀ k : Fin x.t, k.val < I.recd.base.tmark → slotL (letterAt w k) = slotL (letterAt w' k)) :
    [I] ∈ D4.decorate L p x w [I.hist] ↔ [I] ∈ D4.decorate L p x w' [I.hist] := by
  have himp : ∀ (w₁ w₂ : Word d x.t),
      (∀ k : Fin x.t, k.val < I.recd.base.tmark → slotL (letterAt w₁ k) = slotL (letterAt w₂ k)) →
      [I] ∈ D4.decorate L p x w₁ [I.hist] → [I] ∈ D4.decorate L p x w₂ [I.hist] := by
    intro w₁ w₂ hsl hdec₁
    obtain ⟨b, v, j, front, q_back, hbs, hhist, hbt, hvst, hterm_I, hj0, hjt, hItmark, hpw,
      hIrows, hfront_spec, hqb_spec, hIeq⟩ :=
      pred_part_structure hd L p x hr hg w₁ hidx hsp hdec₁ hpred
    have hv : ∀ m ≤ j, SCB25.bareVtx x.P w₁ m = SCB25.bareVtx x.P w₂ m :=
      bareVtx_congr_of_slots x.P hjt.le (fun k hk => hsl k (hItmark ▸ hk))
    have hdepth : D4.depth x w₁ j I.recd.base.tslot = D4.depth x w₂ j I.recd.base.tslot :=
      depth_congr x I.recd.base.tslot (hv j le_rfl) (hv (j - 1) (by omega))
    obtain ⟨F, hF, hIF⟩ := (decorate_single_pred_iff L p x w₁ I.hist I hpred.2).mp hdec₁
    unfold D4.frames at hF
    obtain ⟨s, hs_slot, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨front', hfront', hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨back', hback', rfl⟩ := List.mem_map.mp hF
    have hIrec : I.recd = D4.project (D4.skeleton p.R I.hist s) (front' ++ back') := by
      rw [hIF]; exact signed_nil_eq _
    have hItslot : I.recd.base.tslot = s := by rw [hIrec]; rfl
    have hsk_strPiv : (D4.skeleton p.R I.hist s).strPiv = I.recd.base.strPiv := by rw [hIrec]; rfl
    have hsk_tmark : (D4.skeleton p.R I.hist s).tmark = j := by rw [← hItmark, hIrec]; rfl
    have hfront_in : front' ∈ D4.product (D4.stopMenus L x w₂ (D4.skeleton p.R I.hist s)) := by
      have hfa := mem_product_iff_forall₂.mp hfront'
      unfold D4.stopMenus at hfa ⊢
      rw [List.forall₂_map_right_iff] at hfa
      rw [mem_product_iff_forall₂, List.forall₂_map_right_iff]
      have hpred_f : ∀ q ∈ front', isPredRow q := fun q hq => by
        apply hpred.2 q
        rw [hIrec, rows_project_eq]
        exact List.mem_append_left _ hq
      have hij_lt_f : ∀ ij ∈ (D4.skeleton p.R I.hist s).strPiv.zip
            ((D4.skeleton p.R I.hist s).strPiv.tail ++ [(D4.skeleton p.R I.hist s).tmark]),
          ij.1 < j := fun ij hij => by
        have hij_mem : ij.1 ∈ I.recd.base.strPiv := by
          rw [← hsk_strPiv]; exact (List.of_mem_zip hij).1
        exact (List.pairwise_append.mp hpw).2.2 ij.1 hij_mem j List.mem_cons_self
      have hgen : ∀ (fs : List (D4.Inc d)) (zs : List D4.Span),
          List.Forall₂ (fun q ij => q ∈ D4.stopped L x w₁ ij) fs zs →
          (∀ q ∈ fs, isPredRow q) → (∀ ij ∈ zs, ij.1 < j) →
          List.Forall₂ (fun q ij => q ∈ D4.stopped L x w₂ ij) fs zs := by
        intro fs zs hrel
        induction hrel with
        | nil => intro _ _; exact .nil
        | @cons q ij qs ijs hq_in _ ih =>
          intro hpf hlf
          have hij_lt_j : ij.1 < j := hlf ij List.mem_cons_self
          have hij_lt : ij.1 < x.t := lt_trans hij_lt_j hjt
          have hq_eq := (stopped_mem_pred_iff L x w₁ hij_lt q).mp ⟨hq_in, hpf q List.mem_cons_self⟩
          have hsl_k : slotL (letterAt w₁ ⟨ij.1, hij_lt⟩) = slotL (letterAt w₂ ⟨ij.1, hij_lt⟩) :=
            hsl ⟨ij.1, hij_lt⟩ (hItmark.symm ▸ hij_lt_j)
          refine .cons ((stopped_mem_pred_iff L x w₂ hij_lt q).mpr (by rw [← hsl_k]; exact hq_eq)).1
            (ih (fun r hr => hpf r (List.mem_cons_of_mem _ hr))
                (fun p hp => hlf p (List.mem_cons_of_mem _ hp)))
      exact hgen _ _ hfa hpred_f hij_lt_f
    have hback_in : back' ∈ D4.terminalRows L x w₂ I.hist s := by
      unfold D4.terminalRows at hback' ⊢
      rw [hterm_I] at hback' ⊢
      dsimp only at hback' ⊢
      rw [hvst] at hback' ⊢
      obtain ⟨qb, hqb_in, rfl⟩ := List.mem_map.mp hback'
      have hqb_pred : isPredRow qb := by
        apply hpred.2 qb
        rw [hIrec, rows_project_eq]
        simp
      have hqb_eq := (atSlot_mem_pred_iff L x w₁ j s qb).mp ⟨hqb_in, hqb_pred⟩
      refine List.mem_map.mpr ⟨qb, ?_, rfl⟩
      rw [hItslot] at hdepth
      rw [hdepth] at hqb_eq
      exact ((atSlot_mem_pred_iff L x w₂ j s qb).mpr hqb_eq).1
    have hF₂ : ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front' ++ back')⟩ ∈
        D4.frames L p x w₂ I.hist := by
      unfold D4.frames
      exact List.mem_flatMap.mpr ⟨s, hs_slot,
        List.mem_flatMap.mpr ⟨front', hfront_in, List.mem_map.mpr ⟨back', hback_in, rfl⟩⟩⟩
    refine (decorate_single_pred_iff L p x w₂ I.hist I hpred.2).mpr ⟨_, hF₂, ?_⟩
    rw [hIF]
    exact emit_nil_indep_w L x w₁ w₂ _ hterm_I
  exact ⟨himp w w' hslots, himp w' w fun k hk => (hslots k hk).symm⟩

end ZeroDriftPredictor

end CritFPTAS.CA1V2J.P16.altAgy
end
