import CritFPTAS.CA1V2_P16_alt_agy_Replay

/-! # Replay decay, including attachments to permanent walls

This strengthens altAgy's replay table estimates. A local move either
leaves its run factors on a live word or freezes them in the obstacle
product. Tracking both simultaneously preserves every thetaW factor.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.WallRun
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 ConcreteCA1.L
open SC.Phi.N.lemmaB_inj_aux P3 P12 P12.altCodex P16 altAgy
open private altAgy.wdeg altAgy.frozenProd altAgy.eval_le_env
  altAgy.env_product_le altAgy.step_inv altAgy.decode_localMove
  altAgy.focus_three_aux altAgy.neighbour_unf altAgy.neighbour_wd
  altAgy.runs_le_two altAgy.fixed_spinTable_norm
  altAgy.wdeg_items altAgy.degree_sum altAgy.restrict_mem
  altAgy.extract_placement altAgy.words_tracks altAgy.sub_flatMap
  altAgy.layer_fixed altAgy.quadrature_nonempty
  from CritFPTAS.CA1V2_P16_alt_agy_Replay

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d g m t : ℕ}

def hours (s : Step) : ℕ := (s.runs.map fun a => a.2.2.1).sum

def time (r : Replay d t) : ℕ := (r.steps.map hours).sum

private theorem recorded {l : List (Item d)} {s : Step} {m : Move d}
    (h : D4.localMove g l s = some m) : (m.runs.map D3.Run.len).sum = hours s := by
  unfold D4.localMove at h
  cases hf : focus l with
  | none => simp [hf] at h
  | some q =>
    obtain ⟨pre,left,w,right,post⟩ := q
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp h
    have ht := List.find?_some hb
    simp only [decide_eq_true_eq] at ht
    have hh : b.runs.map Run.entry = s.runs := ht.2.2.2.2.2.1
    cases Option.some.inj he
    rw [hours,← hh,List.map_map]
    rfl

private def runFree (ws : List (Item d)) : ℕ := ((words ws).map (·.l)).sum

private lemma runFree_append (xs ys : List (Item d)) : runFree (xs ++ ys) = runFree xs + runFree ys := by
  simp [runFree, words, List.filterMap_append]

private lemma runFree_neighbour (f : Tape) (i : ℕ) (x : Item d) :
    runFree [D4.neighbour f i x] = runFree [x] := by
  cases x <;> rfl

private lemma runFree_wrap (l r y : Item d) (jl jr : Bool) :
    runFree (wrap l r jl jr y) + prepaid (·.l) jl l + prepaid (·.l) jr r =
      runFree [l] + runFree [y] + runFree [r] := by
  unfold wrap
  cases jl <;> cases jr <;> cases l <;> cases r <;> cases y <;>
    simp [runFree, words, prepaid] <;> ring

private lemma runFree_five (xs ys : List (Item d)) (a b c : Item d) :
    runFree (xs ++ a :: b :: c :: ys) = runFree xs + runFree [a] + runFree [b] + runFree [c] + runFree ys := by
  cases a <;> cases b <;> cases c <;> simp [runFree, words, List.filterMap_append] <;> ring


private def absorbed (m : Move d) :=
  m.word.l + (m.runs.map D3.Run.len).sum + prepaid (·.l) (jRE m.events) m.right +
    prepaid (·.l) (jLE m.events) m.left

private def frozenDegree (m : Move d) :=
  m.word.deg + prepaid (·.deg) (jLE m.events) m.left + prepaid (·.deg) (jRE m.events) m.right

private theorem move_decay (hd : 2 ≤ d) {l : Layer d} {s : Step} {m : Move d}
    (hg : Good l) (hm : D4.localMove g l.work s = some m) :
    runFree m.work + (if isOb m.result then absorbed m else 0) = runFree l.work + hours s ∧
    ∀ σ, UnitSpins σ → |altAgy.frozenProd (l.applyMove m) σ| ≤
      (if isOb m.result then replayUnit d ^ frozenDegree m * thetaW d ^ absorbed m else 1) *
        |altAgy.frozenProd l σ| := by
  rw [← recorded hm]
  obtain ⟨pre, left, w, right, post, hf, b, hb, rfl⟩ := altAgy.decode_localMove hm
  obtain ⟨he, hu, hr⟩ := focus_spec hf
  have h3 := altAgy.focus_three_aux (D4.neighbour (D4.frontier s) 0 left)
    (D4.neighbour (D4.frontier s) 3 right) w hu
    (by rw [altAgy.neighbour_unf]; exact hr _ List.mem_cons_self)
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
    intro y hy; change b.left = .wd y at hy; rw [hbl] at hy; rw [he, altAgy.neighbour_wd hy]; simp
  have hR : ∀ y, m.right = .wd y → Item.wd y ∈ l.work := by
    intro y hy; change b.right = .wd y at hy; rw [hbr] at hy; rw [he, altAgy.neighbour_wd hy]; simp
  have hlength : runFree l.work = runFree pre + runFree [m.left] + m.word.l + runFree [m.right] + runFree post := by
    change runFree l.work = runFree pre + runFree [b.left] + b.word.l + runFree [b.right] + runFree post
    rw [he, runFree_five, hbl, hbr, hbw, runFree_neighbour, runFree_neighbour]
    have : runFree [Item.wd w] = w.l := by simp [runFree, words]
    rw [this]
  have htwo : m.runs.length ≤ 2 := by change b.runs.length ≤ 2; exact altAgy.runs_le_two hb_in
  have hw_unf : m.word.st.unfinished = true := by change b.word.st.unfinished = true; rw [hbw]; exact hu
  have hwrap := runFree_wrap m.left m.right m.result (jLE m.events) (jRE m.events)
  have hwork : runFree m.work + prepaid (·.l) (jLE m.events) m.left +
      prepaid (·.l) (jRE m.events) m.right =
      runFree pre + runFree [m.left] + runFree [m.result] + runFree [m.right] + runFree post := by
    change runFree (pre ++ wrap m.left m.right (jLE m.events) (jRE m.events) m.result ++ post) + _ + _ = _
    rw [runFree_append, runFree_append]
    omega
  cases hres : b.result with
  | wd u =>
    have hres' : m.result = .wd u := hres

    have hl : u.l = m.word.l + (m.runs.map D3.Run.len).sum +
        prepaid (·.l) (jLE m.events) m.left + prepaid (·.l) (jRE m.events) m.right :=
      (step_data hb_in hres).len
    constructor
    · rw [hres', show runFree [Item.wd u] = u.l by simp [runFree,words]] at hwork

      simp only [isOb,Bool.false_eq_true,if_false]
      rw [← hres]
      change runFree m.work + 0 = runFree l.work + (m.runs.map Run.len).sum
      omega
    · intro σ _
      simp [Layer.applyMove,isOb,altAgy.frozenProd]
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

    constructor
    · rw [hres', show runFree [Item.ob lo hi att] = 0 by simp [runFree,words]] at hwork

      simp only [isOb,if_true]
      rw [← hres]
      change runFree m.work + absorbed m = runFree l.work + (m.runs.map Run.len).sum
      unfold absorbed
      omega
    · intro σ hσ
      simp only [Layer.applyMove, isOb, if_true, altAgy.frozenProd, List.map_cons,
        List.prod_cons, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (altAgy.eval_le_env hd hσ _).trans ((altAgy.env_product_le hd hg hmem hL hR htwo hσ).trans ?_)
      have hs1 := stagePrice_one d
      have hth0 := (thetaW_pos hd).le
      have hL_st := hst_i (jLE m.events) m.left hL
      have hR_st := hst_i (jRE m.events) m.right hR
      have hpow_st : 1 + stages m.word + prepaid stages (jRE m.events) m.right +
          prepaid stages (jLE m.events) m.left ≤ 2 * Δ := by
        dsimp only [Δ]; omega
      unfold capWord capItem P12.altCodex.scale replayUnit
      rw [mul_pow, ← pow_mul]

      have htheta : thetaW d ^ m.word.l * thetaW d ^ (m.runs.map D3.Run.len).sum *
          thetaW d ^ prepaid (·.l) (jRE m.events) m.right *
          thetaW d ^ prepaid (·.l) (jLE m.events) m.left = thetaW d ^ absorbed m := by
        rw [← pow_add, ← pow_add, ← pow_add]
        rfl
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

        _ ≤ 3 ^ Δ * stagePrice d ^ (2 * Δ) * thetaW d ^ absorbed m := by
            rw [h3,htheta]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp (by positivity))
              (pow_nonneg hth0 _)


private theorem decay_step (hd : 2 ≤ d) {l : Layer d} {s : Step} {m : Move d}
    (hg : Good l) (hm : D4.localMove g l.work s = some m) (D : ℕ)
    (hw : altAgy.wdeg l.work ≤ D) (σ : Spins d) (hσ : UnitSpins σ)
    {A : ℝ} (ha : |altAgy.frozenProd l σ| * thetaW d ^ runFree l.work ≤ A * replayUnit d ^ (D - altAgy.wdeg l.work)) :
    |altAgy.frozenProd (l.applyMove m) σ| * thetaW d ^ runFree m.work ≤
      (A * thetaW d ^ hours s) * replayUnit d ^ (D - altAgy.wdeg (l.applyMove m).work) := by
  let k := if isOb m.result then frozenDegree m else 0
  let n := if isOb m.result then absorbed m else 0
  have hk : altAgy.wdeg (l.applyMove m).work + k = altAgy.wdeg l.work := (altAgy.step_inv hd hg hm).2.1
  obtain ⟨hn,hp⟩ := move_decay hd hg hm
  have hl : n + runFree m.work = runFree l.work + hours s := (Nat.add_comm ..).trans hn
  have hf : |altAgy.frozenProd (l.applyMove m) σ| ≤
      (replayUnit d ^ k * thetaW d ^ n) * |altAgy.frozenProd l σ| := by
    apply (hp σ hσ).trans
    unfold k n
    split <;> simp
  have ht := thetaW_pos hd
  have hu := replayUnit_pos d
  calc
    _ ≤ (replayUnit d ^ k * thetaW d ^ n) * |altAgy.frozenProd l σ| * thetaW d ^ runFree m.work :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = |altAgy.frozenProd l σ| * thetaW d ^ runFree l.work *
        (thetaW d ^ hours s * replayUnit d ^ k) := by
      have he := congrArg (fun j => thetaW d ^ j) hl
      simp only [pow_add] at he
      rw [show ∀ a b c d : ℝ, (a*b)*c*d = c*(b*d)*a by intros; ring,he]
      ring
    _ ≤ (A * replayUnit d ^ (D - altAgy.wdeg l.work)) * (thetaW d ^ hours s * replayUnit d ^ k) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by
      rw [show D - altAgy.wdeg (l.applyMove m).work = (D-altAgy.wdeg l.work)+k by omega,pow_add]
      ring

private theorem fold_decay (hd : 2 ≤ d) (D : ℕ) (ss : List Step) (l₀ l : Layer d)
    (hgood : Good l₀) (hwd : altAgy.wdeg l₀.work ≤ D)
    (hl : ss.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l₀ = some l)
    (σ : Spins d) (hσ : UnitSpins σ) {A : ℝ}
    (hfz : |altAgy.frozenProd l₀ σ| * thetaW d ^ runFree l₀.work ≤ A * replayUnit d ^ (D - altAgy.wdeg l₀.work)) :
    Good l ∧ altAgy.wdeg l.work ≤ D ∧
      |altAgy.frozenProd l σ| * thetaW d ^ runFree l.work ≤
        (A * thetaW d ^ (ss.map hours).sum) * replayUnit d ^ (D - altAgy.wdeg l.work) := by
  induction ss generalizing l₀ A with
  | nil =>
    cases Option.some.inj hl
    exact ⟨hgood,hwd,by simpa using hfz⟩
  | cons s ss ih =>
    simp only [List.foldlM_cons] at hl
    cases hmv : D4.localMove g l₀.work s with
    | none => simp [hmv] at hl
    | some m =>
      simp only [hmv, Option.map_some, Option.bind_eq_bind, Option.bind_some] at hl
      obtain ⟨hgood', hwd', _⟩ := altAgy.step_inv hd hgood hmv
      have he : (l₀.applyMove m).work = m.work := by
        unfold Layer.applyMove
        split <;> rfl
      have hb := decay_step hd hgood hmv D hwd σ hσ hfz
      have hx := ih (l₀.applyMove m) hgood' (by omega) hl (A := A * thetaW d ^ hours s) (by
        rw [he] at hb ⊢
        exact hb)
      simpa only [List.map_cons,List.sum_cons,pow_add,mul_assoc] using hx

private theorem free_bound (hd : 2 ≤ d) {l : Layer d} (hg : Good l) {σ : Spins d}
    (hσ : UnitSpins σ) (ws : List (WWord d)) (hws : ∀ u ∈ ws, Item.wd u ∈ l.work) :
    |(ws.map fun u => l.free u σ).prod| ≤
      replayUnit d ^ (ws.map (·.deg)).sum * thetaW d ^ (ws.map (·.l)).sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have ht := thetaW_pos hd
    have hu := replayUnit_pos d
    have hw := hg u (hws u List.mem_cons_self)
    have hc : capWord u ≤ replayUnit d ^ u.deg * thetaW d ^ u.l := by
      have hs := stagePrice_one d
      have hst : stages u ≤ 2 * u.deg := by unfold stages; split <;> omega
      unfold capWord P12.altCodex.scale replayUnit
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hst) (by positivity)) (by positivity)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,abs_mul,pow_add]
    refine (mul_le_mul ((hw.2 σ hσ).trans hc)
      (ih fun v hv => hws v (List.mem_cons_of_mem _ hv)) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)


private theorem fresh_empty {n : ℕ} (p : ℕ) (s : Source d n) (P : Finset ℕ) (zs : List D2.Span) :
    runFree (zs.map (D2.item p s P)) = 0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, show ∀ (a : Item d) b, a :: b = [a] ++ b by intros; rfl, runFree_append,ih]
    unfold D2.item
    split <;> simp [runFree,words,D2.freeWord]

/-- The actual runs, including those ending against walls, retain their theta factors. -/
theorem layer_decay (hd : 2 ≤ d) (L : Plan d) (p : Par) (hg : 1 ≤ L.block.g) (hr : 1 ≤ p.R)
    (r : Replay d t) (hs : r.src ∈ D2.sources d t)
    (hP : ∀ i ∈ D4.blockers r, i ≤ t) (hfix : r.fixed.Pairwise fun a b => a.2 < b.1)
    {l : Layer d} (hl : D9.layer L p r = some l)
    (hsub : words r.work = words l.work) {σ : Spins d} (hσ : UnitSpins σ) :
    |D9.evaluate r l σ| ≤ (3 * replayUnit d) ^ degTotal (r.src.degree p.R) * thetaW d ^ time r := by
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
  have hwd : altAgy.wdeg l₀.work ≤ D := by
    rw [hw0]
    refine (altAgy.wdeg_items p.R s P _).trans (altAgy.degree_sum hs _ ?_)
    exact hsep.imp fun h => by omega
  have hfz : ∀ θ, UnitSpins θ → |altAgy.frozenProd l₀ θ| ≤ 3 ^ D * replayUnit d ^ (D - altAgy.wdeg l₀.work) := by
    intro θ hθ
    have hfl : altAgy.frozenProd l₀ θ = (r.fixed.map fun z => D9.spinTable s z [] [] θ).prod := by
      simp [altAgy.frozenProd, l₀, Function.comp_def]
    rw [hfl]
    have hprod : ∀ zs : List D2.Span,
        |(zs.map fun z => D9.spinTable s z [] [] θ).prod| ≤
          3 ^ (zs.map fun z => degTotal (D2.degreeAt p.R s z)).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
        exact mul_le_mul (altAgy.fixed_spinTable_norm hd hr hs z θ hθ) ih (abs_nonneg _) (by positivity)
    refine (hprod r.fixed).trans ?_
    refine (pow_le_pow_right₀ (by norm_num) (altAgy.degree_sum hs _ hfix)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (replayUnit_one d))
  have hfold : r.steps.foldlM (fun l s => (D4.localMove L.block.g l.work s).map l.applyMove) l₀ =
      some l := hl

  have hx : |altAgy.frozenProd l₀ σ| * thetaW d ^ runFree l₀.work ≤
      3 ^ D * replayUnit d ^ (D - altAgy.wdeg l₀.work) := by
    rw [show runFree l₀.work = 0 by rw [hw0]; exact fresh_empty ..,pow_zero,mul_one]
    exact hfz σ hσ
  obtain ⟨hgood',hwd',hfz'⟩ := fold_decay hd D r.steps l₀ l hgood hwd hfold σ hσ hx
  have hmem : ∀ u ∈ words l.work, Item.wd u ∈ l.work := by
    intro u hu'
    obtain ⟨y,hy,hyu⟩ := List.mem_filterMap.mp hu'
    cases y <;> simp at hyu
    exact hyu ▸ hy
  have hw := free_bound hd hgood' hσ _ hmem
  have hu1 := replayUnit_pos d
  unfold D9.evaluate
  rw [abs_mul]
  change |((words r.work).map fun u => l.free u σ).prod| * |altAgy.frozenProd l σ| ≤ _
  rw [hsub]
  calc
    _ ≤ (replayUnit d ^ altAgy.wdeg l.work * thetaW d ^ runFree l.work) * |altAgy.frozenProd l σ| :=
      mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = replayUnit d ^ altAgy.wdeg l.work * (|altAgy.frozenProd l σ| * thetaW d ^ runFree l.work) := by ring
    _ ≤ replayUnit d ^ altAgy.wdeg l.work *
        ((3 ^ D * thetaW d ^ time r) * replayUnit d ^ (D - altAgy.wdeg l.work)) :=
      mul_le_mul_of_nonneg_left hfz' (by positivity)
    _ = (3 * replayUnit d) ^ D * thetaW d ^ time r := by
      rw [mul_left_comm, ← pow_add,Nat.add_sub_of_le hwd',mul_pow]
      ring


open P7.Shuffle P7.Shuffle.Sequence

private theorem block_words {bs : List (Block d)} {B : Block d} {a : Replay d t} {l : Layer d}
    (hal : Allocation g a l bs) (hB : B ∈ bs) :
    words B.work = (words a.work).filter fun u => D4.inside B.span u.s := by
  have hin (b : Block d) (hb : b ∈ bs) (u : WWord d) (hu : u ∈ words b.work) :
      b.span.1 ≤ u.s ∧ u.s ≤ b.span.2 := by
    have hw1 : (words b.work).Sublist (words a.work) := by
      rw [← hal.full, ← hal.free]
      exact (altAgy.sub_flatMap Block.work hb).filterMap _
    obtain ⟨y, hy, hyu⟩ := List.mem_filterMap.mp hu
    cases y <;> simp at hyu
    subst hyu
    obtain ⟨h1, h2⟩ := hal.inside b hb _ hy
    have hlo := hal.inv.lohi _ (by
      rw [hal.full]
      obtain ⟨z,hz,hzu⟩ := List.mem_filterMap.mp (hw1.subset hu)
      cases z <;> simp at hzu
      exact hzu ▸ hz)
    simp only [Item.lo, Item.hi] at h1 h2 hlo
    exact ⟨h1,hlo.trans h2⟩
  have outside (us : List (Block d)) (h : ∀ b ∈ us, b ∈ bs ∧
        (b.span.2 < B.span.1 ∨ B.span.2 < b.span.1)) :
      ((words (us.flatMap Block.work)).filter fun u => D4.inside B.span u.s) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    obtain ⟨q,hq,hqu⟩ := List.mem_filterMap.mp hu
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨hbs,hout⟩ := h b hb
    obtain ⟨h1,h2⟩ := hin b hbs u (List.mem_filterMap.mpr ⟨q,hq,hqu⟩)
    simp only [D4.inside,decide_eq_true_eq]
    omega
  obtain ⟨pre,post,e⟩ := List.append_of_mem hB
  have hp := hal.sorted
  rw [e,List.map_append,List.map_cons,List.pairwise_append,List.pairwise_cons] at hp
  have he1 := outside pre (by
    intro b hb
    have hh := hp.2.2 b.span (List.mem_map.mpr ⟨b,hb,rfl⟩) B.span List.mem_cons_self
    exact ⟨by rw [e]; exact List.mem_append_left _ hb, Or.inl (by omega)⟩)
  have he2 := outside post (by
    intro b hb
    have hh := hp.2.1.1 b.span (List.mem_map.mpr ⟨b,hb,rfl⟩)
    exact ⟨by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb),Or.inr (by omega)⟩)
  have hbb : ((words B.work).filter fun u => D4.inside B.span u.s) = words B.work :=
    List.filter_eq_self.mpr fun u hu => decide_eq_true (hin B hB u hu)
  rw [← hal.full,← hal.free,e,List.flatMap_append,List.flatMap_cons]
  simp only [words,List.filterMap_append,List.filter_append] at he1 he2 hbb ⊢
  rw [he1,hbb,he2,List.nil_append,List.append_nil]

theorem table_decay (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (β : D3.Beta d x.t) :
    |Outer.table L p x w σ I.hist β| ≤ (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist := by
  obtain ⟨m0⟩ := altAgy.quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => m0
  obtain ⟨a, ha, bs, hbs, B, hB, hh, _, hint⟩ := altAgy.extract_placement hc hI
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
    exact mul_nonneg (pow_nonneg (by linarith [replayUnit_pos d]) _) (pow_nonneg (thetaW_pos hd).le _)
  | some l =>
    rw [hk, hl] at hboth
    have hlw : l.work = ys := hboth.work.symm.trans hkw
    have hs : r.src ∈ D2.sources d x.t := altAgy.restrict_mem hal.source_mem _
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
      have hf := altAgy.layer_fixed ha'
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

    have hsub : words r.work = words l.work := by
      rw [hlw,altAgy.words_tracks ht]
      exact block_words hal hB
    have hb := layer_decay hd L p (by omega) hr r hs hP hfix hl hsub
      (P12.unit_physical x w r.src β σ)
    simpa [r, D4.restrictTo, hint] using hb

/-- Total resolved-slot weight bound for every part `I ∈ c ∈ D8.placements L p x w`. -/
theorem outer_weight_sum_le (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (A : Finset (List (Option ℕ))) :
    ∑ a ∈ A, Outer.weight L p x w σ I.hist a ≤ (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist := by
  refine (Outer.total L p x w σ I.hist A).trans ?_
  have hcard : (0 : ℝ) < (Fintype.card (D3.Beta d x.t) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc ∑ β : D3.Beta d x.t, |Outer.table L p x w σ I.hist β|
      ≤ ∑ _β : D3.Beta d x.t, (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist :=
        sum_le_sum fun β _ => table_decay hd Q L p x w hr hg hc hI σ β
    _ = (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist * (Fintype.card (D3.Beta d x.t) : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- Pointwise `Outer.weight` bound for every part `I ∈ c ∈ D8.placements L p x w`. -/
theorem outer_weight_le (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (a : List (Option ℕ)) :
    Outer.weight L p x w σ I.hist a ≤ (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist := by
  simpa using outer_weight_sum_le hd Q L p x w hr hg hc hI σ {a}

/-- Full `Outer.price` bound for every part `I ∈ c ∈ D8.placements L p x w`, separating the
`w4C d`-dependent replay factor `(3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist` from the cover
demand/volume factor. -/
theorem outer_price_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements (plan hd Q ε h) p x w)
    {I : Part d x.t} (hI : I ∈ c) (σ : Finset x.V) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    Outer.price L₀ p x w σ I ≤
      (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist *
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
      (3 * replayUnit d) ^ (degTotal (D8.uGrade c)) * thetaW d ^ (c.map (fun I => time I.hist)).sum *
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
        (3 * replayUnit d) ^ (degTotal (D8.uGrade xs)) * thetaW d ^ (xs.map (fun I => time I.hist)).sum *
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
      have hnn2 : 0 ≤ (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ time I.hist *
          ((SCAn.A20.a20C (K₀).ε0) ^ Outer.demands L₀ x w I *
            Real.exp ((K₀).ε0 * Outer.volume L₀ x w I)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg (thetaW_pos hd).le _)) (mul_nonneg (pow_nonneg hc1 _) (Real.exp_pos _).le)
      have hdeg : degTotal (D8.uGrade (I :: xs)) =
          degTotal I.intrinsic + degTotal (D8.uGrade xs) := by
        simp [D8.uGrade, degTotal]; omega
      simp only [List.map_cons, List.prod_cons, List.sum_cons, hdeg, Nat.cast_add, pow_add,
        mul_add, Real.exp_add]
      exact (mul_le_mul hI hrest hnn1 hnn2).trans (le_of_eq (by ring))
  exact haux c fun _ hI => hI


end CritFPTAS.CA1V2J.P16.P16K3.WallRun
end
