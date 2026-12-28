import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12_alt_codex_Stage

/-!
# CA-1 v2, P25. Spin tables along a restricted replay

The codex stage estimate (CA1V2_P12_alt_codex_Stage.lean:304) with base 6
per degree instead of 3, applied to the decoded moves of D4.localLayer.
An obstacle result freezes its whole product. Its degree leaves the work
list and pays the new frozen factor.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.Tab
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 ConcreteCA1.L SC.Phi.N.lemmaB_inj_aux
open P12 P12.altCodex
open private P12.altCodex.envelope P12.altCodex.env_mul P12.altCodex.env_nn
  P12.altCodex.abs_list P12.altCodex.forward_cap P12.altCodex.env_le P12.altCodex.expose_le
  P12.altCodex.env_primary P12.altCodex.price_le from CritFPTAS.CA1V2_P12_alt_codex_Stage
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d : ℕ}

def capK (w : WWord d) : ℝ := 6 ^ w.deg * stagePrice d ^ stages w * thetaW d ^ w.l

def capItemK (j : Bool) (i : Item d) : ℝ :=
  6 ^ prepaid (·.deg) j i * stagePrice d ^ prepaid stages j i * thetaW d ^ prepaid (·.l) j i

def GoodK (l : Layer d) : Prop :=
  ∀ w, Item.wd w ∈ l.work → 1 ≤ w.deg ∧ Bounded (l.free w) (capK w)

/-- The price of one unit of degree. -/
def unit (d : ℕ) : ℝ := 6 * stagePrice d ^ 2

def wdeg (ws : List (Item d)) : ℕ := ((words ws).map (·.deg)).sum

def frozenProd (l : Layer d) (σ : Spins d) : ℝ := (l.frozen.map fun z => z.2 σ).prod

theorem theta_le (hd : 2 ≤ d) : thetaW d ≤ 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1/2 ≤ qd d := by
    unfold qd
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hq0 := qd_pos hd
  have hr := one_lt_rhoW hd
  unfold thetaW
  rw [div_le_one (by positivity)]
  have h1 : (1 / (d:ℝ)) / qd d ≤ 1 := by
    rw [div_le_one hq0, div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 0 ≤ (rhoW d - 1) * qd d ^ (d-1) := mul_nonneg (by linarith) (by positivity)
  linarith

theorem unit_one : 1 ≤ unit d := by
  have := stagePrice_one d
  unfold unit
  nlinarith [one_le_pow₀ (n := 2) this]

theorem capK_nn (hd : 2 ≤ d) (w : WWord d) : 0 ≤ capK w := by
  have := zero_le_one.trans (stagePrice_one d)
  have := thetaW_pos hd
  unfold capK
  positivity

theorem capItemK_nn (hd : 2 ≤ d) (j : Bool) (i : Item d) : 0 ≤ capItemK j i := by
  have := zero_le_one.trans (stagePrice_one d)
  have := thetaW_pos hd
  unfold capItemK
  positivity

/-- A word with positive degree uses at most two prices per degree. -/
theorem capK_le (hd : 2 ≤ d) {w : WWord d} (hw : 1 ≤ w.deg) : capK w ≤ unit d ^ w.deg := by
  have hs := stagePrice_one d
  have hst : stages w ≤ 2 * w.deg := by unfold stages; split <;> omega
  unfold capK unit
  rw [mul_pow, ← pow_mul]
  calc _ ≤ 6 ^ _ * stagePrice d ^ _ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hst) (by positivity))
          (pow_le_one₀ (thetaW_pos hd).le (theta_le hd)) (pow_nonneg (thetaW_pos hd).le _)
          (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hs) _))
    _ = _ := mul_one _

theorem capItemK_le (hd : 2 ≤ d) {i : Item d} (h : ∀ y, i = Item.wd y → 1 ≤ y.deg) (j : Bool) :
    capItemK j i ≤ unit d ^ prepaid (·.deg) j i := by
  have hs := stagePrice_one d
  have hst : prepaid stages j i ≤ 2 * prepaid (·.deg) j i := by
    cases j
    · simp [prepaid]
    cases i with
    | ob => simp [prepaid]
    | wd y =>
      have := h y rfl
      simp only [prepaid,stages]
      split <;> omega
  unfold capItemK unit
  rw [mul_pow, ← pow_mul]
  calc _ ≤ 6 ^ _ * stagePrice d ^ _ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hst) (by positivity))
          (pow_le_one₀ (thetaW_pos hd).le (theta_le hd)) (pow_nonneg (thetaW_pos hd).le _)
          (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hs) _))
    _ = _ := mul_one _

variable {σ : Spins d} {l : Layer d} {m : Move d}

theorem eval_le (hd : 2 ≤ d) (hs : UnitSpins σ) (f : D3.Factor d) :
    |f.eval σ| ≤ P12.altCodex.envelope σ f := by
  have hsides := P12.altCodex.abs_list σ.side (fun y => y_le hd (hs.1 y.piv) (hs.2 y.piv y.lab)) f.sides
  rw [one_pow] at hsides
  have hf := P12.altCodex.abs_list σ.forward (P12.altCodex.forward_cap hd hs) f.forward
  simp only [D3.Factor.eval,abs_mul]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hsides) hf (abs_nonneg _)
    (abs_nonneg _)

theorem neighbor_leK (hd : 2 ≤ d) (h : GoodK l) (j : Bool) (i : Item d)
    (hi : ∀ y, i = .wd y → Item.wd y ∈ l.work) (hs : UnitSpins σ) :
    P12.altCodex.envelope σ (l.neighbor j i) ≤ capItemK j i * (2*(d:ℝ)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  cases j <;> cases i
  all_goals try exact P12.altCodex.expose_le hd _ ((h _ (hi _ rfl)).2 σ hs)
  all_goals simp [Layer.neighbor,P12.altCodex.envelope,capItemK,prepaid]; linarith

theorem creditK (h : GoodK l) (j : Bool) (i : Item d)
    (hi : ∀ y, i = .wd y → Item.wd y ∈ l.work) (hj : j = true → ∃ y, i = .wd y) :
    prepaid stages j i + j.toNat ≤ 2 * prepaid (·.deg) j i := by
  cases j
  · simp [prepaid]
  obtain ⟨y,rfl⟩ := hj rfl
  have := (h y (hi y rfl)).1
  simp only [prepaid,Bool.toNat_true,stages]
  split <;> omega

theorem env_product (hd : 2 ≤ d) (h : GoodK l) (hv : Item.wd m.word ∈ l.work)
    (hL : ∀ y, m.left = .wd y → Item.wd y ∈ l.work)
    (hR : ∀ y, m.right = .wd y → Item.wd y ∈ l.work)
    (htwo : m.runs.length ≤ 2) (hs : UnitSpins σ) :
    P12.altCodex.envelope σ (l.product m) ≤
      stagePrice d * capK m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
        capItemK (jRE m.events) m.right * capItemK (jLE m.events) m.left := by
  have hp := P12.altCodex.env_primary hd hs m.word (h _ hv).2 m.events
  have hr : P12.altCodex.envelope σ (runProduct m.runs) ≤
      81 * thetaW d ^ (m.runs.map D3.Run.len).sum := by
    simpa [P12.altCodex.envelope,runProduct] using pair_run_cap hd m.runs htwo σ hs
  have h₁ := neighbor_leK hd h (jRE m.events) _ hR hs
  have h₂ := neighbor_leK hd h (jLE m.events) _ hL hs
  have ht := mul_le_mul hp hr (P12.altCodex.env_nn _) ((P12.altCodex.env_nn _).trans hp)
  have ht' := mul_le_mul ht h₁ (P12.altCodex.env_nn _) ((mul_nonneg (P12.altCodex.env_nn _) (P12.altCodex.env_nn _)).trans ht)
  have ht'' := mul_le_mul ht' h₂ (P12.altCodex.env_nn _) ((mul_nonneg
    (mul_nonneg (P12.altCodex.env_nn _) (P12.altCodex.env_nn _)) (P12.altCodex.env_nn _)).trans ht')
  rw [Layer.product,P12.altCodex.env_mul,P12.altCodex.env_mul,P12.altCodex.env_mul]
  refine ht''.trans ?_
  have hnn : 0 ≤ capK m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
        capItemK (jRE m.events) m.right * capItemK (jLE m.events) m.left :=
    mul_nonneg (mul_nonneg (mul_nonneg (capK_nn hd _) (pow_nonneg (thetaW_pos hd).le _))
      (capItemK_nn hd _ _)) (capItemK_nn hd _ _)
  convert mul_le_mul_of_nonneg_right (P12.altCodex.price_le hd) hnn using 1 <;> ring

/-! ## Decoding a restricted step -/

theorem neighbour_wd {f : Tape} {i : ℕ} {b : Item d} {y : WWord d}
    (h : D4.neighbour f i b = .wd y) : b = .wd y := by
  cases b <;> simp_all [D4.neighbour]

theorem neighbour_unf (f : Tape) (i : ℕ) (b : Item d) :
    (D4.neighbour f i b).isUnf = b.isUnf := by
  cases b <;> rfl

theorem focus_three' (l r : Item d) (w : WWord d) (h : w.st.unfinished = true)
    (hr : r.isUnf = false) :
    focus [l,.wd w,r] = some ([],l,w,r,[]) := by
  have hw : (Item.wd w).isUnf = true := h
  unfold focus
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.findIdx?_cons,hr,hw,Bool.false_eq_true,if_false,if_true]
  rfl

theorem decode {g : ℕ} {work : List (Item d)} {s : Step}
    (h : D4.localMove g work s = some m) :
    ∃ pre left w right post, focus work = some (pre,left,w,right,post) ∧
      ∃ b ∈ moves g [D4.neighbour (D4.frontier s) 0 left,.wd w,
        D4.neighbour (D4.frontier s) 3 right], m = {b with pre := pre,post := post} := by
  unfold D4.localMove at h
  cases hf : focus work with
  | none => simp [hf] at h
  | some x =>
    obtain ⟨pre,left,w,right,post⟩ := x
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨pre,left,w,right,post,rfl,b,List.mem_of_find?_eq_some hb,?_⟩
    exact (Option.some.inj he).symm

/-- The fields of a decoded step in terms of the old work list. -/
theorem decode_fields {g : ℕ} {work pre post : List (Item d)} {left right : Item d}
    {w : WWord d} {f : Tape} {b : Move d}
    (hf : focus work = some (pre,left,w,right,post))
    (hb : b ∈ moves g [D4.neighbour f 0 left,.wd w,D4.neighbour f 3 right]) :
    b.left = D4.neighbour f 0 left ∧ b.word = w ∧ b.right = D4.neighbour f 3 right ∧
      work = pre ++ left :: .wd w :: right :: post ∧ w.st.unfinished = true := by
  obtain ⟨he,hu,hr⟩ := focus_spec hf
  have h3 := focus_three' (D4.neighbour f 0 left) (D4.neighbour f 3 right) w hu
    (by rw [neighbour_unf]; exact hr _ List.mem_cons_self)
  have hm := (P3.Coordinates.move_focus
    (l := ⟨[D4.neighbour f 0 left,.wd w,D4.neighbour f 3 right],fun _ _ => 0,[]⟩) hb).1
  rw [h3] at hm
  simp only [Option.some.injEq,Prod.mk.injEq] at hm
  exact ⟨hm.2.1.symm,hm.2.2.1.symm,hm.2.2.2.1.symm,he,hu⟩

theorem runs_two {g : ℕ} {ws : List (Item d)} {b : Move d} (hb : b ∈ moves g ws) :
    b.runs.length ≤ 2 := by
  have hn := (P3.Coordinates.move_focus (l := ⟨ws,fun _ _ => 0,[]⟩) hb).2.2
  unfold Move.runs
  unfold nw at hn
  cases hB : brOf b.word b.events with
  | none => simp
  | some B =>
    rw [hB] at hn
    cases B with
    | pair es wi sides rl rr E =>
      simp only [Option.bind_some,nwBr] at hn
      have hE : E.length ≤ 2 := by
        unfold nwPair at hn
        split at hn <;> simp_all
      exact (List.length_filterMap_le _ _).trans hE
    | _ => simp

/-! ## Degrees of the work list -/

theorem wdeg_append (xs ys : List (Item d)) : wdeg (xs ++ ys) = wdeg xs + wdeg ys := by
  simp [wdeg,words,List.filterMap_append]

theorem wdeg_cons (x : Item d) (ys : List (Item d)) : wdeg (x :: ys) = wdeg [x] + wdeg ys := by
  rw [show x :: ys = [x] ++ ys from rfl,wdeg_append]

theorem wdeg_one (x : Item d) : wdeg [x] = prepaid (·.deg) true x := by
  cases x <;> simp [wdeg,words,prepaid]

theorem wdeg_neighbour (f : Tape) (i : ℕ) (x : Item d) :
    wdeg [D4.neighbour f i x] = wdeg [x] := by
  cases x <;> rfl

theorem prepaid_neighbour (k : WWord d → ℕ) (j : Bool) (f : Tape) (i : ℕ) (x : Item d) :
    prepaid k j (D4.neighbour f i x) = prepaid k j x := by
  cases j <;> cases x <;> rfl

theorem wdeg_wrap (l r y : Item d) (jl jr : Bool) :
    wdeg (wrap l r jl jr y) + prepaid (·.deg) jl l + prepaid (·.deg) jr r =
      wdeg [l] + wdeg [y] + wdeg [r] := by
  unfold wrap
  cases jl <;> cases jr <;> cases l <;> cases r <;> cases y <;>
    simp [wdeg,words,prepaid] <;> ring

theorem words_wrap {l r y : Item d} {jl jr : Bool} {v : WWord d}
    (h : Item.wd v ∈ wrap l r jl jr y) : Item.wd v = l ∨ Item.wd v = y ∨ Item.wd v = r := by
  unfold wrap at h
  cases jl <;> cases jr <;> simp_all <;> tauto

/-! ## One restricted step -/

theorem wdeg_five (xs ys : List (Item d)) (a b c : Item d) :
    wdeg (xs ++ a :: b :: c :: ys) = wdeg xs + wdeg [a] + wdeg [b] + wdeg [c] + wdeg ys := by
  cases a <;> cases b <;> cases c <;> simp [wdeg,words,List.filterMap_append] <;> ring

/-- The decoded step with the work list written around the old window. -/
theorem step_shape {g : ℕ} {s : Step} (hm : D4.localMove g l.work s = some m) :
    ∃ pre post b, b ∈ moves g [m.left,.wd m.word,m.right] ∧ b.left = m.left ∧
      b.word = m.word ∧ b.right = m.right ∧ b.events = m.events ∧ b.result = m.result ∧
      m.runs = b.runs ∧ m.word.st.unfinished = true ∧ Item.wd m.word ∈ l.work ∧
      (∀ y, m.left = .wd y → Item.wd y ∈ l.work) ∧ (∀ y, m.right = .wd y → Item.wd y ∈ l.work) ∧
      m.work = pre ++ wrap m.left m.right (jLE m.events) (jRE m.events) m.result ++ post ∧
      (∀ z ∈ pre ++ post, z ∈ l.work) ∧
      wdeg l.work = wdeg pre + wdeg [m.left] + m.word.deg + wdeg [m.right] + wdeg post := by
  obtain ⟨pre,left,w,right,post,hf,b,hb,rfl⟩ := decode hm
  obtain ⟨hbl,hbw,hbr,he,hu⟩ := decode_fields hf hb
  refine ⟨pre,post,b,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,?_,?_⟩
  · change b ∈ moves g [b.left,.wd b.word,b.right]
    rw [hbl,hbw,hbr]; exact hb
  · change b.word.st.unfinished = true; rw [hbw]; exact hu
  · change Item.wd b.word ∈ l.work; rw [hbw,he]; simp
  · intro y hy
    change b.left = _ at hy
    rw [hbl] at hy
    rw [he,neighbour_wd hy]
    simp
  · intro y hy
    change b.right = _ at hy
    rw [hbr] at hy
    rw [he,neighbour_wd hy]
    simp
  · intro z hz
    rw [he]
    rcases List.mem_append.mp hz with h|h <;> simp [h]
  · change wdeg l.work = wdeg pre + wdeg [b.left] + b.word.deg + wdeg [b.right] + wdeg post
    rw [he,wdeg_five,hbl,hbr,hbw,wdeg_neighbour,wdeg_neighbour]
    have : wdeg [Item.wd w] = w.deg := by simp [wdeg,words]
    rw [this]

/-- All data of a decoded step for the potential argument. -/
theorem step_inv (hd : 2 ≤ d) {g : ℕ} {s : Step} (hg : GoodK l)
    (hm : D4.localMove g l.work s = some m) :
    GoodK (l.applyMove m) ∧
      wdeg (l.applyMove m).work + (if isOb m.result then
        m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
          prepaid (·.deg) (jRE m.events) m.right else 0) = wdeg l.work ∧
      ∀ σ, UnitSpins σ → |frozenProd (l.applyMove m) σ| ≤
        (if isOb m.result then unit d ^ (m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
          prepaid (·.deg) (jRE m.events) m.right) else 1) * |frozenProd l σ| := by
  obtain ⟨pre,post,b,hb,hbl,hbw,hbr,hbe,hbres,hruns,hu,hmem,hL,hR,hwork0,hpp,hdeg⟩ :=
    step_shape hm
  have hwork : (l.applyMove m).work = m.work := by
    unfold Layer.applyMove
    cases m.result <;> rfl
  have hold : ∀ v, Item.wd v ∈ m.work → Item.wd v ∈ l.work ∨ Item.wd v = m.result := by
    intro v hv
    rw [hwork0] at hv
    rcases List.mem_append.mp hv with hv|hv
    · rcases List.mem_append.mp hv with hv|hv
      · exact Or.inl (hpp _ (List.mem_append_left _ hv))
      · rcases words_wrap hv with h|h|h
        · exact Or.inl (hL v h.symm)
        · exact Or.inr h
        · exact Or.inl (hR v h.symm)
    · exact Or.inl (hpp _ (List.mem_append_right _ hv))
  have hww := wdeg_wrap m.left m.right m.result (jLE m.events) (jRE m.events)
  have htwo : m.runs.length ≤ 2 := hruns ▸ runs_two hb
  have hnL : ∀ y, m.left = .wd y → 1 ≤ y.deg := fun y hy => (hg y (hL y hy)).1
  have hnR : ∀ y, m.right = .wd y → 1 ≤ y.deg := fun y hy => (hg y (hR y hy)).1
  have hn := (hg _ hmem).1
  have hbnd := (hg _ hmem).2
  have he' : stages m.word = 2 * (m.word.deg-1) := by simp [stages,hu]
  rw [hwork]
  cases hres : m.result with
  | ob lo hi att =>
    have hob : isOb (Item.ob lo hi att : Item d) = true := rfl
    simp only [hob,if_true]
    refine ⟨?_,?_,?_⟩
    · intro v hv
      have hv' : Item.wd v ∈ m.work := by rwa [hwork] at hv
      rcases hold v hv' with h|h
      · have := hg v h
        simpa [Layer.applyMove,hres] using this
      · rw [hres] at h; cases h
    · rw [hwork0,hres,wdeg_append,wdeg_append,hdeg]
      rw [hres] at hww
      have h0 : wdeg [(Item.ob lo hi att : Item d)] = 0 := rfl
      omega
    · intro σ hσ
      have hfz : frozenProd (l.applyMove m) σ = (l.product m).eval σ * frozenProd l σ := by
        simp [frozenProd,Layer.applyMove,hres]
      rw [hfz,abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hp := env_product hd hg hmem hL hR htwo hσ
      refine (eval_le hd hσ _).trans (hp.trans ?_)
      have hs := stagePrice_one d
      have hcw : stagePrice d * capK m.word ≤ unit d ^ m.word.deg := by
        unfold capK unit
        rw [he',mul_pow,← pow_mul]
        have ht := pow_le_one₀ (n := m.word.l) (thetaW_pos hd).le (theta_le hd)
        have h6 : (0:ℝ) ≤ 6 ^ m.word.deg := by positivity
        have hs0 : (0:ℝ) ≤ stagePrice d := zero_le_one.trans hs
        calc stagePrice d * (6 ^ m.word.deg * stagePrice d ^ (2 * (m.word.deg - 1)) *
              thetaW d ^ m.word.l)
            ≤ stagePrice d * (6 ^ m.word.deg * stagePrice d ^ (2 * (m.word.deg - 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ hs0
              exact mul_le_of_le_one_right (mul_nonneg h6 (pow_nonneg hs0 _)) ht
          _ = 6 ^ m.word.deg * stagePrice d ^ (2 * (m.word.deg - 1) + 1) := by ring
          _ ≤ 6 ^ m.word.deg * stagePrice d ^ (2 * m.word.deg) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) h6
      have hrun : thetaW d ^ (m.runs.map D3.Run.len).sum ≤ 1 :=
        pow_le_one₀ (thetaW_pos hd).le (theta_le hd)
      have h1 := capItemK_le hd hnR (jRE m.events)
      have h2 := capItemK_le hd hnL (jLE m.events)
      have hu0 := zero_le_one.trans (unit_one (d := d))
      calc stagePrice d * capK m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
            capItemK (jRE m.events) m.right * capItemK (jLE m.events) m.left
          ≤ unit d ^ m.word.deg * 1 * unit d ^ prepaid (·.deg) (jRE m.events) m.right *
              unit d ^ prepaid (·.deg) (jLE m.events) m.left := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hcw hrun (pow_nonneg (thetaW_pos hd).le _)
              (pow_nonneg hu0 _)) h1 (capItemK_nn hd _ _) (by positivity)) h2
              (capItemK_nn hd _ _) (by positivity)
        _ = _ := by
            rw [mul_one,← pow_add,← pow_add]
            congr 1
            ring
  | wd u =>
    have hob : isOb (Item.wd u : Item d) = false := rfl
    simp only [hob,Bool.false_eq_true,if_false,one_mul,add_zero]
    have hsd := step_data hb (hbres.trans hres)
    have hgd := hsd.deg
    rw [hbl,hbw,hbr,hbe] at hgd
    refine ⟨?_,?_,?_⟩
    · intro v hv
      simp only [Layer.applyMove,hres] at hv ⊢
      by_cases hne : v = u
      case neg =>
        rw [Function.update_of_ne hne]
        rcases hold v hv with h|h
        · exact hg v h
        · rw [hres] at h; exact (hne (Item.wd.inj h)).elim
      subst v
      rw [Function.update_self]
      refine ⟨by omega,?_⟩
      cases hc : u.st.cdPiv.isSome with
      | true =>
        obtain ⟨hl,hr,hrun,hscalar⟩ := hsd.bare hc
        have hl' := hsd.len
        rw [hbl,hbw,hbr,hbe] at hl'
        rw [hbe] at hl hr
        rw [hbw,hbe] at hscalar
        have hrunb := hrun
        rw [← hruns] at hrun
        simp [hl,hr,hrunb,prepaid] at hgd hl'
        have ht : capK u = capK m.word := by
          unfold capK
          rw [he']
          simp [stages,hc,hgd,hl']
        rw [ht]
        exact bare_bound hd hbnd hl hr hrun hscalar
      | false =>
        have hcost : 1 + stages m.word + prepaid stages (jLE m.events) m.left +
            prepaid stages (jRE m.events) m.right ≤ stages u := by
          have h₁ := creditK hg (jLE m.events) m.left hL (by rw [← hbl,← hbe]; exact hsd.left)
          have h₂ := creditK hg (jRE m.events) m.right hR (by rw [← hbr,← hbe]; exact hsd.right)
          have hf := finishes_without_join hb (hbres.trans hres)
          rw [hbe] at hf
          rw [he']
          conv_rhs => unfold stages
          rw [hc,Bool.or_false]
          cases h1 : jLE m.events <;> cases h2 : jRE m.events <;>
            simp only [h1,h2,Bool.toNat_true,Bool.toNat_false] at hgd h₁ h₂ <;>
            first | (rw [hf h1 h2]; simp; omega) | (split <;> omega)
        intro σ hσ
        have hp := env_product hd hg hmem hL hR htwo hσ
        refine (P12.altCodex.env_le hd hσ _ u.st).trans (hp.trans ?_)
        have hs := stagePrice_one d
        have hl := hsd.len
        rw [hbl,hbw,hbr,hbe,← hruns] at hl
        unfold capK capItemK
        rw [hgd,hl]
        calc stagePrice d * (6 ^ m.word.deg * stagePrice d ^ stages m.word * thetaW d ^ m.word.l) *
              thetaW d ^ (m.runs.map D3.Run.len).sum *
              (6 ^ prepaid (·.deg) (jRE m.events) m.right *
                stagePrice d ^ prepaid stages (jRE m.events) m.right *
                thetaW d ^ prepaid (·.l) (jRE m.events) m.right) *
              (6 ^ prepaid (·.deg) (jLE m.events) m.left *
                stagePrice d ^ prepaid stages (jLE m.events) m.left *
                thetaW d ^ prepaid (·.l) (jLE m.events) m.left)
            = 6 ^ (m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
                prepaid (·.deg) (jRE m.events) m.right) *
              stagePrice d ^ (1 + stages m.word + prepaid stages (jLE m.events) m.left +
                prepaid stages (jRE m.events) m.right) *
              thetaW d ^ (m.word.l + (m.runs.map D3.Run.len).sum +
                prepaid (·.l) (jLE m.events) m.left + prepaid (·.l) (jRE m.events) m.right) := by
              simp only [pow_add,pow_one]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hs hcost) (by positivity))
                (pow_nonneg (thetaW_pos hd).le _)
    · rw [hwork0,hres,wdeg_append,wdeg_append,hdeg]
      rw [hres] at hww
      have h0 : wdeg [(Item.wd u : Item d)] = u.deg := by simp [wdeg,words]
      rw [h0] at hww
      omega
    · intro σ _
      simp [frozenProd,Layer.applyMove,hres]

/-- The potential along a restricted replay. -/
theorem fold_inv (hd : 2 ≤ d) {g : ℕ} (E₀ : ℕ) (F₀ : ℝ) (steps : List Step) :
    ∀ (l l' : Layer d), GoodK l → wdeg l.work ≤ E₀ →
      (∀ σ, UnitSpins σ → |frozenProd l σ| ≤ F₀ * unit d ^ (E₀ - wdeg l.work)) →
      steps.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l = some l' →
      GoodK l' ∧ wdeg l'.work ≤ E₀ ∧
        ∀ σ, UnitSpins σ → |frozenProd l' σ| ≤ F₀ * unit d ^ (E₀ - wdeg l'.work) := by
  induction steps with
  | nil =>
    intro l l' hg he hf h
    cases Option.some.inj h
    exact ⟨hg,he,hf⟩
  | cons s ss ih =>
    intro l l' hg he hf h
    simp only [List.foldlM_cons] at h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨hg',hw,hz⟩ := step_inv hd hg hm
    refine ih _ l' hg' (by split at hw <;> omega) ?_ h
    intro σ hσ
    have hu := zero_le_one.trans (unit_one (d := d))
    refine (hz σ hσ).trans ?_
    split
    · rename_i hob
      rw [if_pos hob] at hw
      calc _ ≤ unit d ^ (m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
              prepaid (·.deg) (jRE m.events) m.right) * (F₀ * unit d ^ (E₀ - wdeg l.work)) :=
            mul_le_mul_of_nonneg_left (hf σ hσ) (pow_nonneg hu _)
        _ = F₀ * unit d ^ ((m.word.deg + prepaid (·.deg) (jLE m.events) m.left +
              prepaid (·.deg) (jRE m.events) m.right) + (E₀ - wdeg l.work)) := by
            rw [pow_add]; ring
        _ = _ := by congr 2; omega
    · rename_i hob
      rw [if_neg hob] at hw
      rw [one_mul]
      refine (hf σ hσ).trans (le_of_eq ?_)
      congr 2
      omega

end CritFPTAS.CA1V2J.P25.Tab
end
