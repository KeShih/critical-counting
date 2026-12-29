import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12_alt_codex_Moves
import CritFPTAS.CA1V2_P12_alt_codex_Caps

/-! # P12. Norm cost of one stage
Reserve one factor 2d for each exposed forward incidence. The bare
direction is treated separately since its incidence is retained.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 ConcreteCA1.L SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d : ℕ} {σ : Spins d} {b : ℝ} {v : WWord d} {u : Table d}

private def envelope (σ : Spins d) (f : D3.Factor d) :=
  |f.mul σ| * (2*(d:ℝ)) ^ f.forward.length

private theorem env_mul (f g : D3.Factor d) :
    envelope σ (f.times g) = envelope σ f * envelope σ g := by
  simp only [envelope,D3.Factor.times,abs_mul,List.length_append,pow_add]
  ring

private theorem env_nn (f : D3.Factor d) : 0 ≤ envelope σ f := by
  unfold envelope
  positivity

private theorem abs_list {α : Type} (f : α → ℝ) (h : ∀ a, |f a| ≤ b) (xs : List α) :
    |(xs.map f).prod| ≤ b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,abs_mul,pow_succ']
    exact mul_le_mul (h _) ih (abs_nonneg _) ((abs_nonneg _).trans (h a))

private theorem forward_cap (hd : 2 ≤ d) (hs : UnitSpins σ) (y : ℕ × FM) :
    |σ.forward y| ≤ 2 * (d:ℝ) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hf : |fPiv d (σ.a y.1) (σ.a (y.1+1))| ≤ 1 := y_le hd (hs.1 _) (hs.1 _)
  unfold Spins.forward
  dsimp only
  split
  · exact hf.trans (by linarith)
  have hz : |∑ j, σ.side ⟨y.1,j⟩| ≤ (d:ℝ)-1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun j _ => y_le hd (hs.1 y.1) (hs.2 y.1 j))).trans ?_
    simp [Nat.cast_sub (by omega : 1 ≤ d)]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (d:ℝ)-1)]
  nlinarith

private theorem erase_le {α : Type} [BEq α] [LawfulBEq α] (ys xs : List α) :
    (ys.foldl List.erase xs).length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    exact (ih (xs.erase y)).trans (List.erase_sublist.length_le)

private theorem env_le (hd : 2 ≤ d) (hs : UnitSpins σ) (f : D3.Factor d) (st : WSt d) :
    |f.multiplier st σ| ≤ envelope σ f := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hsides := abs_list σ.side (fun y => y_le hd (hs.1 y.piv) (hs.2 y.piv y.lab))
    ((keptSides st).foldl List.erase f.sides)
  rw [one_pow] at hsides
  have hf := abs_list σ.forward (forward_cap hd hs)
    ((keptForward st).foldl List.erase f.forward)
  simp only [D3.Factor.multiplier,D3.Factor.eval,abs_mul]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hsides)
    (hf.trans (pow_le_pow_right₀ (by linarith) (erase_le _ _))) (abs_nonneg _) (abs_nonneg _)

private theorem expose_le (hd : 2 ≤ d) (st : WSt d) (hu : |u σ| ≤ b) :
    envelope σ (expose st u) ≤ b * (2*(d:ℝ)) := by
  have h : (expose st u).forward.length ≤ 1 := by cases st <;> simp [expose,keptForward]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine mul_le_mul hu ?_ (by positivity) ((abs_nonneg _).trans hu)
  simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 2*(d:ℝ)) h

private theorem single_coeff (hd : 2 ≤ d) (k : ℕ) :
    |singletonCoeff d k| ≤ 4 * (d:ℝ) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq := qd_pos hd
  have hl := lamc_pos hd
  unfold singletonCoeff
  split
  · rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ (d:ℝ)-1),
      abs_of_pos hl,abs_of_nonneg (by positivity)]
    have h : 0 ≤ (d:ℝ)-1 := by linarith
    exact (mul_le_of_le_one_right (mul_nonneg h hl.le)
      (pow_le_one₀ hq.le (qd_lt_one hd).le)).trans (by nlinarith [lamc_le_four hd])
  · rw [abs_zero]; positivity

private theorem env_chain (hd : 2 ≤ d) (hs : UnitSpins σ) (i : ℕ) (e f : ℝ)
    (he : |e| ≤ b) (ha : |f + ((d:ℝ)-1)*e| ≤ b) (es : List (Ev d)) :
    envelope σ (chain i e f es) ≤ 4 * d * b := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hb := (abs_nonneg _).trans he
  let a := f + ((d:ℝ)-1)*e
  let c := a / (2*(d:ℝ))
  have hc : |c| ≤ b := by
    unfold c
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*(d:ℝ))]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans ha
  have hp (p) (dir) : |σ.path p dir| ≤ 1 := y_le hd (hs.1 _) (hs.1 _)
  have hh (y : ℝ) (hy : |y| ≤ 2*b) : |y| * (2*(d:ℝ)) ≤ 4 * d * b := by
    exact (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ 2*(d:ℝ))).trans (le_of_eq (by ring))
  unfold chain
  dsimp only
  split
  · rw [envelope,List.length_singleton,pow_one]
    exact hh _ ((abs_sub ..).trans (by change |e| + |c| ≤ _; linarith))
  · rename_i js bk fw tail
    have hv (q : Bool) (dir) : |if q then σ.path i dir else 1| ≤ 1 := by
      split
      · exact hp _ _
      · simp
    simp only [envelope,singletonFactor,List.length_nil,pow_zero,mul_one,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hv _ _)).trans
      ((mul_le_of_le_one_right (by positivity) (hv _ _)).trans
        ((mul_le_mul hc (single_coeff hd _) (abs_nonneg _) hb).trans (le_of_eq (mul_comm ..))))
  · simp only [envelope,List.length_singleton,pow_one]
    apply hh
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · simp only [envelope,List.length_singleton,pow_one,abs_neg]
    apply hh
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · simp only [envelope,Pi.zero_apply,abs_zero,zero_mul]
    positivity


private def primaryPrice (d : ℕ) := 4 * (d:ℝ) * max 1 (w4C d)

private theorem env_primary (hd : 2 ≤ d) (hs : UnitSpins σ) (w : WWord d)
    (hu : Bounded u b) (es : List (Ev d)) :
    envelope σ (primary w u es) ≤ primaryPrice d * b := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d:ℝ)-1 := by linarith
  have hm := mean_le hd hu w
  have hb := (abs_nonneg _).trans hm
  have ht : 4 * (d:ℝ) * b ≤ primaryPrice d * b :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hb
  have hdB : b ≤ (d:ℝ) * b := le_mul_of_one_le_left hb (by linarith)
  have hf (f : FM) : |outgoing d f| ≤ d := by
    cases f <;> simp only [outgoing,abs_neg,abs_one,abs_of_pos hd1] <;> linarith
  have pair (e : Ev d) (c : ℝ) (xs : List (Side d)) (hc : |c| ≤ d) :
      envelope σ (pairFactor w u e c xs) ≤ primaryPrice d * b := by
    simp only [envelope,pairFactor,List.length_nil,pow_zero,mul_one,abs_mul]
    have hp := projected_le hd hu w ((leaf w e).getD (0,0)) σ hs
    refine (mul_le_mul hc hp (abs_nonneg _) (by positivity)).trans ?_
    unfold primaryPrice
    have h : w4C d * ((d:ℝ)*b) ≤ max 1 (w4C d) * ((d:ℝ)*b) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have he : |D3.mean w u / ((d:ℝ)-1)| ≤ b := by
    rw [abs_div,abs_of_pos hd1]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hm
  have ha : 0 + ((d:ℝ)-1)*(D3.mean w u / ((d:ℝ)-1)) = D3.mean w u := by field_simp; ring
  have h0 : |(1:ℝ)| ≤ d := by rw [abs_one]; linarith
  unfold primary
  split
  · exact (expose_le hd _ (hu _ hs)).trans (le_trans (by nlinarith) ht)
  · exact (env_chain hd hs _ _ _ he (by rw [ha]; exact hm) _).trans ht
  · exact pair _ _ _ h0
  · exact pair _ _ _ h0
  · exact pair _ _ _ h0
  · exact (env_chain hd hs _ _ _ (by simpa using hb) (by simpa using hm) _).trans ht
  · simp only [envelope,List.length_singleton,pow_one]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*(d:ℝ))).trans ?_
    exact le_trans (by nlinarith) ht
  · exact pair _ _ _ h0
  · exact pair _ _ _ h0
  · exact pair _ _ _ (hf _)
  · exact pair _ _ _ (hf _)
  · simp [envelope]
    exact (hu _ hs).trans (le_trans (by linarith) ht)
  · simp only [envelope,List.length_nil,pow_zero,mul_one,abs_mul]
    exact (mul_le_mul (hf _) (hu _ hs) (abs_nonneg _) (by positivity)).trans (le_trans (by linarith) ht)
  · simp [envelope]
    exact (hu _ hs).trans (le_trans (by linarith) ht)
  · simp only [envelope,List.length_nil,pow_zero,mul_one,abs_mul]
    exact (mul_le_mul (hf _) (hu _ hs) (abs_nonneg _) (by positivity)).trans (le_trans (by linarith) ht)
  · simp only [envelope,Pi.zero_apply,abs_zero,zero_mul]
    exact le_trans (by positivity) ht

def stagePrice (d : ℕ) : ℝ := 2048 * stageBase d

theorem stagePrice_one (d : ℕ) : 1 ≤ stagePrice d := by
  have hh : 1 ≤ stageBase d := le_max_left _ _
  unfold stagePrice
  linarith

private theorem price_le (hd : 2 ≤ d) :
    primaryPrice d * 81 * (2*(d:ℝ)) * (2*(d:ℝ)) ≤ stagePrice d := by
  have ht := stage_floor hd
  have hp : 0 ≤ max 1 (w4C d) := zero_le_one.trans (le_max_left _ _)
  unfold primaryPrice stagePrice
  linarith [mul_nonneg (sq_nonneg (d:ℝ)) hp,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) d) 3) hp]

variable {m : Move d} {l : Layer d} {w : WWord d}

private theorem mean_chain (hd : 2 ≤ d) {a : ℝ} (ha : |a| ≤ b) :
    |a / ((d:ℝ)-1) - (0 + ((d:ℝ)-1)*(a / ((d:ℝ)-1))) / (2*d)| ≤ b := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d:ℝ)-1 := by linarith
  have hp : 0 < 2*(d:ℝ) := by linarith
  rw [show a / ((d:ℝ)-1) - (0 + ((d:ℝ)-1)*(a / ((d:ℝ)-1))) / (2*d) =
    a / ((d:ℝ)-1) * (1-((d:ℝ)-1)/(2*d)) by ring,abs_mul]
  have hq : 0 ≤ ((d:ℝ)-1)/(2*d) := div_nonneg hd1.le hp.le
  have hq' : ((d:ℝ)-1)/(2*d) ≤ 1 := (div_le_one hp).mpr (by linarith)
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans ?_
  rw [abs_div,abs_of_pos hd1]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans ha

theorem bare_bound (hd : 2 ≤ d) (hu : Bounded (l.free m.word) b)
    (hl : jLE m.events = false) (hr : jRE m.events = false) (hrs : m.runs = [])
    (hst : ScalarStage m.word m.events w) :
    Bounded ((l.product m).multiplier w.st) b := by
  have hm := mean_le hd hu m.word
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  intro σ _
  simp only [Layer.product,hl,hr,hrs,Layer.neighbor]
  rcases hst with ⟨x,hw,he,hf⟩|⟨i,hw,he,hf⟩|⟨i,hw,he,hf⟩ <;>
    simp [hw,he,hf,primary,chain,D3.Factor.multiplier,keptSides,keptForward,D3.Factor.eval,
      D3.Factor.times,runProduct]
  · simpa only [zero_add] using mean_chain hd hm
  · rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*(d:ℝ))]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hm
  · exact hm


/-- A completed word has one more available stage than an unfinished
one, except that a bare direction retains the full scalar margin. -/
def stages (w : WWord d) :=
  2*(w.deg-1) + if w.st.unfinished || w.st.cdPiv.isSome then 0 else 1

def scale (d k n a : ℕ) : ℝ := 3^k * stagePrice d ^ n * thetaW d ^ a

def capWord (w : WWord d) := scale d w.deg (stages w) w.l

def capItem (j : Bool) (i : Item d) :=
  scale d (prepaid (·.deg) j i) (prepaid stages j i) (prepaid (·.l) j i)

theorem scale_nn (hd : 2 ≤ d) (k n a : ℕ) : 0 ≤ scale d k n a := by
  have := zero_le_one.trans (stagePrice_one d)
  have := thetaW_pos hd
  unfold scale
  positivity

def Good (l : Layer d) := ∀ w, Item.wd w ∈ l.work →
  1 ≤ w.deg ∧ Bounded (l.free w) (capWord w)

private theorem neighbor_le (hd : 2 ≤ d) (h : Good l) (j : Bool) (i : Item d)
    (hi : i ∈ l.work) (hs : UnitSpins σ) :
    envelope σ (l.neighbor j i) ≤ capItem j i * (2*(d:ℝ)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  cases j <;> cases i
  all_goals try exact expose_le hd _ ((h _ hi).2 σ hs)
  all_goals simp [Layer.neighbor,envelope,capItem,scale,prepaid]; linarith

private theorem credit (h : Good l) (j : Bool) (i : Item d) (hi : i ∈ l.work)
    (hj : j = true → ∃ y, i = .wd y) :
    prepaid stages j i + j.toNat ≤ 2 * prepaid (·.deg) j i := by
  cases j
  · simp [prepaid]
  obtain ⟨y,rfl⟩ := hj rfl
  have := (h y hi).1
  simp only [prepaid,Bool.toNat_true,stages]
  split <;> omega

private theorem step_le (hd : 2 ≤ d) (h : Good l) (hL : m.left ∈ l.work)
    (hR : m.right ∈ l.work) (hv : Item.wd m.word ∈ l.work) (htwo : m.runs.length ≤ 2)
    (st : WSt d) :
    Bounded ((l.product m).multiplier st)
      (stagePrice d * capWord m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
        capItem (jRE m.events) m.right * capItem (jLE m.events) m.left) := by
  intro σ hs
  refine (env_le hd hs _ st).trans ?_
  have hp := env_primary hd hs m.word (h _ hv).2 m.events
  have hr : envelope σ (runProduct m.runs) ≤
      81 * thetaW d ^ (m.runs.map D3.Run.len).sum := by
    simpa [envelope,runProduct] using pair_run_cap hd m.runs htwo σ hs
  have h₁ := neighbor_le hd h (jRE m.events) _ hR hs
  have h₂ := neighbor_le hd h (jLE m.events) _ hL hs
  have ht := mul_le_mul hp hr (env_nn _) ((env_nn _).trans hp)
  have ht' := mul_le_mul ht h₁ (env_nn _) ((mul_nonneg (env_nn _) (env_nn _)).trans ht)
  have ht'' := mul_le_mul ht' h₂ (env_nn _) ((mul_nonneg
    (mul_nonneg (env_nn _) (env_nn _)) (env_nn _)).trans ht')
  rw [Layer.product,env_mul,env_mul,env_mul]
  refine ht''.trans ?_
  have hnn : 0 ≤ capWord m.word * thetaW d ^ (m.runs.map D3.Run.len).sum *
        capItem (jRE m.events) m.right * capItem (jLE m.events) m.left :=
    mul_nonneg (mul_nonneg (mul_nonneg (scale_nn hd _ _ _) (pow_nonneg (thetaW_pos hd).le _))
      (scale_nn hd _ _ _)) (scale_nn hd _ _ _)
  convert mul_le_mul_of_nonneg_right (price_le hd) hnn using 1 <;> ring


private theorem scale_mono (hd : 2 ≤ d) (k a : ℕ) {n m : ℕ} (h : n ≤ m) :
    scale d k n a ≤ scale d k m a :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (stagePrice_one d) h) (by positivity)) (pow_nonneg (thetaW_pos hd).le _)

theorem good_move {g : ℕ} (hd : 2 ≤ d) (h : Good l) (hm : m ∈ moves g l.work)
    (hw : m.result = .wd w) : Good (l.applyMove m) := by
  obtain ⟨he,hu,_⟩ := focus_spec (P3.Coordinates.move_focus hm).1
  have hL : m.left ∈ l.work := by rw [he]; simp
  have hR : m.right ∈ l.work := by rw [he]; simp
  have hv : Item.wd m.word ∈ l.work := by rw [he]; simp
  obtain ⟨hn,hb⟩ := h _ hv
  intro v hmem
  simp only [Layer.applyMove,hw] at hmem ⊢
  by_cases hne : v = w
  case neg =>
    rw [Function.update_of_ne hne]
    rcases P3.Cut.old_or_result (l:=l) hm hmem with hx|hx
    · exact h _ hx
    · exact (hne (Item.wd.inj (hx.trans hw))).elim
  subst v
  rw [Function.update_self]
  have hs := step_data hm hw
  have hg := hs.deg
  refine ⟨by omega,?_⟩
  have he' : stages m.word = 2 * (m.word.deg-1) := by simp [stages,hu]
  cases hc : w.st.cdPiv.isSome with
  | true =>
    obtain ⟨hl,hr,hrun,hscalar⟩ := hs.bare hc
    have hl' := hs.len
    simp [hl,hr,hrun,prepaid] at hg hl'
    have ht : capWord w = capWord m.word := by
      unfold capWord
      rw [he']
      simp [stages,hc,hg,hl']
    rw [ht]
    exact bare_bound hd hb hl hr hrun hscalar
  | false =>
    have hcost : 1 + stages m.word + prepaid stages (jLE m.events) m.left +
        prepaid stages (jRE m.events) m.right ≤ stages w := by
      have h₁ := credit h _ _ hL hs.left
      have h₂ := credit h _ _ hR hs.right
      have hf := finishes_without_join hm hw
      rw [he']
      conv_rhs => unfold stages
      rw [hc,Bool.or_false]
      cases h1 : jLE m.events <;> cases h2 : jRE m.events <;>
        simp only [h1,h2,Bool.toNat_true,Bool.toNat_false] at hg h₁ h₂ <;>
        first | (rw [hf h1 h2]; simp; omega) | (split <;> omega)
    intro σ hσ
    refine (step_le hd h hL hR hv hs.two w.st _ hσ).trans (le_trans ?_ (scale_mono hd _ _ hcost))
    unfold capWord capItem scale
    rw [hg,hs.len]
    simp only [pow_add,pow_one]
    exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P12.altCodex
end
