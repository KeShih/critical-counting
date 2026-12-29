import CritFPTAS.CA1V2_P16_Joint
import CritFPTAS.CA1V2_P7_Integral

/-!
# P16. A single full wall

Up to the gap length, the replay is a single wall for each nonneutral
source. Its covered average uses P7's exact spin calculation. Count the
original alternatives before the switch windows are evaluated, so the
count has no R dependence. Reserve one factor of the D0 radius for every
nonneutral source.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Short
open Finset MeasureTheory AH AH.N.RD8S SCB25 ReadoutAsm CA2 SC.Words D2
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Count

-- Adapt MSATabN_tabEnum_length.length_flatMap_le, preserving multiplicity.
private lemma length_flat {α β : Type} {l : List α} {f : α → List β} {n b : ℕ}
    (hl : l.length ≤ n) (hf : ∀ x, (f x).length ≤ b) : (l.flatMap f).length ≤ n * b := by
  refine le_trans ?_ (Nat.mul_le_mul_right b hl)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (hf a)

def countBits (d t : ℕ) := 1 + ((t+3)*t + (2*t + (3*d*t + t)))

lemma count (d t : ℕ) : (sources d t).length ≤ 2 ^ countBits d t := by
  unfold sources countBits
  simp only [pow_add]
  refine length_flat (by decide) fun f => length_flat ?_ fun g =>
    length_flat ?_ fun e => length_flat ?_ fun v => ?_
  · simp only [tables,ordered,length_sort,transitions]
    refine le_trans (card_filter_le _ _) ?_
    rw [Fintype.card_piFinset,pow_mul]
    refine le_trans (prod_le_prod' (g := fun _ => 2 ^ (t+3)) ?_) (by simp)
    intro k _
    refine le_trans (b := t + 3) ?_ (Nat.lt_two_pow_self).le
    unfold selOpts
    split
    · have ha := card_insert_le none ((range (k.val+2)).image some)
      have hb := card_image_le (f := some) (s := range (k.val+2))
      rw [card_range] at hb
      omega
    · simp
  · simp only [endTables,tables,ordered,length_sort]
    refine le_trans (card_le_univ _) ?_
    simp [Ends,pow_mul]
  · simp only [sideTables,tables,ordered,length_sort,card_univ]
    simp only [Sides,Row,SideChoice,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_option,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by decide : 2 * (2+1) ≤ 2^3) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1))) _
  · simp only [centers,List.length_map,ordered,length_sort,card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((card_le_univ _).trans (Fintype.card_fin t).le)

end Count

section Values
variable (hd : 2 ≤ d)
include hd

lemma elementary : 0 < pd d ∧ pd d ≤ 1/2 ∧ 1/2 ≤ qd d ∧ p0 d ≤ 1/2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : pd d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hd'
  exact ⟨by unfold pd; positivity,hp,by linarith [pd_add_qd (d := d) (by omega)],
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

lemma spin_diff {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |1 / (d : ℝ) * (1 - a) - b| ≤ 1 := by
  obtain ⟨hp,hp',_⟩ := elementary hd
  change |pd d * (1 - a) - b| ≤ 1
  rw [abs_le]
  constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2]

lemma chain_le (a : ℕ → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin t) (j : Option ℕ) : |transitionVal d a k j| ≤ 2 := by
  obtain ⟨hp,hp',hq,h0⟩ := elementary hd
  have hq' : 0 < qd d := by linarith
  have hb (j : ℕ) : |armVal d a k.val j| ≤ 1 := by
    match j with
    | 0 => simp [armVal]
    | 1 => simpa [armVal,abs_of_pos (p0_pos d)] using (show p0 d ≤ 1 by linarith)
    | r+2 =>
      rw [armVal]
      split
      · rw [abs_mul,abs_pow,abs_neg,abs_of_pos hp]
        exact mul_le_one₀ (pow_le_one₀ hp.le (by linarith)) (abs_nonneg _)
          (abs_le.mpr (by constructor <;> linarith [(ha r).1,(ha r).2,p0_pos d]))
      · norm_num
  cases j with
  | none => norm_num [transitionVal]
  | some j =>
    rw [transitionVal]
    split
    · rw [abs_div,abs_of_pos hq',abs_mul,div_le_iff₀ hq']
      exact (mul_le_one₀ (hb j) (abs_nonneg _) (spin_diff hd (ha _) (ha _))).trans (by linarith)
    · norm_num

lemma spin_le {a : ℝ} {z : Fin (d-1) → ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) (v : Row d) : |spinProduct a z v| ≤ 2 ^ (2*d) := by
  obtain ⟨_,_,hq,h0⟩ := elementary hd
  have hq' : 0 < qd d := by linarith
  have hb (j : Fin (d-1)) : |sideVal d a (z j) (v j)| ≤ 4 := by
    unfold sideVal
    split
    · rw [abs_mul,abs_mul,abs_div,abs_of_pos hq']
      have h1 : |if (v j).1 then p0 d else 1| ≤ 1 := by
        split <;> simp [abs_of_pos (p0_pos d)]
        linarith
      have h2 : |if (v j).2.isSome then (1 - p0 d)⁻¹ else 1| ≤ 2 := by
        split
        · rw [abs_inv,abs_of_pos (by linarith : 0 < 1 - p0 d),inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
        · norm_num
      have h3 : |yInc d a (z j)| / qd d ≤ 2 :=
        (div_le_iff₀ hq').mpr ((spin_diff hd ha (hz j)).trans (by linarith))
      exact le_trans (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3
        (by positivity) (by norm_num)) (by norm_num)
    · norm_num
  rw [spinProduct,Finset.abs_prod,pow_mul]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hb j)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  norm_num
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)

lemma row_le (Q : Quadrature d m) {a : ℝ} {z : Fin (d-1) → ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1)
    (v : Row d) (e : Pair d m) (b : Bool) :
    |rowVal Q v b e a z| ≤ 2 ^ (2*d+1) := by
  have hp : 0 ≤ (2 : ℝ) ^ (2*d) := by positivity
  unfold rowVal
  split
  · rw [abs_mul,pow_succ]
    refine mul_le_mul (spin_le hd ha hz v) ?_ (abs_nonneg _) hp
    exact (abs_sub _ _).trans (by linarith [priority_abs Q hd v e,mean_abs Q hd v (slotL e.1)])
  split
  · let B := Equiv.Perm (Fin (d-1))
    have hc : 0 < (Fintype.card B : ℝ) := by positivity
    rw [meanRow,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _ : B, (2 : ℝ) ^ (2*d+1)) (sum_le_sum fun β _ => ?_) (by simp)
    rw [abs_mul,pow_succ]
    exact mul_le_mul (spin_le hd ha hz _) ((mean_abs Q hd _ _).trans (by norm_num)) (abs_nonneg _) hp
  · rw [abs_one]
    exact one_le_pow₀ (by norm_num)

def valueBits (d t : ℕ) := 1 + t + (2*d+1)*t

lemma bracket_le (Q : Quadrature d m) (x : Instc d) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (s : Source d x.t) (σ : Finset x.V) :
    ‖bracket Q x w ρ s σ‖ ≤ 2 ^ valueBits d x.t := by
  let a (i : ℕ) := if h : i < x.t then spinV σ (pivAt x.P w ⟨i,h⟩) else 0
  have ha (i : ℕ) : a i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold a spinV
    split_ifs <;> simp
  have hz (v : Option x.V) : spinO σ v ∈ Set.Icc (0 : ℝ) 1 := by
    cases v <;> simp [spinO,spinV]
    split <;> simp
  have hi : |initialVal d (a 0) s.initial| ≤ 2 := by
    unfold initialVal
    split
    · have hn : p0 d ≤ 1/2 := (elementary hd).2.2.2
      have hp : 0 < 1 - p0 d := by linarith
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
      constructor <;> linarith [(ha 0).1,(ha 0).2,p0_pos d]
    · norm_num
  simp only [bracket,scalar,Complex.norm_real,Real.norm_eq_abs,abs_mul,Finset.abs_prod]
  rw [valueBits,pow_add,pow_add,pow_one,pow_mul]
  refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by norm_num)) ?_
    (by positivity) (by positivity)
  · have he : |if s.sign then (-1 : ℝ) else 1| = 1 := by split <;> simp
    rw [he,one_mul]
    exact hi
  · exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => chain_le hd a ha k _)).trans
      (by simp)
  · refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_).trans (b := ∏ _ : Fin x.t,
      (2 : ℝ) ^ (2*d+1)) (by simp)
    exact fun k _ => row_le hd Q (ha k.val) (fun j => hz _) _ _ _

end Values

open D0
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "E₀" => (D0.envelope hd ε h)

section Rates

lemma fit {g : ℕ} (ht : t ≤ g) :
    countBits d t + (t + 3 + valueBits d t) ≤ (g + 2*g + 4)*(g+1)*(4*(d+2)+1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (show t + 2*t+4 ≤ g + 2*g+4 by omega) (Nat.succ_le_succ ht)))
  unfold countBits valueBits
  nlinarith [Nat.zero_le (d*t*t),Nat.zero_le (d*t),Nat.zero_le (t*t)]

lemma fitted (ht : t ≤ (layout hd ε).g) :
    countBits d t + (t + 3 + valueBits d t) ≤ padding hd ε := by
  refine (fit ht).trans ?_
  unfold padding sitePrice D0.span D0.roles
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show gap d (small hd ε) + 2*gap d (small hd ε) + 4 ≤ _ from
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)))
    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))

lemma rate : 2 * r₀ * E₀ ≤ 1/64 ∧ r₀ ≤ 1/2 := by
  have he := envelope_pos hd ε h
  have hr := (activity hd ε h).choose_spec.1
  have ht : (activity hd ε h).choose ≤ reference hd ε h (tolerance hd ε h) :=
    (activity hd ε h).choose_spec.2.1.trans (min_le_right _ _)
  have hs : small hd ε ≤ 1/64 :=
    (small_le_early hd h).trans ((min_le_left _ _).trans
      (show loss d ε ≤ 1/64 from (min_le_left _ _).trans (min_le_right _ _)))
  have hb : (activity hd ε h).choose ≤ 1/64 := by
    unfold reference at ht
    refine le_trans ?_ ((((le_div_iff₀ (by positivity)).mp ht).trans (min_le_left _ _)).trans hs)
    exact le_mul_of_one_le_right hr.le (by
      linarith only [he,abs_nonneg ((words hd ε).choose /
        ConcreteCA1.L.epsM4T (tolerance hd ε h) ^ 5)])
  constructor
  · refine le_trans ?_ hb
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (tube_le_act hd ε h) (by norm_num)) he.le) ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hr,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (auxPrice d (small hd ε)))]
  · exact (tube_le_act hd ε h).trans (le_trans (div_le_self hr.le (by
      linarith only [he,Nat.cast_nonneg (α := ℝ) (auxPrice d (small hd ε))])) (by linarith only [hb]))

lemma exp_le : Real.exp r₀ ≤ 2 := by
  have hh := (rate hd ε h).2
  exact (Real.exp_bound_div_one_sub_of_interval (tube_pos hd ε h).le (by linarith)).trans
    ((div_le_iff₀ (by linarith)).mpr (by linarith))

def err (d t : ℕ) (r : ℝ) := r * 2 ^ (t + 3 + valueBits d t)

lemma afford (ht : t ≤ (layout hd ε).g) :
    ((sources d t).length : ℝ) * err d t r₀ ≤ 1 / 2 := by
  have hp := tube_pos hd ε h
  have hu : reserve hd ε h ≤ E₀ := by
    unfold envelope
    have ht : 0 ≤ tieCount hd ε := by unfold tieCount; positivity
    repeat' apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    linarith only [ht]
  have hb : (2 : ℝ)^(countBits d t + (t+3+valueBits d t)) ≤ E₀ := by
    have hs := small_pos hd h
    refine le_trans ?_ hu
    refine le_trans (pow_le_pow_right₀ (by norm_num) (fitted hd ε ht)) ?_
    refine le_trans (pow_le_pow_left₀ (by norm_num)
      (show (2 : ℝ) ≤ d + 2 by linarith [Nat.cast_nonneg (α := ℝ) d]) _) ?_
    apply le_mul_of_one_le_left (by positivity)
    repeat' apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_rfl
  have hc : ((sources d t).length : ℝ) ≤ 2 ^ countBits d t := by exact_mod_cast count d t
  rw [err,mul_left_comm]
  refine le_trans (b := r₀ * E₀) (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (2:ℝ) ^ (t+3+valueBits d t))).trans
      (by rw [← pow_add]; exact hb)) hp.le) ?_
  linarith only [(rate hd ε h).1]

end Rates

section Packet

lemma degree_factor {u : U3} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2)
    (hu : ∀ i, ‖u i‖ ≤ r) (z : ℂ) (hz : ‖z‖ ≤ 2) {δ : A3} (hδ : δ ≠ 0)
    {k : ℕ} (hk : k ≤ δ.1 + δ.2.1 + δ.2.2 + 1 + (t + 1)) :
    ‖z ^ k * mon δ u‖ ≤ r * 2 ^ (t+3) := by
  let n := δ.1 + δ.2.1 + δ.2.2
  have hn : 1 ≤ n := by
    rcases δ with ⟨i,j,l⟩
    simp [Prod.ext_iff] at hδ
    dsimp [n]
    omega
  have hm : ‖mon δ u‖ ≤ r ^ n := by
    unfold mon n
    rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,pow_add,pow_add]
    gcongr <;> exact hu _
  have hh : (2*r)^n ≤ 2*r := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ 2*r)
      (by linarith) hn
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (2 : ℝ) ^ (n + (t+2)) * (r ^ n) := by
      refine mul_le_mul ?_ hm (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans
        (pow_le_pow_right₀ (by norm_num) (by unfold n; omega))
    _ = (2*r)^n * 2^(t+2) := by rw [pow_add,mul_pow]; ring
    _ ≤ 2*r * 2^(t+2) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [show t + 3 = t + 2 + 1 by omega,pow_succ]; ring

lemma wall_cost (w : Word d x.t) (s : Source d x.t) (b : Tape) (j : Fin d) :
    (P7.wallPart L₀ p x w s b j).cost ≤
      (s.degree p.R).1 + (s.degree p.R).2.1 + (s.degree p.R).2.2 + 1 + (x.t + 1) := by
  let k := (s.degree p.R).1 + (s.degree p.R).2.1 + (s.degree p.R).2.2
  let B := D4.blockers (P7.wall s b)
  change k + 0 + 1 + (Icc 0 x.t \ B).card + 0 + 0 ≤ k + 1 + (x.t + 1)
  have hc := card_le_card (sdiff_subset (s := Icc 0 x.t) (t := B))
  rw [Nat.card_Icc] at hc
  omega

open SC.Phi
variable (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ)
local notation "P₀" => (permanents x.P w)
local notation "μ₀" => (μ L₀ p x)

lemma wall_bound (hu : ∀ i, ‖u i‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀)
    (hr : 1 ≤ p.R) (s : Source d x.t) (hs : s ∈ original x)
    (ha : s.occurrence ≠ [0]) (b : Tape) :
    ‖z ^ (P7.wallPart L₀ p x w s b (P7.slot0 hd)).cost *
      P3.weight Q L₀ p x w ρ u (start L₀ p x P₀ s)‖ ≤ err d x.t r₀ := by
  let k := (P7.wallPart L₀ p x w s b (P7.slot0 hd)).cost
  let f := fun σ => bracket Q x w ρ s σ
  have hδ : s.degree p.R ≠ 0 := fun hz => ha (P7.zero_occurrence hr hs hz)
  have hm := degree_factor (tube_pos hd ε h) (rate hd ε h).2 hu z
    (hz.trans (exp_le hd ε h)) hδ (wall_cost hd Q ε h p x w s b (P7.slot0 hd))
  have hf : ‖∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) * f σ‖ ≤ 2 ^ valueBits d x.t := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ σ ∈ indepSets x.P.G x.P.S, gibbsW x.P σ * (2 : ℝ) ^ valueBits d x.t)
      (sum_le_sum fun σ _ => ?_) (by rw [← sum_mul,sum_gibbsW x.P hd,one_mul])
    have hg := (N2.gibbsW_pos x.P hd σ).le
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (bracket_le hd Q x w ρ s σ) hg
  unfold P3.weight
  simp_rw [P3.start_eq Q L₀ p x (P3.gap_pos hd Q ε h) w ρ s hs]
  rw [← mul_assoc,norm_mul,err,pow_add _ (x.t+3),← mul_assoc]
  have := tube_pos hd ε h
  exact mul_le_mul hm hf (norm_nonneg _) (by positivity)

open Classical in
def packet (s : Source d x.t) (η : Ω L₀ p x) : ℂ :=
  (((split L₀ p x (start L₀ p x P₀ s)).filter (fun c => decide (compatible L₀ p x w c))).map
    fun c => (c.map fun I => full Q L₀ p x w ρ η I u z v).prod).sum

local notation "F₀" => (packet hd Q ε h p x w ρ u)

lemma packet_diff (ht : x.t ≤ (L₀).block.g)
    (hu : ∀ i, ‖u i‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀)
    (hr : 1 ≤ p.R) (s : Source d x.t) (hs : s ∈ original x) :
    Integrable (fun η => F₀ z v s η - F₀ 0 v s η) μ₀ ∧
    ‖∫ η, F₀ z v s η - F₀ 0 v s η ∂μ₀‖ ≤ err d x.t r₀ := by
  classical
  let a := start L₀ p x P₀ s
  have hw : a.work = [.ob 0 x.t []] := P7.short_work ht _ _ _
  have hf : a.fixed = [(0,x.t)] := P7.short_fixed ht _ _ _
  have hsrc : a.src = s := rfl
  by_cases hn : s.occurrence = [0]
  · have hu' : unfinishedAny a.work = false := by rw [hw]; rfl
    have hspl : split L₀ p x a = [[]] := by simp [split,hu',hsrc,hn]
    have he (z : ℂ) (η : Ω L₀ p x) : F₀ z v s η = 1 := by
      have hc : compatible L₀ p x w [] := Or.inl rfl
      unfold a at hspl
      simp [packet,hspl,hc]
    simp only [he,sub_self,integral_zero,norm_zero]
    refine ⟨integrable_const _,?_⟩
    have := tube_pos hd ε h
    unfold err
    positivity
  have hp : a.walls = [(0,x.t)] := P7.short_walls ht p.R P₀ hs hn
  obtain ⟨b,he⟩ := P7.wall_split L₀ p x hd w a hs hn hw rfl hp hf
  let I := P7.wallPart L₀ p x w s b (P7.slot0 hd)
  have hc : compatible L₀ p x w [I] :=
    P7.wall_compatible L₀ p x hd (P3.gap_pos hd Q ε h) w s b
  change split L₀ p x (start L₀ p x P₀ s) = [[I]] at he
  have he' (z v : ℂ) (η : Ω L₀ p x) :
      F₀ z v s η = z^I.cost * P7.total L₀ p x Q w ρ u [a] η := by
    have hrow : D4.rows I.recd = [] := rfl
    unfold packet P7.total P7.packet a
    simp [he,hc,full,D8.scalar,hrow]
    ring
  have hi : I.cost ≠ 0 := by
    let n := (s.degree p.R).1 + (s.degree p.R).2.1 + (s.degree p.R).2.2
    change n + 0 + 1 + (Icc 0 x.t \ D4.blockers (P7.wall s b)).card + 0 + 0 ≠ 0
    omega
  have hg := P6.grid hd Q ε h p x
  have hb := P7.wall_balanced L₀ p x Q w ρ u hd (P3.gap_pos hd Q ε h) hg.2.1 hg.2.2.1
    s hs hw hf hp
  simp only [he',zero_pow hi,zero_mul,sub_zero]
  refine ⟨hb.1.const_mul _,?_⟩
  unfold a
  rw [integral_const_mul,hb.2,List.map_singleton,List.sum_singleton]
  exact wall_bound hd Q ε h p x w ρ u z hu hz hr s hs hn b


lemma shadow_packets (ht : x.t ≤ (L₀).block.g) (η : Ω L₀ p x) :
    shadow Q L₀ p x w ρ η u z v =
      ((original x).map fun s => F₀ z v s η).sum := by
  classical
  unfold shadow D8.placements packet
  rw [P7.short_finals L₀ p x ht P₀]
  induction original x with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.flatMap_cons,List.filter_append,List.map_append,
      List.sum_append,List.sum_cons,ih]

lemma integrated {α A : Type} [MeasurableSpace A] {μ : Measure A}
    (f g : α → A → ℂ) (l : List α) (B : ℝ)
    (hf : ∀ i ∈ l, Integrable (fun η => f i η - g i η) μ ∧
      ‖∫ η, f i η - g i η ∂μ‖ ≤ B) :
    Integrable (fun η => (l.map fun i => f i η).sum - (l.map fun i => g i η).sum) μ ∧
      ‖∫ η, (l.map fun i => f i η).sum - (l.map fun i => g i η).sum ∂μ‖ ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hb⟩ := hf i (List.mem_cons_self ..)
    obtain ⟨ht,hl⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    simp_rw [add_sub_add_comm (f i _) _ (g i _) _]
    refine ⟨hi.add ht,?_⟩
    rw [integral_add hi ht,add_mul,one_mul,add_comm (_*B)]
    exact (norm_add_le _ _).trans (add_le_add hb hl)

lemma avg_le (hx : OK (L₀).K ε p x) (ht : x.t ≤ (L₀).block.g)
    (hw : x.P.live w) (hu : ∀ i, ‖u i‖ ≤ r₀) (hz : ‖z‖ ≤ Real.exp r₀) :
    ‖avg hd Q ε h p x u z v w ρ‖ ≤ 3/2 := by
  have hi := (integrated (F₀ z v) (F₀ 0 v) (original x) (err d x.t r₀)
    (packet_diff hd Q ε h p x w ρ u z v ht hu hz hx.1)).2
  simp_rw [← shadow_packets hd Q ε h p x w ρ u z v ht,
    ← shadow_packets hd Q ε h p x w ρ u 0 v ht,shadow_zero_cost hd Q ε h p x hx w
      (x.P.sdl_bareLive_of_live w hw)] at hi
  have := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  have hμ := CritFPTAS.CA1V2J.prob L₀ p x
  have hg : Integrable (fun _ : Ω L₀ p x => (1 : ℂ)) μ₀ := integrable_const _
  have hsub := (integrated (F₀ z v) (F₀ 0 v) (original x) (err d x.t r₀)
    (packet_diff hd Q ε h p x w ρ u z v ht hu hz hx.1)).1
  simp_rw [← shadow_packets hd Q ε h p x w ρ u z v ht,
    ← shadow_packets hd Q ε h p x w ρ u 0 v ht,shadow_zero_cost hd Q ε h p x hx w
      (x.P.sdl_bareLive_of_live w hw)] at hsub
  have hu' : Integrable (fun η => shadow Q L₀ p x w ρ η u z v) μ₀ := by
    simpa [Pi.add_def] using hsub.add hg
  rw [integral_sub hu' hg,integral_const,probReal_univ,one_smul] at hi
  have ha : ‖avg hd Q ε h p x u z v w ρ - 1‖ ≤ 1/2 := hi.trans (afford hd ε h ht)
  exact (norm_le_norm_sub_add _ (1 : ℂ)).trans (by rw [norm_one]; linarith only [ha])

end Packet


/-- Uniform K-BD at every allowed point throughout the one-wall regime. -/
theorem kbd_short (hx : OK (L₀).K ε p x) (ht : x.t ≤ (L₀).block.g) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  intro u hu z hz v hv
  exact small_comparison hd Q ε h p x hx u z hv fun w hw _ ρ =>
    avg_le hd Q ε h p x w ρ u z v hx ht hw hu hz

end CritFPTAS.CA1V2J.P16.Short
end
