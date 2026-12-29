import CritFPTAS.CA1V2_P16_Rows
import CritFPTAS.CA1V2_P16_Readers

/-!
# P16. Signed static forecast reads

An occurrence in a placement may read a row also read by other
placements. Sum its complex coefficient at that row before using
the weighted row norm. The output index can be a free departure
or an arbitrary issuer. Neither the placement nor the row map
is required to be injective.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Static
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7 ConcreteD
set_option maxHeartbeats 170000
set_option maxRecDepth 4096
variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
local notation "R₀" => (rowsV d x.t 1 (D0.roles d))
local notation "I₀" => (D6.Index d x.t)

def Forecast (a : Entry d) : Prop := a.2.1.ch = .fore ∧ a.2.1.term = .static

def Placed (a : Entry d) : Prop :=
  ∃ c ∈ placements L p x w, a ∈ ordered x c

lemma valid (hg : 1 ≤ L.block.g) {a : Entry d} (ha : Placed L p x w a)
    {i : I₀} (hi : D6.index x a.1 a.2 = some i)
    (hn : (D6.physical x w i).isSome) : i ∈ R₀ := by
  classical
  obtain ⟨c,hc,ha⟩ := ha
  obtain ⟨I,hI,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  have ht : I.recd.base.term.e ≤ x.t :=
    ((valid_of_placement L p x w hc (List.ne_nil_of_mem hI)).1 I hI).1.last_le hg
  let b : Request x := ⟨w,I.recd,q,i⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases hu : q.2.nm.isSome
  · obtain ⟨j,hj,h₁,h₂,_⟩ := ordinary_index x b hi hu
    change i = .inl j at hj
    change j.1.val = I.recd.base.term.s at h₁
    change j.2.1.val = I.recd.base.term.e + 1 - I.recd.base.term.s at h₂
    rw [hj] at hn ⊢
    simp only [D6.physical,D6.request] at hn
    split at hn
    · rename_i h
      simp only [Idx13.valid]
      omega
    · contradiction
  · obtain ⟨j,k,hj,_⟩ := directional_index x b hi (Option.not_isSome_iff_eq_none.mp hu)
    change i = .inr (j,k) at hj
    rw [hj]
    trivial

def scalar (η : Ω L p x) (a : Entry d) :=
  multiplier x w a.2 * vacancy L p x w η a.2.1.pos

def baseline (η : Ω L p x) (i : I₀) :=
  D6.baseline x w L (D6.observed x L p η.1) i

local notation "b₀" => (baseline L p x w)

lemma value (η : Ω L p x) (hd : 2 ≤ d) {a : Entry d} (hs : Forecast a)
    {i : I₀} (hi : D6.index x a.1 a.2 = some i) :
    fixedRow L p x w hd η a = scalar L p x w η a * (b₀ η i : ℂ) := by
  simp only [fixedRow,hi,hs.1,hs.2,reduceCtorEq,if_false,before,scalar,baseline,mul_assoc]

lemma no_label (η : Ω L p x) (i : I₀) (hn : D6.physical x w i = none) :
    b₀ η i = 0 := by
  simp [baseline,D6.baseline,D6.atDepth,hn]

lemma expansion (hg : 1 ≤ L.block.g) (η : Ω L p x) (hd : 2 ≤ d) {a : Entry d}
    (ha : Placed L p x w a) (hs : Forecast a) :
    fixedRow L p x w hd η a = ∑ i ∈ R₀,
      (if D6.index x a.1 a.2 = some i then scalar L p x w η a else 0) * (b₀ η i : ℂ) := by
  cases hi : D6.index x a.1 a.2 with
  | none => simp only [fixedRow,hi,reduceCtorEq,if_false,zero_mul,sum_const_zero]
  | some i =>
    rw [value L p x w η hd hs hi]
    simp only [Option.some.injEq,ite_mul,zero_mul,sum_ite_eq]
    split
    · rfl
    · rename_i hn
      have hz := mt (valid L p x w hg ha hi) hn
      rw [no_label L p x w η i (Option.not_isSome_iff_eq_none.mp hz),Complex.ofReal_zero,mul_zero]

variable {ι : Type} (S : Finset ι) (A : ι → Entry d) (η : Ω L p x) (g : ι → ℂ)

def matrix (i : I₀) :=
  ∑ j ∈ S, g j *
    (if D6.index x (A j).1 (A j).2 = some i then scalar L p x w η (A j) else 0)

local notation "M₀" => (matrix L p x w S A η)

theorem regroup (hg : 1 ≤ L.block.g) (hd : 2 ≤ d)
    (ha : ∀ j ∈ S, Placed L p x w (A j)) (hs : ∀ j ∈ S, Forecast (A j)) :
    ∑ j ∈ S, g j * fixedRow L p x w hd η (A j) =
      ∑ i ∈ R₀, M₀ g i * (b₀ η i : ℂ) := by
  simp only [matrix,Finset.sum_mul]
  rw [sum_comm (s := R₀)]
  refine sum_congr rfl fun j hj => ?_
  rw [expansion L p x w hg η hd (ha j hj) (hs j hj),Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm


section Weighted
variable {α γ : Type} (s : Finset α) (t : Finset γ)

def enlarged (M : α → γ → ℂ) (l : γ → ℝ) (j : α) (i : γ) :=
  ‖M j i‖ * Real.exp (l i / 2)

/-- Schur estimate with separate sums for incoming and outgoing
weights. Only the row sum has the exponential discount in its square. -/
lemma schur (M : α → γ → ℂ) (b : γ → ℝ) (l : γ → ℝ)
    {r c : ℝ} (hr : 0 ≤ r)
    (hR : ∀ j ∈ s, ∑ i ∈ t, enlarged M l j i ≤ r)
    (hC : ∀ i ∈ t, ∑ j ∈ s, enlarged M l j i ≤ c) :
    ∑ j ∈ s, ‖∑ i ∈ t, M j i * (b i : ℂ)‖ ^ 2 ≤
      r * c * ∑ i ∈ t, Real.exp (-l i) * b i ^ 2 := by
  let f := enlarged M l
  let g := fun i => Real.exp (-l i) * b i ^ 2
  have hf (j i) : 0 ≤ f j i := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hg (i) : 0 ≤ g i := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have he (j i) : ‖M j i * (b i : ℂ)‖ ^ 2 = f j i * (f j i * g i) := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,← sq]
    simp only [f,enlarged,mul_pow,g,← Real.exp_nat_mul]
    rw [mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add]
    rw [show (↑(2 : ℕ) : ℝ) * (l i / 2) + -l i = 0 by push_cast; ring,Real.exp_zero,one_mul]
  calc
    _ ≤ ∑ j ∈ s, r * ∑ i ∈ t, f j i * g i := by
      refine sum_le_sum fun j hj => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      exact (sum_sq_le_sum_mul_sum_of_sq_le_mul t (fun i _ => hf j i)
        (fun i _ => mul_nonneg (hf j i) (hg i)) (fun i _ => (he j i).le)).trans
          (mul_le_mul_of_nonneg_right (hR j hj)
            (sum_nonneg fun i _ => mul_nonneg (hf j i) (hg i)))
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_comm,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hr
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hC i hi) (hg i)
end Weighted


open Predict
variable (v : ℂ) (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (placements L₀ p x w)
section Charge
local notation "V₀" => (Score.view hd Q ε h p x)
local notation "β₀" => (D0.small hd ε)
local notation "PE" => (Rows.row hd Q ε h p x)
local notation "b₁" => (baseline L₀ p x w)

def tilt (i : I₀) := β₀ * i.len

local notation "l₀" => (tilt x hd ε)

theorem norm_rows (hw : (x.P.bareRun w).isSome) (y : Ω L₀ p x) :
    ∑ i ∈ R₀, Real.exp (-l₀ i) * b₁ y i ^ 2 ≤ PE w (V₀ y.1) y.1.2.1 := by
  simp only [Rows.row,RD13L.FcData.score,D6.staticWith,D6.fullWith,
    RD13L.rowBr,range_zero,sum_empty,add_zero]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (Real.exp_pos _).le
  exact D6.baseline_le x w hd hw L₀ (D6.observed x L₀ p y.1) i

variable {γ : Type} (s : Finset γ) (y : Ω (plan hd Q ε h) p x) (G : γ → ι → ℂ)
def coefficients (j : γ) : I₀ → ℂ := matrix L₀ p x w S A y (G j)
local notation "A₀" => (coefficients p x w S A hd Q ε h y G)

/-- Any signed subfamily of static forecast reads. The same row can
be read in several placements at the same output. The two price
hypotheses apply to the sum within each such group. -/
theorem cost (hw : (x.P.bareRun w).isSome)
    (ha : ∀ j ∈ S, Placed L₀ p x w (A j)) (hs : ∀ j ∈ S, Forecast (A j))
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hR : ∀ j ∈ s, ∑ i ∈ R₀, enlarged A₀ l₀ j i ≤ r)
    (hC : ∀ i ∈ R₀, ∑ j ∈ s, enlarged A₀ l₀ j i ≤ c) :
    ∑ j ∈ s, ‖∑ k ∈ S, G j k * fixedRow L₀ p x w hd y (A k)‖ ^ 2 ≤
      r * c * PE w (V₀ y.1) y.1.2.1 := by
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  refine le_trans (le_of_eq ?_) ((schur s R₀ A₀ (b₁ y) l₀ hr hR hC).trans
    (mul_le_mul_of_nonneg_left (norm_rows p x w hd Q ε h hw y) (mul_nonneg hr hc)))
  exact sum_congr rfl fun j _ => congrArg (fun v : ℂ => ‖v‖ ^ 2)
    (regroup L₀ p x w S A y (G j) hg hd ha hs)

end Charge


section Extract
open MeasureTheory Predict
open private Readers.ordered_prod from CritFPTAS.CA1V2_P16_Readers

variable (c : List (Part d x.t)) (j : Occ x c)
local notation "a₁" => (List.get (ordered x c))

def omitRow (y : Ω L p x) :=
  (∏ k : Fin c.length, D8.emit L p x w y (c.get k)) *
    ∏ k ∈ univ.erase j, D8.row L p x w y (a₁ k).1 (a₁ k).2 v

theorem raw_eq (y : Ω L p x) (hs : Forecast (a₁ j)) :
    (c.map (Readers.raw L p x w v y)).prod =
      omitRow L p x w v c j y * fixedRow L p x w hd y (a₁ j) := by
  have he : D8.row L p x w y (a₁ j).1 (a₁ j).2 v = fixedRow L p x w hd y (a₁ j) := by
    cases hi : D6.index x (a₁ j).1 (a₁ j).2 <;>
      simp only [D8.row,fixedRow,hi,hs.2,reduceCtorEq,if_false]
  rw [Readers.ordered_prod L p x w c v y,omitRow,← he,mul_assoc]
  exact congrArg (_ * ·) (prod_erase_mul _ _ (mem_univ j)).symm

local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
variable (y : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
local notation "pt" => (point hd Q ε h p x y)

theorem stable (ω : Hid2.Z12Om K₀ (X₀).toV2) (b : Private L₀ p x) (hs : Forecast (a₁ j)) :
    fixedRow L₀ p x w hd (refresh K₀ (X₀).toV2 y ω,a,b) (a₁ j) =
      fixedRow L₀ p x w hd pt (a₁ j) := by
  cases he : D6.index x (a₁ j).1 (a₁ j).2 with
  | none => simp only [fixedRow,he]
  | some i =>
    rw [value L₀ p x w _ hd hs he,value L₀ p x w pt hd hs he]
    rfl

theorem extract (hs : Forecast (a₁ j)) :
    direct L₀ p x (fun t => (c.map (Readers.raw L₀ p x w v t)).prod) y a =
      direct L₀ p x (omitRow L₀ p x w v c j) y a * fixedRow L₀ p x w hd pt (a₁ j) := by
  unfold direct trialsAvg privAvg
  simp_rw [fun Y => raw_eq L₀ p x w v hd c j Y hs,
    fun ω b => stable p x w hd Q ε h c j y a ω b hs,integral_mul_const]
  rw [Finset.sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

variable (i : Fin (placements (plan hd Q ε h) p x w).length)
local notation "c₁" => (List.get C₀ i)

def remainder (k : Occ x c₁) :=
  mon (uGrade c₁) u * z^zGrade c₁ *
    (Readers.outer L₀ p x w c₁ y a * direct L₀ p x (omitRow L₀ p x w v c₁ k) y a)

/-- No positivity assumption on the other rows and no division by
the pivot. In particular this also applies if the pivot is vacant
with probability zero under the given conditioning. -/
theorem core_eq (k : Occ x c₁) (hs : Forecast ((ordered x c₁).get k)) :
    core hd Q ε h p x y a u z v w i =
      remainder p x w v hd Q ε h y a u z i k * fixedRow L₀ p x w hd pt ((ordered x c₁).get k) := by
  rw [term_grade,core,Readers.direct_outer,extract p x w v hd Q ε h c₁ k y a hs,remainder]
  simp only [mul_assoc]
end Extract


section Source
open Predict
variable (y : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
variable {γ : Type} (s : Finset γ)
    (i : ι → Fin (placements (plan hd Q ε h) p x w).length)
    (k : ∀ b, Occ x ((placements (plan hd Q ε h) p x w).get (i b))) (H : γ → ι → ℂ)

def entry (b : ι) := (ordered x ((C₀).get (i b))).get (k b)
def rest (j : γ) (b : ι) := H j b *
  remainder p x w v hd Q ε h y a u z (i b) (k b)

local notation "J₁" => (entry p x w hd Q ε h i k)
local notation "G₁" => (rest p x w v hd Q ε h y a u z i k H)
local notation "pt" => (point hd Q ε h p x y)
local notation "l₁" => (tilt x hd ε)

def issued :=
  enlarged (coefficients p x w S J₁ hd Q ε h pt G₁) l₁

local notation "M₁" => (issued p x w S v hd Q ε h y a u z i k H)

/-- The full averaged coefficients with one designated static read
per occurrence. The labels in the two Schur sums are the booked D6
indices. The bound includes both the physical and permanent signs. -/
theorem signed (hw : (x.P.bareRun w).isSome)
    (hs : ∀ b ∈ S, Forecast (J₁ b))
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hR : ∀ j ∈ s, ∑ l ∈ R₀, M₁ j l ≤ r)
    (hC : ∀ l ∈ R₀, ∑ j ∈ s, M₁ j l ≤ c) :
    ∑ j ∈ s, ‖∑ b ∈ S, H j b * core hd Q ε h p x y a u z v w (i b)‖ ^ 2 ≤
      r * c * Rows.row hd Q ε h p x w (Score.view hd Q ε h p x y) y.2.1 := by
  have ha : ∀ b ∈ S, Placed L₀ p x w (J₁ b) :=
    fun b _ => ⟨_,List.get_mem C₀ (i b),List.get_mem _ (k b)⟩
  refine le_trans (le_of_eq ?_)
    (cost p x w S J₁ hd Q ε h s pt G₁ hw ha hs hr hc hR hC)
  refine sum_congr rfl fun j _ => congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (sum_congr rfl fun b hb => ?_)
  rw [core_eq p x w v hd Q ε h y a u z (i b) (k b) (hs b hb),← mul_assoc]
  rfl
end Source

end CritFPTAS.CA1V2J.P16.Static
end
