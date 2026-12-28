import CritFPTAS.CA1V2_P16K3_InwardCoeff
import CritFPTAS.CA1V2_P16K3_Multi
import CritFPTAS.CA1V2_P16K3_InwardSum

/-! A single prefix table covers all words, even if there are no placements
for a given word. Permanent tests are applied after the table is evaluated. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21
open Classical Predict P16K P16K.P3acx P16K.V2CX
open AH.N.RD8S (slotL)
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option Elab.async false
set_option maxRecDepth 4096

variable {d t m : ℕ}

def ByArrow (F : List (Part d t) → Prop) : Prop :=
  ∀ c c' : List (Part d t),
    c.map (fun I => (I.recd.base.tmark,I.recd.base.tgts)) =
      c'.map (fun I => (I.recd.base.tmark,I.recd.base.tgts)) → (F c ↔ F c')

def grade (c : List (Part d t)) : A3 × ℕ := (D8.uGrade c,D8.zGrade c)

def Inside (F : List (Part d t) → Prop) (c : List (Part d t)) : Prop :=
  F c ∧ Multi.B22.Hits ∅ c

theorem Inside.congr {F : List (Part d t) → Prop} (hF : ByArrow F)
    (c c' : List (Part d t)) (he : c.map Part.recd = c'.map Part.recd) :
    Inside F c ↔ Inside F c' := by
  have he' := congrArg (List.map (fun I : IRec2 d => (I.base.tmark,I.base.tgts))) he
  simp only [List.map_map, Function.comp_def] at he'
  exact and_congr (hF c c' he') (Multi.B22.hits_recd ∅ he)

section Fixed
variable (L : Plan d) (p : Par) (x : Instc d)
local notation "W₀" => (Word d x.t)
local notation "T₀" => (Tag d x.t)
variable (F : List (Part d x.t) → Prop)

def table : Finset T₀ :=
  (univ : Finset W₀).biUnion (fun w =>
    (universeW L p x w).filter fun z => Inside F z.2)

def passes (w : W₀) (z : T₀) : Prop :=
  ∀ I ∈ z.2, D4.obstacles L.block (permanents x.P w) I.recd

def blocks (z : T₀) (i : ℕ) : Prop :=
  ∃ I ∈ z.2, ¬ D4.obstacles L.block {i} I.recd

def hits (z : T₀) : Finset ℕ :=
  (range (x.t+1)).filter (blocks L x z)

abbrev Ticket := ↥(table L p x F)
local notation "α₀" => (Ticket L p x F)

theorem table_spec (b : α₀) : (∃ w, Allowed L p x w b.val) ∧ Inside F b.val.2 := by
  obtain ⟨w, -, hw⟩ := mem_biUnion.mp b.property
  obtain ⟨hm,h⟩ := mem_filter.mp hw
  exact ⟨⟨w,(mem_universe L p x w _).mp hm⟩,h⟩

theorem discarded (w : W₀) (b : α₀) (h : ¬ passes L x w b.val) :
    ∃ j ∈ permBare x.P w, j ∈ hits L x b.val := by
  obtain ⟨y,hy⟩ := (table_spec L p x F b).1
  by_contra! hnone
  apply h
  intro I hi
  have hn : I.recd.base.tkind ≠ .wall := by rw [(hy.opt I hi).1]; decide
  have hs (j : ℕ) (hj : j ∈ permBare x.P w) : D4.obstacles L.block {j} I.recd := by
    by_contra hb
    exact hnone j hj (mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (P3.perm_bound x w j hj)),I,hi,hb⟩)
  unfold D4.obstacles
  rw [if_neg hn]
  constructor
  · exact disjoint_left.mpr fun {j} hj hj' =>
      disjoint_left.mp (hs j hj').1 hj (mem_singleton_self _)
  · refine disjoint_left.mpr fun {i} hi' hi'' => ?_
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hi''
    have hh := (hs j hj).2
    rw [if_neg hn] at hh
    exact disjoint_left.mp hh hi' (mem_biUnion.mpr ⟨j, mem_singleton_self _, hp⟩)

theorem totals {M : Type} [AddCommMonoid M] (w : W₀) (U : T₀ → Prop) [DecidablePred U]
    (f : α₀ → M) (g : T₀ → M)
    (he : ∀ b : α₀, f b = if Allowed L p x w b.val then g b.val else 0) :
    (∑ b ∈ univ.filter (fun b : α₀ => U b.val), f b) =
      ∑ z ∈ (universeW L p x w).filter (fun z => Inside F z.2 ∧ U z), g z := by
  simp_rw [he]
  rw [← sum_filter]
  refine sum_bij (fun b _ => b.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨hb',ha⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨(mem_universe L p x w _).mpr ha, (table_spec L p x F b).2,
      (mem_filter.mp hb').2⟩
  · intro z hz
    obtain ⟨ha,hf,hu⟩ := mem_filter.mp hz
    have hb : z ∈ table L p x F := mem_biUnion.mpr ⟨w,mem_univ _, mem_filter.mpr ⟨ha,hf⟩⟩
    exact ⟨⟨z,hb⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,
      (mem_universe L p x w z).mp ha⟩,rfl⟩

variable (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
include hd hr hg in
theorem receipt (b : α₀) :
    lastMark b.val.2 < x.t ∧ ∃ s : Fin d, ∃ k : P7.Occ x b.val.2,
      ((P7.ordered x b.val.2).get k).2.1.pos = lastMark b.val.2 ∧
      ((P7.ordered x b.val.2).get k).2.1.slot = some s.val := by
  obtain ⟨w,hw⟩ := (table_spec L p x F b).1
  obtain ⟨ht,k,hk,s,hs⟩ := hw.last_row hd hr hg
  exact ⟨ht,s,k,hk,hs⟩

def time (b : α₀) : Fin x.t :=
  ⟨lastMark b.val.2,(receipt L p x F hd hr hg b).1⟩
def chosen (b : α₀) : Fin d := (receipt L p x F hd hr hg b).2.choose
def label (b : α₀) : A3 × ℕ := grade b.val.2
def risk (b : α₀) : Finset ℕ := hits L x b.val
def keep (w : W₀) : Finset α₀ := univ.filter fun b => passes L x w b.val

end Fixed
section Policy
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "W₀" => (Word d x.t)
local notation "T₀" => (Tag d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
variable (F : List (Part d x.t) → Prop)
local notation "α₀" => (Ticket L₀ p x F)
variable (hr : 1 ≤ p.R)
local notation "T₁" => (time L₀ p x F hd hr (padded hd Q ε h))
local notation "J₁" => (chosen L₀ p x F hd hr (padded hd Q ε h))
local notation "K₁" => (keep L₀ p x F)
local notation "G₁" => (label L₀ p x F)
local notation "H₁" => (risk L₀ p x F)

def val (η : H₀) (a : A₀) (b : α₀) (l : List (Fin d)) : ℂ :=
  let w := Predict.history hd x.t l
  if Allowed L₀ p x w b.val then value hd Q ε h p x w η a b.val.2 else 0

local notation "V₁" => (val hd Q ε h p x F)

theorem coeff_eq (w : W₀) (η : H₀) (a : A₀) (b : α₀) :
    Issue.coeff T₁ (V₁ η a) w b =
      if Allowed L₀ p x w b.val then value hd Q ε h p x w η a b.val.2 else 0 := by
  let w' := Predict.history hd x.t (((wordToList w).take (T₁ b).val).map rawSlot)
  have hs : ∀ k : Fin x.t, k.val < lastMark b.val.2 →
      slotL (letterAt w' k) = slotL (letterAt w k) :=
    fun k hk => history_slotL_eq hd w _ (T₁ b).isLt.le k hk
  have he : Allowed L₀ p x w' b.val ↔ Allowed L₀ p x w b.val :=
    ⟨fun ha => ha.prefix hd hr (padded hd Q ε h) hs,
     fun ha => ha.prefix hd hr (padded hd Q ε h) (fun k hk => (hs k hk).symm)⟩
  change (if Allowed L₀ p x w' b.val then value hd Q ε h p x w' η a b.val.2 else 0) = _
  by_cases ha : Allowed L₀ p x w' b.val
  · rw [if_pos ha,if_pos (he.mp ha)]
    exact value_prefix hd Q ε h p x hr ha (table_spec L₀ p x F b).2.2 η a hs
  · rw [if_neg ha,if_neg (mt he.mpr ha)]

theorem term_eq (w : W₀) (η : H₀) (a : A₀) (b : α₀) :
    Issue.term T₁ J₁ (V₁ η a) w b =
      if Allowed L₀ p x w b.val then
        rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) b.val.2 else 0 := by
  unfold Issue.term
  rw [coeff_eq]
  by_cases ha : Allowed L₀ p x w b.val
  · rw [if_pos ha,if_pos ha]
    obtain ⟨k,hp,hs⟩ := (receipt L₀ p x F hd hr (padded hd Q ε h) b).2.choose_spec
    exact (raw_factor hd Q ε h p x hr ha η a (T₁ b) (J₁ b) rfl k hp hs _).symm
  · rw [if_neg ha,if_neg ha,mul_zero]

def internal (w : W₀) : Finset (CutOptComp hd Q ε h p x w) :=
  (Multi.cleanSet hd Q ε h p x w).filter (fun c => Inside F c.1.1.2)

/-- The exact coefficient identity for the internal endpoints. -/
theorem grade_sum (hx : OK (L₀).K ε p x) (hF : ByArrow F)
    (w : W₀) (hw : x.P.live w) (η : H₀) (a : A₀) (j : A3 × ℕ) :
    (∑ c ∈ (internal hd Q ε h p x F w).filter (fun c => Issue.grades hd Q ε h p x w c = j),
      cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) c) =
    ∑ b ∈ (K₁ w).filter (fun b => G₁ b = j), Issue.term T₁ J₁ (V₁ η a) w b := by
  rw [internal, filter_filter, sum_clean_grade hd Q ε h p x hx w hw η a
    (Inside F) (Inside.congr hF) j, keep, filter_filter]
  have he := totals L₀ p x F w (fun z => passes L₀ x w z ∧ grade z.2 = j)
    (Issue.term T₁ J₁ (V₁ η a) w)
    (fun z => rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) z.2)
    (term_eq hd Q ε h p x F hr w η a)
  refine Eq.trans ?_ he.symm
  refine sum_congr ?_ (fun _ _ => rfl)
  ext z
  constructor
  · intro hz
    obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h1,h3,h2,h4⟩
  · intro hz
    obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h1,h3,h2,h4⟩

local notation "u₀" => (fun _ : Fin 3 => ((D0.tube hd ε h : ℝ) : ℂ))

/-- Incident loads for the actual empty-environment placements at a single word. -/
def incoming (w : W₀) (i : ℕ) : Finset T₀ :=
  (universeW L₀ p x w).filter fun z =>
    Inside F z.2 ∧ (lastMark z.2 = i ∨ i ∈ hits L₀ x z)

def cost (w : W₀) (η : H₀) (a : A₀) (z : T₀) : ℝ :=
  (D0.tube hd ε h) ^ degTotal (D8.uGrade z.2) * Real.exp (L₀).K.ν ^ D8.zGrade z.2 *
    ‖value hd Q ε h p x w η a z.2‖

def load (w : W₀) (η : H₀) (a : A₀) (i : ℕ) : ℝ :=
  ∑ z ∈ incoming hd Q ε h p x F w i, cost hd Q ε h p x w η a z


def rawCost (w : W₀) (η : H₀) (a : A₀) (z : T₀) : ℝ :=
  (D0.tube hd ε h) ^ degTotal (D8.uGrade z.2) * Real.exp (L₀).K.ν ^ D8.zGrade z.2 *
    ‖rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) z.2‖

include hr in
theorem cost_le (w : W₀) (η : H₀) (a : A₀) (z : T₀) (hz : Allowed L₀ p x w z) :
    cost hd Q ε h p x w η a z ≤ rawCost hd Q ε h p x w η a z := by
  obtain ⟨ht,k,hp,s,hs⟩ := hz.last_row hd hr (padded hd Q ε h)
  let j : Fin x.t := ⟨lastMark z.2,ht⟩
  have hm : 1 ≤ ‖SCB25.slotMul d (rawSlot (letterAt w j)) s‖ := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    unfold SCB25.slotMul
    split
    · rw [mul_one,show (1 : ℂ) - d = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      linarith
    · rw [mul_zero,sub_zero,norm_one]
  unfold cost rawCost
  rw [raw_factor hd Q ε h p x hr hz η a j s rfl k hp hs,norm_mul]
  have := D0.tube_pos hd ε h
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hm) (by positivity)

include hr in
theorem load_le (w : W₀) (η : H₀) (a : A₀) (i : ℕ) :
    load hd Q ε h p x F w η a i ≤
      ∑ z ∈ incoming hd Q ε h p x F w i, rawCost hd Q ε h p x w η a z := by
  exact sum_le_sum fun z hz => cost_le hd Q ε h p x hr w η a z
    ((mem_universe L₀ p x w z).mp (mem_filter.mp hz).1)

theorem load_eq (w : W₀) (η : H₀) (a : A₀) (i : ℕ) :
    Issue.load T₁ (Issue.liftVal (V₁ η a) G₁ u₀ ((Real.exp (L₀).K.ν : ℝ) : ℂ)) w H₁ i =
      load hd Q ε h p x F w η a i := by
  refine totals L₀ p x F w (fun z => lastMark z.2 = i ∨ i ∈ hits L₀ x z)
    (fun b => ‖Issue.coeff T₁ (Issue.liftVal (V₁ η a) G₁ u₀ ((Real.exp (L₀).K.ν : ℝ) : ℂ)) w b‖)
    (cost hd Q ε h p x w η a) ?_
  intro b
  change ‖mon (G₁ b).1 u₀ * ((Real.exp (L₀).K.ν : ℝ) : ℂ) ^ (G₁ b).2 * Issue.coeff T₁ (V₁ η a) w b‖ = _
  rw [coeff_eq]
  split
  · simp only [cost, degTotal, pow_add, mon, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h), abs_of_pos (Real.exp_pos _),
      label,grade]
  · simp


variable (f : Predict.Units hd Q ε h p x)
local notation "E₀" => (scoreEOf hd Q ε h p x f)
local notation "B₁" => (internal hd Q ε h p x F)

/-- A price on the empty placements produces a single table for all continuations. -/
theorem expansion (hx : OK (L₀).K ε p x) (hF : ByArrow F)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (η : H₀) (a : A₀)
    (ht : ∀ w : W₀, Good x w → (∑ i : Fin (x.t+1),
      load hd Q ε h p x F w η a i.val ^ 2) ≤ issueRate hd ε h * E₀ w η a) :
    Expansion hd Q ε h p x f η a
      (fun w => Principal.Mixed.residual hd Q ε h p x B₁ w η a u z) := by
  let hr : 1 ≤ p.R := hx.1
  let T := time L₀ p x F hd hr (padded hd Q ε h)
  let J := chosen L₀ p x F hd hr (padded hd Q ε h)
  refine ⟨α₀,inferInstance,T,J,Issue.liftVal (V₁ η a) G₁ u z,fun _ => H₁,?_,?_⟩
  · intro w hw
    have hi (i : Fin 3) : ‖u i‖ ≤ ‖u₀ i‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]
      exact hu i
    have hj : ‖z‖ ≤ ‖((Real.exp (L₀).K.ν : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hz
    apply Multi.test_of_squares
    refine le_trans ?_ (ht w hw)
    refine sum_le_sum fun i _ => ?_
    rw [← load_eq hd Q ε h p x F hr]
    refine pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) ?_ 2
    refine sum_le_sum fun b _ => ?_
    unfold Issue.coeff Issue.liftVal mon
    simp only [norm_mul,norm_pow]
    gcongr <;> exact hi _
  · intro w hw _
    refine ⟨K₁ w, fun b hb => discarded L₀ p x F w b
      (fun hp => hb (mem_filter.mpr ⟨mem_univ _,hp⟩)), ?_⟩
    have hc := grade_sum hd Q ε h p x F hr hx hF w hw η a
    refine Eq.trans ?_ ((Issue.regroup (B₁ w) (K₁ w) (Issue.grades hd Q ε h p x w)
      G₁ (cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t)) (Issue.term T J (V₁ η a) w) hc
      (fun j => mon j.1 u * z ^ j.2)).trans ?_)
    · exact sum_congr rfl fun c _ => component_factor hd Q ε h p x w c η a u z 0 (firstOrder Q x.t)
    · refine sum_congr rfl fun b _ => ?_
      unfold Issue.term Issue.coeff Issue.liftVal
      exact mul_left_comm _ _ _

end Policy
end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
