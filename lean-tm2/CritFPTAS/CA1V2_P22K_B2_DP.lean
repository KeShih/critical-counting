import CritFPTAS.CA1V2_P22K_B2_Assembly

/-!
# CA-1 v2, P22K B2. The single-descriptor sum as a row transfer

For a list of option rows at one descriptor `j`, the weighted sum of `Hj j` over all choices is
the backward transfer `runRows j F rows (fin F)` (`sum_eq_run`), when every choice has the same
total full count `F`. The transfer splits into an early and a late transfer on rows whose
options act only on the early register (`early_step`) or only on the late register
(`late_step`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

section Transfer
variable (j : Des L p x)

/-- One row of the backward transfer. -/
def rowStep (row : List (Loc L p x × RPol)) (G : Cell → ℕ → RPol) : Cell → ℕ → RPol :=
  fun c o => (row.map fun y =>
    if y.1.ws.length ≤ 1 then
      y.2 * MvPolynomial.C (y.1.factor j c) *
        (match y.1.effect j c with
         | none => 0
         | some c' => G c' (o + y.1.opens))
    else 0).sum

def runRows (rows : List (List (Loc L p x × RPol))) (G : Cell → ℕ → RPol) : Cell → ℕ → RPol :=
  rows.foldr (rowStep j) G

open Classical in
/-- The final test: blank cell and the phase test with total full count `F`. -/
def fin (F : ℕ) : Cell → ℕ → RPol :=
  fun c o => if c = (.empty, false) ∧ o ≤ 1 ∧ (1 ≤ o → 1 ≤ F) then 1 else 0

theorem runRows_append (r₁ r₂ : List (List (Loc L p x × RPol))) (G : Cell → ℕ → RPol) :
    runRows j (r₁ ++ r₂) G = runRows j r₁ (runRows j r₂ G) := by
  unfold runRows
  rw [List.foldr_append]

open Classical in
/-- **The single-descriptor sum is the transfer.** -/
theorem sum_eq_run (F : ℕ) (rows : List (List (Loc L p x × RPol)))
    (hF : ∀ ys ∈ D4.product rows, ((ys.map Prod.fst).map Loc.full).sum = F) :
    ((D4.product rows).map fun ys => (ys.map Prod.snd).prod * Hj j (ys.map Prod.fst)).sum =
      runRows j rows (fin F) (.empty, false) 0 := by
  -- generalized statement
  have key : ∀ (rows : List (List (Loc L p x × RPol))) (c : Cell) (o : ℕ),
      ((D4.product rows).map fun ys => (ys.map Prod.snd).prod *
        (if (∀ y ∈ ys.map Prod.fst, y.ws.length ≤ 1) ∧
            o + ((ys.map Prod.fst).map Loc.opens).sum ≤ 1 ∧
            (1 ≤ o + ((ys.map Prod.fst).map Loc.opens).sum → 1 ≤ F)
          then MvPolynomial.C (lcontract j (ys.map Prod.fst) c) else 0)).sum =
        runRows j rows (fin F) c o := by
    intro rows
    induction rows with
    | nil =>
      intro c o
      simp only [sum_product_nil, List.map_nil, List.prod_nil, one_mul, List.sum_nil,
        add_zero, runRows, List.foldr_nil, fin, List.not_mem_nil, false_imp_iff, imp_true_iff,
        true_and, lcontract]
      by_cases hc : c = (.empty, false)
      · simp [hc]
      · simp [hc]
    | cons row rows ih =>
      intro c o
      rw [sum_product_cons]
      change _ = rowStep j row (runRows j rows (fin F)) c o
      unfold rowStep
      apply congrArg List.sum
      apply List.map_congr_left
      intro y _
      by_cases hv : y.1.ws.length ≤ 1
      · rw [if_pos hv]
        cases he : y.1.effect j c with
        | none =>
          dsimp only
          rw [mul_zero]
          apply List.sum_eq_zero
          intro z hz
          obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hz
          simp only [List.map_cons, lcontract, he]
          split <;> simp
        | some c' =>
          dsimp only
          rw [← ih c' (o + y.1.opens), ← List.sum_map_mul_left]
          apply congrArg List.sum
          apply List.map_congr_left
          intro ys _
          simp only [List.map_cons, List.prod_cons, List.sum_cons, List.forall_mem_cons, lcontract,
            he]
          have hsum : o + (y.1.opens + ((ys.map Prod.fst).map Loc.opens).sum) =
              o + y.1.opens + ((ys.map Prod.fst).map Loc.opens).sum := by ring
          rw [hsum]
          by_cases hc : (∀ y ∈ ys.map Prod.fst, y.ws.length ≤ 1) ∧
              o + y.1.opens + ((ys.map Prod.fst).map Loc.opens).sum ≤ 1 ∧
              (1 ≤ o + y.1.opens + ((ys.map Prod.fst).map Loc.opens).sum → 1 ≤ F)
          · rw [if_pos ⟨⟨hv, hc.1⟩, hc.2⟩, if_pos hc, map_mul]
            ring
          · rw [if_neg (fun h => hc ⟨h.1.2, h.2⟩), if_neg hc]
            ring
      · rw [if_neg hv]
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hz
        simp only [List.map_cons, List.forall_mem_cons]
        rw [if_neg (fun h => hv h.1.1), mul_zero]
  rw [← key rows (.empty, false) 0]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ys hys
  unfold Hj Good
  rw [hF ys hys, zero_add]
  congr 1
  by_cases h1 : (∀ y ∈ ys.map Prod.fst, y.ws.length ≤ 1)
  · by_cases h2 : ((ys.map Prod.fst).map Loc.opens).sum ≤ 1 ∧
        (1 ≤ ((ys.map Prod.fst).map Loc.opens).sum → 1 ≤ F)
    · rw [if_pos ⟨h2, h1⟩, if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h1 h.1)]

end Transfer

/-! ## Early and late registers -/

section Split
variable (j : Des L p x)

/-- Early part of a write. -/
def changeE : Early → Write (Des L p x) → Option Early
  | e, .early _ a b => if e = a then some b else none
  | e, .late .. => some e

/-- Late part of a write. -/
def changeL : Bool → Write (Des L p x) → Option Bool
  | l, .late _ a b => if l = a then some b else none
  | l, .early .. => some l

/-- A local event acting only on the early register. -/
def EarlyOnly (y : Loc L p x) : Prop :=
  y.kind ≠ .r14 ∧ y.opens = 0 ∧ ∀ z ∈ y.ws, ∃ k a b, z = .early k a b

/-- A local event acting only on the late register. -/
def LateOnly (y : Loc L p x) : Prop :=
  y.kind = .r14 ∧ ∀ z ∈ y.ws, ∃ k a b, z = .late k a b

def factorE (y : Loc L p x) (e : Early) : ℂ :=
  if y.kind = .f13 ∧ j.1 ≠ y.site ∧ e = .opened then D11.factor L p x j y.site else 1

def beforeE (y : Loc L p x) (e : Early) : Early :=
  if y.kind = .f13 ∧ j.1 = y.site then D11.freeze e else e

def effectE (y : Loc L p x) (e : Early) : Option Early := y.ws.foldlM changeE (beforeE j y e)

def factorL (y : Loc L p x) (l : Bool) : ℂ :=
  if y.ws = [] ∧ l = true then D11.factor L p x j y.site else 1

def effectL (y : Loc L p x) (l : Bool) : Option Bool := y.ws.foldlM changeL l

/-- Early transfer of one row. -/
def rowE (row : List (Loc L p x × RPol)) (E : Early → RPol) : Early → RPol :=
  fun e => (row.map fun y =>
    if y.1.ws.length ≤ 1 then
      y.2 * MvPolynomial.C (factorE j y.1 e) * ((effectE j y.1 e).elim 0 E)
    else 0).sum

/-- Late transfer of one row, with the opening count. -/
def rowL (row : List (Loc L p x × RPol)) (Λ : Bool → ℕ → RPol) : Bool → ℕ → RPol :=
  fun l o => (row.map fun y =>
    if y.1.ws.length ≤ 1 then
      y.2 * MvPolynomial.C (factorL j y.1 l) * ((effectL y.1 l).elim 0 fun l' => Λ l' (o + y.1.opens))
    else 0).sum

theorem foldE (ws : List (Write (Des L p x))) (hw : ∀ z ∈ ws, ∃ k a b, z = .early k a b)
    (hj : ∀ z ∈ ws, z.addr = j) (e : Early) (l : Bool) :
    ws.foldlM (Run.change j) (e, l) = (ws.foldlM changeE e).map fun e' => (e', l) := by
  induction ws generalizing e with
  | nil => rfl
  | cons z ws ih =>
    obtain ⟨k, a, b, rfl⟩ := hw z List.mem_cons_self
    have hk : k = j := hj _ List.mem_cons_self
    subst hk
    rw [List.foldlM_cons, List.foldlM_cons]
    by_cases he : e = a
    · subst he
      simp only [Run.change, changeE, if_true]
      exact ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
        (fun z hz => hj z (List.mem_cons_of_mem _ hz)) b
    · simp [Run.change, changeE, he]

theorem foldL (ws : List (Write (Des L p x))) (hw : ∀ z ∈ ws, ∃ k a b, z = .late k a b)
    (hj : ∀ z ∈ ws, z.addr = j) (e : Early) (l : Bool) :
    ws.foldlM (Run.change j) (e, l) = (ws.foldlM changeL l).map fun l' => (e, l') := by
  induction ws generalizing l with
  | nil => rfl
  | cons z ws ih =>
    obtain ⟨k, a, b, rfl⟩ := hw z List.mem_cons_self
    have hk : k = j := hj _ List.mem_cons_self
    subst hk
    rw [List.foldlM_cons, List.foldlM_cons]
    by_cases he : l = a
    · subst he
      simp only [Run.change, changeL, if_true]
      exact ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
        (fun z hz => hj z (List.mem_cons_of_mem _ hz)) b
    · simp [Run.change, changeL, he]

/-- Rows acting only on the early register. -/
theorem early_step (row : List (Loc L p x × RPol)) (hrow : ∀ y ∈ row, EarlyOnly y.1)
    (hj : ∀ y ∈ row, ∀ z ∈ y.1.ws, z.addr = j)
    (E : Early → RPol) (Λ : Bool → ℕ → RPol) (e : Early) (l : Bool) (o : ℕ) :
    rowStep j row (fun c o => E c.1 * Λ c.2 o) (e, l) o = rowE j row E e * Λ l o := by
  unfold rowStep rowE
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  obtain ⟨hk, ho, hw⟩ := hrow y hy
  split
  · have hf : y.1.factor j (e, l) = factorE j y.1 e := by
      unfold Loc.factor factorE
      cases hy' : y.1.kind <;> simp_all
    have heff : y.1.effect j (e, l) = (effectE j y.1 e).map fun e' => (e', l) := by
      unfold Loc.effect effectE
      have hb : y.1.before j (e, l) = (beforeE j y.1 e, l) := by
        unfold Loc.before beforeE
        split <;> rfl
      rw [hb]
      exact foldE j _ hw (hj y hy) _ l
    rw [hf, heff, ho, add_zero]
    cases effectE j y.1 e <;> simp [mul_assoc]
  · simp

/-- Rows acting only on the late register. -/
theorem late_step (row : List (Loc L p x × RPol)) (hrow : ∀ y ∈ row, LateOnly y.1)
    (hj : ∀ y ∈ row, ∀ z ∈ y.1.ws, z.addr = j)
    (E : Early → RPol) (Λ : Bool → ℕ → RPol) (e : Early) (l : Bool) (o : ℕ) :
    rowStep j row (fun c o => E c.1 * Λ c.2 o) (e, l) o = E e * rowL j row Λ l o := by
  unfold rowStep rowL
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  obtain ⟨hk, hw⟩ := hrow y hy
  split
  · have hf : y.1.factor j (e, l) = factorL j y.1 l := by
      unfold Loc.factor factorL
      rw [hk]
    have heff : y.1.effect j (e, l) = (effectL y.1 l).map fun l' => (e, l') := by
      unfold Loc.effect effectL
      have hb : y.1.before j (e, l) = (e, l) := by
        unfold Loc.before
        rw [hk]
        simp
      rw [hb]
      exact foldL j _ hw (hj y hy) e l
    rw [hf, heff]
    cases effectL y.1 l <;> simp [mul_assoc, mul_left_comm]
  · simp

end Split

#print axioms sum_eq_run
#print axioms early_step
#print axioms late_step

end CritFPTAS.CA1V2J.P22.K.B2
end
