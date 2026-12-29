import CritFPTAS.TMSProg

/-!
# Basic stack routines with exact step counts (Milestone B, layer 2 base)

`TM2_DESIGN.md` §2. Each routine is an `SProg` with an `Exec` specification that gives the
**exact** number of steps.

A routine reads symbols into a one-symbol register stored in the control state, through a lens
`r : SymReg σ A`. This lets routines be composed inside one program with a larger state type.

* `moveAll k k' r`: pop all of stack `k` onto `k'`, so `k'` becomes `reverse (S k) ++ S k'`,
  in exactly `4 |S k| + 2` steps.
* `drain k r B`: generic drain loop, exactly `(tB+3)|S k| + 2` steps (`drain_exec`).
* `clear k r`: empty `k` in exactly `4 |S k| + 2` steps (`clear_exec`).
* `copy k k' tmp r`: `k'` becomes `S k ++ S k'`, exactly `9 |S k| + 4` steps (`copy_exec`).
-/

namespace CritFPTAS.TM

variable {K : Type} [DecidableEq K] {A : Type} [Inhabited A] {σ : Type}

/-- A one-symbol register inside the control state. -/
structure SymReg (σ A : Type) where
  rd : σ → Option A
  wr : σ → Option A → σ
  rd_wr : ∀ v x, rd (wr v x) = x
  wr_wr : ∀ v x y, wr (wr v x) y = wr v y

omit [Inhabited A] in
theorem Exec.cast {p : SProg K A σ} {a b b' : σ × Stacks K A} {t t' : ℕ}
    (h : Exec p a b t) (hb : b = b') (ht : t = t') : Exec p a b' t' := by
  subst hb; subst ht; exact h

/-- Load the top of stack `k` into the register. -/
def refresh (k : K) (r : SymReg σ A) : SProg K A σ := .peek k r.wr

/-- One move: pop `k` into the register, push it on `k'`, reload the top of `k`. -/
def moveBody (k k' : K) (r : SymReg σ A) : SProg K A σ :=
  .seq (.seq (.pop k r.wr) (.push k' fun v => (r.rd v).getD default)) (refresh k r)

/-- Pop all of `k` onto `k'`. -/
def moveAll (k k' : K) (r : SymReg σ A) : SProg K A σ :=
  .seq (refresh k r) (.loop (fun v => (r.rd v).isSome) (moveBody k k' r))

theorem moveAll_loop (k k' : K) (hk : k ≠ k') (r : SymReg σ A) (v : σ) :
    ∀ (l acc : List A) (S : Stacks K A), S k = l → S k' = acc →
      Exec (.loop (fun v => (r.rd v).isSome) (moveBody k k' r)) (r.wr v l.head?, S)
        (r.wr v none, Function.update (Function.update S k []) k' (l.reverseAux acc))
        (4 * l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro acc S hS hS'
    have hfix : Function.update (Function.update S k []) k' ([].reverseAux acc) = S := by
      funext j
      by_cases hj : j = k'
      · subst hj; simp [hS']
      · by_cases hj' : j = k
        · subst hj'; simp [Function.update_of_ne hj, hS]
        · simp [Function.update_of_ne hj, Function.update_of_ne hj']
    rw [hfix]
    exact Exec.loop_false (by simp [r.rd_wr])
  | cons x l ih =>
    intro acc S hS hS'
    set S₂ : Stacks K A := Function.update (Function.update S k l) k' (x :: acc) with hS₂
    have h₂k : S₂ k = l := by simp [hS₂, Function.update_of_ne hk]
    have h₂k' : S₂ k' = x :: acc := by simp [hS₂]
    have hbody : Exec (moveBody k k' r) (r.wr v (x :: l).head?, S) (r.wr v l.head?, S₂) 3 := by
      have e := Exec.seq (Exec.seq (Exec.pop k r.wr (r.wr v (some x)) S)
        (Exec.push k' (fun v => (r.rd v).getD default) _ _)) (Exec.peek k r.wr _ _)
      refine Exec.cast e ?_ rfl
      ext1
      · simp only [hS, List.head?_cons, List.tail_cons, r.wr_wr, Function.update_of_ne hk,
          Function.update_self]
      · simp only [hS, List.head?_cons, List.tail_cons, r.wr_wr, r.rd_wr, Option.getD_some]
        rw [Function.update_of_ne hk.symm, hS', hS₂]
    have hrest := ih (x :: acc) S₂ h₂k h₂k'
    have hupd : Function.update (Function.update S₂ k []) k' (l.reverseAux (x :: acc)) =
        Function.update (Function.update S k []) k' ((x :: l).reverseAux acc) := by
      funext j
      by_cases hj : j = k'
      · subst hj; simp [List.reverseAux]
      · by_cases hj' : j = k
        · subst hj'; simp [Function.update_of_ne hj]
        · simp [hS₂, Function.update_of_ne hj, Function.update_of_ne hj']
    rw [← hupd]
    exact Exec.cast (Exec.loop_true (c := fun v => (r.rd v).isSome) (by simp [r.rd_wr]) hbody hrest)
      rfl (by simp only [List.length_cons]; ring)

/-- **`moveAll`**: exactly `4 |S k| + 2` steps; `k` emptied, `k'` gets `reverse (S k) ++ S k'`. -/
theorem moveAll_exec (k k' : K) (hk : k ≠ k') (r : SymReg σ A) (v : σ) (S : Stacks K A) :
    Exec (moveAll k k' r) (v, S)
      (r.wr v none, Function.update (Function.update S k []) k' ((S k).reverseAux (S k')))
      (4 * (S k).length + 2) := by
  have e1 := Exec.peek k r.wr v S
  have e2 := moveAll_loop k k' hk r v (S k) (S k') S rfl rfl
  exact Exec.cast (Exec.seq e1 e2) rfl (by omega)

/-! ## A generic drain loop

`drain k r B` repeatedly pops the top of `k` into the register and runs `B`, until `k` is empty.
`B` may read the register and change other stacks, but must leave the state unchanged and must
not touch `k`. -/

/-- One drain step: pop `k` into the register, run `B`, reload the top of `k`. -/
def drainBody (k : K) (r : SymReg σ A) (B : SProg K A σ) : SProg K A σ :=
  .seq (.seq (.pop k r.wr) B) (refresh k r)

/-- Drain stack `k` through `B`. -/
def drain (k : K) (r : SymReg σ A) (B : SProg K A σ) : SProg K A σ :=
  .seq (refresh k r) (.loop (fun v => (r.rd v).isSome) (drainBody k r B))

/-- The stacks after draining the list `l` (the current contents of `k`) through `F`. -/
def drainF (k : K) (F : A → Stacks K A → Stacks K A) : List A → Stacks K A → Stacks K A
  | [], S => S
  | x :: l, S => drainF k F l (F x (Function.update S k l))

omit [Inhabited A] in
theorem drain_loop (k : K) (r : SymReg σ A) (B : SProg K A σ) (F : A → Stacks K A → Stacks K A)
    (tB : ℕ) (hFk : ∀ x S, F x S k = S k)
    (hB : ∀ x u S, Exec B (r.wr u (some x), S) (r.wr u (some x), F x S) tB) (v : σ) :
    ∀ (l : List A) (S : Stacks K A), S k = l →
      Exec (.loop (fun v => (r.rd v).isSome) (drainBody k r B)) (r.wr v l.head?, S)
        (r.wr v none, drainF k F l S) ((tB + 3) * l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro S _
    exact Exec.loop_false (by simp [r.rd_wr])
  | cons x l ih =>
    intro S hS
    set S₁ := F x (Function.update S k l) with hS₁
    have h₁k : S₁ k = l := by rw [hS₁, hFk]; simp
    have hbody : Exec (drainBody k r B) (r.wr v (x :: l).head?, S) (r.wr v l.head?, S₁) (tB + 2) := by
      have e1 := Exec.pop k r.wr (r.wr v (some x)) S
      rw [hS, List.head?_cons, List.tail_cons, r.wr_wr] at e1
      have e2 := hB x v (Function.update S k l)
      have e3 := Exec.peek k r.wr (r.wr v (some x)) S₁
      rw [h₁k, r.wr_wr] at e3
      exact Exec.cast (Exec.seq (Exec.seq e1 e2) e3) rfl (by omega)
    exact Exec.cast (Exec.loop_true (by simp [r.rd_wr]) hbody (ih S₁ h₁k)) rfl
      (by simp only [List.length_cons]; ring)

omit [Inhabited A] in
/-- **`drain`**: exactly `(tB + 3) |S k| + 2` steps. -/
theorem drain_exec (k : K) (r : SymReg σ A) (B : SProg K A σ) (F : A → Stacks K A → Stacks K A)
    (tB : ℕ) (hFk : ∀ x S, F x S k = S k)
    (hB : ∀ x u S, Exec B (r.wr u (some x), S) (r.wr u (some x), F x S) tB) (v : σ) (S : Stacks K A) :
    Exec (drain k r B) (v, S) (r.wr v none, drainF k F (S k) S) ((tB + 3) * (S k).length + 2) :=
  Exec.cast (Exec.seq (Exec.peek k r.wr v S) (drain_loop k r B F tB hFk hB v (S k) S rfl)) rfl
    (by omega)

omit [Inhabited A] in
theorem drainF_k (k : K) (F : A → Stacks K A → Stacks K A) (hFk : ∀ x S, F x S k = S k) :
    ∀ (l : List A) (S : Stacks K A), drainF k F l S k = (if l = [] then S k else []) := by
  intro l
  induction l with
  | nil => intro S; simp [drainF]
  | cons x l ih =>
    intro S
    simp only [drainF, ih, hFk, Function.update_self, List.cons_ne_nil, if_false]
    split_ifs with h <;> simp [h]

/-! ## Clear -/

/-- Empty stack `k`. -/
def clear (k : K) (r : SymReg σ A) : SProg K A σ := drain k r (.load id)

omit [Inhabited A] in
/-- **`clear`**: exactly `4 |S k| + 2` steps; only stack `k` changes, to `[]`. -/
theorem clear_exec (k : K) (r : SymReg σ A) (v : σ) (S : Stacks K A) :
    Exec (clear k r) (v, S) (r.wr v none, Function.update S k []) (4 * (S k).length + 2) := by
  have h := drain_exec k r (.load id) (fun _ S => S) 1 (fun _ _ => rfl)
    (fun x u S => Exec.load id (r.wr u (some x)) S) v S
  refine Exec.cast h ?_ rfl
  congr 1
  have key : ∀ (l : List A) (S : Stacks K A), S k = l →
      drainF k (fun _ S => S) l S = Function.update S k [] := by
    intro l
    induction l with
    | nil => intro S hS; simp [drainF, ← hS]
    | cons x l ih =>
      intro S hS
      simp only [drainF]
      rw [ih _ (by simp)]
      simp
  exact key (S k) S rfl

/-! ## Copy -/

/-- Push the register onto both `k₁` and `k₂`. -/
def pushBoth (k₁ k₂ : K) (r : SymReg σ A) : SProg K A σ :=
  .seq (.push k₁ fun v => (r.rd v).getD default) (.push k₂ fun v => (r.rd v).getD default)

/-- Pop all of `k` onto both `k₁` and `k₂`. -/
def moveBoth (k k₁ k₂ : K) (r : SymReg σ A) : SProg K A σ := drain k r (pushBoth k₁ k₂ r)

theorem moveBoth_exec (k k₁ k₂ : K) (h₁ : k ≠ k₁) (h₂ : k ≠ k₂) (h₁₂ : k₁ ≠ k₂) (r : SymReg σ A)
    (v : σ) (S : Stacks K A) :
    Exec (moveBoth k k₁ k₂ r) (v, S)
      (r.wr v none, Function.update (Function.update (Function.update S k []) k₁
        ((S k).reverseAux (S k₁))) k₂ ((S k).reverseAux (S k₂))) (5 * (S k).length + 2) := by
  set F : A → Stacks K A → Stacks K A :=
    fun x S => Function.update (Function.update S k₁ (x :: S k₁)) k₂ (x :: S k₂) with hF
  have hFk : ∀ x S, F x S k = S k := by
    intro x S; simp [hF, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hB : ∀ x u S, Exec (pushBoth k₁ k₂ r) (r.wr u (some x), S) (r.wr u (some x), F x S) 2 := by
    intro x u S
    have e := Exec.seq (Exec.push k₁ (fun v => (r.rd v).getD default) (r.wr u (some x)) S)
      (Exec.push k₂ (fun v => (r.rd v).getD default) (r.wr u (some x)) _)
    refine Exec.cast e ?_ rfl
    simp [hF, r.rd_wr, Function.update_of_ne h₁₂.symm]
  have h := drain_exec k r (pushBoth k₁ k₂ r) F 2 hFk hB v S
  refine Exec.cast h ?_ (by ring)
  congr 1
  have key : ∀ (l : List A) (S : Stacks K A), S k = l →
      drainF k F l S = Function.update (Function.update (Function.update S k []) k₁
        (l.reverseAux (S k₁))) k₂ (l.reverseAux (S k₂)) := by
    intro l
    induction l with
    | nil =>
      intro S hS
      funext j
      by_cases hj2 : j = k₂
      · subst hj2; simp [drainF]
      · by_cases hj1 : j = k₁
        · subst hj1; simp [drainF, Function.update_of_ne hj2]
        · by_cases hj : j = k
          · subst hj; simp [drainF, Function.update_of_ne hj2, Function.update_of_ne hj1, hS]
          · simp [drainF, Function.update_of_ne hj2, Function.update_of_ne hj1, Function.update_of_ne hj]
    | cons x l ih =>
      intro S hS
      simp only [drainF]
      rw [ih _ (by simp [hF, Function.update_of_ne h₁, Function.update_of_ne h₂])]
      funext j
      by_cases hj2 : j = k₂
      · subst hj2
        simp [hF, List.reverseAux, Function.update_of_ne h₂.symm, Function.update_of_ne h₁₂.symm]
      · by_cases hj1 : j = k₁
        · subst hj1
          simp [hF, List.reverseAux, Function.update_of_ne hj2, Function.update_of_ne h₁.symm]
        · by_cases hj : j = k
          · subst hj; simp [hF, Function.update_of_ne hj2, Function.update_of_ne hj1]
          · simp [hF, Function.update_of_ne hj2, Function.update_of_ne hj1, Function.update_of_ne hj]
  exact key (S k) S rfl

/-- Append a copy of `k` on top of `k'`, keeping `k`; `tmp` is scratch (empty before and after). -/
def copy (k k' tmp : K) (r : SymReg σ A) : SProg K A σ :=
  .seq (moveAll k tmp r) (moveBoth tmp k k' r)

/-- **`copy`**: exactly `9 |S k| + 4` steps; `k'` becomes `S k ++ S k'`, everything else unchanged
(given an empty scratch stack). -/
theorem copy_exec (k k' tmp : K) (hkk' : k ≠ k') (hkt : k ≠ tmp) (hk't : k' ≠ tmp) (r : SymReg σ A)
    (v : σ) (S : Stacks K A) (hS : S tmp = []) :
    Exec (copy k k' tmp r) (v, S) (r.wr v none, Function.update S k' (S k ++ S k'))
      (9 * (S k).length + 4) := by
  have e1 := moveAll_exec k tmp hkt r v S
  set S₁ := Function.update (Function.update S k []) tmp ((S k).reverseAux (S tmp)) with hS₁
  have e2 := moveBoth_exec tmp k k' hkt.symm hk't.symm hkk' r (r.wr v none) S₁
  have hlen : (S₁ tmp).length = (S k).length := by simp [hS₁, hS, List.reverseAux_eq]
  refine Exec.cast (Exec.seq e1 e2) ?_ (by rw [hlen]; ring)
  rw [r.wr_wr]
  congr 1
  funext j
  by_cases hj' : j = k'
  · subst hj'; simp [hS₁, hS, List.reverseAux_eq, Function.update_of_ne hk't, Function.update_of_ne hkk'.symm]
  · by_cases hj : j = k
    · subst hj; simp [hS₁, hS, List.reverseAux_eq, Function.update_of_ne hj', Function.update_of_ne hkt]
    · by_cases ht : j = tmp
      · subst ht; simp [hS₁, hS, Function.update_of_ne hj', Function.update_of_ne hj]
      · simp [hS₁, Function.update_of_ne hj', Function.update_of_ne hj, Function.update_of_ne ht]

end CritFPTAS.TM
