import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node ORDSQ = walks.md (27) in Green form (round w15b, leaf node)

Frozen statement: `OrdSqStmt` at `lean/CritFPTAS/WalksT2Stmts.lean:103` (template `ordsq_node` at
`lean/CritFPTAS/WalksT2Sub.lean:57`, sha256 of `WalksT2Stmts.lean` `3601d442…`). Proved here as
`ordsq_proof`, with the verbatim type `{d : ℕ} (hd : 2 ≤ d) : OrdSqStmt d` of the template, and
restated under the template name as `ordsq_node`; no `may_assume` statement is used.

Source (walks.md lines 280–284: "For any nonnegative vector `f` fixed at time `i`,
`E[(Σ_{j≥i, j<T} f(X_j))² | F_i] ≤ 2B‖f‖²`. Indeed the expected sum from any current vertex is at
most `√B‖f‖`, and we can order the two indices in the square"; line 249: "Ordering the two visits
in the square … and using successive conditional visitation bounds").

## Proof

Write `S_τ(l) = Σ_{τ ⊑ σ ⊑ l} f(head σ) = pathSum f (l.take (|l| + 1 − |τ|))` and
`B(σ) = Σ_{σ' ⊒ σ} π(σ') f(head σ')`.

* `w15bOrdsq_lin` (first moment, by splitting the suffix class): `Σ_{l ⊒ τ} Pr(P = l) S_τ(l) = B(τ)`.
* `w15bOrdsq_sq` (ordering the two indices in the square, same induction; any real `f`):
  `Σ_{l ⊒ τ} Pr(P = l) S_τ(l)² ≤ 2 Σ_{σ ⊒ τ} f(head σ) B(σ)`.
  With `x = head τ`, the class of `τ` splits into `τ` and the classes of the fresh extensions
  `u :: τ` (`sufCls_split`), on which `S_τ = f(x) + S_{u::τ}`; expanding the square and using
  `sum_disp_ext` and the first moment, the excess of the right side over the left side is
  `π(τ) f(x)² ≥ 0`.
* REM-GREEN twice (`rem_green`): `B(σ) ≤ π(σ) Σ_y G(head σ, y) f(y)`, then the remaining sum of
  `g(x) = f(x) Σ_y G(x,y) f(y) ≥ 0` from `τ` is at most `π(τ) Σ_x G(head τ, x) g(x)`.

The degree hypothesis of the statement is not used (nor is `disp ≥ 0`): every step is an identity
or uses only `f ≥ 0`, `π ≥ 0` and `G ≥ 0`.

Reused (exact names): `Walks.sufCls_split`, `Walks.mem_sufCls`, `Walks.rem_green` (Walks15),
`Walks.sum_disp_ext` (WalksDisp), `Walks.live_cons_fresh`, `Walks.live_ne_nil` (WalksT4),
`Walks.mem_liveSet`, `Walks.liveWt_nonneg` (WalksModel), `Walks.disp` (WalksPhi, by definition),
`Walks.greenFn_nonneg` (WalksDefs), `Walks.pathSum` (Walks15Defs); the strong induction on
`card V + 1 − |τ|` is the pattern of `Walks.om_list`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section ordsq

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- Along a display `l ⊒ x :: τ'`, the vertices from the current one `x` on are those of the
newer part `l.take (|l| − |x :: τ'|)` followed by `x`. -/
lemma w15bOrdsq_take (f : V → ℝ) {x : V} {τ' l : List V} (h : (x :: τ') <:+ l) :
    pathSum f (l.take (l.length + 1 - (x :: τ').length)) =
      pathSum f (l.take (l.length - (x :: τ').length)) + f x := by
  obtain ⟨e, rfl⟩ := h
  have h1 : (e ++ x :: τ').length + 1 - (x :: τ').length = e.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  have h2 : (e ++ x :: τ').length - (x :: τ').length = e.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [h1, h2, List.take_length_add_append, List.take_append_length]
  simp [pathSum]

omit [Fintype V] [DecidableEq V] in
/-- The path sum from the current vertex `x` of `x :: τ'` is `f x` on the prefix itself. -/
lemma w15bOrdsq_base (f : V → ℝ) (x : V) (τ' : List V) :
    pathSum f ((x :: τ').take ((x :: τ').length + 1 - (x :: τ').length)) = f x := by
  simp [pathSum]

omit [Fintype V] [DecidableEq V] in
/-- On the class of a fresh extension `u :: x :: τ'`, the path sum from `x` is `f x` plus the path
sum from `u`. -/
lemma w15bOrdsq_step (f : V → ℝ) {u x : V} {τ' l : List V} (h : (u :: x :: τ') <:+ l) :
    pathSum f (l.take (l.length + 1 - (x :: τ').length)) =
      pathSum f (l.take (l.length + 1 - (u :: x :: τ').length)) + f x := by
  rw [w15bOrdsq_take f ((List.suffix_cons u _).trans h)]
  congr 3
  simp only [List.length_cons]; omega

/-- **First moment** from a live prefix: `Σ_{l ⊒ τ} Pr(P = l) Σ_{τ ⊑ σ ⊑ l} f(head σ) =
Σ_{σ ⊒ τ} π(σ) f(head σ)`. -/
theorem w15bOrdsq_lin (a : V) (f : V → ℝ) (τ : List V) (hτ : τ ∈ liveSet G a) :
    ∑ l ∈ sufCls G a τ, disp G d l * pathSum f (l.take (l.length + 1 - τ.length)) =
      ∑ σ ∈ sufCls G a τ, liveWt d σ * f (σ.headD a) := by
  suffices H : ∀ k, ∀ τ : List V, τ ∈ liveSet G a → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ sufCls G a τ, disp G d l * pathSum f (l.take (l.length + 1 - τ.length)) =
        ∑ σ ∈ sufCls G a τ, liveWt d σ * f (σ.headD a) from H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    have hτl := (mem_liveSet G).1 hτ
    obtain ⟨x, τ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτl)
    have hchild : ∀ u ∈ freshNbrs G (x :: τ'),
        ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l *
            pathSum f (l.take (l.length + 1 - (x :: τ').length)) =
          ∑ σ ∈ sufCls G a (u :: x :: τ'), liveWt d σ * f (σ.headD a) +
            f x * liveWt d (u :: x :: τ') := by
      intro u hu
      have hu' := live_cons_fresh hτl hu
      have hlen : (u :: x :: τ').length ≤ Fintype.card V := hu'.2.1.length_le_card
      have ih' := ih _ (by simp only [List.length_cons] at hlen hk ⊢; omega) (u :: x :: τ')
        ((mem_liveSet G).2 hu') rfl
      have hD : ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l = liveWt d (u :: x :: τ') :=
        sum_disp_ext a (u :: x :: τ') hu'
      rw [← ih', ← hD, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [w15bOrdsq_step f (mem_sufCls.1 hl).2]
      ring
    rw [sufCls_split a hτl, sufCls_split a hτl (fun σ => liveWt d σ * f (σ.headD a)),
      Finset.sum_congr rfl hchild, Finset.sum_add_distrib, ← Finset.mul_sum, w15bOrdsq_base]
    have hdisp : disp G d (x :: τ') =
        liveWt d (x :: τ') - ∑ u ∈ freshNbrs G (x :: τ'), liveWt d (u :: x :: τ') := rfl
    rw [hdisp]
    simp only [List.headD_cons]
    ring

/-- **Ordering the two indices in the square** from a live prefix:
`Σ_{l ⊒ τ} Pr(P = l) (Σ_{τ ⊑ σ ⊑ l} f(head σ))² ≤ 2 Σ_{σ ⊒ τ} f(head σ) Σ_{σ' ⊒ σ} π(σ') f(head σ')`. -/
theorem w15bOrdsq_sq (a : V) (f : V → ℝ) (τ : List V) (hτ : τ ∈ liveSet G a) :
    ∑ l ∈ sufCls G a τ, disp G d l * (pathSum f (l.take (l.length + 1 - τ.length))) ^ 2 ≤
      2 * ∑ σ ∈ sufCls G a τ, f (σ.headD a) *
        ∑ σ' ∈ sufCls G a σ, liveWt d σ' * f (σ'.headD a) := by
  suffices H : ∀ k, ∀ τ : List V, τ ∈ liveSet G a → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ sufCls G a τ, disp G d l * (pathSum f (l.take (l.length + 1 - τ.length))) ^ 2 ≤
        2 * ∑ σ ∈ sufCls G a τ, f (σ.headD a) *
          ∑ σ' ∈ sufCls G a σ, liveWt d σ' * f (σ'.headD a) from H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    have hτl := (mem_liveSet G).1 hτ
    obtain ⟨x, τ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτl)
    set N := freshNbrs G (x :: τ') with hN
    set B : List V → ℝ := fun σ => ∑ σ' ∈ sufCls G a σ, liveWt d σ' * f (σ'.headD a) with hB
    set C : List V → ℝ := fun σ => ∑ σ' ∈ sufCls G a σ, f (σ'.headD a) * B σ' with hC
    have hchild : ∀ u ∈ N,
        ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l *
            (pathSum f (l.take (l.length + 1 - (x :: τ').length))) ^ 2 ≤
          2 * C (u :: x :: τ') + 2 * f x * B (u :: x :: τ') +
            f x ^ 2 * liveWt d (u :: x :: τ') := by
      intro u hu
      have hu' := live_cons_fresh hτl hu
      have hlen : (u :: x :: τ').length ≤ Fintype.card V := hu'.2.1.length_le_card
      have ih' := ih _ (by simp only [List.length_cons] at hlen hk ⊢; omega) (u :: x :: τ')
        ((mem_liveSet G).2 hu') rfl
      have hlin := w15bOrdsq_lin (G := G) (d := d) a f (u :: x :: τ') ((mem_liveSet G).2 hu')
      have hD : ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l = liveWt d (u :: x :: τ') :=
        sum_disp_ext a (u :: x :: τ') hu'
      have e : ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l *
            (pathSum f (l.take (l.length + 1 - (x :: τ').length))) ^ 2 =
          ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l *
              (pathSum f (l.take (l.length + 1 - (u :: x :: τ').length))) ^ 2 +
            2 * f x * ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l *
              pathSum f (l.take (l.length + 1 - (u :: x :: τ').length)) +
            f x ^ 2 * ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [w15bOrdsq_step f (mem_sufCls.1 hl).2]
        ring
      rw [e, hlin, hD]
      have : ∑ σ ∈ sufCls G a (u :: x :: τ'), liveWt d σ * f (σ.headD a) = B (u :: x :: τ') := rfl
      rw [this]
      linarith
    have hBsplit : B (x :: τ') = liveWt d (x :: τ') * f x + ∑ u ∈ N, B (u :: x :: τ') := by
      have := sufCls_split a hτl (fun σ => liveWt d σ * f (σ.headD a))
      simpa only [List.headD_cons] using this
    have hCsplit : C (x :: τ') = f x * B (x :: τ') + ∑ u ∈ N, C (u :: x :: τ') := by
      have := sufCls_split a hτl (fun σ => f (σ.headD a) * B σ)
      simpa only [List.headD_cons] using this
    have hdisp : disp G d (x :: τ') = liveWt d (x :: τ') - ∑ u ∈ N, liveWt d (u :: x :: τ') := rfl
    have hL0 : 0 ≤ liveWt d (x :: τ') * f x ^ 2 :=
      mul_nonneg (liveWt_nonneg d _) (sq_nonneg _)
    change _ ≤ 2 * C (x :: τ')
    rw [sufCls_split a hτl, w15bOrdsq_base]
    have hsum := Finset.sum_le_sum hchild
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum
    rw [hCsplit, hBsplit, hdisp]
    nlinarith

/-- **ORDSQ = walks.md (27), Green form** (walks.md line 282: "`E[(Σ_{j≥i,j<T} f(X_j))² | F_i] ≤
2B‖f‖²`. Indeed the expected sum from any current vertex is at most `√B‖f‖`, and we can order the
two indices in the square"). Verbatim type of the frozen template `ordsq_node`
(`WalksT2Sub.lean:57`). -/
theorem ordsq_proof {d : ℕ} (hd : 2 ≤ d) : OrdSqStmt d := by
  intro V _ _ G _ _hdeg a f hf τ hτ
  have hd1 : 1 ≤ d := by omega
  refine (w15bOrdsq_sq (G := G) (d := d) a f τ hτ).trans ?_
  set h : V → ℝ := fun x => ∑ y, greenFn G d x y * f y with hh
  have h0 : ∀ x, 0 ≤ h x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (greenFn_nonneg G d x y) (hf y)
  have step1 : ∀ σ ∈ sufCls G a τ,
      f (σ.headD a) * ∑ σ' ∈ sufCls G a σ, liveWt d σ' * f (σ'.headD a) ≤
        liveWt d σ * (f (σ.headD a) * h (σ.headD a)) := by
    intro σ hσ
    have hr := rem_green hd1 a f hf (mem_sufCls.1 hσ).1
    calc f (σ.headD a) * ∑ σ' ∈ sufCls G a σ, liveWt d σ' * f (σ'.headD a)
        ≤ f (σ.headD a) * (liveWt d σ * h (σ.headD a)) :=
          mul_le_mul_of_nonneg_left hr (hf _)
      _ = liveWt d σ * (f (σ.headD a) * h (σ.headD a)) := by ring
  have step2 := rem_green hd1 a (fun x => f x * h x) (fun x => mul_nonneg (hf x) (h0 x)) hτ
  have e : ∑ x, greenFn G d (τ.headD a) x * (f x * h x) =
      ∑ x, greenFn G d (τ.headD a) x * f x * ∑ y, greenFn G d x y * f y :=
    Finset.sum_congr rfl fun x _ => by rw [hh]; ring
  calc 2 * ∑ σ ∈ sufCls G a τ, f (σ.headD a) *
        ∑ σ' ∈ sufCls G a σ, liveWt d σ' * f (σ'.headD a)
      ≤ 2 * ∑ σ ∈ sufCls G a τ, liveWt d σ * (f (σ.headD a) * h (σ.headD a)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum step1) (by norm_num)
    _ ≤ 2 * (liveWt d τ * ∑ x, greenFn G d (τ.headD a) x * (f x * h x)) :=
        mul_le_mul_of_nonneg_left step2 (by norm_num)
    _ = 2 * liveWt d τ * ∑ x, greenFn G d (τ.headD a) x * f x * ∑ y, greenFn G d x y * f y := by
        rw [e, mul_assoc]

/-- **ORDSQ = (27)** under the template name (`WalksT2Sub.lean:57`), for the prover contract of
report §8.1 ("same name and same type as the template"); never import together with
`WalksT2Sub`. -/
theorem ordsq_node {d : ℕ} (hd : 2 ≤ d) : OrdSqStmt d := ordsq_proof hd

end ordsq

end W15b
end Walks
end CritFPTAS
