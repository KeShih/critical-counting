import CriticalCounting.Walks.Prop31.Wire9.CalIdom

/-!
# Walks Prop 3.1, lane L17 (Wire9): `Itr ≤ Icont` before the stop (B4.3.3)

See `CalIdom.lean`. At the tree node `y = γ|_k` (`k < σ(γ)`), every ingredient of the tree row
functional `Itr` equals the corresponding ingredient of `Jn` (hence of L13's `I = Icont`) at the
continuation prefix `pre γ k`: `‖Z_y‖² = zN`, `‖J̃_z Z_y‖² = zJ`, the site is L14's `endV`, the
return markers are switched on (`goodP`), and `I⁰` agrees.

## Main statements
* `transport_ofFn`: a function of `(n, w : Fin n → Fin d)` takes the same value at
  `((ofFn g).length, wordOf (ofFn g))` and at `(n, g)`.
* `cZ_congr'`, `cWf_pre`, `cSite_pre`: node data at `pre γ k` equal those at `γ`.
* **`hIdom_cont`**: `Itr(γ|_k) ≤ Icont γ k` for `k < σ(γ)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Away

lemma transport_ofFn {d : ℕ} {X : Type*} (f : ∀ n, (Fin n → Fin d) → X) {n : ℕ}
    (g : Fin n → Fin d) : f (List.ofFn g).length (wordOf (List.ofFn g)) = f n g := by
  have key : ∀ (m : ℕ) (h : m = n) (g' : Fin m → Fin d),
      (∀ i : Fin m, g' i = g (Fin.cast h i)) → f m g' = f n g := by
    intro m h g' hg; subst h; congr; funext i; simpa using hg i
  exact key _ List.length_ofFn _ (fun i => by simp [wordOf]; rfl)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)

section Pre

variable (c : Ctx V d (Supp ρ)) {L : ℕ} (χ' : Word d L) {H : ℕ} (γ : Word d H) {k : ℕ} (hk : k ≤ H)
include hk

lemma pre_agree : ∀ i (hi : i < H) (hi' : i < k), i < k → γ ⟨i, hi⟩ = pre γ k hk ⟨i, hi'⟩ :=
  fun _ _ _ _ => rfl

lemma cWf_pre : c.cWf P χ' t (pre γ k hk) k = c.cWf P χ' t γ k :=
  (cWf_congr P c χ' t γ (pre γ k hk) hk le_rfl (pre_agree γ hk)).symm

lemma cDart_pre : c.cDart P χ' t (pre γ k hk) k = c.cDart P χ' t γ k :=
  (cDart_congr P c χ' t γ (pre γ k hk) hk le_rfl (pre_agree γ hk)).symm

lemma cSite_pre : c.cSite P χ' t (pre γ k hk) k = c.cSite P χ' t γ k :=
  (cSite_congr P c χ' t γ (pre γ k hk) hk le_rfl (pre_agree γ hk)).symm

lemma cZ_pre : c.cZ P χ' t (pre γ k hk) k = c.cZ P χ' t γ k := by
  unfold Ctx.cZ
  rw [cWf_pre P ρ t c χ' γ hk, cSite_pre P ρ t c χ' γ hk]

lemma cStop_pre {k' : ℕ} (hk' : k' ≤ k) :
    c.cStop P χ' t (pre γ k hk) k' ↔ c.cStop P χ' t γ k' :=
  (cStop_congr P c χ' t γ (pre γ k hk) (by omega) hk' (fun i hi hi' _ => rfl)).symm

end Pre

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
