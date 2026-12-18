import CriticalCounting.Walks.Prop31.Scale.Swap

/-!
# Walks/Prop31/Scale/Restore: restoring legality (B1 S15)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
"Restoring legality" (`paper/critical-counting-walks.tex`):

> Keep the order `≤ k` part of the virtual readout under the passing law and extend it by zero on
> undefined values of its own coordinates. Its sup norm is at most `(C(m+2))^{k+1}`, since a
> component is a signed sum of at most `2^k` conditional means. [...] With the exact indicator the
> conditional errors have their actual passing masses. [...] The legality indicator is a
> conjunction of unary and binary tests, so its squared tail above `r` is `O(e^{-cr})`. Hence the
> product has squared tail above `k + r` at most `M² e^{-cr}`.

Blueprint `B1-sec4.md` S15 (A1, A2, A6 `tail_conjSet_le`, A7 `tail_mul_le_of_lowOrder`, A8).

## Result

`restore`: for a boundary tuple `b` with `π(b) > 0` and positive pass probabilities, writing
`ν = ν_b`, `ν^{pass} = passPW`, `g₁ = Fq b`, `g^{virt} = gvirt b`, `ψ = psi b`:
`τ^ν_{>k+r}(g₁) ≤ 2 M_k² · 2(3/4)^{⌊r/4⌋} + 2 τ^{ν^{pass}}_{>k}(g^{virt})`, with
`M_k = Σ_{|A| ≤ k} 2^{|A|} ≤ (2m+1)^k` (`blkSum_le`).

The retained part is `ṽ = Σ_{|A| ≤ k} (Π_{a∈A} 1_{pass_a}) (g^{virt})^{ν^{pass}}_A` ("extended by zero
on undefined values of its own coordinates"); `ψ ṽ = ψ (g^{virt})_{≤k}` on the support of `ν`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.Walks.Prop31.Anova

/-- `M_k = Σ_{A ⊆ [m], |A| ≤ k} 2^{|A|}`. -/
def blkSum (m k : ℕ) : ℝ :=
  ∑ A ∈ (univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ k), (2 : ℝ) ^ A.card

lemma blkSum_le (m k : ℕ) : blkSum m k ≤ (2 * m + 1) ^ k := by
  have hset : (univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ k) =
      (range (k + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin m))) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    constructor
    · intro h; exact ⟨A.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  unfold blkSum
  rw [hset, sum_biUnion]
  · have : ∀ j ∈ range (k + 1), ∑ A ∈ powersetCard j (univ : Finset (Fin m)), (2 : ℝ) ^ A.card =
        (m.choose j : ℝ) * 2 ^ j := by
      intro j _
      rw [sum_congr rfl fun A hA => by rw [(mem_powersetCard.1 hA).2], sum_const,
        card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_congr rfl this]
    have hpow : ((2 * m + 1 : ℕ) : ℝ) ^ k = ∑ j ∈ range (k + 1), ((2 * m : ℕ) : ℝ) ^ j * 1 ^ (k - j) *
        (k.choose j : ℝ) := by
      rw [← add_pow]; push_cast; ring
    push_cast at hpow
    rw [hpow]
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ k := by simp at hj; omega
    have h1 : (m.choose j : ℝ) ≤ (m : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow m j
    have h2 : (1 : ℝ) ≤ (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj'
    rw [one_pow, mul_one, mul_pow]
    calc (m.choose j : ℝ) * 2 ^ j ≤ (m : ℝ) ^ j * 2 ^ j :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 ^ j * (m : ℝ) ^ j * 1 := by ring
      _ ≤ 2 ^ j * (m : ℝ) ^ j * (k.choose j : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  · intro i _ j _ hij
    exact disjoint_left.2 fun A hi hj => hij ((mem_powersetCard.1 hi).2.symm.trans
      (mem_powersetCard.1 hj).2)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {t : ℕ} {q : Part t} {hd : 0 < d} {st : HState V d} {u₀ : V}
  {f : (Fin d → ℂ) → ℂ} {P₀ : ℝ} {b : Fin (q.m + 1) → Option (Dart V d)}

lemma bool_mul {x y : ℂ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

lemma bool_prod {κ : Type*} (s : Finset κ) (g : κ → ℂ) (h : ∀ i ∈ s, g i = 0 ∨ g i = 1) :
    ∏ i ∈ s, g i = 0 ∨ ∏ i ∈ s, g i = 1 :=
  Finset.prod_induction g (fun z => z = 0 ∨ z = 1) (fun _ _ => bool_mul) (Or.inr rfl) h

lemma psi_bool (u : ∀ a : Fin q.m, Word d (q.len a)) :
    psi P q st.S (insert u₀ st.S) P₀ b u = 0 ∨ psi P q st.S (insert u₀ st.S) P₀ b u = 1 := by
  classical
  unfold psi
  exact bool_mul (bool_prod _ _ fun a _ => by split_ifs <;> simp)
    (bool_prod _ _ fun aa _ => by split_ifs <;> simp)

lemma psi_pass {u : ∀ a : Fin q.m, Word d (q.len a)}
    (h : psi P q st.S (insert u₀ st.S) P₀ b u ≠ 0) (a : Fin q.m) :
    passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) (u a) := by
  classical
  by_contra ha
  apply h
  unfold psi
  rw [prod_eq_zero (s := univ) (i := a) (mem_univ _) (by simp [ha]), zero_mul]

lemma normSq_psi_le (u : ∀ a : Fin q.m, Word d (q.len a)) :
    Complex.normSq (psi P q st.S (insert u₀ st.S) P₀ b u) ≤ passInd P q st u₀ P₀ b u := by
  classical
  rcases psi_bool (P := P) (q := q) (st := st) (u₀ := u₀) (P₀ := P₀) (b := b) u with h | h
  · rw [h, Complex.normSq_zero]; exact passInd_nonneg P q st u₀ P₀ b u
  · have hp : passInd P q st u₀ P₀ b u = 1 := by
      unfold passInd PW.indEv passEv
      exact prod_eq_one fun a _ => by simp [psi_pass (by rw [h]; exact one_ne_zero) a]
    rw [h, hp, Complex.normSq_one]

/-- **S15 (restoring legality)**. -/
theorem restore (hd2 : 2 ≤ d) (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    {U : Set (Fin d → ℂ)} (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b) (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    (k r : ℕ) :
    (q.bridge P hd b).tail (k + r) (Fq P q st u₀ f P₀ b) ≤
      2 * (blkSum q.m k ^ 2 * (2 * (3 / 4 : ℝ) ^ (r / 4))) +
        2 * (passPW P q hd st u₀ P₀ b hπ).tail k (gvirt P q (insert u₀ st.S) f u₀ b) := by
  classical
  set ν := q.bridge P hd b
  set ρ := passPW P q hd st u₀ P₀ b hπ
  set gv := gvirt P q (insert u₀ st.S) f u₀ b
  set ψ := psi P q st.S (insert u₀ st.S) P₀ b
  set S := (univ : Finset (Finset (Fin q.m))).filter (fun A => A.card ≤ k)
  let ind : Finset (Fin q.m) → (∀ a : Fin q.m, Word d (q.len a)) → ℂ := fun A u =>
    ∏ a ∈ A, if passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) (u a) then 1 else 0
  let vt : (∀ a : Fin q.m, Word d (q.len a)) → ℂ := fun u => ∑ A ∈ S, ind A u * ρ.anova A gv u
  let v : (∀ a : Fin q.m, Word d (q.len a)) → ℂ := fun u => ∑ A ∈ S, ρ.anova A gv u
  have hgv1 : ∀ u, ‖gv u‖ ≤ 1 := fun u => norm_readSet_le P hd2 hU hf1 _ _ _
  -- the retained part has order `≤ k` and sup norm `≤ M_k`
  have hlow : ν.LowOrder k vt := by
    refine PW.lowOrder_sum S fun A hA => PW.lowOrder_of_depOn (S := A) ?_ (mem_filter.1 hA).2
    have h1 : DepOn A (ind A) := fun ω ω' h => prod_congr rfl fun a ha => by rw [h a ha]
    have := DepOn.comp₂ h1 (ρ.depOn_anova A gv) (fun x y => x * y)
    rwa [union_self] at this
  have hsup : ∀ u, ν.wt u ≠ 0 → ‖vt u‖ ≤ blkSum q.m k := by
    intro u _
    refine (norm_sum_le _ _).trans (sum_le_sum fun A _ => ?_)
    rw [norm_mul]
    have hi : ‖ind A u‖ ≤ 1 := by
      simp only [ind, norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) fun a _ => by split_ifs <;> simp
    have := ρ.norm_anova_le hgv1 A u
    nlinarith [norm_nonneg (ρ.anova A gv u), norm_nonneg (ind A u)]
  -- on the support of `ν`: `g₁ = ψ g^{virt}` and `ψ ṽ = ψ v`
  have hsupp : ∀ u, ν.wt u ≠ 0 →
      Fq P q st u₀ f P₀ b u - vt u * ψ u = ψ u * (gv u - v u) := by
    intro u hwu
    have hbu := q.bdry_eq_of_pos P hd hb hwu
    have hF : Fq P q st u₀ f P₀ b u = ψ u * gv u := by
      simp only [Fq, gq, ψ, gv]
      rw [hbu, g1_eq P q u st hs hu f P₀]
    rw [hF]
    by_cases hψ : ψ u = 0
    · rw [hψ]; ring
    · have hall := psi_pass hψ
      have : vt u = v u := by
        refine sum_congr rfl fun A _ => ?_
        have : ind A u = 1 := prod_eq_one fun a _ => by simp [hall a]
        rw [this, one_mul]
      rw [this]; ring
  -- split the tail
  have hsplit : ν.tail (k + r) (Fq P q st u₀ f P₀ b) ≤
      2 * ν.tail (k + r) (fun u => vt u * ψ u) +
        2 * ν.tail (k + r) (fun u => Fq P q st u₀ f P₀ b u - vt u * ψ u) := by
    have := ν.tail_add_le (k + r) (fun u => vt u * ψ u)
      (fun u => Fq P q st u₀ f P₀ b u - vt u * ψ u)
    simp only [add_sub_cancel] at this
    exact this
  have h1 : ν.tail (k + r) (fun u => vt u * ψ u) ≤ blkSum q.m k ^ 2 * (2 * (3 / 4 : ℝ) ^ (r / 4)) := by
    refine (PW.tail_mul_le_of_lowOrder hlow hsup).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact tail_conjSet_le ν (fun a => {v : Word d (q.len a) |
        passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) v})
      (fun a a' => {vv : Word d (q.len a) × Word d (q.len a') |
        ChW P (b a.castSucc) (b a'.castSucc) vv.1 vv.2}) r
  have h2 : ν.tail (k + r) (fun u => Fq P q st u₀ f P₀ b u - vt u * ψ u) ≤ ρ.tail k gv := by
    refine (ν.tail_le_nsq _ _).trans ?_
    calc ν.nsq (fun u => Fq P q st u₀ f P₀ b u - vt u * ψ u)
        ≤ ν.E (fun u => passInd P q st u₀ P₀ b u * Complex.normSq (gv u - v u)) := by
          refine PW_E_le_of_supp ν fun u hwu => ?_
          show Complex.normSq (Fq P q st u₀ f P₀ b u - vt u * ψ u) ≤ _
          rw [hsupp u hwu, Complex.normSq_mul]
          exact mul_le_mul_of_nonneg_right (normSq_psi_le u) (Complex.normSq_nonneg _)
      _ = (∏ a, massA P q hd st u₀ P₀ b a) * ρ.E (fun u => Complex.normSq (gv u - v u)) :=
          E_bridge_passInd hπ _
      _ ≤ ρ.E (fun u => Complex.normSq (gv u - v u)) := by
          have h0 : 0 ≤ ρ.E (fun u => Complex.normSq (gv u - v u)) :=
            ρ.E_nonneg fun _ => Complex.normSq_nonneg _
          have hm : ∏ a, massA P q hd st u₀ P₀ b a ≤ 1 :=
            prod_le_one (fun a _ => massA_nonneg P q hd st u₀ P₀ b a)
              fun a _ => massA_le_one P q hd st u₀ P₀ b a
          nlinarith
      _ = ρ.tail k gv := by
          rw [← PW.nsq_high]
          refine ρ.nsq_congr fun u => ?_
          simp only [v, PW.high]
          conv_lhs => rw [← ρ.sum_anova gv u, ← sum_filter_add_sum_filter_not univ
            (fun A : Finset (Fin q.m) => A.card ≤ k)]
          rw [add_sub_cancel_left]
          exact sum_congr (by ext A; simp) fun _ _ => rfl
  linarith

end CriticalCounting.Walks.Prop31.Scale
