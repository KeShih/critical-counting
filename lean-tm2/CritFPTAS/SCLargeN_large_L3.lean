import CritFPTAS.SCLargeDefs
import CritFPTAS.SCHeatFinal

/-!
# SC-LARGE node `large_L3` (`proof/large.md` §1, (L3)): PROVED

Proves `large_L3_proof` with the verbatim type of `SCLargeNodes.large_L3` (`LgL3Stmt d` from
`PosNLStmt d` and `LgL2Stmt d`), importing only sorry-free modules (`SCLargeDefs`, `SCHeatFinal`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

/-! ## Elementary helpers -/

section elem

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma l3_fwdOcc_mem {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) :
    ∀ (n : ℕ) (u v : V), 0 ≤ fwdOcc G d σ n u v ∧ fwdOcc G d σ n u v ≤ 1 := by
  intro n
  induction n with
  | zero => intro u v; exact ⟨spinR_nonneg σ v, spinR_le_one σ v⟩
  | succ n ih =>
    intro u v
    have hl := (lamc_pos hd).le
    set Pr := ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d σ n v w)
    have hP0 : 0 ≤ Pr := Finset.prod_nonneg fun w _ => by linarith [(ih v w).2]
    have hx : 0 ≤ lamc d * Pr := mul_nonneg hl hP0
    show 0 ≤ (lamc d * Pr) / (1 + lamc d * Pr) ∧ (lamc d * Pr) / (1 + lamc d * Pr) ≤ 1
    refine ⟨div_nonneg hx (by linarith), ?_⟩
    rw [div_le_one (by linarith)]; linarith

private lemma l3_abs_fwdF_le_one {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) (s : ℕ) (a z : V) :
    |fwdF G d σ s a z| ≤ 1 := by
  obtain ⟨h0, h1⟩ := l3_fwdOcc_mem G hd σ s a z
  have hdi : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  unfold fwdF
  rw [abs_le]
  constructor <;> linarith

private lemma l3_fullBall_mono {d : ℕ} {x : V} {l l' : ℕ}
    (h : SCCutsPre.FullBall G d x l) (hl : l' ≤ l) : SCCutsPre.FullBall G d x l' :=
  ⟨fun γ hγ hlen => h.1 γ hγ (hlen.trans hl), fun γ hγ γ' hγ' h1 h2 he =>
    h.2 γ hγ γ' hγ' (h1.trans (by omega)) (h2.trans (by omega)) he⟩

private lemma l3_expect_condE {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ)
    (B : Finset V) (f : (V → Bool) → ℝ) :
    SCPositive.expect μ (SCCutsPre.condE μ B f) = SCPositive.expect μ f := by
  unfold SCPositive.expect SCCutsPre.condE
  let res : (V → Bool) → (B → Bool) := fun σ z => σ z.1
  have hfib : ∀ (σ τ : V → Bool), (∀ z ∈ B, τ z = σ z) ↔ res τ = res σ := by
    intro σ τ
    constructor
    · intro h; funext z; exact h z.1 z.2
    · intro h z hz; exact congrFun h ⟨z, hz⟩
  simp_rw [hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (B → Bool)))
    (g := res) (fun _ _ => mem_univ _)]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (B → Bool)))
    (g := res) (fun _ _ => mem_univ _)]
  symm
  refine Finset.sum_congr rfl fun α _ => ?_
  set Fα := univ.filter (fun σ : V → Bool => res σ = α)
  have hnum : ∀ σ ∈ Fα, (∑ τ, if res τ = res σ then μ τ * f τ else 0) =
      ∑ τ ∈ Fα, μ τ * f τ := fun σ hσ => by
    have hα : res σ = α := (mem_filter.1 hσ).2
    rw [hα, ← Finset.sum_filter]
  have hden : ∀ σ ∈ Fα, (∑ τ, if res τ = res σ then μ τ else 0) =
      ∑ τ ∈ Fα, μ τ := fun σ hσ => by
    have hα : res σ = α := (mem_filter.1 hσ).2
    rw [hα, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl fun σ hσ => by rw [hnum σ hσ, hden σ hσ]]
  rw [← Finset.sum_mul]
  by_cases h0 : ∑ τ ∈ Fα, μ τ = 0
  · rw [h0, zero_mul]
    have hz : ∀ τ ∈ Fα, μ τ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ τ).1 h0
    exact (Finset.sum_eq_zero fun τ hτ => by rw [hz τ hτ, zero_mul]).symm
  · exact mul_div_cancel₀ _ h0

private lemma l3_lamOK_nonneg {d : ℕ} {lamLo : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ}
    (hlam : SCCutsPre.LamOK d lamLo lam) (x : V) : 0 ≤ lam x := by
  rcases hlam x with h0 | ⟨h1, -⟩
  · rw [h0]
  · linarith

private lemma l3_lamOK_subcrit {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ}
    (hlam : SCCutsPre.LamOK d lamLo lam) : IsSubcrit d lam := by
  intro x
  rcases hlam x with h0 | ⟨h1, h2⟩
  · rw [h0]; exact ⟨le_rfl, (lamc_pos hd).le⟩
  · exact ⟨by linarith, h2⟩

end elem

/-! ## Sub-balls and forward-path concatenation on full tree balls -/

section ballsub

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

private def l3_bsRec (w : V) (p : List V) : List V :=
  if p.tail.head? = some w then p.tail else w :: p

private lemma l3_bs_shape {z w : V} {L : ℕ}
    (hU : ∀ γ ∈ pfrom G z, ∀ γ' ∈ pfrom G z, γ.length ≤ L + 1 → γ'.length ≤ L + 1 →
      γ.getLastD z = γ'.getLastD z → γ = γ')
    (hzw : G.Adj z w) {β : List V} (hβ : β ∈ pfrom G w) (hlen : β.length ≤ L) (hz : z ∈ β) :
    ∃ ρ, β = w :: z :: ρ := by
  obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
  obtain ⟨A, ρ, rfl⟩ := List.append_of_mem hz
  have hA := List.nodup_append.1 h2
  have hzA : z ∉ A := fun h => hA.2.2 z h z List.mem_cons_self rfl
  rcases A with _ | ⟨a, A'⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h1
    exact absurd h1 hzw.ne
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hpre : (a :: A' ++ [z]).IsChain G.Adj := h3.prefix ⟨ρ, by simp⟩
    have hrev : (a :: A' ++ [z]).reverse.IsChain G.Adj :=
      List.isChain_reverse.2 (hpre.imp fun _ _ h => h.symm)
    have e : (a :: A' ++ [z]).reverse = z :: (A'.reverse ++ [a]) := by simp
    rw [e] at hrev
    have hp : z :: (A'.reverse ++ [a]) ∈ pfrom G z := by
      refine mem_pfrom.2 ⟨rfl, ?_, hrev⟩
      refine List.nodup_cons.2 ⟨fun h => hzA (by simp at h ⊢; tauto), ?_⟩
      have : (a :: A').reverse.Nodup := List.nodup_reverse.2 hA.1
      simpa using this
    have hq : [z, a] ∈ pfrom G z :=
      mem_pfrom.2 ⟨rfl, by simp [hzw.ne], List.isChain_cons_cons.2 ⟨hzw, List.isChain_singleton _⟩⟩
    have hlen' : (a :: A' ++ z :: ρ).length = A'.length + ρ.length + 2 := by simp; omega
    have he : (z :: (A'.reverse ++ [a])).getLastD z = [z, a].getLastD z := by
      rw [List.getLastD_cons, List.getLastD_concat]; rfl
    have := congrArg List.length (hU _ hp _ hq (by simp; omega) (by simp; omega) he)
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil] at this
    have hA' : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA'
    exact ⟨ρ, rfl⟩

private lemma l3_bs_lift {z w : V} {L : ℕ}
    (hU : ∀ γ ∈ pfrom G z, ∀ γ' ∈ pfrom G z, γ.length ≤ L + 1 → γ'.length ≤ L + 1 →
      γ.getLastD z = γ'.getLastD z → γ = γ')
    (hzw : G.Adj z w) {β : List V} (hβ : β ∈ pfrom G w) (hlen : β.length ≤ L) :
    ∃ p ∈ pfrom G z, p.length ≤ β.length + 1 ∧ p.getLastD z = β.getLastD w ∧ l3_bsRec w p = β := by
  by_cases hz : z ∈ β
  · obtain ⟨ρ, rfl⟩ := l3_bs_shape hU hzw hβ hlen hz
    obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
    have hwρ : w ∉ ρ := fun h => (List.nodup_cons.1 h2).1 (List.mem_cons_of_mem _ h)
    refine ⟨z :: ρ, mem_pfrom.2 ⟨rfl, h2.of_cons, h3.tail⟩, by simp,
      by simp only [List.getLastD_cons], ?_⟩
    have hn : ¬ (z :: ρ).tail.head? = some w := fun h => hwρ (List.mem_of_mem_head? h)
    unfold l3_bsRec
    rw [if_neg hn]
  · obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
    rcases β with _ | ⟨b, β'⟩
    · simp at h1
    · simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      refine ⟨z :: b :: β', mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hz, h2⟩,
        List.isChain_cons_cons.2 ⟨hzw, h3⟩⟩, by simp, by simp only [List.getLastD_cons], ?_⟩
      unfold l3_bsRec
      simp

private lemma l3_fullBall_step {z w : V} {L : ℕ} (h : SCCutsPre.FullBall G d z L) (hzw : G.Adj z w)
    (hL : 1 ≤ L) : SCCutsPre.FullBall G d w (L - 1) := by
  refine ⟨fun β hβ hlen => ?_, fun β hβ β' hβ' h1 h2 he => ?_⟩
  · obtain ⟨p, hp, hpl, hpe, -⟩ := l3_bs_lift h.2 hzw hβ (by omega)
    rw [← hpe]
    exact h.1 p hp (by omega)
  · obtain ⟨p, hp, hpl, hpe, hpr⟩ := l3_bs_lift h.2 hzw hβ (by omega)
    obtain ⟨p', hp', hpl', hpe', hpr'⟩ := l3_bs_lift h.2 hzw hβ' (by omega)
    have : p = p' := h.2 p hp p' hp' (by omega) (by omega) (by rw [hpe, hpe', he])
    rw [← hpr, ← hpr', this]

private lemma l3_ball_sub_aux : ∀ (γ : List V) (z : V) (L : ℕ), SCCutsPre.FullBall G d z L →
    γ ∈ pfrom G z → γ.length ≤ L + 1 → SCCutsPre.FullBall G d (γ.getLastD z) (L + 1 - γ.length)
  | [], z, L, h, hγ, _ => by simp [mem_pfrom] at hγ
  | [x], z, L, h, hγ, _ => by
    have hx : x = z := by simpa [mem_pfrom] using hγ
    subst hx
    simpa using h
  | x :: w :: rest, z, L, h, hγ, hlen => by
    obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hγ
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hxw : G.Adj x w := (List.isChain_cons_cons.1 h3).1
    have hw : w :: rest ∈ pfrom G w := mem_pfrom.2 ⟨rfl, h2.of_cons, h3.tail⟩
    simp only [List.length_cons] at hlen
    have hstep := l3_fullBall_step h hxw (by omega)
    have ih := l3_ball_sub_aux (w :: rest) w (L - 1) hstep hw (by simp; omega)
    have e1 : (x :: w :: rest).getLastD x = (w :: rest).getLastD w := by
      simp only [List.getLastD_cons]
    have e2 : L + 1 - (x :: w :: rest).length = L - 1 + 1 - (w :: rest).length := by
      simp; omega
    rw [e1, e2]
    exact ih

private lemma l3_list_first_mem {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α), (∃ x ∈ l, P x) → ∃ A w B, l = A ++ w :: B ∧ P w ∧ ∀ x ∈ A, ¬ P x
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: l, h => by
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · have hl : ∃ x ∈ l, P x := by
        obtain ⟨x, hx, hPx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact absurd hPx ha
        · exact ⟨x, hx', hPx⟩
      obtain ⟨A, w, B, rfl, hPw, hA⟩ := l3_list_first_mem P l hl
      refine ⟨a :: A, w, B, rfl, hPw, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha
      · exact hA x hx'

private lemma l3_getLastD_eq_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) (a b : α) :
    l.getLastD a = l.getLastD b := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?]
  cases h : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) hl
  | some v => rfl

private lemma l3_getLastD_append_of_ne_nil {α : Type*} :
    ∀ (l₁ : List α) {l₂ : List α}, l₂ ≠ [] → ∀ (a : α), (l₁ ++ l₂).getLastD a = l₂.getLastD a
  | [], _, _, _ => rfl
  | x :: xs, l₂, hl₂, a => by
    show (x :: (xs ++ l₂)).getLastD a = l₂.getLastD a
    rw [List.getLastD_cons, l3_getLastD_append_of_ne_nil xs hl₂ x]
    exact l3_getLastD_eq_of_ne_nil hl₂ x a

private lemma l3_fwdPaths_decomp {a z : V} {j : ℕ} {γ : List V} (hγ : γ ∈ fwdPaths G a z j) :
    ∃ rest : List V, γ = a :: z :: rest ∧ rest.length = j ∧
      (z :: rest) ∈ pfrom G z ∧ (z :: rest).getLastD z = γ.getLastD a := by
  simp only [fwdPaths, mem_filter] at hγ
  obtain ⟨hp, hlen, h1⟩ := hγ
  obtain ⟨hhead, hnod, hch⟩ := mem_pfrom.1 hp
  rcases γ with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq, List.getElem?_cons_succ,
      List.getElem?_cons_zero] at hhead h1
    subst hhead; subst h1
    refine ⟨rest, rfl, by simp at hlen; omega, mem_pfrom.2 ⟨rfl, hnod.of_cons, hch.tail⟩, ?_⟩
    change (y :: rest).getLastD y = (y :: rest).getLastD x
    exact l3_getLastD_eq_of_ne_nil (List.cons_ne_nil y rest) y x

private lemma l3_getLastD_eq_getElem {α : Type*} (d0 : α) :
    ∀ (l : List α) (h : 0 < l.length), l.getLastD d0 = l[l.length - 1]'(by omega)
  | [], h => by simp at h
  | [x], _ => by simp
  | x :: y :: rest, _ => by
    have ih := l3_getLastD_eq_getElem d0 (y :: rest) (by simp)
    simpa [List.getLastD_cons] using ih

private lemma l3_fwdPaths_adj {a z : V} {j : ℕ} {γ : List V} (hγ : γ ∈ fwdPaths G a z j) :
    G.Adj (γ.getD j a) (γ.getLastD a) := by
  simp only [fwdPaths, mem_filter] at hγ
  obtain ⟨hp, hlen, -⟩ := hγ
  obtain ⟨-, -, hch⟩ := mem_pfrom.1 hp
  have h1 : γ.getD j a = γ[j]'(by omega) := List.getD_eq_getElem γ a (by omega)
  have h2 : γ.getLastD a = γ[j + 1]'(by omega) := by
    rw [l3_getLastD_eq_getElem a γ (by omega)]
    congr 1; omega
  rw [h1, h2]
  exact (List.isChain_iff_getElem.1 hch) j (by omega)

private lemma l3_fwdPaths_zero {a z : V} {γ : List V} (hγ : γ ∈ fwdPaths G a z 0) :
    γ = [a, z] ∧ γ.getD 0 a = a ∧ γ.getLastD a = z := by
  obtain ⟨rest, rfl, hlen, -, -⟩ := l3_fwdPaths_decomp hγ
  have hr : rest = [] := List.eq_nil_of_length_eq_zero hlen
  subst hr
  simp

private lemma l3_fwdPaths_append {a z : V} {s j k : ℕ} {γ δ : List V}
    (hadj : G.Adj a z) (hs : 1 ≤ s) (hball : SCCutsPre.FullBall G d z (2 * s))
    (hj : 4 * j ≤ s) (hγ : γ ∈ fwdPaths G a z j)
    (hk1 : 1 ≤ k) (hks : k < s - j)
    (hδ : δ ∈ fwdPaths G (γ.getD j a) (γ.getLastD a) k) :
    γ ++ δ.drop 2 ∈ fwdPaths G a z (j + k) ∧
      (γ ++ δ.drop 2).getLastD a = δ.getLastD (γ.getD j a) := by
  set u := γ.getD j a
  set v := γ.getLastD a
  have huv : G.Adj u v := l3_fwdPaths_adj hγ
  obtain ⟨γrest, hγeq, hγlen, -, -⟩ := l3_fwdPaths_decomp hγ
  obtain ⟨rest, hδeq, hrestlen, hvrest_pf, hδlast⟩ := l3_fwdPaths_decomp hδ
  have hdrop : δ.drop 2 = rest := by rw [hδeq]; rfl
  rw [hdrop]
  have hγpf : γ ∈ pfrom G a := (mem_filter.1 hγ).1
  obtain ⟨hγhead, hγnod, hγch⟩ := mem_pfrom.1 hγpf
  have hγL : γ.length = j + 2 := (mem_filter.1 hγ).2.1
  have hγ1 : γ[1]? = some z := (mem_filter.1 hγ).2.2
  have hδpf : δ ∈ pfrom G u := (mem_filter.1 hδ).1
  obtain ⟨-, hδnod, hδch⟩ := mem_pfrom.1 hδpf
  rw [hδeq] at hδnod hδch
  have hvrest_ch : (v :: rest).IsChain G.Adj := hδch.tail
  have hrest_nod : rest.Nodup := (hδnod.of_cons).of_cons
  have hrest_ne : rest ≠ [] := by intro h; rw [h] at hrestlen; simp at hrestlen; omega
  have hlast_eq : (γ ++ rest).getLastD a = δ.getLastD u := by
    rw [l3_getLastD_append_of_ne_nil _ hrest_ne, ← hδlast, List.getLastD_cons]
    exact l3_getLastD_eq_of_ne_nil hrest_ne a v
  refine ⟨?_, hlast_eq⟩
  simp only [fwdPaths, mem_filter]
  refine ⟨mem_pfrom.2 ⟨?_, ?_, ?_⟩, by simp [hγL, hrestlen]; omega, ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by rw [hγeq]; simp)]; exact hγhead
  · -- Nodup of γ ++ rest
    refine List.nodup_append.2 ⟨hγnod, hrest_nod, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hex : ∃ w ∈ rest, w ∈ γ := ⟨x, hy, hx⟩
    obtain ⟨R₁, w, R₂, hrest_eq, hwγ, hR₁⟩ := l3_list_first_mem (fun w => w ∈ γ) rest hex
    have hw_rest : w ∈ rest := by rw [hrest_eq]; simp
    have hw_ne_v : w ≠ v := by
      intro h; subst h
      exact (List.nodup_cons.1 hδnod.of_cons).1 hw_rest
    -- Split γ at w
    obtain ⟨P₁, P₂, hγ_split⟩ := List.append_of_mem hwγ
    have hP₂_ne : P₂ ≠ [] := by
      intro h; subst h
      have : γ.getLastD a = w := by rw [hγ_split, List.getLastD_concat]
      exact hw_ne_v this.symm
    have hP₁w_pf : P₁ ++ [w] ∈ pfrom G a := by
      have hpre : P₁ ++ [w] <+: γ := ⟨P₂, by rw [hγ_split]; simp⟩
      refine mem_pfrom.2 ⟨?_, hγnod.sublist hpre.sublist, hγch.prefix hpre⟩
      rw [← hγhead]
      rcases P₁ with _ | ⟨p0, P₁'⟩
      · rw [hγ_split]; simp
      · rw [hγ_split]; simp
    have hP₁w_len : (P₁ ++ [w]).length ≤ j + 1 := by
      have h1 : (P₁ ++ w :: P₂).length = j + 2 := by rw [← hγ_split, hγL]
      have h2 : 1 ≤ P₂.length := List.length_pos_of_ne_nil hP₂_ne
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
      omega
    have hball_a : SCCutsPre.FullBall G d a (2 * s - 1) :=
      l3_fullBall_step hball hadj.symm (by omega)
    have hball_w : SCCutsPre.FullBall G d w (2 * s - (P₁ ++ [w]).length) := by
      have h := l3_ball_sub_aux (P₁ ++ [w]) a (2 * s - 1) hball_a hP₁w_pf (by omega)
      have heq : (P₁ ++ [w]).getLastD a = w := List.getLastD_concat
      have heq2 : 2 * s - 1 + 1 - (P₁ ++ [w]).length = 2 * s - (P₁ ++ [w]).length := by omega
      rwa [heq, heq2] at h
    -- Path 1: w :: P₂ ∈ pfrom G w ending at v
    have hp1 : w :: P₂ ∈ pfrom G w := by
      have hsuf : w :: P₂ <:+ γ := ⟨P₁, hγ_split.symm⟩
      refine mem_pfrom.2 ⟨rfl, hγnod.sublist hsuf.sublist, hγch.suffix hsuf⟩
    have hp1_last : (w :: P₂).getLastD w = v := by
      change (w :: P₂).getLastD w = γ.getLastD a
      rw [hγ_split, l3_getLastD_append_of_ne_nil _ (List.cons_ne_nil w P₂)]
      exact l3_getLastD_eq_of_ne_nil (List.cons_ne_nil w P₂) w a
    have hp1_len : (w :: P₂).length ≤ 2 * s - (P₁ ++ [w]).length + 1 := by
      have h1 : P₁.length + (w :: P₂).length = j + 2 := by
        simpa [List.length_append] using (congrArg List.length hγ_split).symm.trans hγL
      simp only [List.length_append, List.length_singleton]
      omega
    -- Path 2: (v :: R₁ ++ [w]).reverse = w :: R₁.reverse ++ [v] ∈ pfrom G w ending at v
    have hvR₁w_pre : v :: R₁ ++ [w] <+: v :: rest := ⟨R₂, by rw [hrest_eq]; simp⟩
    have hvR₁w_nod : (v :: R₁ ++ [w]).Nodup := hδnod.of_cons.sublist hvR₁w_pre.sublist
    have hvR₁w_ch : (v :: R₁ ++ [w]).IsChain G.Adj := hvrest_ch.prefix hvR₁w_pre
    have hp2_rev : (v :: R₁ ++ [w]).reverse = w :: (R₁.reverse ++ [v]) := by simp
    have hp2 : w :: (R₁.reverse ++ [v]) ∈ pfrom G w := by
      refine mem_pfrom.2 ⟨rfl, ?_, ?_⟩
      · rw [← hp2_rev]; exact List.nodup_reverse.2 hvR₁w_nod
      · rw [← hp2_rev]; exact List.isChain_reverse.2 (hvR₁w_ch.imp fun _ _ h => h.symm)
    have hp2_last : (w :: (R₁.reverse ++ [v])).getLastD w = v := by
      rw [List.getLastD_cons, List.getLastD_concat]
    have hp2_len : (w :: (R₁.reverse ++ [v])).length ≤ 2 * s - (P₁ ++ [w]).length + 1 := by
      have hR₁_le : R₁.length + 1 ≤ k := by
        have := congrArg List.length hrest_eq
        simp only [List.length_append, List.length_cons] at this
        omega
      simp only [List.length_cons, List.length_append, List.length_reverse] at hP₁w_len ⊢
      omega
    have hpath_eq : w :: P₂ = w :: (R₁.reverse ++ [v]) :=
      hball_w.2 _ hp1 _ hp2 hp1_len hp2_len (hp1_last.trans hp2_last.symm)
    -- u = γ[j] lies in w :: P₂
    have hu_mem : u ∈ w :: P₂ := by
      have hlen_split : P₁.length + (w :: P₂).length = j + 2 := by
        simpa [List.length_append] using (congrArg List.length hγ_split).symm.trans hγL
      have hP₂_pos : 1 ≤ P₂.length := List.length_pos_of_ne_nil hP₂_ne
      have hj_ge : P₁.length ≤ j := by simp only [List.length_cons] at hlen_split; omega
      have hu_eq : u = γ[j]'(by omega) := List.getD_eq_getElem γ a (by omega)
      rw [hu_eq]
      have hget : γ[j]'(by omega) = (w :: P₂)[j - P₁.length]'(by omega) := by
        have h1 : (P₁ ++ w :: P₂)[j]'(by rw [← hγ_split]; omega) =
            (w :: P₂)[j - P₁.length]'(by omega) := List.getElem_append_right hj_ge
        simpa [hγ_split] using h1
      rw [hget]
      exact List.getElem_mem _
    rw [hpath_eq] at hu_mem
    have hu_in_rest : u ∈ rest := by
      rw [hrest_eq]
      simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hu_mem ⊢
      rcases hu_mem with rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h1
      · exact absurd h2 huv.ne
    exact (List.nodup_cons.1 hδnod).1 (List.mem_cons_of_mem _ hu_in_rest)
  · -- IsChain of γ ++ rest
    refine List.isChain_append.2 ⟨hγch, hvrest_ch.tail, fun x hx y hy => ?_⟩
    have hxv : x = v := by
      have h1 : γ.getLastD a = x := by
        rw [List.getLastD_eq_getLast?, Option.mem_def.1 hx]; rfl
      exact h1.symm
    subst hxv
    rcases rest with _ | ⟨r, rs⟩
    · simp at hy
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact (List.isChain_cons_cons.1 hvrest_ch).1
  · rw [List.getElem?_append_left (by omega)]; exact hγ1

end ballsub

/-! ## Forward tree bridge to `SCHeat.PinTree` and `[FWD-FLIP]` via `SCHeat.heat_H13_eps` -/

section fwdflip

variable {V : Type} [Fintype V] [DecidableEq V]

private def l3_wordsLen (d k : ℕ) : Finset (List (Fin d)) :=
  (univ : Finset (Fin k → Fin d)).image List.ofFn

private lemma l3_mem_wordsLen {d k : ℕ} {γ : List (Fin d)} :
    γ ∈ l3_wordsLen d k ↔ γ.length = k := by
  unfold l3_wordsLen
  rw [mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩; simp
  · intro h
    refine ⟨fun i => γ[i.1]'(by omega), mem_univ _, ?_⟩
    apply List.ext_get (by simp [h])
    intro n h1 h2; simp

private lemma l3_card_wordsLen_le (d k : ℕ) : (l3_wordsLen d k).card ≤ d ^ k := by
  calc (l3_wordsLen d k).card ≤ (univ : Finset (Fin k → Fin d)).card := card_image_le
    _ = d ^ k := by simp

private def l3_treeS (d h : ℕ) : Finset (List (Fin d)) :=
  (Finset.range h).biUnion (l3_wordsLen d)

private def l3_treeP (d h : ℕ) : Finset (List (Fin d)) := l3_wordsLen d h

private lemma l3_mem_treeS {d h : ℕ} {γ : List (Fin d)} :
    γ ∈ l3_treeS d h ↔ γ.length < h := by
  unfold l3_treeS
  simp [l3_mem_wordsLen]

private lemma l3_mem_treeP {d h : ℕ} {γ : List (Fin d)} :
    γ ∈ l3_treeP d h ↔ γ.length = h := l3_mem_wordsLen

private lemma l3_pinTree {d h : ℕ} (hh : 1 ≤ h) :
    SCHeat.PinTree d (lamc d) (l3_treeS d h) (l3_treeP d h) (fun _ => lamc d) where
  root_mem := l3_mem_treeS.2 (by simp; omega)
  card_le := by simp
  disj := Finset.disjoint_left.2 fun γ hS hP => by
    have h1 := l3_mem_treeS.1 hS
    have h2 := l3_mem_treeP.1 hP
    omega
  pin_par γ hγ := by
    have hlen := l3_mem_treeP.1 hγ
    refine ⟨by intro h; simp [h] at hlen; omega, l3_mem_treeS.2 ?_⟩
    simp [hlen]; omega
  branch v _ := (card_filter_le _ _).trans (by simp)
  lam_lo _ _ := le_rfl
  lam_hi _ _ := le_rfl

private lemma l3_isBalanced (d h : ℕ) :
    SCHeat.IsBalanced 1 (l3_treeS d h) (l3_treeP d h) := by
  intro v _ γ hγ γ' hγ' _ _
  have h1 := l3_mem_treeP.1 hγ
  have h2 := l3_mem_treeP.1 hγ'
  rw [h1, h2, one_mul]

private lemma l3_isCritReg (d h : ℕ) :
    SCHeat.IsCritReg d (l3_treeS d h) (l3_treeP d h) (fun _ => lamc d) := by
  refine ⟨fun _ _ _ => rfl, fun v hv => ?_⟩
  have hvL : v.length < h := l3_mem_treeS.1 hv
  have hfilt : univ.filter (fun i : Fin d => v ++ [i] ∈ l3_treeS d h ∪ l3_treeP d h) = univ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, iff_true, mem_union, l3_mem_treeS, l3_mem_treeP,
      List.length_append, List.length_singleton]
    omega
  rw [hfilt]; simp

private def l3_fwdChild (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (p x : V) (i : Fin d) : V :=
  if hc : ((G.neighborFinset x).erase p).card = d then
    (((G.neighborFinset x).erase p).equivFinOfCardEq hc).symm i
  else x

private lemma l3_card_erase_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {p x : V} (hpx : G.Adj p x) (hdeg : G.degree x = d + 1) :
    ((G.neighborFinset x).erase p).card = d := by
  have hp : p ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x p).2 hpx.symm
  rw [Finset.card_erase_of_mem hp, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

private lemma l3_fwdChild_mem {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {p x : V} (hc : ((G.neighborFinset x).erase p).card = d) (i : Fin d) :
    l3_fwdChild G d p x i ∈ (G.neighborFinset x).erase p := by
  unfold l3_fwdChild
  rw [dif_pos hc]
  exact (((G.neighborFinset x).erase p).equivFinOfCardEq hc).symm i |>.2

private lemma l3_fwdChild_inj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {p x : V} (hc : ((G.neighborFinset x).erase p).card = d) :
    Function.Injective (l3_fwdChild G d p x) := by
  intro i j hij
  unfold l3_fwdChild at hij
  rw [dif_pos hc, dif_pos hc] at hij
  have : (((G.neighborFinset x).erase p).equivFinOfCardEq hc).symm i =
      (((G.neighborFinset x).erase p).equivFinOfCardEq hc).symm j := Subtype.ext hij
  exact (((G.neighborFinset x).erase p).equivFinOfCardEq hc).symm.injective this

private lemma l3_prod_fwdChild {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {p x : V} (hc : ((G.neighborFinset x).erase p).card = d) (f : V → ℝ) :
    ∏ i : Fin d, f (l3_fwdChild G d p x i) = ∏ w ∈ (G.neighborFinset x).erase p, f w := by
  rw [← Finset.prod_image (f := f) (g := l3_fwdChild G d p x)
    (fun i _ j _ h => l3_fwdChild_inj hc h)]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    exact l3_fwdChild_mem hc i
  · rw [Finset.card_image_of_injective _ (l3_fwdChild_inj hc), card_univ, Fintype.card_fin, hc]

private def l3_fwdDart (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    V → V → List (Fin d) → V × V
  | p, x, [] => (p, x)
  | p, x, i :: rest => l3_fwdDart G d x (l3_fwdChild G d p x i) rest

private lemma l3_fwdDart_append (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∀ (γ δ : List (Fin d)) (p x : V),
      l3_fwdDart G d p x (γ ++ δ) =
        l3_fwdDart G d (l3_fwdDart G d p x γ).1 (l3_fwdDart G d p x γ).2 δ
  | [], _, _, _ => rfl
  | i :: γ, δ, p, x => l3_fwdDart_append G d γ δ x (l3_fwdChild G d p x i)

private def l3_fwdPath (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    V → V → List (Fin d) → List V
  | p, x, [] => [p, x]
  | p, x, i :: rest => p :: l3_fwdPath G d x (l3_fwdChild G d p x i) rest

private lemma l3_fwdPath_length (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∀ (γ : List (Fin d)) (p x : V), (l3_fwdPath G d p x γ).length = γ.length + 2
  | [], _, _ => rfl
  | i :: rest, p, x => by simp [l3_fwdPath, l3_fwdPath_length G d rest]

private lemma l3_fwdPath_ne_nil (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (p x : V) (γ : List (Fin d)) : l3_fwdPath G d p x γ ≠ [] := by
  cases γ <;> simp [l3_fwdPath]

private lemma l3_fwdPath_getElem?_zero (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (p x : V) (γ : List (Fin d)) : (l3_fwdPath G d p x γ)[0]? = some p := by
  cases γ <;> rfl

private lemma l3_fwdPath_prop {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    ∀ (γ : List (Fin d)) (p x : V) (L : ℕ), G.Adj p x → SCCutsPre.FullBall G d x L →
      γ.length ≤ L →
      l3_fwdPath G d p x γ ∈ pfrom G p ∧
        (l3_fwdPath G d p x γ).tail ∈ pfrom G x ∧
        (l3_fwdPath G d p x γ).tail.length = γ.length + 1 ∧
        (l3_fwdPath G d p x γ).tail.getLastD x = (l3_fwdDart G d p x γ).2 ∧
        G.Adj (l3_fwdDart G d p x γ).1 (l3_fwdDart G d p x γ).2
  | [], p, x, _, hpx, _, _ => by
    dsimp only [l3_fwdPath, l3_fwdDart]
    refine ⟨mem_pfrom.2 ⟨rfl, by simp [hpx.ne],
        List.isChain_cons_cons.2 ⟨hpx, List.isChain_singleton _⟩⟩,
      mem_pfrom.2 ⟨rfl, by simp, List.isChain_singleton _⟩, rfl, rfl, hpx⟩
  | i :: rest, p, x, L, hpx, hball, hlen => by
    simp only [List.length_cons] at hlen
    have hdegx : G.degree x = d + 1 :=
      hball.1 [x] (mem_pfrom.2 ⟨rfl, by simp, List.isChain_singleton _⟩) (by simp; omega)
    have hc : ((G.neighborFinset x).erase p).card = d := l3_card_erase_eq hpx hdegx
    set w := l3_fwdChild G d p x i
    have hw_mem : w ∈ (G.neighborFinset x).erase p := l3_fwdChild_mem hc i
    have hwp : w ≠ p := (mem_erase.1 hw_mem).1
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).1 (mem_erase.1 hw_mem).2
    have hball_w : SCCutsPre.FullBall G d w (L - 1) := l3_fullBall_step hball hxw (by omega)
    obtain ⟨hpf, htail_pf, htail_len, htail_last, hadj_end⟩ :=
      l3_fwdPath_prop rest x w (L - 1) hxw hball_w (by omega)
    have htail_eq : (l3_fwdPath G d p x (i :: rest)).tail = l3_fwdPath G d x w rest := rfl
    have hpf_len : (l3_fwdPath G d x w rest).length = rest.length + 2 :=
      l3_fwdPath_length G d rest x w
    have hpf_head2 : (l3_fwdPath G d x w rest).head? = some x ∧
        (l3_fwdPath G d x w rest)[1]? = some w := by
      cases rest with
      | nil => simp [l3_fwdPath]
      | cons j r => simp [l3_fwdPath, l3_fwdPath_getElem?_zero]
    -- Show p ∉ l3_fwdPath G d x w rest
    have hp_not_mem : p ∉ l3_fwdPath G d x w rest := by
      intro hmem
      obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hpf
      obtain ⟨A, B, hsp⟩ := List.append_of_mem hmem
      have hAp_pre : A ++ [p] <+: l3_fwdPath G d x w rest := ⟨B, by rw [hsp]; simp⟩
      have hAp_pf : A ++ [p] ∈ pfrom G x := by
        refine mem_pfrom.2 ⟨?_, h2.sublist hAp_pre.sublist, h3.prefix hAp_pre⟩
        rw [← h1]
        rcases A with _ | ⟨a0, A'⟩
        · rw [hsp]; simp
        · rw [hsp]; simp
      have hAp_len : (A ++ [p]).length ≤ L + 1 := by
        have := hAp_pre.length_le; omega
      have hxp_pf : [x, p] ∈ pfrom G x :=
        mem_pfrom.2 ⟨rfl, by simp [hpx.symm.ne],
          List.isChain_cons_cons.2 ⟨hpx.symm, List.isChain_singleton _⟩⟩
      have heq : A ++ [p] = [x, p] :=
        hball.2 _ hAp_pf _ hxp_pf hAp_len (by simp; omega)
          (by rw [List.getLastD_concat]; rfl)
      have hA_eq : A = [x] := by
        have := congrArg List.dropLast heq
        simpa using this
      rw [hA_eq] at hsp
      have h2' : (l3_fwdPath G d x w rest)[1]? = some p := by rw [hsp]; simp
      rw [hpf_head2.2] at h2'
      exact hwp (Option.some.inj h2')
    have hfull_pf : p :: l3_fwdPath G d x w rest ∈ pfrom G p := by
      obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hpf
      refine mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hp_not_mem, h2⟩, ?_⟩
      cases hr : l3_fwdPath G d x w rest with
      | nil => simp [hr] at h1
      | cons a l =>
        rw [hr] at h1 h3
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        exact List.isChain_cons_cons.2 ⟨hpx, h3⟩
    have hlast_eq : (l3_fwdPath G d x w rest).getLastD x = (l3_fwdDart G d x w rest).2 := by
      cases rest with
      | nil => rfl
      | cons j rest' =>
        change (x :: l3_fwdPath G d w (l3_fwdChild G d x w j) rest').getLastD x = _
        rw [List.getLastD_cons, l3_getLastD_eq_of_ne_nil (l3_fwdPath_ne_nil G d _ _ _) x w]
        exact htail_last
    exact ⟨hfull_pf, hpf, by rw [htail_eq, hpf_len]; simp, hlast_eq, hadj_end⟩

private lemma l3_fwdPath_inj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    ∀ (γ₁ γ₂ : List (Fin d)) (p x : V) (L : ℕ), G.Adj p x → SCCutsPre.FullBall G d x L →
      γ₁.length ≤ L → γ₂.length ≤ L →
      l3_fwdPath G d p x γ₁ = l3_fwdPath G d p x γ₂ → γ₁ = γ₂
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, _, _, heq => by
    have := congrArg List.length heq
    rw [l3_fwdPath_length, l3_fwdPath_length] at this
    simp at this
  | _ :: _, [], _, _, _, _, _, _, _, heq => by
    have := congrArg List.length heq
    rw [l3_fwdPath_length, l3_fwdPath_length] at this
    simp at this
  | i₁ :: r₁, i₂ :: r₂, p, x, L, hpx, hball, h1, h2, heq => by
    simp only [List.length_cons] at h1 h2
    have hdegx : G.degree x = d + 1 :=
      hball.1 [x] (mem_pfrom.2 ⟨rfl, by simp, List.isChain_singleton _⟩) (by simp; omega)
    have hc : ((G.neighborFinset x).erase p).card = d := l3_card_erase_eq hpx hdegx
    have htail : l3_fwdPath G d x (l3_fwdChild G d p x i₁) r₁ =
        l3_fwdPath G d x (l3_fwdChild G d p x i₂) r₂ := by
      simpa [l3_fwdPath] using heq
    have h2nd : (l3_fwdPath G d x (l3_fwdChild G d p x i₁) r₁)[1]? =
        (l3_fwdPath G d x (l3_fwdChild G d p x i₂) r₂)[1]? := congrArg (·[1]?) htail
    have hget1 : ∀ (r : List (Fin d)) (w : V), (l3_fwdPath G d x w r)[1]? = some w := by
      intro r w; cases r <;> simp [l3_fwdPath, l3_fwdPath_getElem?_zero]
    rw [hget1, hget1, Option.some.injEq] at h2nd
    have hi : i₁ = i₂ := l3_fwdChild_inj hc h2nd
    subst hi
    set w := l3_fwdChild G d p x i₁
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).1 (mem_erase.1 (l3_fwdChild_mem hc i₁)).2
    have hball_w := l3_fullBall_step hball hxw (by omega)
    have hr := l3_fwdPath_inj r₁ r₂ x w (L - 1) hxw hball_w (by omega) (by omega) htail
    rw [hr]

private lemma l3_multBound {G : SimpleGraph V} [DecidableRel G.Adj] {d h : ℕ}
    {u v : V} (huv : G.Adj u v) (hball : SCCutsPre.FullBall G d v h) :
    SCHeat.MultBound 1 (l3_treeP d h) (fun γ => (l3_fwdDart G d u v γ).2) := by
  intro y
  refine card_le_one.2 fun γ₁ h₁ γ₂ h₂ => ?_
  have hγ₁P : γ₁ ∈ l3_treeP d h := (mem_filter.1 h₁).1
  have hγ₂P : γ₂ ∈ l3_treeP d h := (mem_filter.1 h₂).1
  have hl₁ : γ₁.length = h := l3_mem_treeP.1 hγ₁P
  have hl₂ : γ₂.length = h := l3_mem_treeP.1 hγ₂P
  have hy₁ : (l3_fwdDart G d u v γ₁).2 = y := (mem_filter.1 h₁).2
  have hy₂ : (l3_fwdDart G d u v γ₂).2 = y := (mem_filter.1 h₂).2
  obtain ⟨-, ht₁, htl₁, hte₁, -⟩ := l3_fwdPath_prop γ₁ u v h huv hball (by omega)
  obtain ⟨-, ht₂, htl₂, hte₂, -⟩ := l3_fwdPath_prop γ₂ u v h huv hball (by omega)
  have hteq : (l3_fwdPath G d u v γ₁).tail = (l3_fwdPath G d u v γ₂).tail :=
    hball.2 _ ht₁ _ ht₂ (by omega) (by omega) (by rw [hte₁, hte₂, hy₁, hy₂])
  have hpeq : l3_fwdPath G d u v γ₁ = l3_fwdPath G d u v γ₂ := by
    have hcons : ∀ γ : List (Fin d), l3_fwdPath G d u v γ = u :: (l3_fwdPath G d u v γ).tail := by
      intro γ; cases γ <;> rfl
    rw [hcons γ₁, hcons γ₂, hteq]
  exact l3_fwdPath_inj γ₁ γ₂ u v h huv hball (by omega) (by omega) hpeq

private lemma l3_occMsg_eq_fwdOcc {G : SimpleGraph V} [DecidableRel G.Adj] {d h : ℕ}
    (hd : 2 ≤ d) {u v : V} (huv : G.Adj u v) (hball : SCCutsPre.FullBall G d v h)
    (hh : 1 ≤ h) (σ : V → Bool) :
    ∀ k : ℕ, 1 ≤ k → k ≤ h → ∀ w : List (Fin d), w.length + k = h →
      SCHeat.occMsg (SCHeat.pinS (l3_treeS d h) (l3_treeP d h)
          (fun γ => (l3_fwdDart G d u v γ).2) σ) (fun _ => lamc d) w =
        fwdOcc G d σ k (l3_fwdDart G d u v w).1 (l3_fwdDart G d u v w).2 := by
  set S := l3_treeS d h
  set P := l3_treeP d h
  set lab : List (Fin d) → V := fun γ => (l3_fwdDart G d u v γ).2
  set Sσ := SCHeat.pinS S P lab σ
  have hlam0 : ∀ w ∈ Sσ, 0 ≤ lamc d := fun _ _ => (lamc_pos hd).le
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkh w hwk
    obtain ⟨-, ht, htl, hte, hadj_w⟩ := l3_fwdPath_prop w u v h huv hball (by omega)
    set p' := (l3_fwdDart G d u v w).1
    set x' := (l3_fwdDart G d u v w).2
    have hdegx' : G.degree x' = d + 1 := by
      rw [← hte]
      exact hball.1 _ ht (by omega)
    have hcard : ((G.neighborFinset x').erase p').card = d := l3_card_erase_eq hadj_w hdegx'
    have hchild_dart : ∀ i : Fin d, l3_fwdDart G d u v (w ++ [i]) = (x', l3_fwdChild G d p' x' i) := by
      intro i
      rw [l3_fwdDart_append]
      rfl
    have hrec := SCHeat.tree_rec Sσ (fun _ => lamc d) hlam0 w
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · -- Base case: k + 1 = 1, so w.length = h - 1
      have hwS : w ∈ S := l3_mem_treeS.2 (by omega)
      have hchild_notS : ∀ i : Fin d, w ++ [i] ∉ Sσ := fun i hmem => by
        have := l3_mem_treeS.1 (mem_filter.1 hmem).1
        simp at this; omega
      have hchild_zero : ∀ i : Fin d, SCHeat.occMsg Sσ (fun _ => lamc d) (w ++ [i]) = 0 := fun i => by
        rw [SCHeat.tree_rec Sσ (fun _ => lamc d) hlam0 (w ++ [i]), if_neg (hchild_notS i)]
      have hmem_iff : w ∈ Sσ ↔ ∀ i : Fin d, σ (l3_fwdChild G d p' x' i) = false := by
        simp only [Sσ, SCHeat.pinS, mem_filter, hwS, true_and]
        constructor
        · intro hall_f i
          have hwiP : w ++ [i] ∈ P := l3_mem_treeP.2 (by simp; omega)
          have hdl : (w ++ [i]).dropLast = w := List.dropLast_concat
          have := hall_f (w ++ [i]) hwiP hdl
          simpa [lab, hchild_dart i] using this
        · intro hall_f γ hγP hdl
          have hγL : γ.length = h := l3_mem_treeP.1 hγP
          have hγne : γ ≠ [] := by intro he; subst he; simp at hγL; omega
          have hγeq : γ = w ++ [γ.getLast hγne] := by
            rw [← hdl]; exact (List.dropLast_append_getLast hγne).symm
          rw [hγeq]
          simpa [lab, hchild_dart (γ.getLast hγne)] using hall_f (γ.getLast hγne)
      have hprod_eq : ∏ y ∈ (G.neighborFinset x').erase p', (1 - fwdOcc G d σ 0 x' y) =
          ∏ i : Fin d, (1 - spinR σ (l3_fwdChild G d p' x' i)) := by
        change ∏ y ∈ (G.neighborFinset x').erase p', (1 - spinR σ y) = _
        exact (l3_prod_fwdChild hcard (fun y => 1 - spinR σ y)).symm
      rw [hrec]
      show (if w ∈ Sσ then SCRP.parOcc (lamc d) (fun i => SCHeat.occMsg Sσ (fun _ => lamc d) (w ++ [i])) else 0) =
        (lamc d * ∏ y ∈ (G.neighborFinset x').erase p', (1 - fwdOcc G d σ 0 x' y)) /
          (1 + lamc d * ∏ y ∈ (G.neighborFinset x').erase p', (1 - fwdOcc G d σ 0 x' y))
      rw [hprod_eq]
      by_cases hall : ∀ i : Fin d, σ (l3_fwdChild G d p' x' i) = false
      · rw [if_pos (hmem_iff.2 hall)]
        simp only [SCRP.parOcc, hchild_zero, sub_zero, Finset.prod_const_one, mul_one]
        have hp1 : ∏ i : Fin d, (1 - spinR σ (l3_fwdChild G d p' x' i)) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [spinR, hall i]
        rw [hp1, mul_one]
      · rw [if_neg (fun h => hall (hmem_iff.1 h))]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hi₀t : σ (l3_fwdChild G d p' x' i₀) = true := Bool.eq_true_of_not_eq_false hi₀
        have hp0 : ∏ i : Fin d, (1 - spinR σ (l3_fwdChild G d p' x' i)) = 0 :=
          Finset.prod_eq_zero (mem_univ i₀) (by simp [spinR, hi₀t])
        rw [hp0, mul_zero, zero_div]
    · -- Inductive step: k ≥ 1, so w.length < h - 1
      have hwSσ : w ∈ Sσ := by
        simp only [Sσ, SCHeat.pinS, mem_filter]
        refine ⟨l3_mem_treeS.2 (by omega), fun γ hγP hdl => ?_⟩
        have hγL : γ.length = h := l3_mem_treeP.1 hγP
        have := congrArg List.length hdl
        simp [hγL] at this
        omega
      rw [hrec, if_pos hwSσ]
      unfold SCRP.parOcc
      have hih : ∀ i : Fin d, SCHeat.occMsg Sσ (fun _ => lamc d) (w ++ [i]) =
          fwdOcc G d σ k x' (l3_fwdChild G d p' x' i) := fun i => by
        have := ih hkpos (by omega) (w ++ [i]) (by simp; omega)
        simpa [hchild_dart i] using this
      simp_rw [hih]
      rw [l3_prod_fwdChild hcard (fun y => 1 - fwdOcc G d σ k x' y)]
      rfl

private lemma l3_predObs_eq_fwdOcc {G : SimpleGraph V} [DecidableRel G.Adj] {d h : ℕ}
    (hd : 2 ≤ d) {u v : V} (huv : G.Adj u v) (hball : SCCutsPre.FullBall G d v h)
    (hh : 1 ≤ h) (σ : V → Bool) :
    SCHeat.predObs (l3_treeS d h) (l3_treeP d h) (fun γ => (l3_fwdDart G d u v γ).2)
        (fun _ => lamc d) σ 1 (fun _ => 0) =
      fwdOcc G d σ h u v := by
  unfold SCHeat.predObs
  rw [SCHeat.hcE_linObs]
  simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero, ← SCHeat.occMsg_nil]
  simpa [l3_fwdDart] using l3_occMsg_eq_fwdOcc hd huv hball hh σ h hh le_rfl [] (by simp)

private lemma l3_fwd_flip {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (u v : V) (h : ℕ), G.Adj u v → 1 ≤ h →
          SCCutsPre.FullBall G d v h →
          ∃ L : Finset V, L.card ≤ d ^ h ∧ ∀ (σ : V → Bool) (y : V),
            |fwdOcc G d (Function.update σ y true) h u v -
                fwdOcc G d (Function.update σ y false) h u v| ≤
              if y ∈ L then C * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)) else 0 := by
  obtain ⟨C, hC, H13⟩ :=
    SCHeat.heat_H13_eps hd (lamc_pos hd) 1 le_rfl 1 (1 / 8 : ℝ) (by norm_num)
  refine ⟨C, hC, fun V _ _ G _ _ u v h huv hh hball => ?_⟩
  set lab : List (Fin d) → V := fun γ => (l3_fwdDart G d u v γ).2
  set L : Finset V := (l3_treeP d h).image lab
  refine ⟨L, card_image_le.trans (l3_card_wordsLen_le d h), fun σ y => ?_⟩
  have h1 := H13 (Fin d) V (l3_treeS d h) (l3_treeP d h) lab (fun _ => lamc d)
    (l3_pinTree hh) (l3_isBalanced d h) (l3_multBound huv hball) (l3_isCritReg d h)
    1 (fun _ => 0) (by simp) σ y
  rw [l3_predObs_eq_fwdOcc hd huv hball hh, l3_predObs_eq_fwdOcc hd huv hball hh] at h1
  refine h1.trans ?_
  have hterm : ∀ γ ∈ (l3_treeP d h).filter (fun γ => lab γ = y),
      C * (d : ℝ) ^ (-(1 - (1 / 8 : ℝ)) * (γ.length : ℝ)) =
        C * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)) := fun γ hγ => by
    have hl : γ.length = h := l3_mem_treeP.1 (mem_filter.1 hγ).1
    rw [hl]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  by_cases hy : y ∈ L
  · rw [if_pos hy]
    have hcm : (((l3_treeP d h).filter (fun γ => lab γ = y)).card : ℝ) ≤ 1 := by
      exact_mod_cast l3_multBound huv hball y
    have hnn : 0 ≤ C * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)) :=
      mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    nlinarith
  · rw [if_neg hy]
    have hemp : (l3_treeP d h).filter (fun γ => lab γ = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro γ hγ hlab
      exact hy (mem_image.2 ⟨γ, hγ, hlab⟩)
    rw [hemp]; simp

end fwdflip

/-! ## Concentration from (F10)(II) and main proof of (L3) -/

section main

private lemma l3_flipBound_scaled {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d h : ℕ} (lam : V → ℝ) (u v : V)
    {fl : V → ℝ} (hfl : ∀ y, 0 ≤ fl y)
    (hflip : ∀ (σ : V → Bool) (y : V),
      |fwdOcc G d (Function.update σ y true) h u v -
          fwdOcc G d (Function.update σ y false) h u v| ≤ fl y)
    {c t : ℝ} (hct : |c| ≤ t) :
    IsFlipBound G lam (fun σ => c * fwdF G d σ h u v) (fun y => t * fl y) := by
  intro σ y _ _
  have hd_eq : c * fwdF G d σ h u v - c * fwdF G d (SCProb.flipAt σ y) h u v =
      c * (fwdOcc G d (SCProb.flipAt σ y) h u v - fwdOcc G d σ h u v) := by
    unfold fwdF; ring
  rw [hd_eq, abs_mul]
  have hobs : |fwdOcc G d (SCProb.flipAt σ y) h u v - fwdOcc G d σ h u v| ≤ fl y := by
    unfold SCProb.flipAt
    cases hy : σ y
    · have h1 : Function.update σ y false = σ := by
        funext z; by_cases hz : z = y <;> simp [Function.update, hz, hy]
      simpa [h1] using hflip σ y
    · have h1 : Function.update σ y true = σ := by
        funext z; by_cases hz : z = y <;> simp [Function.update, hz, hy]
      rw [abs_sub_comm]
      simpa [h1] using hflip σ y
  exact mul_le_mul hct hobs (abs_nonneg _) ((abs_nonneg c).trans hct)

private lemma l3_sum_mu_exp_pos {V : Type*} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (F : (V → Bool) → ℝ) :
    0 < ∑ σ, μ σ * Real.exp (F σ) := by
  have h0 : ∀ σ ∈ (univ : Finset (V → Bool)), 0 ≤ μ σ * Real.exp (F σ) :=
    fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ hσ => by
      rcases mul_eq_zero.1 (hz σ hσ) with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    linarith

private lemma l3_abs_expect_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (F : (V → Bool) → ℝ) {t A : ℝ} (ht : 0 < t)
    (hpos : centLogMGF μ (fun σ => t * F σ) ≤ A)
    (hneg : centLogMGF μ (fun σ => -(t * F σ)) ≤ A) :
    SCPositive.expect μ (fun σ => |F σ - SCPositive.expect μ F|) ≤ 2 * Real.exp A / t := by
  set mF := SCPositive.expect μ F
  have hEp : SCPositive.expect μ (fun σ => t * F σ) = t * mF := by
    unfold mF SCPositive.expect
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hEn : SCPositive.expect μ (fun σ => -(t * F σ)) = -(t * mF) := by
    unfold mF SCPositive.expect
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hS1 : ∑ σ, μ σ * Real.exp (t * (F σ - mF)) ≤ Real.exp A := by
    unfold centLogMGF at hpos
    have heq : (∑ σ, μ σ * Real.exp (t * F σ - SCPositive.expect μ (fun σ => t * F σ))) =
        ∑ σ, μ σ * Real.exp (t * (F σ - mF)) :=
      Finset.sum_congr rfl fun σ _ => by rw [hEp]; ring_nf
    rw [heq] at hpos
    have hgt := l3_sum_mu_exp_pos hμ hμ1 (fun σ => t * (F σ - mF))
    exact (Real.log_le_iff_le_exp hgt).1 hpos
  have hS2 : ∑ σ, μ σ * Real.exp (-(t * (F σ - mF))) ≤ Real.exp A := by
    unfold centLogMGF at hneg
    have heq : (∑ σ, μ σ * Real.exp (-(t * F σ) - SCPositive.expect μ (fun σ => -(t * F σ)))) =
        ∑ σ, μ σ * Real.exp (-(t * (F σ - mF))) :=
      Finset.sum_congr rfl fun σ _ => by rw [hEn]; ring_nf
    rw [heq] at hneg
    have hgt := l3_sum_mu_exp_pos hμ hμ1 (fun σ => -(t * (F σ - mF)))
    exact (Real.log_le_iff_le_exp hgt).1 hneg
  have hpt : ∀ σ, t * |F σ - mF| ≤
      Real.exp (t * (F σ - mF)) + Real.exp (-(t * (F σ - mF))) := fun σ => by
    have h1 : ∀ x : ℝ, |x| ≤ Real.exp x + Real.exp (-x) := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
      · rw [abs_of_nonpos hx]; linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
    have := h1 (t * (F σ - mF))
    rwa [abs_mul, abs_of_pos ht] at this
  have hmul : t * SCPositive.expect μ (fun σ => |F σ - mF|) ≤ 2 * Real.exp A := by
    calc t * SCPositive.expect μ (fun σ => |F σ - mF|)
        = ∑ σ, μ σ * (t * |F σ - mF|) := by
            unfold SCPositive.expect; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ ∑ σ, μ σ * (Real.exp (t * (F σ - mF)) + Real.exp (-(t * (F σ - mF)))) :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ σ)
      _ = (∑ σ, μ σ * Real.exp (t * (F σ - mF))) +
            (∑ σ, μ σ * Real.exp (-(t * (F σ - mF)))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun σ _ => mul_add _ _ _
      _ ≤ Real.exp A + Real.exp A := add_le_add hS1 hS2
      _ = 2 * Real.exp A := by ring
  exact (le_div_iff₀' ht).2 hmul

private lemma l3_rpow_sum_le {V : Type} [Fintype V] [DecidableEq V] {d s h : ℕ}
    (hd : 2 ≤ d) (h34 : 3 * s ≤ 4 * h) {Cfl : ℝ} (hCfl : 0 ≤ Cfl)
    {L : Finset V} (hL : L.card ≤ d ^ h) :
    ∑ y : V,
        (Real.exp ((Real.log (d : ℝ) / 16) * (s : ℝ)) *
          (if y ∈ L then Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)) else 0)) ^ ((4 : ℝ) / 3) ≤
      Cfl ^ ((4 : ℝ) / 3) := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set t := Real.exp ((Real.log (d : ℝ) / 16) * (s : ℝ))
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have hterm : ∀ y : V,
      (t * (if y ∈ L then Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)) else 0)) ^ ((4 : ℝ) / 3) =
        if y ∈ L then (t * (Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)))) ^ ((4 : ℝ) / 3) else 0 := by
    intro y
    by_cases hy : y ∈ L
    · simp [hy]
    · simp [hy, Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (L.card : ℝ) ≤ (d : ℝ) ^ h := by exact_mod_cast hL
  have hfac_nn : 0 ≤ (t * (Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)))) ^ ((4 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg ht0 (mul_nonneg hCfl (Real.rpow_nonneg hd0.le _))) _
  calc (L.card : ℝ) * (t * (Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)))) ^ ((4 : ℝ) / 3)
      ≤ (d : ℝ) ^ h * (t * (Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)))) ^ ((4 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hcard hfac_nn
    _ = Cfl ^ ((4 : ℝ) / 3) *
          (Real.exp (Real.log (d : ℝ) * ((1 / 12 : ℝ) * (s : ℝ) - (1 / 6 : ℝ) * (h : ℝ)))) := by
        rw [Real.mul_rpow ht0 (mul_nonneg hCfl (Real.rpow_nonneg hd0.le _)),
          Real.mul_rpow hCfl (Real.rpow_nonneg hd0.le _),
          ← Real.rpow_mul hd0.le, ← Real.rpow_natCast (d : ℝ) h]
        have ht_pow : t ^ ((4 : ℝ) / 3) =
            Real.exp ((Real.log (d : ℝ) / 12) * (s : ℝ)) := by
          rw [show t = Real.exp ((Real.log (d : ℝ) / 16) * (s : ℝ)) from rfl, ← Real.exp_mul]
          congr 1; ring
        have hd_comb : (d : ℝ) ^ (h : ℝ) * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ) * ((4 : ℝ) / 3)) =
            Real.exp (-(1 / 6 : ℝ) * (h : ℝ) * Real.log (d : ℝ)) := by
          rw [← Real.rpow_add hd0, Real.rpow_def_of_pos hd0]
          congr 1; ring
        rw [ht_pow]
        calc (d : ℝ) ^ (h : ℝ) *
              (Real.exp (Real.log (d : ℝ) / 12 * (s : ℝ)) *
                (Cfl ^ ((4 : ℝ) / 3) * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ) * ((4 : ℝ) / 3))))
            = Cfl ^ ((4 : ℝ) / 3) *
                (Real.exp (Real.log (d : ℝ) / 12 * (s : ℝ)) *
                  ((d : ℝ) ^ (h : ℝ) * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ) * ((4 : ℝ) / 3)))) := by
                ring
          _ = Cfl ^ ((4 : ℝ) / 3) *
                (Real.exp (Real.log (d : ℝ) / 12 * (s : ℝ)) *
                  Real.exp (-(1 / 6 : ℝ) * (h : ℝ) * Real.log (d : ℝ))) := by rw [hd_comb]
          _ = Cfl ^ ((4 : ℝ) / 3) *
                Real.exp (Real.log (d : ℝ) * ((1 / 12 : ℝ) * (s : ℝ) - (1 / 6 : ℝ) * (h : ℝ))) := by
                rw [← Real.exp_add]; congr 2; ring
    _ ≤ Cfl ^ ((4 : ℝ) / 3) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hCfl _)
        rw [Real.exp_le_one_iff]
        have h34r : (3 : ℝ) * (s : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast h34
        have hdiff : (1 / 12 : ℝ) * (s : ℝ) - (1 / 6 : ℝ) * (h : ℝ) ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hlogd.le hdiff
    _ = Cfl ^ ((4 : ℝ) / 3) := mul_one _

end main

/-- **[L3] PROVED.** `proof/large.md` §1 (L3): verbatim statement of `SCLargeNodes.large_L3`. -/
theorem large_L3_proof {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) (hL2 : LgL2Stmt d) :
    LgL3Stmt d := by
  intro lamLo κ cb hlo hκ hcb hcb4
  obtain ⟨CNL, hCNL, HNL⟩ := hNL
  obtain ⟨Cfl, hCfl, Hfl⟩ := l3_fwd_flip hd
  obtain ⟨c₁, C₁, hc₁, hC₁, HL2⟩ := hL2 lamLo hlo
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  set α : ℝ := Real.log (d : ℝ) / 16
  have hα : 0 < α := div_pos (Real.log_pos hd1) (by norm_num)
  set c₂ : ℝ := min α κ
  have hc₂ : 0 < c₂ := lt_min hα hκ
  set A : ℝ := CNL * Cfl ^ ((4 : ℝ) / 3)
  refine ⟨c₂, hc₂, fun Cbias hCbias => ?_⟩
  set C : ℝ := max (Real.exp c₂)
    ((1 + C₁ / c₁) * (2 * Real.exp A) + C₁ * Cbias / c₁)
  have hC : 0 ≤ C := le_max_of_le_left (Real.exp_pos _).le
  refine ⟨C, hC, fun V _ _ G _ hdeg lam hlam a z s hadj hs hball hcrit hbias j hj γ hγ => ?_⟩
  set μ := SCProb.hcMu G lam
  have hlam0 : ∀ x, 0 ≤ lam x := l3_lamOK_nonneg hlo hlam
  have hsub : IsSubcrit d lam := l3_lamOK_subcrit hd hlo hlam
  have hμ0 : ∀ σ, 0 ≤ μ σ := hcMu_nonneg G hlam0
  have hμ1 : ∑ σ, μ σ = 1 := hcMu_sum_one G hlam0
  set u := γ.getD j a
  set v := γ.getLastD a
  set h := s - j
  set F : (V → Bool) → ℝ := fun σ => fwdF G d σ h u v
  -- Case s = 1: trivial from |F| ≤ 1
  by_cases hs1 : s = 1
  · subst hs1
    have hE1 : SCPositive.expect μ (fun σ => |F σ|) ≤ 1 := by
      unfold SCPositive.expect
      calc ∑ σ, μ σ * |F σ| ≤ ∑ σ, μ σ * 1 :=
            Finset.sum_le_sum fun σ _ =>
              mul_le_mul_of_nonneg_left (l3_abs_fwdF_le_one G hd σ h u v) (hμ0 σ)
        _ = 1 := by simp [hμ1]
    have h1le : (1 : ℝ) ≤ C * Real.exp (-(c₂ * (1 : ℕ))) := by
      have hce : Real.exp c₂ ≤ C := le_max_left _ _
      have he : Real.exp c₂ * Real.exp (-(c₂ * (1 : ℕ))) = 1 := by
        rw [Nat.cast_one, mul_one, ← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp c₂ * Real.exp (-(c₂ * (1 : ℕ))) := he.symm
        _ ≤ C * Real.exp (-(c₂ * (1 : ℕ))) :=
            mul_le_mul_of_nonneg_right hce (Real.exp_pos _).le
    exact hE1.trans h1le
  -- Case 2 ≤ s
  have hs2 : 2 ≤ s := by omega
  have hjr : (j : ℝ) ≤ cb * (s : ℝ) :=
    (Nat.cast_le.2 hj).trans (Nat.floor_le (by positivity))
  have h4jr : (4 : ℝ) * (j : ℝ) ≤ (s : ℝ) := by nlinarith
  have h4j : 4 * j ≤ s := by exact_mod_cast h4jr
  have h34 : 3 * s ≤ 4 * h := by omega
  have hh2 : 2 ≤ h := by omega
  have huv : G.Adj u v := l3_fwdPaths_adj hγ
  -- Full tree ball at v of radius 2*s - j ≥ h
  obtain ⟨γrest, hγeq, hγlen, hγtail_pf, hγtail_last⟩ := l3_fwdPaths_decomp hγ
  have hball_v_full : SCCutsPre.FullBall G d v (2 * s - j) := by
    have hsub_ball := l3_ball_sub_aux (z :: γrest) z (2 * s) hball hγtail_pf
      (by simp [hγlen]; omega)
    have hl : (z :: γrest).length = j + 1 := by simp [hγlen]
    have hlast : (z :: γrest).getLastD z = v := hγtail_last
    have hrad : 2 * s + 1 - (z :: γrest).length = 2 * s - j := by omega
    rwa [hlast, hrad] at hsub_ball
  have hball_vh : SCCutsPre.FullBall G d v h := l3_fullBall_mono G hball_v_full (by omega)
  -- Concentration via [FWD-FLIP] and (F10)(II)
  obtain ⟨L, hLcard, hLflip⟩ := Hfl V G hdeg u v h huv (by omega) hball_vh
  set fl : V → ℝ := fun y => if y ∈ L then Cfl * (d : ℝ) ^ (-(7 / 8 : ℝ) * (h : ℝ)) else 0
  have hfl0 : ∀ y, 0 ≤ fl y := fun y => by
    unfold fl; split_ifs
    · exact mul_nonneg hCfl (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    · exact le_rfl
  set t : ℝ := Real.exp (α * (s : ℝ))
  have ht_pos : 0 < t := Real.exp_pos _
  have hfb_pos : IsFlipBound G lam (fun σ => t * F σ) (fun y => t * fl y) :=
    l3_flipBound_scaled G lam u v hfl0 hLflip (by rw [abs_of_pos ht_pos])
  have hfb_neg : IsFlipBound G lam (fun σ => -(t * F σ)) (fun y => t * fl y) := by
    have h := l3_flipBound_scaled G lam u v hfl0 hLflip (c := -t) (t := t)
      (by rw [abs_neg, abs_of_pos ht_pos])
    simpa [neg_mul] using h
  have hsum_fl : ∑ y : V, (t * fl y) ^ ((4 : ℝ) / 3) ≤ Cfl ^ ((4 : ℝ) / 3) :=
    l3_rpow_sum_le hd h34 hCfl hLcard
  have hnl_pos : centLogMGF μ (fun σ => t * F σ) ≤ A :=
    (HNL V G hdeg lam hsub (fun σ => t * F σ) (fun y => t * fl y)
      (fun y => mul_nonneg ht_pos.le (hfl0 y)) hfb_pos).trans
      (mul_le_mul_of_nonneg_left hsum_fl hCNL)
  have hnl_neg : centLogMGF μ (fun σ => -(t * F σ)) ≤ A :=
    (HNL V G hdeg lam hsub (fun σ => -(t * F σ)) (fun y => t * fl y)
      (fun y => mul_nonneg ht_pos.le (hfl0 y)) hfb_neg).trans
      (mul_le_mul_of_nonneg_left hsum_fl hCNL)
  have hconc : SCPositive.expect μ (fun σ => |F σ - SCPositive.expect μ F|) ≤
      (2 * Real.exp A) * Real.exp (-(α * (s : ℝ))) := by
    have h1 := l3_abs_expect_sub_le hμ0 hμ1 F ht_pos hnl_pos hnl_neg
    rwa [div_eq_mul_inv, show t⁻¹ = Real.exp (-(α * (s : ℝ))) from (Real.exp_neg _).symm] at h1
  -- Descendant CritBranch and application of (L2)
  have hhead_uv : lam v = lamc d ∨ (lam u = 0 ∧ lamLo ≤ lam v ∧ lam v ≤ lamc d) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · obtain ⟨-, hu0, hv0⟩ := l3_fwdPaths_zero hγ
      have hu' : u = a := hu0
      have hv' : v = z := hv0
      rw [hu', hv']
      exact hcrit.1
    · exact Or.inl (hcrit.2 j hjpos (by omega) γ hγ)
  have hcrit_uv : CritBranch G d lamLo lam u v h := by
    refine ⟨hhead_uv, fun k hk1 hkh δ hδ => ?_⟩
    obtain ⟨hcat, hcat_last⟩ := l3_fwdPaths_append hadj hs hball h4j hγ hk1 hkh hδ
    rw [← hcat_last]
    exact hcrit.2 (j + k) (by omega) (by omega) _ hcat
  obtain ⟨hL2_mean, hL2_fac⟩ := HL2 V G hdeg lam hlam u v h huv hh2 hhead_uv
  have hfac_all := hL2_fac hball_vh hcrit_uv
  -- Bias bound on |E[Y]|
  have hbias_uv : |dartOcc G d lam u v - (d : ℝ)⁻¹| ≤ Cbias * Real.exp (-(κ * (s : ℝ))) :=
    hbias j hj γ hγ
  have hEY : |SCPositive.expect μ (Yobs d lam u v)| ≤ C₁ * Cbias * Real.exp (-(κ * (s : ℝ))) :=
    hL2_mean.trans (by
      calc C₁ * |dartOcc G d lam u v - (d : ℝ)⁻¹|
          ≤ C₁ * (Cbias * Real.exp (-(κ * (s : ℝ)))) := mul_le_mul_of_nonneg_left hbias_uv hC₁
        _ = C₁ * Cbias * Real.exp (-(κ * (s : ℝ))) := by ring)
  -- Multiplier field mm from (L2)
  let mm : (V → Bool) → ℝ := fun σ =>
    if hσ : 0 < μ σ then Classical.choose (hfac_all σ hσ) else c₁
  have hmm_lo : ∀ σ, c₁ ≤ mm σ := fun σ => by
    unfold mm; split_ifs with hσ
    · exact (Classical.choose_spec (hfac_all σ hσ)).1
    · exact le_rfl
  have hmm_hi : ∀ σ, 0 < μ σ → mm σ ≤ C₁ := fun σ hσ => by
    unfold mm; rw [dif_pos hσ]
    exact (Classical.choose_spec (hfac_all σ hσ)).2.1
  have hmm_eq : ∀ σ, 0 < μ σ → Mproj G d lam u v h σ = mm σ * F σ := fun σ hσ => by
    unfold mm; rw [dif_pos hσ]
    exact (Classical.choose_spec (hfac_all σ hσ)).2.2
  -- Tower identity: E[mm * F] = E[M] = E[Y]
  have hEmF : SCPositive.expect μ (fun σ => mm σ * F σ) = SCPositive.expect μ (Yobs d lam u v) := by
    have h1 : SCPositive.expect μ (fun σ => mm σ * F σ) =
        SCPositive.expect μ (Mproj G d lam u v h) := by
      unfold SCPositive.expect
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases (hμ0 σ).lt_or_eq with hpos | hzero
      · rw [hmm_eq σ hpos]
      · rw [← hzero]; simp
    rw [h1]
    exact l3_expect_condE hμ0 (sphere G v h) (Yobs d lam u v)
  -- W-E correction: c₁ * |E[F]| ≤ E[mm] * |E[F]| ≤ |E[Y]| + C₁ * E|F - E[F]|
  set mF := SCPositive.expect μ F
  have hEm_ge : c₁ ≤ SCPositive.expect μ mm := by
    unfold SCPositive.expect
    calc c₁ = ∑ σ, μ σ * c₁ := by rw [← Finset.sum_mul, hμ1, one_mul]
      _ ≤ ∑ σ, μ σ * mm σ := Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hmm_lo σ) (hμ0 σ)
  have hEm_id : SCPositive.expect μ mm * mF =
      SCPositive.expect μ (Yobs d lam u v) -
        SCPositive.expect μ (fun σ => mm σ * (F σ - mF)) := by
    rw [← hEmF]
    unfold SCPositive.expect
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hEm_err : |SCPositive.expect μ (fun σ => mm σ * (F σ - mF))| ≤
      C₁ * SCPositive.expect μ (fun σ => |F σ - mF|) := by
    unfold SCPositive.expect
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rcases (hμ0 σ).lt_or_eq with hpos | hzero
    · have hm0 : 0 ≤ mm σ := hc₁.le.trans (hmm_lo σ)
      rw [abs_mul, abs_mul, abs_of_nonneg hpos.le, abs_of_nonneg hm0]
      calc μ σ * (mm σ * |F σ - mF|)
          ≤ μ σ * (C₁ * |F σ - mF|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hmm_hi σ hpos) (abs_nonneg _)) hpos.le
        _ = C₁ * (μ σ * |F σ - mF|) := by ring
    · rw [← hzero]; simp
  have hmF_bd : |mF| ≤ (C₁ * Cbias / c₁) * Real.exp (-(κ * (s : ℝ))) +
      (C₁ / c₁) * SCPositive.expect μ (fun σ => |F σ - mF|) := by
    have h1 : c₁ * |mF| ≤ C₁ * Cbias * Real.exp (-(κ * (s : ℝ))) +
        C₁ * SCPositive.expect μ (fun σ => |F σ - mF|) := by
      calc c₁ * |mF| ≤ SCPositive.expect μ mm * |mF| :=
            mul_le_mul_of_nonneg_right hEm_ge (abs_nonneg _)
        _ = |SCPositive.expect μ mm * mF| := by
            rw [abs_mul, abs_of_pos (hc₁.trans_le hEm_ge)]
        _ = |SCPositive.expect μ (Yobs d lam u v) -
              SCPositive.expect μ (fun σ => mm σ * (F σ - mF))| := by
            rw [hEm_id]
        _ ≤ |SCPositive.expect μ (Yobs d lam u v)| +
              |SCPositive.expect μ (fun σ => mm σ * (F σ - mF))| :=
            abs_sub _ _
        _ ≤ C₁ * Cbias * Real.exp (-(κ * (s : ℝ))) +
              C₁ * SCPositive.expect μ (fun σ => |F σ - mF|) := add_le_add hEY hEm_err
    have h2 : |mF| ≤ (C₁ * Cbias * Real.exp (-(κ * (s : ℝ))) +
        C₁ * SCPositive.expect μ (fun σ => |F σ - mF|)) / c₁ := (le_div_iff₀' hc₁).2 h1
    linarith [show (C₁ * Cbias * Real.exp (-(κ * (s : ℝ))) +
        C₁ * SCPositive.expect μ (fun σ => |F σ - mF|)) / c₁ =
      (C₁ * Cbias / c₁) * Real.exp (-(κ * (s : ℝ))) +
        (C₁ / c₁) * SCPositive.expect μ (fun σ => |F σ - mF|) by ring]
  -- Combine E|F| ≤ E|F - mF| + |mF|
  have hEF_tri : SCPositive.expect μ (fun σ => |F σ|) ≤
      SCPositive.expect μ (fun σ => |F σ - mF|) + |mF| := by
    unfold SCPositive.expect
    calc ∑ σ, μ σ * |F σ|
        ≤ ∑ σ, μ σ * (|F σ - mF| + |mF|) := Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (by simpa [sub_add_cancel] using abs_add_le (F σ - mF) mF)
            (hμ0 σ)
      _ = (∑ σ, μ σ * |F σ - mF|) + (∑ σ, μ σ) * |mF| := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ σ, μ σ * |F σ - mF|) + |mF| := by rw [hμ1, one_mul]
  have hexp_α : Real.exp (-(α * (s : ℝ))) ≤ Real.exp (-(c₂ * (s : ℝ))) :=
    Real.exp_le_exp.2 (by
      have : c₂ ≤ α := min_le_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) s])
  have hexp_κ : Real.exp (-(κ * (s : ℝ))) ≤ Real.exp (-(c₂ * (s : ℝ))) :=
    Real.exp_le_exp.2 (by
      have : c₂ ≤ κ := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) s])
  have h1c : 0 ≤ 1 + C₁ / c₁ := by positivity
  have hCc : 0 ≤ C₁ * Cbias / c₁ := by positivity
  calc SCPositive.expect μ (fun σ => |F σ|)
      ≤ (1 + C₁ / c₁) * SCPositive.expect μ (fun σ => |F σ - mF|) +
          (C₁ * Cbias / c₁) * Real.exp (-(κ * (s : ℝ))) := by linarith [hEF_tri, hmF_bd]
    _ ≤ (1 + C₁ / c₁) * ((2 * Real.exp A) * Real.exp (-(α * (s : ℝ)))) +
          (C₁ * Cbias / c₁) * Real.exp (-(κ * (s : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hconc h1c) le_rfl
    _ ≤ (1 + C₁ / c₁) * ((2 * Real.exp A) * Real.exp (-(c₂ * (s : ℝ)))) +
          (C₁ * Cbias / c₁) * Real.exp (-(c₂ * (s : ℝ))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_α (by positivity)) h1c)
          (mul_le_mul_of_nonneg_left hexp_κ hCc)
    _ = ((1 + C₁ / c₁) * (2 * Real.exp A) + C₁ * Cbias / c₁) * Real.exp (-(c₂ * (s : ℝ))) := by
        ring
    _ ≤ C * Real.exp (-(c₂ * (s : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end CritFPTAS.SCLarge
