import CriticalCounting.Walks.Prop31.Scale.Restore
import CriticalCounting.Walks.Prop31.Scale.Arith

/-!
# Walks/Prop31/Scale/MainCase: the kept boundaries (B1 S14(b) + S15 with I-41)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "Replacing
intervals" and "Restoring legality" (`paper/critical-counting-walks.tex`).

Blueprint `B1-sec4.md` S14 (hypothesis check for I-41, items 1–10) and S15.

## Result

`main_case`: for a boundary tuple `b` with `π(b) > 0`, all interval transitions `≥ e^{-L²}`, all
pass probabilities `≥ e^{-L²}` and a good legal witness of unnormalized mass `≥ e^{-L²}`, and
for `k ≥ max(L, 2e^{11} L C₄ L^{K₄})`, `r = 16(10L + 2k(L+1) + 2)`:
`τ^{ν_b}_{>k+r}(g₁) ≤ 2 e^{-10L}`, given Lemma 4.1 in the form `I41At d U (20 C₀) (K₀+4) C₄ K₄`
(`P₀ = C₀ L^{K₀}`) and `L ≥ C₄ + log(n+2)`, `n + 2 ≤ e^L`, `L ≥ 4`.

The hypotheses of I-41 are checked as in B1 S14: (1) `m ≤ t < |S₀| ≤ n` (a legal witness exists);
(2) independence (the passing law is a product); (3) internal liveness from `⟨S_* \ {q_a}, b_a⟩`
(S2 from `S₀ \ {q_a}`), start `≠ q_a` (looplessness); (4) density `≤ d^{-ℓ}/(Q π_a) ≤ e^{2L²} d^{-ℓ}`;
(5) `b(A_a) ≤ P₀` on the support; (6) `b(Σ E A_a) ≤ 2(L²+3)P₀` (S12(b)); (7) `q_a ∈ D_fix ⊆ 𝔇` and
`b(𝔇) ≤ (1+λ_L)P₀` off `e^{-L⁴}` (S12(c)); (8) the sites of the terminal dart; all three
polynomials are `≤ 20 C₀ L^{K₀+4}`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.Walks.Prop31.Anova

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {t : ℕ} {q : Part t} {hd : 0 < d} {st : HState V d} {u₀ : V}
  {f : (Fin d → ℂ) → ℂ} {P₀ : ℝ} {b : Fin (q.m + 1) → Option (Dart V d)}

lemma brW_le {a : Fin q.m} (hT : 0 < Part.trans P (q.len a) (b a.castSucc) (b a.succ))
    (v : Word d (q.len a)) :
    (q.bridge P hd b).p a v ≤ ((d : ℝ)⁻¹) ^ q.len a / Part.trans P (q.len a) (b a.castSucc) (b a.succ) := by
  simp only [Part.bridge, Part.brW, if_pos hT]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (by positivity) hT.le

lemma passPW_p_le (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a) {a : Fin q.m}
    (hT : 0 < Part.trans P (q.len a) (b a.castSucc) (b a.succ)) (v : Word d (q.len a)) :
    (passPW P q hd st u₀ P₀ b hπ).p a v ≤ ((d : ℝ)⁻¹) ^ q.len a /
      (Part.trans P (q.len a) (b a.castSucc) (b a.succ) * massA P q hd st u₀ P₀ b a) := by
  simp only [passPW, PW.cond]
  split_ifs
  · rw [← div_div]
    exact div_le_div_of_nonneg_right (brW_le hT v) (hπ a).le
  · exact div_nonneg (by positivity) (mul_pos hT (hπ a)).le

lemma exists_pass {a : Fin q.m} (h : 0 < massA P q hd st u₀ P₀ b a) :
    ∃ v : Word d (q.len a), passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) v := by
  classical
  by_contra hc
  push Not at hc
  apply h.ne'
  unfold massA PW.mass passEv
  exact sum_eq_zero fun v _ => by simp [hc v]

/-- **The kept boundaries.** -/
theorem main_case (hd2 : 2 ≤ d) (hP : PortInj P) (hs : P.Good st)
    (hu : P.nbr st.x st.inc = some u₀) {U : Set (Fin d → ℂ)} (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U)
    (hfd : DifferentiableOn ℂ f U) (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    {C0 : ℝ} (hC0 : 0 < C0) {K₀ : ℕ} {C₄ : ℝ} (hC₄ : 0 < C₄) {K₄ : ℕ}
    (h41 : I41At d U (20 * C0) (K₀ + 4) C₄ K₄)
    {L : ℕ} (hL4 : 4 ≤ L) (hLC : C₄ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hn : (Fintype.card V : ℝ) + 2 ≤ Real.exp L)
    {k : ℕ} (hkL : L ≤ k) (hk : 2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄) ≤ k)
    (hP₀ : P₀ = C0 * (L : ℝ) ^ K₀)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b)
    (htr : ∀ a : Fin q.m, Real.exp (-(L : ℝ) ^ 2) ≤ Part.trans P (q.len a) (b a.castSucc) (b a.succ))
    (hpa : ∀ a, Real.exp (-(L : ℝ) ^ 2) ≤ massA P q hd st u₀ P₀ b a)
    (hwit : Real.exp (-(L : ℝ) ^ 2) ≤
      (q.bridge P hd b).E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u)) :
    (q.bridge P hd b).tail (k + 16 * (10 * L + 2 * k * (L + 1) + 2)) (Fq P q st u₀ f P₀ b) ≤
      2 * Real.exp (-(10 * (L : ℝ))) := by
  classical
  have hL4r : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
  set ε := Real.exp (-(L : ℝ) ^ 2) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a := fun a => lt_of_lt_of_le hε0 (hpa a)
  set ρ := passPW P q hd st u₀ P₀ b hπ with hρ
  set Sst := insert u₀ st.S with hSst
  have hP₀pos : 0 < P₀ := by rw [hP₀]; positivity
  -- the witness under the passing law
  have hprod1 : ∏ a, massA P q hd st u₀ P₀ b a ≤ 1 :=
    prod_le_one (fun a _ => massA_nonneg P q hd st u₀ P₀ b a) fun a _ => massA_le_one P q hd st u₀ P₀ b a
  have hWρ : ε ≤ ρ.E (Wind P q st u₀ P₀) := by
    have h := E_bridge_passInd hπ (Wind P q st u₀ P₀)
    have h0 : 0 ≤ ρ.E (Wind P q st u₀ P₀) := ρ.E_nonneg fun u => Wind_nonneg P q st u₀ P₀ u
    have : (∏ a, massA P q hd st u₀ P₀ b a) * ρ.E (Wind P q st u₀ P₀) ≤ ρ.E (Wind P q st u₀ P₀) := by
      nlinarith
    linarith
  -- a legal word exists, so `m ≤ t < n`
  have htn : t < Fintype.card V := by
    have hpos : 0 < (q.bridge P hd b).E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) :=
      lt_of_lt_of_le hε0 hwit
    obtain ⟨u, -, hu'⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hW : Wind P q st u₀ P₀ u ≠ 0 := fun h => hu' (by simp [h])
    unfold Wind at hW
    have hg : (P.runF st t (q.concat u)).isSome := by
      by_contra h; exact hW (if_neg fun h' => h h'.1)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hg
    exact lt_of_lt_of_le (P.runF_lt_card hs hs') (card_le_univ _)
  have hmn : q.m ≤ Fintype.card V := (q.m_le).trans htn.le
  have hmr : (q.m : ℝ) ≤ Real.exp (L : ℝ) := by
    have : (q.m : ℝ) ≤ Fintype.card V := by exact_mod_cast hmn
    linarith
  have hcard : (Sst.card : ℝ) ≤ Real.exp (L : ℝ) := by
    have : (Sst.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    linarith
  -- the hypothesis polynomial dominates the three bounds
  have hpoly : ∀ c : ℝ, c ≤ 20 * (L : ℝ) ^ 4 → c * P₀ ≤ 20 * C0 * (L : ℝ) ^ (K₀ + 4) := by
    intro c hc
    calc c * P₀ ≤ 20 * (L : ℝ) ^ 4 * P₀ := mul_le_mul_of_nonneg_right hc hP₀pos.le
      _ = 20 * C0 * (L : ℝ) ^ (K₀ + 4) := by rw [hP₀, pow_add]; ring
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by nlinarith [pow_le_pow_right₀ hL1 (show 1 ≤ 4 by norm_num)]
  have hLsq : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL14 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hP0le : P₀ ≤ 20 * C0 * (L : ℝ) ^ (K₀ + 4) := by
    have := hpoly 1 (by linarith); linarith
  have hPchi : 2 * ((L : ℝ) ^ 2 + 3) * P₀ ≤ 20 * C0 * (L : ℝ) ^ (K₀ + 4) := hpoly _ (by nlinarith)
  have hPD : (1 + lamL (L : ℝ)) * P₀ ≤ 20 * C0 * (L : ℝ) ^ (K₀ + 4) := hpoly _ (by unfold lamL; nlinarith)
  -- start darts and predecessors of the words
  have hsome : ∀ a : Fin q.m, ∃ y : Dart V d, ∃ q' : V, b a.castSucc = some y ∧ y.1 ∈ st.S ∧
      P.nbr y.1 y.2 = some q' := by
    intro a
    obtain ⟨v, hv⟩ := exists_pass (hπ a)
    obtain ⟨y, q', hy, hyS, hq', -⟩ := hv.1
    exact ⟨y, q', hy, hyS, hq'⟩
  let σ : Fin q.m → Dart V d := fun a => (b a.castSucc).getD (st.x, st.inc)
  let qq : Fin q.m → V := fun a => (P.nbr (σ a).1 (σ a).2).getD u₀
  have hσ : ∀ a, b a.castSucc = some (σ a) := by
    intro a
    obtain ⟨y, q', hy, -, -⟩ := hsome a
    simp [σ, hy]
  have hqq : ∀ a, P.nbr (σ a).1 (σ a).2 = some (qq a) := by
    intro a
    obtain ⟨y, q', hy, -, hq'⟩ := hsome a
    have : σ a = y := by simp [σ, hy]
    simp [qq, this, hq']
  -- the hypotheses of Lemma 4.1
  have h_i : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ qq j ∧
      (P.runF ⟨Sst.erase (qq j), (σ j).1, (σ j).2⟩ (q.len j) v).isSome := by
    intro j v hv
    obtain ⟨⟨y, q', hy, hyS, hq', hlive⟩, -⟩ := (passPW_p_ne hπ hv).1
    have hy' : σ j = y := by rw [hσ j] at hy; exact Option.some.inj hy
    have hq'' : qq j = q' := by
      have := hqq j
      rw [hy', hq'] at this
      exact (Option.some.inj this).symm
    rw [hy', hq'']
    refine ⟨mem_insert_of_mem hyS, ((P.adj_iff _ _).2 ⟨_, hq'⟩ : G.Adj y.1 q').ne, ?_⟩
    rw [hσ j] at hlive
    rw [hy'] at hlive
    exact (runF_isSome_iff P _ y.1 y.2 v).2
      (Live.mono P (erase_subset_erase q' (subset_insert u₀ st.S)) hlive)
  have h_ii : ∀ j v, ρ.p j v ≤ Real.exp (2 * (L : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (q.len j) := by
    intro j v
    have hT := lt_of_lt_of_le hε0 (htr j)
    refine (passPW_p_le hπ hT v).trans ?_
    rw [div_le_iff₀ (mul_pos hT (hπ j))]
    have hεε : ε * ε = Real.exp (-(2 * (L : ℝ) ^ 2)) := by rw [hε, ← Real.exp_add]; ring_nf
    have hmono : ε * ε ≤ Part.trans P (q.len j) (b j.castSucc) (b j.succ) * massA P q hd st u₀ P₀ b j :=
      mul_le_mul (htr j) (hpa j) hε0.le (Part.trans_nonneg P _ _ _)
    have hpos : 0 ≤ ((d : ℝ)⁻¹) ^ q.len j := by positivity
    calc ((d : ℝ)⁻¹) ^ q.len j = Real.exp (2 * (L : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ q.len j * (ε * ε) := by
          rw [hεε, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  have hnbW : ∀ j v, ρ.p j v ≠ 0 →
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (qq j) (q.len j) v) =
        nbhdListO P (b j.castSucc) v := by
    intro j v hv
    obtain ⟨⟨y, q', hy, -, -, hlive⟩, -⟩ := (passPW_p_ne hπ hv).1
    funext z
    rw [hσ j] at hlive ⊢
    rw [nbW_nomPath_eq P (hqq j) (Live.drt_isSome P hlive _) z]
    rfl
  have h_iii : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (qq j) (q.len j) v)) (20 * C0 * (L : ℝ) ^ (K₀ + 4)) := by
    intro j v hv
    rw [hnbW j v hv]
    exact (passPW_p_ne hπ hv).1.2.mono (fun _ => le_rfl) hP0le
  have h_iv : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (qq j) (q.len j) v) z) (20 * C0 * (L : ℝ) ^ (K₀ + 4)) := by
    refine (chord_mean hs hu hb hπ hP₀pos hWρ).mono (fun z => le_of_eq ?_) hPchi
    refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
    by_cases hv : ρ.p j v = 0
    · have hv' : (passPW P q hd st u₀ P₀ b hπ).p j v = 0 := hv
      rw [hv']; simp only [zero_mul]
    · rw [hnbW j v hv]
  -- the swap estimate
  have hgv : gvirt P q Sst f u₀ b = unionFun (fun a v => wErase P (b a.castSucc) v)
      (Dfix P q u₀ b) (readSet P Sst f (b (Fin.last q.m))) := rfl
  have hF : ∀ X, ‖readSet P Sst f (b (Fin.last q.m)) X‖ ≤ 1 :=
    fun X => norm_readSet_le P hd2 hU hf1 _ _ X
  have hswap := swap_tail ρ (fun a v => wErase P (b a.castSucc) v) (Dfix P q u₀ b) hF
    (R := L) (k := k) (by omega) hkL
    (fun ω => AccLe G d Sst (indS (DD P q u₀ b ω)) ((1 + lamL (L : ℝ)) * P₀))
    (B := (C₄ * (L : ℝ) ^ K₄) ^ L) (δ := Real.exp (-((L : ℝ) ^ 4))) (by positivity)
    (fun ω hgood => by
      rcases hbm : b (Fin.last q.m) with _ | βm
      · simp [readSet, Complex.normSq_zero, PW.E]
        positivity
      · have hm2 : q.m ≤ 2 * (Fintype.card V + 2) := by omega
        have h := h41 V G P hP Sst L hLC q.m hm2 q.len σ qq ρ hqq q.one_le_len h_i h_ii h_iii h_iv
          (DD P q u₀ b ω) (fun j => by
            refine mem_union_left _ (mem_insert_of_mem (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩))
            simp [predO, hσ j, hqq j])
          (hgood.mono (fun _ => le_rfl) hPD) (sitesOf P βm) (sitesOf_spec P βm) f hfd hf1
        refine le_of_eq_of_le ?_ h
        refine sum_congr rfl fun Q _ => ?_
        congr 1; funext ω'; congr 1
        refine sum_congr rfl fun I _ => ?_
        congr 1
        simp only [readSet]
        rw [angTuple_eq_siteAng]
        congr 3
        rw [show (I.biUnion fun j => wErase P (b j.castSucc) (ω' j)) =
          I.biUnion fun j => wErase P (some (σ j)) (ω' j) from
          biUnion_congr rfl fun j _ => by rw [hσ j]]
        rfl)
    (chord_draw hs hu hb hπ hP₀pos hWρ hcard)
  rw [← hgv, Fintype.card_fin] at hswap
  have hswap2 := hswap.trans (swap_arith hL4 hkL (P4 := C₄ * (L : ℝ) ^ K₄) (by positivity) hk hmr)
  -- restoring legality and the arithmetic
  have hres := restore hd2 hs hu hU hf1 hb hπ (f := f) k (16 * (10 * L + 2 * k * (L + 1) + 2))
  have hM0 : 0 ≤ blkSum q.m k := sum_nonneg fun _ _ => by positivity
  have hrA := restore_arith (m := q.m) (k := k) (L := L) hM0 (blkSum_le q.m k)
    (two_m_le hn hmn)
  have hfin := main_arith (L := (L : ℝ)) (by linarith)
  calc _ ≤ 2 * (blkSum q.m k ^ 2 * (2 * (3 / 4 : ℝ) ^ (16 * (10 * L + 2 * k * (L + 1) + 2) / 4))) +
        2 * ρ.tail k (gvirt P q Sst f u₀ b) := hres
    _ ≤ Real.exp (-(10 * (L : ℝ))) + 2 * (2 * Real.exp (-(11 * (L : ℝ)))) := by linarith
    _ ≤ 2 * Real.exp (-(10 * (L : ℝ))) := hfin

end CriticalCounting.Walks.Prop31.Scale
