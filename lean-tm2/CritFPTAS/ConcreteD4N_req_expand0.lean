import CritFPTAS.ConcreteD4Defs
import CritFPTAS.RD4V4N_wt_aux
import CritFPTAS.ahm2bN_rd5_identity

/-!
# ConcreteD v4: the repaired request expansion at `Qlen = 0` (`ConcreteD4N_req_expand0`, sorry-free)

Repair lemma for R-Q0 (design report §0, §6). `req_expand0_proof : NReqExpand0` is the root
`RD4L.req_expand_proof` (`RD4LN_req_expand.lean`, copied verbatim in namespace `CritFPTAS.ConcreteD4.RQ`) with one
step changed: an encoded label of length `0` is allowed when `Qlen = 0`, where its law is `1 − reqMass d B 0 = 1 = B⁰`
(`AHReqTable.lean:567`). `rd4_reqexp0 : TgtReqexp0` is the root `RD4V4.rd4_reqexp` (`RD4V4Final.lean:113`) with
`ReqDatumOK0`. Source: `packets.md:15–29`.
-/

namespace CritFPTAS.ConcreteD4.RQ

open CritFPTAS.RD4L (ReqDatum qbReq)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

private def HighE (cap : ℕ) (p : RPol) : Prop :=
  ∀ μ ∈ p.support, cap < μ 5

private lemma highE_add {cap : ℕ} {p q : RPol} (hp : HighE cap p) (hq : HighE cap q) :
    HighE cap (p + q) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hμ
  by_cases hp0 : AddMonoidAlgebra.coeff p μ = 0
  · apply hq μ
    rw [MvPolynomial.mem_support_iff]
    simpa [hp0] using hμ
  · exact hp μ (MvPolynomial.mem_support_iff.mpr hp0)

private lemma highE_mul_right {cap : ℕ} {p q : RPol} (hp : HighE cap p) : HighE cap (p * q) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have ha : a ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have h5 : a 5 + b 5 = μ 5 := by
    simpa using congrArg (fun f : Fin 6 →₀ ℕ => f 5) (Finset.mem_antidiagonal.mp hab)
  have := hp a ha
  omega

private lemma highE_mul_left {cap : ℕ} {p q : RPol} (hq : HighE cap q) : HighE cap (p * q) :=
  mul_comm p q ▸ highE_mul_right hq

private lemma highE_sum {ι : Type*} {cap : ℕ} {s : Finset ι} {f : ι → RPol}
    (hf : ∀ i ∈ s, HighE cap (f i)) : HighE cap (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  exact hf i hi μ (MvPolynomial.mem_support_iff.mpr hne)

private lemma highE_prod_sub {ι : Type*} [DecidableEq ι] {cap : ℕ} (s : Finset ι)
    (f g : ι → RPol) (h : ∀ i ∈ s, HighE cap (f i - g i)) :
    HighE cap (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [HighE]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    exact highE_add (highE_mul_right (h a (Finset.mem_insert_self a s)))
      (highE_mul_left (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma truncE_eq_of_highE_sub {cap : ℕ} {p q : RPol} (h : HighE cap (p - q)) :
    truncE cap p = truncE cap q := by
  ext ν
  rw [AH.N.rd5i_coeff_truncE, AH.N.rd5i_coeff_truncE]
  split_ifs with hν
  · by_contra hne
    have hmem : ν ∈ (p - q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub]
      exact sub_ne_zero.mpr hne
    have := h ν hmem
    omega
  · rfl

open Classical in
private noncomputable def siteFac {Cl : Type} [DecidableEq Cl] {t' Qlen d' : ℕ}
    (B : ℕ) (iss : Finset Cl) (Wt : Cl → RPol) (R : ReqDatum Cl t' Qlen d')
    (j : Fin t') (i : Fin (4 + 4)) (s : ReqLab Qlen d') : RPol :=
  1 + ∑ S ∈ (R.at iss j i).powerset.erase ∅,
    if R.enc j i S = some s then
      MvPolynomial.C ((B : ℂ) ^ (s.1 : ℕ)) * ∏ c ∈ S, Wt c
    else 0

/-- E1 (`packets.md:15–29`): expanding and averaging the request trials gives the truncated issued product. -/
theorem req_expand0_proof : NReqExpand0 := by
  intro Cl _ t' Qlen d' cap B iss Wt R hB hsite henc hhigh
  let lawC : ReqLab Qlen d' → ℂ := fun s => ((reqLabLaw d' B Qlen s : ℝ) : ℂ)
  have hqb : ∀ x : Fin t' → Fin (4 + 4) → ReqLab Qlen d',
      qbReq cap B iss Wt R x =
        truncE cap (∏ j : Fin t', ∏ i : Fin (4 + 4), siteFac B iss Wt R j i (x j i)) := by
    intro x
    unfold qbReq
    apply congrArg (truncE cap)
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    dsimp only [siteFac]
    apply congrArg (1 + ·)
    refine Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_comm]) fun S _ => ?_
    split_ifs <;> rfl
  simp_rw [hqb]
  rw [← AH.N.rd5i_truncE_sum_smul]
  have hsmul : ∀ x : Fin t' → Fin (4 + 4) → ReqLab Qlen d',
      (((∏ j, ∏ i, (reqLabLaw d' B Qlen (x j i) : ℝ)) : ℝ) : ℂ) •
          (∏ j : Fin t', ∏ i : Fin (4 + 4), siteFac B iss Wt R j i (x j i)) =
        ∏ j : Fin t', ∏ i : Fin (4 + 4), lawC (x j i) • siteFac B iss Wt R j i (x j i) := by
    intro x
    simp only [lawC, Complex.ofReal_prod, MvPolynomial.smul_eq_C_mul, map_prod,
      Finset.prod_mul_distrib]
  simp_rw [hsmul]
  rw [← Fintype.prod_sum (fun (j : Fin t') (y : Fin (4 + 4) → ReqLab Qlen d') =>
    ∏ i : Fin (4 + 4), lawC (y i) • siteFac B iss Wt R j i (y i))]
  have hexch_inner : ∀ j : Fin t',
      (∑ y : Fin (4 + 4) → ReqLab Qlen d',
          ∏ i : Fin (4 + 4), lawC (y i) • siteFac B iss Wt R j i (y i)) =
        ∏ i : Fin (4 + 4), ∑ s : ReqLab Qlen d', lawC s • siteFac B iss Wt R j i s := fun j =>
    (Fintype.prod_sum fun (i : Fin (4 + 4)) (s : ReqLab Qlen d') =>
      lawC s • siteFac B iss Wt R j i s).symm
  simp_rw [hexch_inner]
  have hlaw_sum : ∑ s : ReqLab Qlen d', lawC s = 1 := by
    have hq := reqLabLaw_sum d' B Qlen
    have hr : ∑ s : ReqLab Qlen d', (reqLabLaw d' B Qlen s : ℝ) = 1 := by exact_mod_cast hq
    dsimp only [lawC]
    exact_mod_cast hr
  have hsite_avg : ∀ j : Fin t', ∀ i : Fin (4 + 4),
      (∑ s : ReqLab Qlen d', lawC s • siteFac B iss Wt R j i s) =
        1 + ∑ S ∈ (R.at iss j i).powerset.erase ∅,
          if (R.enc j i S).isSome then ∏ c ∈ S, Wt c else 0 := by
    intro j i
    simp only [siteFac, smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hlaw_sum, one_smul]
    apply congrArg (1 + ·)
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    cases hE : R.enc j i S with
    | none => simp
    | some s₀ =>
      simp only [Option.isSome_some, if_true]
      rw [Finset.sum_eq_single s₀]
      · rw [if_pos rfl]
        have hlaw_s0 : reqLabLaw d' B Qlen s₀ = 1 / (B : ℚ) ^ (s₀.1 : ℕ) := by
          rcases henc j i S s₀ hE with hlen | hQ0
          · exact reqLabLaw_eq hB Qlen s₀ hlen
          · have h0 : (s₀.1 : ℕ) = 0 := by have := s₀.1.isLt; omega
            have hm : reqMass d' B Qlen = 0 := by subst hQ0; simp [reqMass]
            unfold reqLabLaw
            rw [hm, if_pos zero_le_one, if_pos h0, h0]
            simp
        have hBne : (B : ℂ) ^ (s₀.1 : ℕ) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        have hcancel : lawC s₀ * (B : ℂ) ^ (s₀.1 : ℕ) = 1 := by
          have : lawC s₀ = 1 / (B : ℂ) ^ (s₀.1 : ℕ) := by
            simp only [lawC, hlaw_s0]
            push_cast
            rfl
          rw [this, one_div_mul_cancel hBne]
        rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, hcancel, map_one, one_mul]
      · intro s _ hs
        rw [if_neg (by intro h; exact hs (Option.some.inj h.symm)), smul_zero]
      · intro h
        exact absurd (Finset.mem_univ s₀) h
  have hsite_diff : ∀ j : Fin t', ∀ i : Fin (4 + 4),
      HighE cap ((∑ s : ReqLab Qlen d', lawC s • siteFac B iss Wt R j i s) -
        ∏ c ∈ R.at iss j i, (1 + Wt c)) := by
    intro j i
    rw [hsite_avg j i, Finset.prod_one_add]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (R.at iss j i)), Finset.prod_empty]
    have hsub : (1 + ∑ S ∈ (R.at iss j i).powerset.erase ∅,
          if (R.enc j i S).isSome then ∏ c ∈ S, Wt c else 0) -
        (1 + ∑ S ∈ (R.at iss j i).powerset.erase ∅, ∏ c ∈ S, Wt c) =
      ∑ S ∈ (R.at iss j i).powerset.erase ∅,
        if (R.enc j i S).isNone then -(∏ c ∈ S, Wt c) else 0 := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      cases R.enc j i S <;> simp
    rw [hsub]
    refine highE_sum fun S hS => ?_
    obtain ⟨hSne_ne, hSpow⟩ := Finset.mem_erase.mp hS
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne_ne
    cases hE : R.enc j i S with
    | none =>
      simp only [Option.isNone_none, if_true]
      intro μ hμ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero,
        ← MvPolynomial.mem_support_iff] at hμ
      exact hhigh j i S (Finset.mem_powerset.mp hSpow) hSne hE μ hμ
    | some _ =>
      simp [HighE]
  have hprod_diff : HighE cap
      ((∏ j : Fin t', ∏ i : Fin (4 + 4), ∑ s : ReqLab Qlen d', lawC s • siteFac B iss Wt R j i s) -
        ∏ j : Fin t', ∏ i : Fin (4 + 4), ∏ c ∈ R.at iss j i, (1 + Wt c)) :=
    highE_prod_sub Finset.univ _ _ fun j _ =>
      highE_prod_sub Finset.univ _ _ fun i _ => hsite_diff j i
  have hreassemble :
      (∏ j : Fin t', ∏ i : Fin (4 + 4), ∏ c ∈ R.at iss j i, (1 + Wt c)) =
        ∏ c ∈ iss, (1 + Wt c) := by
    have hmap : ∀ c ∈ iss, R.site c ∈ (Finset.univ : Finset (Fin t' × Fin (4 + 4))).image some := by
      intro c hc
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hsite c hc)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩
    calc (∏ j : Fin t', ∏ i : Fin (4 + 4), ∏ c ∈ R.at iss j i, (1 + Wt c))
        = ∏ p : Fin t' × Fin (4 + 4),
            ∏ c ∈ iss.filter (fun c => R.site c = some p), (1 + Wt c) := by
          rw [Fintype.prod_prod_type]
          rfl
      _ = ∏ o ∈ (Finset.univ : Finset (Fin t' × Fin (4 + 4))).image some,
            ∏ c ∈ iss.filter (fun c => R.site c = o), (1 + Wt c) := by
          rw [Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
      _ = ∏ c ∈ iss, (1 + Wt c) :=
          Finset.prod_fiberwise_of_maps_to hmap fun c => 1 + Wt c
  rw [← hreassemble]
  exact truncE_eq_of_highE_sub hprod_diff

end CritFPTAS.ConcreteD4.RQ

namespace CritFPTAS.ConcreteD4

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

/-- **T-REQEXP v4, repaired** (`RD4V4Final.lean:113` with `ReqDatumOK0` and `req_expand0_proof`). -/
theorem rd4_reqexp0 : TgtReqexp0 := by
  intro V _ _ d m P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 ξ Ccap n s
    hB hcap hR w _ ρ (η : RD4L.HdT K X (Tag := Tag)) h
  classical
  obtain ⟨h1, h2, h3⟩ := hR w ρ η
  refine ⟨?_, Finset.filter_subset _ _⟩
  rw [← hcap]
  exact RQ.req_expand0_proof cap B (RD4V4.iss4 P t K X Gn Vl certEv w ρ η)
    (RD4V4.wtCl P t K X Gn Vl w ρ η (fun s => wV (RD4V4.N4 K P X Gn Vl) (h.2.1 s))
      (fun n => unitRoot 2 (h.2.2.1 n))) (rq w ρ η) hB h1 h2
    (fun j i S hSub hne hnone μ hμ => by
      rw [RD4V4.wt_aux_proof K P X Gn Vl w ρ η _ _ S μ hμ]
      exact h3 j i S hSub hne hnone)

end CritFPTAS.ConcreteD4
