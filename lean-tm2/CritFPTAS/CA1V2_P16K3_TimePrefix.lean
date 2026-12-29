import CritFPTAS.CA1V2_P16K3_TimeBridge
import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom

/-! A finite receiver menu for the G10 prefix bound. Each prefix
occurs once at its issuing pivot. The new edge test is the union of
the contacts represented by that prefix. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time
open scoped Classical
open private altAgy.card_simple_ext_le from CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d D r s : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ Γ Ψ : Type} [Fintype Λ] [Fintype Γ] [Fintype Ψ]
  {μ : Λ → ℝ} {ν : Γ → ℝ}
  {p : Λ → Fin x.t} {q : Γ → Fin x.t} {a : Λ → List x.V} {b : Γ → List x.V}
  {A : Λ → Γ → ℝ}
local notation "X₀" => (P2cx.backbone x w)
local notation "Z₀" => (graphZ x w)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))

private def merged (f : Γ → Ψ) (A : Λ → Γ → ℝ) (i : Λ) (t : Ψ) : ℝ :=
  if ∃ j, f j = t ∧ A i j ≠ 0 then 1 else 0

omit [Fintype Λ] [Fintype Ψ] in
private theorem merged_contact {f : Γ → Ψ} {i : Λ} {t : Ψ}
    (h : merged f A i t ≠ 0) : ∃ j, f j = t ∧ A i j ≠ 0 := by
  by_contra hn
  exact h (if_neg hn)

private theorem compressed (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hμ : ∀ i, 0 ≤ μ i) (hA : ∀ i j, A i j ≤ 1)
    (f : Γ → Ψ) (q' : Ψ → Fin x.t) (ρ : Ψ → ℝ)
    (hc : Arc x w D K r s p q' μ ρ (merged f A))
    (hρ : ∀ i j, merged f A i j ≠ 0 → ρ j = H₀ s) :
    ∃ G : Ψ → ℝ, (∀ k, 0 ≤ G k) ∧ (∀ j, ∑ i, μ i * A i j ≤ G (f j)) ∧
      (∀ k, G k ≤ K₀) ∧
      (∑ k, H₀ s * G k ≤ g3first d D K * (1+(r:ℝ)+s)^4 * Z₀) := by
  let G (k : Ψ) := ∑ i, μ i * merged f A i k
  have hn (i k) : 0 ≤ merged f A i k := ite_nonneg zero_le_one le_rfl
  refine ⟨G,fun k => sum_nonneg fun i _ => mul_nonneg (hμ i) (hn i k),?_,?_,?_⟩
  · intro j
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hμ i)
    by_cases h : A i j = 0
    · exact h.trans_le (hn _ _)
    · unfold merged
      rw [if_pos (show ∃ u, f u = f j ∧ A i u ≠ 0 from ⟨j,rfl,h⟩)]
      exact hA i j
  · intro k
    exact (hc.fwd hd hw hn k).trans
      (mul_le_of_le_one_right (zero_le_one.trans (le_trans (by norm_num) (g4_ge d D K)))
        (dneg_le_one (log_pos_of_two_le hd).le (mul_nonneg gammaT_pos.le (Nat.cast_nonneg _))))
  · refine le_trans ?_ (hc.price hd hw hn).1
    unfold G
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases h : merged f A i j = 0
    · simp [h]
    · rw [hρ i j h,mul_comm,mul_assoc]

private def admissible (x : Instc d) (w : Word d x.t) (s : ℕ) (z : Fin x.t × List x.V) : Prop :=
  IsArm (P2cx.backbone x w) z.1.val z.2 ∧ z.2.length = s+1 ∧
    z.1.val ∈ Jcap (P2cx.backbone x w) CmT 2 s

private def menuMass (x : Instc d) (w : Word d x.t) (s : ℕ) (z : Fin x.t × List x.V) : ℝ :=
  if admissible x w s z then dneg (Real.log d) s else 0

private theorem menu_arms (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hK : 2 ≤ K) (s : ℕ) (S : Finset (Fin x.t × List x.V)) :
    Arms x w K s (fun z : S => z.val.1) (fun z => menuMass x w s z.val) (fun z => z.val.2) := by
  have hd0 : 0 < d := by omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hKn : 0 ≤ K := by linarith
  refine ⟨fun z => ite_nonneg (dneg_pos _ _).le le_rfl,?_,?_⟩
  · intro z hz
    change admissible x w s z.val
    by_contra hn
    rw [menuMass,if_neg hn] at hz
    exact lt_irrefl _ hz
  intro Q l hl
  unfold menuMass
  let F : Finset S := (univ.filter (fun z : S => Q <+: z.val.2)).filter
    fun z => admissible x w s z.val
  rw [← sum_filter, sum_const, nsmul_eq_mul, dneg_log_nat hd0]
  change (F.card : ℝ) * ((d:ℝ)⁻¹)^s ≤ _
  by_cases hf : F.Nonempty
  · have memF (z : S) (hz : z ∈ F) : Q <+: z.val.2 ∧ admissible x w s z.val :=
      ⟨(mem_filter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩
    obtain ⟨z,hz⟩ := hf
    obtain ⟨hp,ha,hlen,_⟩ := memF z hz
    have hls : l ≤ s := by have := hp.length_le; omega
    have hQ : Q ≠ [] := by intro h; simp [h] at hl
    have hnd : Q.Nodup := ha.2.1.sublist hp.sublist
    have hch : Q.IsChain x.P.GS.Adj := by
      have hh : z.val.2.IsChain x.P.GS.Adj := ha.2.2.1
      obtain ⟨tail,he⟩ := hp
      rw [← he] at hh
      exact (List.isChain_append.mp hh).1
    have hinj : Set.InjOn (fun z : S => z.val.2) (F : Set _) := by
      intro u hu v hv he
      have hhead := congrArg List.head? he
      rw [(memF u hu).2.1.1, (memF v hv).2.1.1, Option.some.injEq] at hhead
      exact Subtype.ext (Prod.ext (Fin.ext
        ((bb_of_live hw).2 _ _ u.val.1.isLt.le v.val.1.isLt.le hhead)) he)
    have hcard : F.card ≤ 2 * d^(s-l) := by
      rw [← card_image_of_injOn hinj]
      refine altAgy.card_simple_ext_le hd x x.P.GS x.P.GS_degree_le (s-l) Q hQ hnd hch _
        fun a ha => ?_
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨hpu,hau,helu,_⟩ := memF u hu
      exact ⟨by omega,hpu,hau.2.1,hau.2.2.1⟩
    have hcard' : (F.card:ℝ) ≤ 2 * (d:ℝ)^(s-l) := by exact_mod_cast hcard
    calc
      _ ≤ (2 * (d:ℝ)^(s-l)) * ((d:ℝ)⁻¹)^s := mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 2 * ((d:ℝ)⁻¹)^l := by
        have hinv : ((d:ℝ)⁻¹)^s = ((d:ℝ)⁻¹)^(s-l) * ((d:ℝ)⁻¹)^l := by
          rw [← pow_add, Nat.sub_add_cancel hls]
        rw [mul_assoc,hinv,← mul_assoc ((d:ℝ)^(s-l)),← mul_pow,mul_inv_cancel₀ hd'.ne',
          one_pow,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero,zero_mul]
    positivity

private theorem direct_fibre (hd : 2 ≤ d) (D : ℕ) (hb : Arms x w K s q ν b)
    (B : List x.V) (u : Finset Γ) (hu : ∀ j ∈ u, b j = B) :
    ∑ j ∈ u, ν j ≤ K₀ * H₀ s := by
  have hnn := (dneg_pos (Real.log d) s).le
  by_cases hl : B.length = s+1
  · have he := hb.ext B s hl
    rw [← dneg_log_nat (show 0 < d by omega)] at he
    refine le_trans ?_ (he.trans
      (mul_le_mul_of_nonneg_right ((k_le K).trans (g4_weight hd _ _)) hnn))
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ j,?_⟩)
      (fun j _ _ => hb.nn j)
    simpa only [hu j hj] using List.prefix_refl B
  · refine le_trans (sum_nonpos ?_)
      (mul_nonneg ((show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge d _ K)) hnn)
    intro j hj
    apply le_of_not_gt
    intro h
    exact hl ((hu j hj) ▸ (hb.valid j h).2.1)

/-- There is one prefix per receiving pivot and arm in the direct case.
For a shifted contact the empty prefix at the receiving pivot suffices. -/
theorem Arc.prefix (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hK : (d:ℝ)+1 ≤ K) (_hA : ∀ i j, 0 ≤ A i j) (ha : Arc x w D K r s p q μ ν A) :
    ∃ (S : Finset (Fin x.t × List x.V)) (pref : Γ → ↥S) (G : ↥S → ℝ),
      (∀ j, (pref j).val.1 = q j) ∧ (∀ z, 0 ≤ G z) ∧
      (∀ j, ∑ i, μ i * A i j ≤ G (pref j)) ∧ (∀ z, G z ≤ K₀) ∧
      (∑ z, H₀ s * G z ≤ g3first d D K * (1+(r:ℝ)+s)^4 * Z₀) ∧
      (∀ z, ∑ j ∈ univ.filter (fun j => pref j = z), ν j ≤ K₀ * H₀ s) := by
  have h1 := ha.le_one
  cases ha with
  | @un a b hl hr h =>
    let S := univ.image (fun j => (q j,b j))
    let pref (j : Γ) : S := ⟨(q j,b j),mem_image_of_mem _ (mem_univ j)⟩
    let ρ (z : S) := menuMass x w s z.val
    have htwo : 2 ≤ K :=
      le_trans ((show (2:ℝ) ≤ d by exact_mod_cast hd).trans (le_add_of_nonneg_right zero_le_one)) hK
    have hm := menu_arms hd hw htwo s S
    have hρ (i : Λ) (z : S) (hz : merged pref A i z ≠ 0) : ρ z = H₀ s := by
      obtain ⟨j,rfl,hj⟩ := merged_contact hz
      exact if_pos (show admissible x w s (pref j).val from (hr.valid j (h i j hj).2.1))
    have hc : Arc x w D K r s p (fun z : S => z.val.1) μ ρ (merged pref A) := by
      refine .un hl hm ?_
      intro i z hz
      obtain ⟨j,rfl,hj⟩ := merged_contact hz
      obtain ⟨hi,_,_,hg⟩ := h i j hj
      refine ⟨hi,?_,?_,hg⟩
      · rw [hρ i (pref j) hz]
        exact dneg_pos _ _
      · unfold merged
        split <;> norm_num
    obtain ⟨G,hn,ht,hc',hg⟩ := compressed hd hw hl.nn h1 pref _ _ hc hρ
    refine ⟨S,pref,G,fun _ => rfl,hn,ht,hc',hg,fun z => ?_⟩
    refine direct_fibre hd D hr z.val.2 _ fun j hj => ?_
    exact congrArg (fun u : S => u.val.2) (mem_filter.mp hj).2
  | sh hl κ hν hpiv h hs =>
    subst s
    let S := univ.image (fun j => (q j, ([] : List x.V)))
    let pref (j : Γ) : S := ⟨(q j,[]),mem_image_of_mem _ (mem_univ j)⟩
    have hempty (z : S) : z.val.2 = [] := by
      obtain ⟨_,_,he⟩ := mem_image.mp z.property
      exact congrArg Prod.snd he.symm
    have hc : Arc x w D K r 0 p (fun z : S => z.val.1) μ (fun _ => 1) (merged pref A) := by
      refine .sh hl κ (fun _ => zero_le_one) ?_ ?_ rfl
      · intro j
        have hcard : (univ.filter (fun z : S => z.val.1 = j)).card ≤ 1 :=
          card_le_one.mpr fun z hz y hy => Subtype.ext (Prod.ext
            ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)
            ((hempty z).trans (hempty y).symm))
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact le_trans (by exact_mod_cast hcard) (le_add_of_nonneg_right (abs_nonneg _))
      · intro i z hz
        obtain ⟨j,rfl,hj⟩ := merged_contact hz
        obtain ⟨hi,_,_,hk,hg⟩ := h i j hj
        refine ⟨hi,zero_lt_one,?_,hk,hg⟩
        unfold merged
        split <;> norm_num
    have hzero : H₀ (0:ℕ) = 1 := by simp [dneg]
    obtain ⟨G,hn,ht,hc',hg⟩ := compressed hd hw hl.nn h1 pref _ _ hc (fun _ _ _ => hzero.symm)
    refine ⟨S,pref,G,fun _ => rfl,hn,ht,hc',hg,fun z => ?_⟩
    rw [hzero,mul_one]
    refine le_trans ?_ ((hpiv z.val.1).trans (g4_weight hd _ _))
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ j,?_⟩)
      (fun j _ _ => hν j)
    exact congrArg (fun u : S => u.val.1) (mem_filter.mp hj).2

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
