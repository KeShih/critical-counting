import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Core
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Disk
import CritFPTAS.CA1V2_P8_Layout
import CritFPTAS.CA1V2_P8_Radius

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 600000
set_option maxRecDepth 2048

/-! ## 2. Exact `sandI d b` invariance under `psiK`, convex mixing, and `P8.Layout` -/

section SandInvariance

variable {n : ℕ}

/-- `sandI (n + 1) b` is convex (closed under `(1 - t) * x + t * y` for `t ∈ [0, 1]`). -/
lemma sandI_convex (b : ℕ) {x y t : ℝ} (hx : x ∈ SCAng.sandI (n + 1) b)
    (hy : y ∈ SCAng.sandI (n + 1) b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t * (y - x) ∈ SCAng.sandI (n + 1) b := by
  simp only [SCAng.sandI, Set.mem_uIcc] at hx hy ⊢
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · left; constructor <;> nlinarith [ht.1, ht.2]
    · have heq : (SCAng.fwd (n + 1))^[b] 0 = (SCAng.fwd (n + 1))^[b - 1] 0 := by linarith
      left; constructor <;> nlinarith [ht.1, ht.2]
  · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have heq : (SCAng.fwd (n + 1))^[b] 0 = (SCAng.fwd (n + 1))^[b - 1] 0 := by linarith
      right; constructor <;> nlinarith [ht.1, ht.2]
    · right; constructor <;> nlinarith [ht.1, ht.2]

/-- `psiK` maps `(sandI (n + 1) b)^(n + 1)` into `sandI (n + 1) b` (in fact `sandI (n + 1) (b + 1)`). -/
lemma psiK_mem_sandI (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b)
    (q : Fin (n + 1) → ℝ) (hq : ∀ i, q i ∈ SCAng.sandI (n + 1) b) :
    psiK (𝕜 := ℝ) q ∈ SCAng.sandI (n + 1) b := by
  refine SCAng.sand_nested hd hb ?_
  rw [SCAng.sandI_succ]
  set a := min ((SCAng.fwd (n + 1))^[b] 0) ((SCAng.fwd (n + 1))^[b - 1] 0)
  set c := max ((SCAng.fwd (n + 1))^[b] 0) ((SCAng.fwd (n + 1))^[b - 1] 0)
  have hm1 := SCAng.iter_mem hd b
  have hm2 := SCAng.iter_mem hd (b - 1)
  have ha0 : 0 ≤ a := le_min hm1.1 hm2.1
  have hc1 : c ≤ 1 := max_le hm1.2 hm2.2
  have hq_bounds : ∀ i, a ≤ q i ∧ q i ≤ c := fun i => by
    have := hq i
    simp only [SCAng.sandI, Set.mem_uIcc] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
  have hprod_lo : (1 - c) ^ (n + 1) ≤ ∏ i : Fin (n + 1), (1 - q i) := by
    calc (1 - c) ^ (n + 1) = ∏ _i : Fin (n + 1), (1 - c) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin (n + 1), (1 - q i) :=
          Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => by linarith [(hq_bounds i).2]
  have hprod_hi : ∏ i : Fin (n + 1), (1 - q i) ≤ (1 - a) ^ (n + 1) := by
    calc ∏ i : Fin (n + 1), (1 - q i)
        ≤ ∏ _i : Fin (n + 1), (1 - a) :=
          Finset.prod_le_prod₀ (fun i _ => by linarith [(hq_bounds i).2]) fun i _ => by
            linarith [(hq_bounds i).1]
      _ = (1 - a) ^ (n + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := fun hx hxy => by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlo : SCAng.fwd (n + 1) c ≤ psiK (𝕜 := ℝ) q := by
    unfold SCAng.fwd psiK
    exact hmono (mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith) _))
      (mul_le_mul_of_nonneg_left hprod_lo (lamc_pos hd).le)
  have hhi : psiK (𝕜 := ℝ) q ≤ SCAng.fwd (n + 1) a := by
    unfold SCAng.fwd psiK
    exact hmono (mul_nonneg (lamc_pos hd).le (Finset.prod_nonneg fun i _ => by linarith [(hq_bounds i).2]))
      (mul_le_mul_of_nonneg_left hprod_hi (lamc_pos hd).le)
  have hstep1 : SCAng.fwd (n + 1) ((SCAng.fwd (n + 1))^[b] 0) = (SCAng.fwd (n + 1))^[b + 1] 0 :=
    (Function.iterate_succ_apply' (SCAng.fwd (n + 1)) b 0).symm
  have hstep2 : SCAng.fwd (n + 1) ((SCAng.fwd (n + 1))^[b - 1] 0) = (SCAng.fwd (n + 1))^[b] 0 := by
    rw [← Function.iterate_succ_apply' (SCAng.fwd (n + 1)) (b - 1) 0, show (b - 1).succ = b by omega]
  rw [Set.mem_uIcc]
  rcases le_total ((SCAng.fwd (n + 1))^[b] 0) ((SCAng.fwd (n + 1))^[b - 1] 0) with hle | hle
  · have ha_eq : a = (SCAng.fwd (n + 1))^[b] 0 := min_eq_left hle
    have hc_eq : c = (SCAng.fwd (n + 1))^[b - 1] 0 := max_eq_right hle
    rw [ha_eq, hstep1] at hhi; rw [hc_eq, hstep2] at hlo
    exact Or.inr ⟨hlo, hhi⟩
  · have ha_eq : a = (SCAng.fwd (n + 1))^[b - 1] 0 := min_eq_right hle
    have hc_eq : c = (SCAng.fwd (n + 1))^[b] 0 := max_eq_left hle
    rw [ha_eq, hstep2] at hhi; rw [hc_eq, hstep1] at hlo
    exact Or.inl ⟨hlo, hhi⟩

/-- `fullV h` maps `(sandI (n + 1) b)`-valued shell tables into `sandI (n + 1) b`. -/
lemma fullV_mem_sandI (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b) :
    ∀ (h : ℕ) (x : Pos n → ℝ),
      (∀ s : Pos n, s.length = h → x s ∈ SCAng.sandI (n + 1) b) →
      fullV (𝕜 := ℝ) h x ∈ SCAng.sandI (n + 1) b
  | 0, x, hx => hx [] rfl
  | h + 1, x, hx =>
      psiK_mem_sandI hd hb _ fun i =>
        fullV_mem_sandI hd hb h (fun δ => x (i :: δ)) fun s hs => hx (i :: s) (by simp [hs])

/-- If `T.sub u = some s` with `b ≤ s.mn`, and `ov` has `pa = pN n` and `u` is not strictly
below `a`, then `tf T σ ov u ∈ sandI (n + 1) b`. -/
lemma tf_mem_sandB (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b)
    (T : PTree n) (σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (u : Pos n) (hnb : NotBelowOv ov u)
    (s : PTree n) (hsub : T.sub u = some s) (hmn : b ≤ s.mn) :
    tf T σ ov u ∈ SCAng.sandI (n + 1) b := by
  -- Prove by induction on `k` that for any tree `t` with `k ≤ t.mn` and any `f` whose values
  -- are in `[0, 1]` at depth `≥ k` or in `sandI (n + 1) b` at depth `< k`, `Bridge.val t f ∈ sandI (n + 1) k`
  -- when `k = b`. More directly: `Bridge.val` on `cutAt` replaces `a` by `pN n ∈ sandI (n + 1) b`.
  have hval_sand : ∀ (k : ℕ) (t : PTree n) (f : Pos n → ℝ),
      (∀ p, f p ∈ Set.Icc (0 : ℝ) 1) →
      (∀ p, t.sub p = some .leaf → p.length < k → f p ∈ SCAng.sandI (n + 1) (k - p.length)) →
      1 ≤ k → Bridge.val t f ∈ SCAng.sandI (n + 1) k := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hk; omega
    | succ k ih =>
      intro t f hf01 hleaf _
      cases t with
      | leaf =>
        have h0 := hleaf [] (by simp [PTree.sub]) (by simp)
        simpa [Bridge.val] using h0
      | node c =>
        simp only [Bridge.val]
        cases k with
        | zero =>
          -- `k + 1 = 1`: `fwdV` of values in `[0, 1]` lies in `[0, fwd 0] = sandI (n + 1) 1`
          have hmem : ∀ i, 0 ≤ Bridge.val (c i) (fun δ => f (i :: δ)) ∧
              Bridge.val (c i) (fun δ => f (i :: δ)) ≤ 1 := by
            have hval01 : ∀ (t' : PTree n) (g : Pos n → ℝ),
                (∀ p, g p ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ Bridge.val t' g ∧ Bridge.val t' g ≤ 1 := by
              intro t'; induction t' with
              | leaf => intro g hg; exact hg []
              | node ch ihc =>
                intro g hg
                have hl := P8.live_psi hd (fun i => Bridge.val (ch i) (fun δ => g (i :: δ)))
                  (fun i => ihc i _ fun p => hg (i :: p))
                exact ⟨hl.1, hl.lt.le⟩
            exact fun i => hval01 (c i) _ fun p => hf01 (i :: p)
          have hprod0 : 0 ≤ ∏ i : Fin (n + 1), (1 - Bridge.val (c i) (fun δ => f (i :: δ))) :=
            Finset.prod_nonneg fun i _ => by linarith [(hmem i).2]
          have hprod1 : ∏ i : Fin (n + 1), (1 - Bridge.val (c i) (fun δ => f (i :: δ))) ≤ 1 :=
            Finset.prod_le_one₀ (fun i _ => by linarith [(hmem i).2])
              (fun i _ => by linarith [(hmem i).1])
          have hfwd0 : SCAng.fwd (n + 1) 0 = lamc (n + 1) / (1 + lamc (n + 1)) := by
            unfold SCAng.fwd; simp
          have h0 : 0 ≤ SCAng.fwdV (lamc (n + 1)) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) := by
            unfold SCAng.fwdV; have := lamc_pos hd; positivity
          have h1 : SCAng.fwdV (lamc (n + 1)) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) ≤
              SCAng.fwd (n + 1) 0 := by
            unfold SCAng.fwdV; rw [hfwd0]
            have hlp := lamc_pos hd
            have hden : 0 < 1 + lamc (n + 1) * ∏ i, (1 - Bridge.val (c i) (fun δ => f (i :: δ))) := by
              linarith [mul_nonneg hlp.le hprod0]
            rw [div_le_div_iff₀ hden (by linarith)]
            nlinarith [mul_le_mul_of_nonneg_left hprod1 hlp.le]
          rw [SCAng.sandI_one, Set.mem_uIcc]
          exact Or.inr ⟨h0, h1⟩
        | succ k' =>
          have hch : ∀ i : Fin (n + 1),
              Bridge.val (c i) (fun δ => f (i :: δ)) ∈ SCAng.sandI (n + 1) (k' + 1) := by
            intro i
            refine ih (c i) (fun δ => f (i :: δ)) (fun p => hf01 (i :: p)) ?_ (Nat.succ_pos k')
            intro p hp hlen
            have hl := hleaf (i :: p) (by simpa [PTree.sub_cons] using hp) (by simp; omega)
            simpa [List.length_cons, Nat.succ_sub_succ] using hl
          -- `fwdV` maps `(sandI (k'+1))^(n+1)` into `sandI (k'+2)`
          have hpsi_eq : SCAng.fwdV (lamc (n + 1)) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) =
              psiK (𝕜 := ℝ) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) := rfl
          rw [hpsi_eq]
          -- Reuse the exact proof of `psiK_mem_sandI` before `sand_nested`
          rw [SCAng.sandI_succ]
          set a0 := min ((SCAng.fwd (n + 1))^[k' + 1] 0) ((SCAng.fwd (n + 1))^[k'] 0)
          set c0 := max ((SCAng.fwd (n + 1))^[k' + 1] 0) ((SCAng.fwd (n + 1))^[k'] 0)
          have hm1 := SCAng.iter_mem hd (k' + 1)
          have hm2 := SCAng.iter_mem hd k'
          have ha0 : 0 ≤ a0 := le_min hm1.1 hm2.1
          have hc1 : c0 ≤ 1 := max_le hm1.2 hm2.2
          have hqb : ∀ i, a0 ≤ Bridge.val (c i) (fun δ => f (i :: δ)) ∧
              Bridge.val (c i) (fun δ => f (i :: δ)) ≤ c0 := fun i => by
            have := hch i
            simp only [SCAng.sandI, Nat.add_sub_cancel, Set.mem_uIcc] at this
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
            · exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
          have hprod_lo : (1 - c0) ^ (n + 1) ≤
              ∏ i : Fin (n + 1), (1 - Bridge.val (c i) (fun δ => f (i :: δ))) := by
            calc (1 - c0) ^ (n + 1) = ∏ _i : Fin (n + 1), (1 - c0) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => by linarith [(hqb i).2]
          have hprod_hi : ∏ i : Fin (n + 1), (1 - Bridge.val (c i) (fun δ => f (i :: δ))) ≤
              (1 - a0) ^ (n + 1) := by
            calc _ ≤ ∏ _i : Fin (n + 1), (1 - a0) :=
                  Finset.prod_le_prod₀ (fun i _ => by linarith [(hqb i).2]) fun i _ => by linarith [(hqb i).1]
              _ = (1 - a0) ^ (n + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := fun hx hxy => by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          have hlo : SCAng.fwd (n + 1) c0 ≤ psiK (𝕜 := ℝ) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) := by
            unfold SCAng.fwd psiK
            exact hmono (mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith) _))
              (mul_le_mul_of_nonneg_left hprod_lo (lamc_pos hd).le)
          have hhi : psiK (𝕜 := ℝ) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) ≤ SCAng.fwd (n + 1) a0 := by
            unfold SCAng.fwd psiK
            exact hmono (mul_nonneg (lamc_pos hd).le (Finset.prod_nonneg fun i _ => by linarith [(hqb i).2]))
              (mul_le_mul_of_nonneg_left hprod_hi (lamc_pos hd).le)
          have hs1 : SCAng.fwd (n + 1) ((SCAng.fwd (n + 1))^[k' + 1] 0) = (SCAng.fwd (n + 1))^[k' + 2] 0 :=
            (Function.iterate_succ_apply' (SCAng.fwd (n + 1)) (k' + 1) 0).symm
          have hs2 : SCAng.fwd (n + 1) ((SCAng.fwd (n + 1))^[k'] 0) = (SCAng.fwd (n + 1))^[k' + 1] 0 :=
            (Function.iterate_succ_apply' (SCAng.fwd (n + 1)) k' 0).symm
          rw [Set.mem_uIcc]
          rcases le_total ((SCAng.fwd (n + 1))^[k' + 1] 0) ((SCAng.fwd (n + 1))^[k'] 0) with hle | hle
          · rw [show a0 = (SCAng.fwd (n + 1))^[k' + 1] 0 from min_eq_left hle, hs1] at hhi
            rw [show c0 = (SCAng.fwd (n + 1))^[k'] 0 from max_eq_right hle, hs2] at hlo
            exact Or.inr ⟨hlo, hhi⟩
          · rw [show a0 = (SCAng.fwd (n + 1))^[k'] 0 from min_eq_right hle, hs2] at hhi
            rw [show c0 = (SCAng.fwd (n + 1))^[k' + 1] 0 from max_eq_left hle, hs1] at hlo
            exact Or.inl ⟨hlo, hhi⟩
  have hsp01 : ∀ p, sp σ p ∈ Set.Icc (0 : ℝ) 1 := fun p => by
    unfold sp bv; split_ifs <;> norm_num
  have hleaf_mn : ∀ (t : PTree n) (p : Pos n), t.sub p = some .leaf → t.mn ≤ p.length := by
    intro t p hp
    have := mn_sub_le p hp
    simp only [mn_leaf] at this; omega
  cases ov with
  | none =>
    simp only [tf, tv, Bridge.occ, hsub]
    refine hval_sand b s (fun δ => sp σ (u ++ δ)) (fun δ => hsp01 _) ?_ hb
    intro p hp hlen
    have := hleaf_mn s p hp; omega
  | some ap =>
    rcases ap with ⟨a, pa⟩
    have hpa_eq : pa = pN n := hpa a pa rfl
    subst hpa_eq
    have hp01 : pN n ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold pN; positivity, by
      unfold pN; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 1)⟩
    have hsub_cut : ∃ sc, (cutAt T a).sub u = some sc ∧
        ∀ p, sc.sub p = some .leaf → p.length < b → u ++ p = a := by
      by_cases hua : u <+: a
      · obtain ⟨r', hr'⟩ := hua
        have hcut_pre : ∀ (pre q : Pos n) (T' : PTree n),
            (cutAt T' (pre ++ q)).sub pre = (T'.sub pre).map (fun s' => cutAt s' q) := by
          intro pre; induction pre with
          | nil => intro q T'; simp
          | cons i pre ih =>
            intro q T'
            cases T' with
            | leaf => simp [cutAt, PTree.sub]
            | node ch => simp only [List.cons_append, cutAt, PTree.sub_cons, ↓reduceIte]; exact ih q (ch i)
        refine ⟨cutAt s r', by rw [← hr', hcut_pre, hsub]; rfl, ?_⟩
        intro p hp hlen
        have hleaf_cut : ∀ (t' : PTree n) (q p' : Pos n),
            (cutAt t' q).sub p' = some .leaf → p'.length < t'.mn → p' = q := by
          intro t'; induction t' with
          | leaf => intro q p' _ hlt; simp at hlt
          | node ch ih =>
            intro q p' hp' hlt
            cases q with
            | nil =>
              simp only [cutAt] at hp'
              cases p' with
              | nil => rfl
              | cons _ _ => simp [PTree.sub] at hp'
            | cons i q' =>
              cases p' with
              | nil => simp [cutAt] at hp'
              | cons j p'' =>
                simp only [cutAt, PTree.sub_cons] at hp'
                have hmnj : p''.length < (ch j).mn := by
                  have := mn_node_le ch j; simp at hlt; omega
                by_cases hji : j = i
                · subst hji; rw [if_pos rfl] at hp'
                  rw [ih j q' p'' hp' hmnj]
                · rw [if_neg hji] at hp'
                  have := hleaf_mn (ch j) p'' hp'; omega
        have hp_eq := hleaf_cut s r' p hp (by omega)
        rw [hp_eq, hr']
      · have hau : ¬ (a <+: u) := fun h1 => by
          by_cases he : a = u
          · exact hua (he ▸ List.prefix_rfl)
          · exact hnb a (pN n) rfl ⟨h1, he⟩
        have hcut_inc : ∀ (u' a' : Pos n) (T' : PTree n),
            ¬ (u' <+: a') → ¬ (a' <+: u') → (cutAt T' a').sub u' = T'.sub u' := by
          intro u'; induction u' with
          | nil => intro a' _ h1 _; exact absurd List.nil_prefix h1
          | cons i u' ih =>
            intro a' T' h1 h2
            cases a' with
            | nil => exact absurd List.nil_prefix h2
            | cons j a' =>
              cases T' with
              | leaf => simp [cutAt, PTree.sub]
              | node ch =>
                simp only [cutAt, PTree.sub_cons]
                by_cases hij : i = j
                · subst hij; rw [if_pos rfl]
                  exact ih a' (ch i) (fun h => h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
                    (fun h => h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
                · rw [if_neg hij]
        refine ⟨s, by rw [hcut_inc u a T hua hau, hsub], fun p hp hlen => ?_⟩
        have := hleaf_mn s p hp; omega
    obtain ⟨sc, hsc, hleaf_eq⟩ := hsub_cut
    simp only [tf, tvO, Bridge.occ, hsc]
    refine hval_sand b sc (fun δ => if u ++ δ = a then pN n else sp σ (u ++ δ))
      (fun δ => by split_ifs; exact hp01; exact hsp01 _) ?_ hb
    intro p hp hlen
    rw [if_pos (hleaf_eq p hp hlen)]
    have := SCAng.sand_fixed hd (show 1 ≤ b - p.length by omega)
    simpa [pN] using this

private lemma pathsLen_length {n L : ℕ} {q : Pos n}
    (hq : q ∈ SC.Phi.Layout2.pathsLen (n := n) L) : q.length = L := by
  induction L generalizing q with
  | zero => simp [SC.Phi.Layout2.pathsLen] at hq; simp [hq]
  | succ r ihr =>
    simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_map] at hq
    obtain ⟨i, q', hq', rfl⟩ := hq
    simp [ihr hq']

private lemma layoutT0_unfold {n L b : ℕ} (hL : 1 ≤ L) (t : PTree n) :
    SC.Phi.Layout2.layoutT0 L b t =
      if L + b + 2 ≤ t.mn then
        ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun q =>
          match t.sub q with
          | some s' => (SC.Phi.Layout2.layoutT0 L b s').map fun u => (q ++ u.1, u.2)
          | none => []
      else [([], PieceKind.last)] := by
  have hgen : ∀ (m' : ℕ) (t' : PTree n), t'.mx ≤ m' → ∀ f, t'.mx ≤ f →
      SC.Phi.Layout2.layoutAux L b f t' =
        if L + b + 2 ≤ t'.mn then
          ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun q =>
            match t'.sub q with
            | some s' => (SC.Phi.Layout2.layoutT0 L b s').map fun u => (q ++ u.1, u.2)
            | none => []
        else [([], PieceKind.last)] := by
    intro m'; induction m' using Nat.strong_induction_on with
    | _ m' ihm' =>
      intro t' ht' f hf
      by_cases hreg : L + b + 2 ≤ t'.mn
      · rw [if_pos hreg]
        have hmx : 1 ≤ t'.mx := by have := mn_le_mx t'; omega
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        unfold SC.Phi.Layout2.layoutAux
        rw [if_pos ⟨hL, hreg⟩]
        congr 1
        refine List.flatMap_congr fun q hq => ?_
        have hqlen : q.length = L := pathsLen_length hq
        cases hs' : t'.sub q with
        | none => rfl
        | some s' =>
          have hsmx : L + s'.mx ≤ t'.mx := by
            have := length_add_mx_sub_le q hs'; omega
          have h1 := ihm' s'.mx (by omega) s' le_rfl f' (by omega)
          have h2 := ihm' s'.mx (by omega) s' le_rfl s'.mx le_rfl
          dsimp only
          rw [h1, ← h2]; rfl
      · rw [if_neg hreg]
        cases f with
        | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, if_neg hreg]
        | succ f' => unfold SC.Phi.Layout2.layoutAux; rw [if_neg (fun h => hreg h.2)]
  exact hgen t.mx t le_rfl t.mx le_rfl

private lemma promAt_mn_le {n : ℕ} (T' : PTree n) (st' : Pos n → Bool) :
    T'.mn ≤ (promAt T' st').mn + 1 := by
  induction T' generalizing st' with
  | leaf => simp [promAt]
  | node c ih =>
    unfold promAt
    split_ifs with h
    · obtain ⟨i, hleaf, _⟩ := h
      have hci : c i = .leaf := by cases hc : c i <;> simp_all [isLeaf]
      have hmn := mn_node_le c i
      rw [hci, mn_leaf] at hmn
      simp [mn_leaf]; omega
    · simp only [PTree.mn]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : Fin (n + 1) => (promAt (c i) (fun δ => st' (i :: δ))).mn)
      have hle := Finset.inf'_le (fun i : Fin (n + 1) => (c i).mn) (mem_univ i)
      have hih := ih i (fun δ => st' (i :: δ))
      omega

private lemma cap_mn_eq {n : ℕ} :
    ∀ (k : ℕ) (t' : PTree n), k ≤ t'.mn → (PTree.cap k t').mn = k
  | 0, _, _ => by simp [PTree.cap]
  | k + 1, .leaf, ht' => by simp at ht'
  | k + 1, .node c, ht' => by
      simp only [PTree.cap, PTree.mn]
      have hch : ∀ i : Fin (n + 1), (PTree.cap k (c i)).mn = k := fun i =>
        cap_mn_eq k (c i) (by have := mn_node_le c i; omega)
      simp only [hch, Finset.inf'_const]
      omega

private lemma layoutT0_reg_spec {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ p : Pos n,
      (p, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t →
      ∃ sv, t.sub p = some sv ∧ L + b + 2 ≤ sv.mn ∧
        ∀ k < p.length, ∀ s', t.sub (p.take k) = some s' → b + 2 ≤ s'.mn := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro t htm p hp
    rw [layoutT0_unfold hL t] at hp
    split_ifs at hp with hreg
    · rcases List.mem_cons.mp hp with h0 | htail
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h0
        exact ⟨t, sub_nil t, hreg, fun k hk => by simp at hk⟩
      · rw [List.mem_flatMap] at htail
        obtain ⟨q, hq, hmq⟩ := htail
        have hqlen : q.length = L := pathsLen_length hq
        cases hs' : t.sub q with
        | none => rw [hs'] at hmq; simp at hmq
        | some s' =>
          rw [hs'] at hmq
          simp only [List.mem_map, Prod.mk.injEq] at hmq
          obtain ⟨⟨p', k'⟩, hp', rfl, rfl⟩ := hmq
          have hsmx : L + s'.mx ≤ t.mx := by
            have := length_add_mx_sub_le q hs'; omega
          obtain ⟨sv, hsv, hmnv, hpre⟩ := ihm s'.mx (by omega) s' le_rfl p' hp'
          refine ⟨sv, by rw [sub_append q p' hs']; exact hsv, hmnv, fun k hk s0 hs0 => ?_⟩
          by_cases hkq : k < L
          · have htake : (q ++ p').take k = q.take k := List.take_append_of_le_length (by omega)
            rw [htake] at hs0
            have h1 := mn_sub_le (q.take k) hs0
            have h2 : (q.take k).length ≤ k := List.length_take_le k q
            omega
          · have htake : (q ++ p').take k = q ++ p'.take (k - L) := by
              rw [List.take_append, List.take_of_length_le (by omega), hqlen]
            rw [htake, sub_append q _ hs'] at hs0
            exact hpre (k - L) (by simp [hqlen] at hk; omega) s0 hs0
    · simp only [List.mem_singleton, Prod.mk.injEq] at hp
      exact absurd hp.2 (by decide)

/-- **Sharpened `P8.Layout.shell` with `sandI (n + 1) b`** (replacing `sandI (n + 1) 1` at both
`promAt` and `actT` shell leaves). -/
theorem shell_sandB (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (W θ : Pos n → ℝ) (st σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : OvOK L b T0 (stoppedFn L b T0 W θ) ov) :
    ∀ v, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
      NotBelowOv ov v → P8.Layout.Apart ov v →
      let f := stoppedFn L b T0 W θ
      let S := stopSet L b T0 W θ
      let X := tf (promAt T0 st) σ ov
      let F := z4f L b T0 f st ov σ
      v.length ≤ T0.mx ∧
      X v = fullV L (fun s => X (v ++ s)) ∧
      (∀ w, F w v = (X v : ℂ) + w * (fullV L (fun s => F w (v ++ s)) - (X v : ℂ))) ∧
      ∀ s : Pos n, s.length = L →
        NotBelowOv ov (v ++ s) ∧
        ((isRegOf L b T0 f (v ++ s) = true ∧ P8.Layout.Apart ov (v ++ s)) ∨
          (X (v ++ s) ∈ SCAng.sandI (n + 1) b ∧
            ∃ y, y ∈ SCAng.sandI (n + 1) b ∧ (∀ w, F w (v ++ s) = (y : ℂ)) ∧
              (y = X (v ++ s) ∨ v ++ s ∈ S))) := by
  classical
  intro v hv hnb hap
  obtain ⟨hlen, hXrec, hFrec, hsh⟩ := P8.Layout.shell hd hL hb T0 W θ st σ ov hov v hv hnb hap
  refine ⟨hlen, hXrec, hFrec, fun s hs => ?_⟩
  obtain ⟨hnu, hcase⟩ := hsh s hs
  refine ⟨hnu, ?_⟩
  rcases hcase with hreg | ⟨_, y, _, hFy, hy_or⟩
  · exact Or.inl hreg
  · right
    have hpa : ∀ a pa, ov = some (a, pa) → pa = pN n := fun a pa h => (hov a pa h).1
    -- Extract `b + 1 ≤ spu.mn` from `v ∈ regRootsT0 L b T0`
    have hv_reg : v ∈ regRootsT0 L b T0 := by
      unfold isRegOf SC.Phi.Layout2.inheritLayout at hv
      have hmem : (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
        rw [decide_eq_true_eq, List.mem_map] at hv
        obtain ⟨⟨p, k⟩, hpk, hmap⟩ := hv
        split_ifs at hmap with h1'
        · cases hmap
        · cases hmap; exact (List.mem_filter.mp hpk).1
      simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨(v, .regular), ⟨hmem, rfl⟩, rfl⟩
    have hT0_v : ∃ sv, T0.sub v = some sv ∧ L + b + 2 ≤ sv.mn ∧
        ∀ k < v.length, ∀ s', T0.sub (v.take k) = some s' → 2 ≤ s'.mn := by
      have hv_mem : (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
        simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hv_reg
        obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hv_reg; exact hp
      obtain ⟨sv, hsv, hmnv, hpre⟩ := layoutT0_reg_spec hL T0.mx T0 le_rfl v hv_mem
      exact ⟨sv, hsv, hmnv, fun k hk s' hs' => by have := hpre k hk s' hs'; omega⟩
    obtain ⟨sv, hsv, hmnv, hpre_v⟩ := hT0_v
    have hsub_su : ∃ su, sv.sub s = some su ∧ b + 2 ≤ su.mn := by
      have hgen : ∀ (t : PTree n) (p : Pos n), p.length + (b + 2) ≤ t.mn →
          ∃ u, t.sub p = some u ∧ b + 2 ≤ u.mn := by
        intro t; induction t with
        | leaf => intro p hp; simp at hp
        | node c ih =>
          intro p hp
          cases p with
          | nil => exact ⟨.node c, rfl, by omega⟩
          | cons i p' =>
            simp only [PTree.sub_cons]
            have hci := mn_node_le c i
            exact ih i p' (by simp at hp; omega)
      exact hgen sv s (by omega)
    obtain ⟨su, hsu, hmnsu⟩ := hsub_su
    have hT0_vs : T0.sub (v ++ s) = some su := by rw [sub_append v s hsv]; exact hsu
    have hprom_sub : ∀ (p : Pos n) (T' s' : PTree n) (st' : Pos n → Bool),
        T'.sub p = some s' →
        (∀ k < p.length, ∀ t', T'.sub (p.take k) = some t' → 2 ≤ t'.mn) →
        (promAt T' st').sub p = some (promAt s' (fun δ => st' (p ++ δ))) := by
      intro p; induction p with
      | nil => intro T' s' st' hsub _; rw [sub_nil] at hsub; cases hsub; simp
      | cons i p ih =>
        intro T' s' st' hsub hpre
        cases T' with
        | leaf => simp [PTree.sub] at hsub
        | node c =>
          have h2 := hpre 0 (by simp) (.node c) (sub_nil _)
          have hno : ¬ ∃ j, isLeaf (c j) = true ∧ st' [j] = true := by
            rintro ⟨j, hlf, _⟩
            have hcj : c j = .leaf := by cases hc : c j <;> simp_all [isLeaf]
            have := mn_node_le c j; rw [hcj, mn_leaf] at this; omega
          rw [sub_cons] at hsub
          simp only [promAt, hno, ↓reduceIte, sub_cons]
          have ih' := ih (c i) s' (fun δ => st' (i :: δ)) hsub fun k hk t' ht' =>
            hpre (k + 1) (by simp; omega) t' (by simpa [List.take_succ_cons, sub_cons] using ht')
          simpa [List.cons_append] using ih'
    have hpre_vs : ∀ k < (v ++ s).length, ∀ t', T0.sub ((v ++ s).take k) = some t' → 2 ≤ t'.mn := by
      intro k hk t' ht'
      by_cases hkv : k < v.length
      · rw [List.take_append_of_le_length hkv.le] at ht'; exact hpre_v k hkv t' ht'
      · rw [List.take_append, List.take_of_length_le (by omega), sub_append v _ hsv] at ht'
        have := mn_sub_le (s.take (k - v.length)) ht'
        have hlen' : (s.take (k - v.length)).length ≤ L := by rw [List.length_take]; omega
        omega
    have hspu_sub := hprom_sub (v ++ s) T0 su st hT0_vs hpre_vs
    have hspu_mn : b ≤ (promAt su (fun δ => st ((v ++ s) ++ δ))).mn := by
      have := promAt_mn_le su (fun δ => st ((v ++ s) ++ δ)); omega
    have hX_sand : tf (promAt T0 st) σ ov (v ++ s) ∈ SCAng.sandI (n + 1) b :=
      tf_mem_sandB hd (by omega) (promAt T0 st) σ ov hpa (v ++ s) hnu _ hspu_sub hspu_mn
    rcases hy_or with rfl | hvS
    · exact ⟨hX_sand, tf (promAt T0 st) σ ov (v ++ s), hX_sand, hFy, Or.inl rfl⟩
    · -- Stopped leaf `v ++ s ∈ S`: either override hit (`y = pN n`) or `y = tf (actT ...)` with `mn ≥ b`
      refine ⟨hX_sand, y, ?_, hFy, Or.inr hvS⟩
      by_cases hov_hit : ∃ a pa, ov = some (a, pa) ∧ v ++ s = a
      · obtain ⟨a, pa, hov_eq, heq⟩ := hov_hit
        have h0 : z4f L b T0 (stoppedFn L b T0 W θ) st ov σ 0 (v ++ s) = (pa : ℂ) := by
          rw [hov_eq]; unfold z4f z4fAux; dsimp only; rw [if_pos heq]
        have hy_pa : y = pa := Complex.ofReal_injective ((hFy 0).symm.trans h0)
        rw [hy_pa, hpa a pa hov_eq]
        simpa [pN] using SCAng.sand_fixed hd (show 1 ≤ b by omega)
      · push Not at hov_hit
        have hnr : isRegOf L b T0 (stoppedFn L b T0 W θ) (v ++ s) = false := by
          unfold isRegOf SC.Phi.Layout2.inheritLayout
          rw [decide_eq_false_iff_not, List.mem_map]
          rintro ⟨⟨p, k⟩, hpk, hmap⟩
          split_ifs at hmap with h1'
          · cases hmap
          · cases hmap
            exact h1' (by simp [stoppedFn, hvS])
        have hy_eq : y = tf (actT b T0 (stoppedFn L b T0 W θ) st) σ ov (v ++ s) := by
          have h0 : z4f L b T0 (stoppedFn L b T0 W θ) st ov σ 0 (v ++ s) =
              (tf (actT b T0 (stoppedFn L b T0 W θ) st) σ ov (v ++ s) : ℂ) := by
            cases hov_eq : ov with
            | none => unfold z4f z4fAux; dsimp only; rw [if_neg (by rw [hnr]; decide)]
            | some ap =>
              rcases ap with ⟨a, pa⟩
              unfold z4f z4fAux; dsimp only; rw [if_neg (hov_hit a pa hov_eq), if_neg (by rw [hnr]; decide)]
          exact Complex.ofReal_injective ((hFy 0).symm.trans h0)
        rw [hy_eq]
        set f := stoppedFn L b T0 W θ
        have hreach_vs : isReached L b T0 W θ (v ++ s) := (Finset.mem_filter.mp hvS).2.1
        have hns_vs : ∀ k < (v ++ s).length, f ((v ++ s).take k) = false := by
          intro k hk
          cases hfk : f ((v ++ s).take k)
          · rfl
          · exfalso
            have hkS : (v ++ s).take k ∈ stopSet L b T0 W θ := by simpa [f, stoppedFn] using hfk
            have hk_reg := (Finset.mem_filter.mp hkS).1
            have hk_ge := (Finset.mem_filter.mp hkS).2.2
            have hk_ne : (v ++ s).take k ≠ v ++ s := fun he => by
              have := congrArg List.length he
              rw [List.length_take, min_eq_left hk.le] at this; omega
            have hlt := hreach_vs.2 _ hk_reg (List.take_prefix k _) hk_ne
            linarith
        have hshort_sub : ∀ (p : Pos n) (T' s' : PTree n) (st' : Pos n → Bool),
            T'.sub p = some s' →
            (∀ k < p.length, st' (p.take k) = false) →
            (shortAt b T' st').sub p = some (shortAt b s' (fun δ => st' (p ++ δ))) := by
          intro p; induction p with
          | nil => intro T' s' st' hsub _; rw [sub_nil] at hsub; cases hsub; simp
          | cons i p ih =>
            intro T' s' st' hsub hns
            cases T' with
            | leaf => simp [PTree.sub] at hsub
            | node c =>
              have h0 : st' [] = false := by simpa using hns 0 (by simp)
              rw [sub_cons] at hsub
              simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, sub_cons]
              have ih' := ih (c i) s' (fun δ => st' (i :: δ)) hsub fun k hk =>
                by simpa [List.take_succ_cons] using hns (k + 1) (by simp; omega)
              simpa [List.cons_append] using ih'
        have hmn_short_ge : ∀ (t' : PTree n) (st' : Pos n → Bool),
            (∀ p u', st' p = true → t'.sub p = some u' → b + 1 ≤ u'.mn) →
            min t'.mn (b + 1) ≤ (shortAt b t' st').mn := by
          intro t'; induction t' with
          | leaf => intro st' _; simp [shortAt]
          | node c ih =>
            intro st' hst
            unfold shortAt
            split_ifs with h0
            · have hle := hst [] (.node c) h0 (sub_nil _)
              rw [cap_mn_eq (b + 1) (.node c) hle]
              exact min_le_right _ _
            · simp only [PTree.mn]
              have hinf : min ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
                    (fun i => (c i).mn)) (b + 1) ≤
                  (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
                    (fun i => (shortAt b (c i) (fun δ => st' (i :: δ))).mn) := by
                refine Finset.le_inf' _ _ fun i _ => ?_
                have hci := ih i (fun δ => st' (i :: δ)) fun p u' hp hu' =>
                  hst (i :: p) u' hp (by simpa [sub_cons] using hu')
                have hle := Finset.inf'_le (fun j : Fin (n + 1) => (c j).mn) (mem_univ i)
                exact le_trans (min_le_min_right (b + 1) hle) hci
              omega
        have hstop_ok : ∀ p u', f p = true → T0.sub p = some u' → b + 1 ≤ u'.mn := by
          intro p u' hfp hpu'
          have hpS : p ∈ stopSet L b T0 W θ := by simpa [f, stoppedFn] using hfp
          have hp_reg : p ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hpS).1
          have hp_mem : (p, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
            simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hp_reg
            obtain ⟨⟨q, k⟩, ⟨hq, rfl⟩, rfl⟩ := hp_reg; exact hq
          obtain ⟨sv', hsv', hmn', _⟩ := layoutT0_reg_spec hL T0.mx T0 le_rfl p hp_mem
          rw [hpu'] at hsv'; cases hsv'; omega
        have hsh_vs := hshort_sub (v ++ s) T0 su f hT0_vs hns_vs
        have hsu_node : ∃ c, su = .node c := by
          cases su with
          | leaf => simp at hmnsu
          | node c => exact ⟨c, rfl⟩
        obtain ⟨c, hc⟩ := hsu_node
        have hcap_eq : shortAt b su (fun δ => f ((v ++ s) ++ δ)) = PTree.cap (b + 1) su := by
          rw [hc]; simp only [shortAt, List.append_nil, show f (v ++ s) = true by simp [f, stoppedFn, hvS],
            ↓reduceIte]
        rw [hcap_eq] at hsh_vs
        have hsub_take : ∀ (p : Pos n) (k : ℕ) (T' s' : PTree n),
            T'.sub p = some s' → ∃ t0, T'.sub (p.take k) = some t0 := by
          intro p; induction p with
          | nil => intro k T' s' hsub; exact ⟨T', by simp⟩
          | cons i p ih =>
            intro k T' s' hsub
            cases k with
            | zero => exact ⟨T', by simp⟩
            | succ k =>
              cases T' with
              | leaf => simp [PTree.sub] at hsub
              | node ch =>
                rw [sub_cons] at hsub
                simpa [List.take_succ_cons, sub_cons] using ih k (ch i) s' hsub
        have hpre_sh : ∀ k < (v ++ s).length, ∀ t',
            (shortAt b T0 f).sub ((v ++ s).take k) = some t' → 2 ≤ t'.mn := by
          intro k hk t' ht'
          obtain ⟨t0, ht0⟩ := hsub_take (v ++ s) k T0 su hT0_vs
          have hns_k : ∀ j < ((v ++ s).take k).length, f (((v ++ s).take k).take j) = false := by
            intro j hj
            rw [List.length_take, min_eq_left hk.le] at hj
            rw [List.take_take, min_eq_left hj.le]
            exact hns_vs j (by omega)
          have hsh_k := hshort_sub ((v ++ s).take k) T0 t0 f ht0 hns_k
          rw [ht'] at hsh_k; cases hsh_k
          have ht0_mn : 2 ≤ t0.mn := hpre_vs k hk t0 ht0
          have hge := hmn_short_ge t0 (fun δ => f ((v ++ s).take k ++ δ)) fun p u' hp hu' =>
            hstop_ok ((v ++ s).take k ++ p) u' hp (by rw [sub_append _ _ ht0]; exact hu')
          omega
        have hact_sub := hprom_sub (v ++ s) (shortAt b T0 f) (PTree.cap (b + 1) su) st hsh_vs hpre_sh
        have hact_mn : b ≤ (promAt (PTree.cap (b + 1) su) (fun δ => st ((v ++ s) ++ δ))).mn := by
          have h1 := cap_mn_eq (b + 1) su (by omega)
          have h2 := promAt_mn_le (PTree.cap (b + 1) su) (fun δ => st ((v ++ s) ++ δ))
          omega
        exact tf_mem_sandB hd (by omega) (actT b T0 f st) σ ov hpa (v ++ s) hnu _ hact_sub hact_mn

end SandInvariance

/-! ## 3. Linear-in-`energy` `(Z4)` bounds on ALL of `dom L₀` -/

section LinearZ4

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Helper: `5 * D0.small hd ε ≤ 1 / 100` (actually `≤ 5 / (64 * 98 * 64)`). -/
lemma five_small_le : 5 * s₀ ≤ 1 / 100 := by
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hbeta : D0.beta hd ε ≤ 1 / 64 := by
    have h1 : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
    have h4 : D0.early hd ε ≤ (1 - CritFPTAS.thetaW d * Real.sqrt d) / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h5 : 0 ≤ CritFPTAS.thetaW d * Real.sqrt d :=
      mul_nonneg (CritFPTAS.thetaW_pos hd).le (Real.sqrt_nonneg _)
    linarith
  have hdef : s₀ = D0.beta hd ε / (64 * ((D0.cap hd ε : ℝ) + 1)) := rfl
  rw [hdef]
  have hle : D0.beta hd ε / (64 * ((D0.cap hd ε : ℝ) + 1)) ≤ (1 / 64) / (64 * 98) :=
    div_le_div₀ (by norm_num) hbeta (by positivity) (by linarith)
  norm_num at hle ⊢; linarith

include h in
/-- Helper: for any rate `lam` with `150 * s₀ ≤ lam * log d`,
`exp (30 * s₀) * d^{-lam} ≤ exp (-4 * lam * log d / 5)`. -/
lemma step_contraction_le_of_rate {lam : ℝ} (h150 : 150 * s₀ ≤ lam * Real.log d) :
    Real.exp (30 * s₀) * (d : ℝ) ^ (-lam) ≤ Real.exp (-(4 * lam * Real.log d) / 5) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpow : (d : ℝ) ^ (-lam) = Real.exp (-(lam * Real.log d)) := by
    rw [Real.rpow_def_of_pos hd0]; congr 1; ring
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs0 : 0 ≤ s₀ := (D0.small_pos hd h).le
  linarith

/-- Helper: `exp (30 * s₀) * d^{-dec} ≤ exp (-D0.beta hd ε / 5)`. -/
lemma step_contraction_le :
    Real.exp (30 * s₀) * (d : ℝ) ^ (-dec) ≤ Real.exp (-(D0.beta hd ε) / 5) := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  have h1 := step_contraction_le_of_rate hd ε h (lam := dec) (by linarith)
  rwa [show 4 * dec * Real.log d = D0.beta hd ε by linarith] at h1

include h in
/-- Helper: for any rate `lam` with `150 * s₀ ≤ lam * log d`,
`exp (60 * s₀ * L) * d^{-alphaK5T * L} ≤ d^{-(1 - lam / 2) * L}`. -/
lemma blkA_rate_le_of_rate {lam : ℝ} (h150 : 150 * s₀ ≤ lam * Real.log d) (L : ℕ) :
    Real.exp (12 * (5 * s₀) * (L : ℝ)) *
      dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (L : ℝ)) ≤
      dpow (d - 1) ((1 - lam / 2) * (L : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hcast : d - 1 + 1 = d := by omega
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  unfold dpow
  rw [hcast, Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hd0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have halpha : Real.log d * -(ConcreteCA1.L.alphaK5T d s₀ * (L : ℝ)) =
      -(L : ℝ) * Real.log d + s₀ / 4 * (L : ℝ) := by
    unfold ConcreteCA1.L.alphaK5T
    field_simp [hlog.ne']; ring
  have hrhs : Real.log d * -((1 - lam / 2) * (L : ℝ)) =
      -(L : ℝ) * Real.log d + (lam * Real.log d / 2) * (L : ℝ) := by ring
  rw [halpha, hrhs]
  have hs0 : 0 ≤ s₀ := (D0.small_pos hd h).le
  have hcoef : 12 * (5 * s₀) + s₀ / 4 ≤ lam * Real.log d / 2 := by linarith
  nlinarith only [hcoef, Nat.cast_nonneg (α := ℝ) L]

/-- Helper: `exp (60 * s₀ * L) * d^{-alphaK5T * L} ≤ d^{-(1 - dec / 2) * L}`. -/
lemma blkA_rate_le (L : ℕ) :
    Real.exp (12 * (5 * s₀) * (L : ℝ)) *
      dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (L : ℝ)) ≤
      dpow (d - 1) ((1 - dec / 2) * (L : ℝ)) := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  exact blkA_rate_le_of_rate hd ε h (by linarith) L

include hd in
/-- Monotonicity of `P8.energy` in the decay rate: `lam ≤ dec → energy lam S u ≤ energy dec S u`. -/
lemma energy_le_of_rate_le {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (S : Finset (Pos (d - 1))) (u : Pos (d - 1)) :
    P8.energy lam₁ S u ≤ P8.energy lam₂ S u := by
  have hd1 : (1 : ℝ) ≤ ((d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 + 1 by omega)
  unfold P8.energy
  refine Finset.sum_le_sum fun y _ => Real.rpow_le_rpow_of_exponent_le hd1 ?_
  have hnn : (0 : ℝ) ≤ ((y.length - u.length : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith only [hle, hnn]

attribute [local irreducible] D0.tube D0.envelope

set_option maxHeartbeats 3600000 in
/-- **Main linear-in-`energy` `(Z4)` theorem on ALL of `dom L₀` at any rate `lam ≤ dec`** with
`150 * s₀ ≤ lam * log d` (covers both `lam = dec` and `SCShortN_z8_slot`'s `ε_Z8`!):
At every active regular root `v` under `Sparse` (`energy dec S v ≤ 2`), for EVERY `w ∈ dom L₀`:
1. Every internal level `h = 0..Lblk` of `fullV h (z4f w (v ++ ·))` and `fullV h (f0 (v ++ ·))`
   lies in `InBall (d - 1) (5 * s₀)`.
2. Every internal level `k` (`p.length + k = Lblk`) satisfies:
   `‖fullV k (z4f w (v ++ p ++ ·)) - fullV k (f0 (v ++ p ++ ·))‖ ≤ (9 * s₀ / d) * energy lam S (v ++ p)`.
3. At the block root `v`: `‖z4f w v - f0 v‖ ≤ (9 * s₀ / d) * energy lam S v`. -/
theorem z4f_ball_and_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st σ : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let X := tf (promAt T0 st) σ ov
    let F := z4f Lblk bblk T0 f st ov σ
    ∀ v, isRegOf Lblk bblk T0 f v = true → P8.Active ov v →
      ‖F w v - (X v : ℂ)‖ ≤ (9 * s₀ / (d : ℝ)) * P8.energy lam S v ∧
      InBall (d - 1) (5 * s₀) (F w v) ∧
      ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ))) ∧
        InBall (d - 1) (4 * s₀) (fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))) ∧
        ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ)) -
          fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))‖ ≤
          (9 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) := by
  dsimp only
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have h4s : 4 * s₀ ≤ 1 / 100 := by linarith
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  set β : ℝ := 4 * lam * Real.log d
  have hβ0 : 0 < β := by positivity
  have hβ_le_beta : β ≤ D0.beta hd ε := by
    have h1 : dec * Real.log d = D0.beta hd ε / 4 := by
      unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
      field_simp [hlog.ne']
    have h2 : lam * Real.log d ≤ dec * Real.log d := mul_le_mul_of_nonneg_right hlam_le hlog.le
    dsimp only [β]; linarith
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set X := tf (promAt T0 st) σ ov
  set F := z4f Lblk bblk T0 f st ov σ
  have hs_lam : ∀ v, isRegOf Lblk bblk T0 f v = true → P8.energy lam S v ≤ 2 := fun v hv =>
    (energy_le_of_rate_le hd hlam_le S v).trans (hs v hv)
  -- Extract nearby real `t ∈ [0, 1]` with explicit `D0.tube` proximity
  have hwt_explicit : ∃ t₀ : ℝ, t₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖w - (t₀ : ℂ)‖ ≤ s₀ * (s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 / 100 := by
    obtain ⟨z0, ⟨t0, ht0a, ht0b, hz0⟩, hwz0⟩ := Metric.mem_thickening_iff.mp hw
    refine ⟨t0, ⟨ht0a, ht0b⟩, (norm_sub_le_norm_sub_add_norm_sub w z0 (t0 : ℂ)).trans ?_⟩
    rw [dist_eq_norm] at hwz0
    have h2t : ‖w - z0‖ + ‖z0 - (t0 : ℂ)‖ ≤ 2 * D0.tube hd ε h := by
      change ‖w - z0‖ < D0.tube hd ε h at hwz0
      change ‖z0 - (t0 : ℂ)‖ ≤ D0.tube hd ε h at hz0
      linarith
    refine h2t.trans ?_
    have he := D0.envelope_pos hd ε h
    have hr := (D0.activity hd ε h).choose_spec.1
    have h1 : (D0.activity hd ε h).choose * D0.envelope hd ε h ≤ s₀ := by
      have hact := altAgy.activity_le_small_div_envelope hd ε h
      rw [le_div_iff₀ (by positivity)] at hact; linarith
    have h2 : 2 * D0.tube hd ε h * D0.envelope hd ε h ≤ (D0.activity hd ε h).choose := by
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (D0.tube_le_act hd ε h) (by norm_num)) he.le) ?_
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (D0.auxPrice d s₀))]
    have h3 : 10 * ((d : ℝ) + 2) ^ (Lblk + 4) ≤ D0.envelope hd ε h * s₀ := by
      have hu := altAgy.reserve_le_envelope hd ε h
      have hb : 1 / s₀ * ((d : ℝ) + 2) ^ D0.padding hd ε ≤ D0.reserve hd ε h :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      have hh : Lblk + 4 + 2 ≤ D0.padding hd ε := by
        change D0.len d s₀ + 4 + 2 ≤ D0.sitePrice d s₀ + D0.buffer d s₀ + 4
        unfold D0.buffer D0.last Probe2Layout.Blast; omega
      calc 10 * ((d : ℝ) + 2) ^ (Lblk + 4)
          ≤ ((d : ℝ) + 2) ^ 2 * ((d : ℝ) + 2) ^ (Lblk + 4) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hd2]) (by positivity)
        _ ≤ ((d : ℝ) + 2) ^ D0.padding hd ε := by
            rw [← pow_add, Nat.add_comm 2]; exact pow_le_pow_right₀ (by linarith only [hd2]) hh
        _ = 1 / s₀ * ((d : ℝ) + 2) ^ D0.padding hd ε * s₀ := by field_simp [hs0_pos.ne']
        _ ≤ D0.envelope hd ε h * s₀ := mul_le_mul_of_nonneg_right (hb.trans hu) hs0_pos.le
    have hEq : 2 * D0.tube hd ε h * D0.envelope hd ε h ^ 2 ≤ s₀ := by
      nlinarith only [mul_le_mul_of_nonneg_right h2 he.le, h1]
    calc 2 * D0.tube hd ε h
        ≤ s₀ / D0.envelope hd ε h ^ 2 := (le_div_iff₀ (sq_pos_of_pos he)).mpr hEq
      _ = s₀ * (s₀ / (D0.envelope hd ε h * s₀)) ^ 2 := by field_simp [he.ne', hs0_pos.ne']
      _ ≤ s₀ * (s₀ / (10 * ((d : ℝ) + 2) ^ (Lblk + 4))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left hs0_pos.le (by positivity) h3) 2) hs0_pos.le
      _ = s₀ * (s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 / 100 := by
          have hne : ((d : ℝ) + 2) ^ (Lblk + 4) ≠ 0 := by positivity
          field_simp [hne]; ring
  obtain ⟨t, ht01, hwt⟩ := hwt_explicit
  -- `sandI d bblk` embeds into `InBall (d - 1) (4 * s₀)`
  have hsand_ball : ∀ y : ℝ, y ∈ SCAng.sandI (d - 1 + 1) bblk → InBall (d - 1) (4 * s₀) (y : ℂ) := by
    intro y hy
    have hwidth := sandI_width_of_k5_chain hd ε h y (by simpa [hcast] using hy)
    unfold InBall
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hcastR]
    have hpN : pN (d - 1) = 1 / (d : ℝ) := by simp [pN, hcast]
    rw [hpN, le_div_iff₀' hd0]
    exact hwidth
  have hsand_diff : ∀ y₁ y₂ : ℝ, y₁ ∈ SCAng.sandI (d - 1 + 1) bblk →
      y₂ ∈ SCAng.sandI (d - 1 + 1) bblk → |y₁ - y₂| ≤ 8 * s₀ / (d : ℝ) := by
    intro y₁ y₂ h1 h2
    have hw1 := sandI_width_of_k5_chain hd ε h y₁ (by simpa [hcast] using h1)
    have hw2 := sandI_width_of_k5_chain hd ε h y₂ (by simpa [hcast] using h2)
    rw [le_div_iff₀' hd0]
    have htri : |y₁ - y₂| ≤ |y₁ - 1 / (d : ℝ)| + |y₂ - 1 / (d : ℝ)| := by
      simpa [abs_sub_comm] using abs_sub_le y₁ (1 / (d : ℝ)) y₂
    nlinarith only [htri, hw1, hw2, hd0]
  -- Helper: `energy` sum over leaves of `PTree.full k`
  have henergy_leaves : ∀ (k : ℕ) (u : Pos (d - 1)),
      ∑ s ∈ leaves (PTree.full k : PTree (d - 1)), P8.energy lam S (u ++ s) ≤
        ((d : ℝ) ^ (1 - lam)) ^ k * P8.energy lam S u := by
    intro k
    induction k with
    | zero => intro u; simp [PTree.full, leaves]
    | succ k ih =>
      intro u
      have hsplit : ∑ s ∈ leaves (PTree.full (k + 1) : PTree (d - 1)), P8.energy lam S (u ++ s) =
          ∑ i : Fin (d - 1 + 1), ∑ s ∈ leaves (PTree.full k : PTree (d - 1)),
            P8.energy lam S ((u ++ [i]) ++ s) := by
        simp only [PTree.full, leaves]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun s _ => by simp [List.append_assoc]
        · intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨_, _, hc⟩ := Finset.mem_image.mp hx2
          exact hij (List.cons.inj hc).1.symm
      rw [hsplit]
      have hdown := P8.energy_down lam S u
      rw [hcastR] at hdown
      calc ∑ i : Fin (d - 1 + 1), ∑ s ∈ leaves (PTree.full k : PTree (d - 1)),
              P8.energy lam S ((u ++ [i]) ++ s)
          ≤ ∑ i : Fin (d - 1 + 1), (((d : ℝ) ^ (1 - lam)) ^ k * P8.energy lam S (u ++ [i])) :=
            Finset.sum_le_sum fun i _ => ih (u ++ [i])
        _ = ((d : ℝ) ^ (1 - lam)) ^ k * ∑ i : Fin (d - 1 + 1), P8.energy lam S (u ++ [i]) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((d : ℝ) ^ (1 - lam)) ^ k * ((d : ℝ) ^ (1 - lam) * P8.energy lam S u) :=
            mul_le_mul_of_nonneg_left hdown (by positivity)
        _ = ((d : ℝ) ^ (1 - lam)) ^ (k + 1) * P8.energy lam S u := by rw [pow_succ]; ring
  -- Contraction factor per level `γ := (exp (6 * (5 * s₀)) / d) * d^(1 - lam) = exp (30 * s₀) * d^{-lam} ≤ exp(-β/5) ≤ 1`
  have hγ_le : (Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (d : ℝ) ^ (1 - lam) ≤
      Real.exp (-β / 5) := by
    have hpow : (d : ℝ) ^ (1 - lam) = (d : ℝ) * (d : ℝ) ^ (-lam) := by
      rw [sub_eq_add_neg, Real.rpow_add hd0, Real.rpow_one]
    rw [hpow, div_mul_eq_mul_div, show Real.exp (6 * (5 * s₀)) * ((d : ℝ) * (d : ℝ) ^ (-lam)) / (d : ℝ) =
      Real.exp (30 * s₀) * (d : ℝ) ^ (-lam) by field_simp [hd0.ne']; ring]
    exact step_contraction_le_of_rate hd ε h h150
  have hγ_le1 : (Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (d : ℝ) ^ (1 - lam) ≤ 1 :=
    hγ_le.trans (Real.exp_le_one_iff.mpr (by linarith only [hβ0]))
  -- Helper: `fullV k` of real values equals `Complex.ofReal` of real `fullV k`
  have hfullV_ofReal : ∀ (k : ℕ) (g : Pos (d - 1) → ℝ),
      fullV (𝕜 := ℂ) k (fun δ => (g δ : ℂ)) = ((fullV (𝕜 := ℝ) k g : ℝ) : ℂ) := by
    intro k; induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g; simp only [fullV, ih, psiK]; push_cast; rfl
  -- Step 1: Real slice `F (t : ℂ)` stays in `sandI d bblk` and has `|F t v - X v| ≤ (8 * s₀ / d) * energy`
  have hreal_aux : ∀ (m0 : ℕ) (v : Pos (d - 1)), T0.mx - v.length ≤ m0 →
      isRegOf Lblk bblk T0 f v = true → P8.Active ov v →
      ∃ yv : ℝ, F (t : ℂ) v = (yv : ℂ) ∧ yv ∈ SCAng.sandI (d - 1 + 1) bblk ∧
        |yv - X v| ≤ (8 * s₀ / (d : ℝ)) * P8.energy lam S v ∧
        (∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          ∃ yu xu : ℝ,
            fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ)) = (yu : ℂ) ∧
            fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ)) = (xu : ℂ) ∧
            yu ∈ SCAng.sandI (d - 1 + 1) bblk ∧ xu ∈ SCAng.sandI (d - 1 + 1) bblk ∧
            |yu - xu| ≤ (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p)) := by
    intro m0
    induction m0 using Nat.strong_induction_on with
    | _ m0 ih =>
      intro v hvm hv ha
      have hnb : NotBelowOv ov v := fun a pa he hpre => ha a pa he hpre.1
      have hap : P8.Layout.Apart ov v := fun a pa he heq => ha a pa he (heq ▸ List.prefix_rfl)
      obtain ⟨hlen, hXrec, hFrec, hsh⟩ := shell_sandB hd' hL1 hb2 T0 W θ st σ ov hov v hv hnb hap
      -- Gather real shell values `ys` and `X (v ++ s)` for all `s.length = Lblk`
      have hshell_real : ∀ s : Pos (d - 1), s.length = Lblk →
          ∃ ys : ℝ, F (t : ℂ) (v ++ s) = (ys : ℂ) ∧
            ys ∈ SCAng.sandI (d - 1 + 1) bblk ∧
            X (v ++ s) ∈ SCAng.sandI (d - 1 + 1) bblk ∧
            |ys - X (v ++ s)| ≤ (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ s) := by
        intro s hsL
        obtain ⟨hnu, hcase⟩ := hsh s hsL
        rcases hcase with ⟨hreg, hne⟩ | ⟨hXs, y, hy, hFy, hy_or⟩
        · have hha' : P8.Active ov (v ++ s) := fun a pa he hpre => by
            by_cases hEq : a = v ++ s
            · exact hne a pa he hEq.symm
            · exact hnu a pa he ⟨hpre, hEq⟩
          have hlen' := (shell_sandB hd' hL1 hb2 T0 W θ st σ ov hov (v ++ s) hreg hnu hne).1
          have hlt : T0.mx - (v ++ s).length < m0 := by rw [List.length_append, hsL] at hlen' ⊢; omega
          obtain ⟨ys, hFys, hys_sand, hys_diff, h_int⟩ := ih _ hlt (v ++ s) le_rfl hreg hha'
          have hXs_sand : X (v ++ s) ∈ SCAng.sandI (d - 1 + 1) bblk := by
            obtain ⟨_, xu, _, hXu, _, hxu_sand, _⟩ := h_int Lblk [] (by simp)
            have hXeq : X (v ++ s) = fullV (𝕜 := ℝ) Lblk (fun δ => X ((v ++ s) ++ δ)) :=
              (shell_sandB hd' hL1 hb2 T0 W θ st σ ov hov (v ++ s) hreg hnu hne).2.1
            have h1 : fullV (𝕜 := ℂ) Lblk (fun δ => (X ((v ++ s) ++ [] ++ δ) : ℂ)) =
                ((X (v ++ s) : ℝ) : ℂ) := by
              rw [hXeq, ← hfullV_ofReal]; simp
            have h2 : X (v ++ s) = xu := Complex.ofReal_injective (h1.symm.trans hXu)
            rwa [h2]
          exact ⟨ys, hFys, hys_sand, hXs_sand, hys_diff⟩
        · refine ⟨y, hFy (t : ℂ), hy, hXs, ?_⟩
          rcases hy_or with rfl | hvS
          · rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (P8.energy_nn _ _ _)
          · have hE1 : 1 ≤ P8.energy lam S (v ++ s) := P8.energy_stop lam S hvS
            calc |y - X (v ++ s)| ≤ 8 * s₀ / (d : ℝ) := hsand_diff y _ hy hXs
              _ ≤ (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ s) :=
                  le_mul_of_one_le_right (by positivity) hE1
      choose ys hFys hys_sand hXs_sand hys_diff using fun s : {s : Pos (d - 1) // s.length = Lblk} =>
        hshell_real s.1 s.2
      let yExt : Pos (d - 1) → ℝ := fun s => if hs : s.length = Lblk then ys ⟨s, hs⟩ else pN (d - 1)
      let xExt : Pos (d - 1) → ℝ := fun s => if s.length = Lblk then X (v ++ s) else pN (d - 1)
      have hfull_eq_y : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ)) =
            ((fullV (𝕜 := ℝ) k (fun δ => yExt (p ++ δ)) : ℝ) : ℂ) := by
        intro k
        induction k with
        | zero =>
          intro p hp
          have hpL : p.length = Lblk := by omega
          simp only [fullV, List.append_nil, yExt, dif_pos hpL]
          exact hFys ⟨p, hpL⟩
        | succ k ihk =>
          intro p hp
          simp only [fullV]
          have hch : ∀ i : Fin (d - 1 + 1),
              fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ (i :: δ))) =
                ((fullV (𝕜 := ℝ) k (fun δ => yExt (p ++ (i :: δ))) : ℝ) : ℂ) := fun i => by
            simpa [List.append_assoc] using ihk (p ++ [i]) (by simp; omega)
          simp only [hch, psiK]; push_cast; rfl
      have hfull_eq_x : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ)) =
            ((fullV (𝕜 := ℝ) k (fun δ => xExt (p ++ δ)) : ℝ) : ℂ) := by
        intro k
        induction k with
        | zero =>
          intro p hp
          have hpL : p.length = Lblk := by omega
          simp only [fullV, List.append_nil, xExt, if_pos hpL]
        | succ k ihk =>
          intro p hp
          simp only [fullV]
          have hch : ∀ i : Fin (d - 1 + 1),
              fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ (i :: δ)) : ℂ)) =
                ((fullV (𝕜 := ℝ) k (fun δ => xExt (p ++ (i :: δ))) : ℝ) : ℂ) := fun i => by
            simpa [List.append_assoc] using ihk (p ++ [i]) (by simp; omega)
          simp only [hch, psiK]; push_cast; rfl
      have hint_sand : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          fullV (𝕜 := ℝ) k (fun δ => yExt (p ++ δ)) ∈ SCAng.sandI (d - 1 + 1) bblk ∧
          fullV (𝕜 := ℝ) k (fun δ => xExt (p ++ δ)) ∈ SCAng.sandI (d - 1 + 1) bblk := by
        intro k p hp
        constructor
        · refine fullV_mem_sandI hd' (by omega) k _ fun δ hδ => ?_
          have hlen' : (p ++ δ).length = Lblk := by simp [hδ]; omega
          simp only [yExt, dif_pos hlen']; exact hys_sand ⟨p ++ δ, hlen'⟩
        · refine fullV_mem_sandI hd' (by omega) k _ fun δ hδ => ?_
          have hlen' : (p ++ δ).length = Lblk := by simp [hδ]; omega
          simp only [xExt, if_pos hlen']; exact hXs_sand ⟨p ++ δ, hlen'⟩
      have hint_diff : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
          |fullV (𝕜 := ℝ) k (fun δ => yExt (p ++ δ)) - fullV (𝕜 := ℝ) k (fun δ => xExt (p ++ δ))| ≤
            (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) := by
        intro k p hp
        have hball : ∀ (r0 : ℕ) (q : Pos (d - 1)), q.length + r0 = k →
            InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) r0 (fun δ => F (t : ℂ) (v ++ p ++ (q ++ δ)))) ∧
            InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) r0 (fun δ => (X (v ++ p ++ (q ++ δ)) : ℂ))) := by
          intro r0 q hqr
          have hlen' : (p ++ q).length + r0 = Lblk := by simp; omega
          have h1 := hfull_eq_y r0 (p ++ q) hlen'
          have h2 := hfull_eq_x r0 (p ++ q) hlen'
          have hs' := hint_sand r0 (p ++ q) hlen'
          have h4to5 : ∀ z, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz =>
            hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
          have h1' : fullV (𝕜 := ℂ) r0 (fun δ => F (t : ℂ) (v ++ p ++ (q ++ δ))) =
              ((fullV (𝕜 := ℝ) r0 (fun δ => yExt (p ++ q ++ δ)) : ℝ) : ℂ) := by
            simpa [List.append_assoc] using h1
          have h2' : fullV (𝕜 := ℂ) r0 (fun δ => (X (v ++ p ++ (q ++ δ)) : ℂ)) =
              ((fullV (𝕜 := ℝ) r0 (fun δ => xExt (p ++ q ++ δ)) : ℝ) : ℂ) := by
            simpa [List.append_assoc] using h2
          rw [h1', h2']
          exact ⟨h4to5 _ (hsand_ball _ hs'.1), h4to5 _ (hsand_ball _ hs'.2)⟩
        have hlip := fullV_lip_ball hd' (by linarith : 0 ≤ 5 * s₀) h5s k
          (fun δ => F (t : ℂ) (v ++ p ++ δ)) (fun δ => (X (v ++ p ++ δ) : ℂ)) hball
        rw [hfull_eq_y k p hp, hfull_eq_x k p hp, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, hcastR] at hlip
        have hsum_leaf : ∑ δ ∈ leaves (PTree.full k : PTree (d - 1)),
            ‖F (t : ℂ) (v ++ p ++ δ) - (X (v ++ p ++ δ) : ℂ)‖ ≤
            (8 * s₀ / (d : ℝ)) * (((d : ℝ) ^ (1 - lam)) ^ k * P8.energy lam S (v ++ p)) := by
          calc ∑ δ ∈ leaves (PTree.full k : PTree (d - 1)),
                  ‖F (t : ℂ) (v ++ p ++ δ) - (X (v ++ p ++ δ) : ℂ)‖
              ≤ ∑ δ ∈ leaves (PTree.full k : PTree (d - 1)),
                  ((8 * s₀ / (d : ℝ)) * P8.energy lam S ((v ++ p) ++ δ)) := by
                refine Finset.sum_le_sum fun δ hδ => ?_
                have hδk : δ.length = k := (SC.Proj.mem_leaves_full k δ).mp hδ
                have hpδL : (p ++ δ).length = Lblk := by simp [hδk]; omega
                rw [List.append_assoc, hFys ⟨p ++ δ, hpδL⟩, ← Complex.ofReal_sub,
                  Complex.norm_real, Real.norm_eq_abs]
                exact hys_diff ⟨p ++ δ, hpδL⟩
            _ = (8 * s₀ / (d : ℝ)) * ∑ δ ∈ leaves (PTree.full k : PTree (d - 1)),
                  P8.energy lam S ((v ++ p) ++ δ) := (Finset.mul_sum _ _ _).symm
            _ ≤ (8 * s₀ / (d : ℝ)) * (((d : ℝ) ^ (1 - lam)) ^ k * P8.energy lam S (v ++ p)) :=
                mul_le_mul_of_nonneg_left (henergy_leaves k (v ++ p)) (by positivity)
        have hpow_le : ((Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (d : ℝ) ^ (1 - lam)) ^ k ≤ 1 :=
          pow_le_one₀ (by positivity) hγ_le1
        calc |fullV (𝕜 := ℝ) k (fun δ => yExt (p ++ δ)) - fullV (𝕜 := ℝ) k (fun δ => xExt (p ++ δ))|
            ≤ (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ k *
                ((8 * s₀ / (d : ℝ)) * (((d : ℝ) ^ (1 - lam)) ^ k * P8.energy lam S (v ++ p))) :=
              hlip.trans (mul_le_mul_of_nonneg_left hsum_leaf (by positivity))
          _ = (((Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (d : ℝ) ^ (1 - lam)) ^ k) *
                ((8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p)) := by rw [mul_pow]; ring
          _ ≤ 1 * ((8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p)) :=
              mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (by positivity) (P8.energy_nn _ _ _))
          _ = (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) := one_mul _
      -- Root value `yv = X v + t * (fullV Lblk yExt - X v)`
      have hX_top : fullV (𝕜 := ℝ) Lblk (fun δ => xExt ([] ++ δ)) = X v := by
        have hXrec' : X v = fullV (𝕜 := ℝ) Lblk (fun δ => X (v ++ δ)) := hXrec
        rw [hXrec']
        have h1 := hfull_eq_x Lblk [] (by simp)
        have h2 : fullV (𝕜 := ℂ) Lblk (fun δ => (X (v ++ [] ++ δ) : ℂ)) =
            ((fullV (𝕜 := ℝ) Lblk (fun δ => X (v ++ δ)) : ℝ) : ℂ) := by
          rw [← hfullV_ofReal]; simp
        exact Complex.ofReal_injective (h1.symm.trans h2)
      set yTop := fullV (𝕜 := ℝ) Lblk (fun δ => yExt ([] ++ δ))
      have hyTop_sand : yTop ∈ SCAng.sandI (d - 1 + 1) bblk := (hint_sand Lblk [] (by simp)).1
      have hXv_sand : X v ∈ SCAng.sandI (d - 1 + 1) bblk := hX_top ▸ (hint_sand Lblk [] (by simp)).2
      have htop_diff : |yTop - X v| ≤ (8 * s₀ / (d : ℝ)) * P8.energy lam S v := by
        have h1 := hint_diff Lblk [] (by simp)
        rw [hX_top, List.append_nil] at h1
        exact h1
      set yv := X v + t * (yTop - X v)
      have hFyv : F (t : ℂ) v = (yv : ℂ) := by
        have hFrec' : F (t : ℂ) v = (X v : ℂ) + (t : ℂ) * (fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)) - (X v : ℂ)) :=
          hFrec (t : ℂ)
        rw [hFrec']
        have h1 := hfull_eq_y Lblk [] (by simp)
        simp only [List.append_nil] at h1
        rw [h1]
        unfold yv yTop; simp only [List.nil_append]; push_cast; rfl
      refine ⟨yv, hFyv, sandI_convex bblk hXv_sand hyTop_sand ht01, ?_, fun k p hp => ?_⟩
      · have hsub : yv - X v = t * (yTop - X v) := by unfold yv; ring
        rw [hsub, abs_mul, abs_of_nonneg ht01.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht01.2).trans htop_diff
      · exact ⟨fullV (𝕜 := ℝ) k (fun δ => yExt (p ++ δ)), fullV (𝕜 := ℝ) k (fun δ => xExt (p ++ δ)),
          hfull_eq_y k p hp, hfull_eq_x k p hp, (hint_sand k p hp).1, (hint_sand k p hp).2,
          hint_diff k p hp⟩
  -- Step 2: Complex-to-real perturbation `‖F w v - F (t : ℂ) v‖ ≤ Mw * energy` with `Mw * 2 * d^L ≤ s₀ / d`
  have hβ_small : β ≤ 1 / 64 := by
    have h1 : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
    have h4 : D0.early hd ε ≤ (1 - CritFPTAS.thetaW d * Real.sqrt d) / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h5 : 0 ≤ CritFPTAS.thetaW d * Real.sqrt d :=
      mul_nonneg (CritFPTAS.thetaW_pos hd).le (Real.sqrt_nonneg _)
    linarith only [hβ_le_beta, h1, h4, h5]
  set Mw : ℝ := ‖w - (t : ℂ)‖ * (160 * s₀ / ((d : ℝ) * β))
  have hMw_nn : 0 ≤ Mw := by positivity
  have hs0_div_β : s₀ / β ≤ 1 / 488 := by
    rw [div_le_div_iff₀ hβ0 (by norm_num : (0 : ℝ) < 488)]
    dsimp only [β]
    linarith only [h150, hs0_pos]
  have hs0_le1 : s₀ ≤ 1 := by linarith [h5s]
  have hdpow_le : (d : ℝ) ^ Lblk ≤ ((d : ℝ) + 2) ^ (Lblk + 4) := by
    calc (d : ℝ) ^ Lblk ≤ ((d : ℝ) + 2) ^ Lblk := pow_le_pow_left₀ hd0.le (by linarith) Lblk
      _ ≤ ((d : ℝ) + 2) ^ (Lblk + 4) := pow_le_pow_right₀ (by linarith) (by omega)
  have h1_le_den : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ (Lblk + 4) := one_le_pow₀ (by linarith)
  have hMw_dom : Mw * (2 * (d : ℝ) ^ Lblk) ≤ s₀ / (d : ℝ) := by
    have hwt_mul : ‖w - (t : ℂ)‖ * (2 * (d : ℝ) ^ Lblk) ≤ s₀ / 50 := by
      have hsq : (s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 * (d : ℝ) ^ Lblk ≤ 1 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
        have hs2 : s₀ ^ 2 ≤ 1 := by nlinarith only [hs0_pos, hs0_le1]
        have hsq_den : ((d : ℝ) + 2) ^ (Lblk + 4) ≤ (((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 := by
          nlinarith only [h1_le_den]
        calc s₀ ^ 2 * (d : ℝ) ^ Lblk ≤ 1 * ((d : ℝ) + 2) ^ (Lblk + 4) :=
              mul_le_mul hs2 hdpow_le (by positivity) zero_le_one
          _ ≤ (((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 := by linarith only [hsq_den]
      calc ‖w - (t : ℂ)‖ * (2 * (d : ℝ) ^ Lblk)
          ≤ (s₀ * (s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 / 100) * (2 * (d : ℝ) ^ Lblk) :=
            mul_le_mul_of_nonneg_right hwt (by positivity)
        _ = (s₀ / 50) * ((s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 * (d : ℝ) ^ Lblk) := by ring
        _ ≤ (s₀ / 50) * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = s₀ / 50 := mul_one _
    calc Mw * (2 * (d : ℝ) ^ Lblk)
        = (‖w - (t : ℂ)‖ * (2 * (d : ℝ) ^ Lblk)) * (160 / β) * (s₀ / (d : ℝ)) := by
          unfold Mw; ring
      _ ≤ (s₀ / 50) * (160 / β) * (s₀ / (d : ℝ)) := by
          gcongr
      _ = (160 / 50) * (s₀ / β) * (s₀ / (d : ℝ)) := by ring
      _ ≤ (160 / 50) * (1 / 488) * (s₀ / (d : ℝ)) := by gcongr
      _ ≤ 1 * (s₀ / (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
      _ = s₀ / (d : ℝ) := one_mul _
  have hMw_le : Mw ≤ s₀ / (d : ℝ) := by
    have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) ^ Lblk := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ Lblk := one_le_pow₀ (by linarith)
      linarith
    exact (le_mul_of_one_le_right hMw_nn h2d).trans hMw_dom
  have hwt_tiny : ‖w - (t : ℂ)‖ ≤ β / 1000 := by
    have hden1 : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ (Lblk + 4) := h1_le_den
    have hq0 : 0 ≤ s₀ / ((d : ℝ) + 2) ^ (Lblk + 4) := div_nonneg hs0_pos.le (by positivity)
    have hq1 : s₀ / ((d : ℝ) + 2) ^ (Lblk + 4) ≤ 1 := (div_le_one (by positivity)).mpr (hs0_le1.trans hden1)
    have hsq1 : (s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
    have hs_β : s₀ ≤ β / 488 :=
      (div_le_iff₀ hβ0).mp hs0_div_β |>.trans_eq (by ring)
    calc ‖w - (t : ℂ)‖ ≤ s₀ * (s₀ / ((d : ℝ) + 2) ^ (Lblk + 4)) ^ 2 / 100 := hwt
      _ ≤ s₀ * 1 / 100 := by gcongr
      _ ≤ (β / 488) / 100 := by linarith only [hs_β]
      _ ≤ β / 1000 := by linarith only [hβ0]
  have hw_contr : ‖w‖ * Real.exp (-β / 5) ^ Lblk ≤ 1 - β / 20 := by
    have hwnorm : ‖w‖ ≤ 1 + β / 1000 := by
      have htri := norm_add_le (t : ℂ) (w - (t : ℂ))
      rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht01.1] at htri
      linarith only [htri, ht01.2, hwt_tiny]
    have hexp_one : Real.exp (-β / 5) ≤ 1 - β / 6 := by
      have hpos : 0 < Real.exp (β / 5) := Real.exp_pos _
      have hge : 1 + β / 5 ≤ Real.exp (β / 5) := by
        linarith [Real.add_one_le_exp (β / 5)]
      rw [show -β / 5 = -(β / 5) by ring, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀ hpos]
      have hprod : (1 - β / 6) * (1 + β / 5) ≥ 1 := by
        nlinarith only [hβ0, hβ_small]
      have hmul : (1 - β / 6) * (1 + β / 5) ≤ (1 - β / 6) * Real.exp (β / 5) :=
        mul_le_mul_of_nonneg_left hge (by linarith only [hβ_small])
      linarith only [hprod, hmul]
    have hexp_L : Real.exp (-β / 5) ^ Lblk ≤ Real.exp (-β / 5) := by
      have hle1 : Real.exp (-β / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-β / 5) ^ Lblk
          ≤ Real.exp (-β / 5) ^ 1 := pow_le_pow_of_le_one (Real.exp_pos _).le hle1 hL1
        _ = Real.exp (-β / 5) := pow_one _
    calc ‖w‖ * Real.exp (-β / 5) ^ Lblk
        ≤ (1 + β / 1000) * (1 - β / 6) :=
          mul_le_mul hwnorm (hexp_L.trans hexp_one) (by positivity) (by positivity)
      _ ≤ 1 - β / 20 := by nlinarith only [hβ0, hβ_small]
  -- Helper: `energy lam S (v ++ p) ≤ d ^ p.length * energy lam S v`
  have henergy_child : ∀ (u p : Pos (d - 1)),
      P8.energy lam S (u ++ p) ≤ (d : ℝ) ^ p.length * P8.energy lam S u := by
    intro u p
    induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p i ih =>
      rw [List.length_append, List.length_singleton, pow_succ, ← List.append_assoc]
      have hdown := P8.energy_down lam S (u ++ p)
      rw [hcastR] at hdown
      have hsingle : P8.energy lam S ((u ++ p) ++ [i]) ≤
          ∑ j : Fin (d - 1 + 1), P8.energy lam S ((u ++ p) ++ [j]) :=
        Finset.single_le_sum (f := fun j : Fin (d - 1 + 1) => P8.energy lam S ((u ++ p) ++ [j]))
          (fun _ _ => P8.energy_nn _ _ _) (mem_univ i)
      have hdr : (d : ℝ) ^ (1 - lam) ≤ (d : ℝ) := by
        calc (d : ℝ) ^ (1 - lam) ≤ (d : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (d : ℝ) := Real.rpow_one _
      have hstep : P8.energy lam S ((u ++ p) ++ [i]) ≤ (d : ℝ) * P8.energy lam S (u ++ p) :=
        hsingle.trans (hdown.trans (mul_le_mul_of_nonneg_right hdr (P8.energy_nn _ _ _)))
      calc P8.energy lam S ((u ++ p) ++ [i])
          ≤ (d : ℝ) * P8.energy lam S (u ++ p) := hstep
        _ ≤ (d : ℝ) * ((d : ℝ) ^ p.length * P8.energy lam S u) :=
            mul_le_mul_of_nonneg_left ih hd0.le
        _ = (d : ℝ) ^ p.length * (d : ℝ) * P8.energy lam S u := by ring
  set γc : ℝ := (Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (d : ℝ) ^ (1 - lam)
  have hγc0 : 0 ≤ γc := by positivity
  -- Outer induction on `T0.mx - v.length`: complex-to-real bound + ball containment at all internal levels
  have hcomplex_aux : ∀ (m0 : ℕ) (v : Pos (d - 1)), T0.mx - v.length ≤ m0 →
      isRegOf Lblk bblk T0 f v = true → P8.Active ov v →
      ‖F w v - F (t : ℂ) v‖ ≤ Mw * P8.energy lam S v ∧
      ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ))) ∧
        ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ)) -
          fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ))‖ ≤
          γc ^ k * Mw * P8.energy lam S (v ++ p) := by
    intro m0
    induction m0 using Nat.strong_induction_on with
    | _ m0 ih =>
      intro v hvm hv ha
      have hnb : NotBelowOv ov v := fun a pa he hpre => ha a pa he hpre.1
      have hap : P8.Layout.Apart ov v := fun a pa he heq => ha a pa he (heq ▸ List.prefix_rfl)
      obtain ⟨hlen, hXrec, hFrec, hsh⟩ := shell_sandB hd' hL1 hb2 T0 W θ st σ ov hov v hv hnb hap
      obtain ⟨yv, hFyv, hyv_sand, hyv_diff, hreal_int⟩ := hreal_aux m0 v hvm hv ha
      -- Inner induction on height `k = 0..Lblk` inside block `v`
      have hinner : ∀ k : ℕ, k ≤ Lblk → ∀ p : Pos (d - 1), p.length + k = Lblk →
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ))) ∧
          ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ)) -
            fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ))‖ ≤
            γc ^ k * Mw * P8.energy lam S (v ++ p) := by
        intro k
        induction k with
        | zero =>
          intro _ p hp
          have hpL : p.length = Lblk := by omega
          simp only [fullV, List.append_nil, pow_zero, one_mul]
          obtain ⟨yu, _, hFtu, _, hyu_sand, _, _⟩ := hreal_int 0 p hp
          simp only [fullV, List.append_nil] at hFtu
          have hball_t : InBall (d - 1) (4 * s₀) (F (t : ℂ) (v ++ p)) := by
            rw [hFtu]; exact hsand_ball yu hyu_sand
          have hdiff_p : ‖F w (v ++ p) - F (t : ℂ) (v ++ p)‖ ≤ Mw * P8.energy lam S (v ++ p) := by
            obtain ⟨hnu, hcase⟩ := hsh p hpL
            rcases hcase with ⟨hreg, hne⟩ | ⟨_, y, _, hFy, _⟩
            · have hha' : P8.Active ov (v ++ p) := fun a pa he hpre => by
                by_cases hEq : a = v ++ p
                · exact hne a pa he hEq.symm
                · exact hnu a pa he ⟨hpre, hEq⟩
              have hlen' := (shell_sandB hd' hL1 hb2 T0 W θ st σ ov hov (v ++ p) hreg hnu hne).1
              have hlt : T0.mx - (v ++ p).length < m0 := by
                rw [List.length_append, hpL] at hlen' ⊢; omega
              exact (ih _ hlt (v ++ p) le_rfl hreg hha').1
            · have hFw : F w (v ++ p) = (y : ℂ) := hFy w
              have hFt : F (t : ℂ) (v ++ p) = (y : ℂ) := hFy (t : ℂ)
              rw [hFw, hFt, sub_self, norm_zero]
              exact mul_nonneg hMw_nn (P8.energy_nn _ _ _)
          have hEv_le : P8.energy lam S (v ++ p) ≤ 2 * (d : ℝ) ^ Lblk := by
            calc P8.energy lam S (v ++ p) ≤ (d : ℝ) ^ p.length * P8.energy lam S v := henergy_child v p
              _ = (d : ℝ) ^ Lblk * P8.energy lam S v := by rw [hpL]
              _ ≤ (d : ℝ) ^ Lblk * 2 := mul_le_mul_of_nonneg_left (hs_lam v hv) (by positivity)
              _ = 2 * (d : ℝ) ^ Lblk := by ring
          have hsmall : ‖F w (v ++ p) - F (t : ℂ) (v ++ p)‖ ≤ s₀ / (d : ℝ) :=
            hdiff_p.trans ((mul_le_mul_of_nonneg_left hEv_le hMw_nn).trans hMw_dom)
          refine ⟨?_, hdiff_p⟩
          unfold InBall at hball_t ⊢
          rw [hcastR] at hball_t ⊢
          calc ‖F w (v ++ p) - ((pN (d - 1) : ℝ) : ℂ)‖
              ≤ ‖F w (v ++ p) - F (t : ℂ) (v ++ p)‖ + ‖F (t : ℂ) (v ++ p) - ((pN (d - 1) : ℝ) : ℂ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ s₀ / (d : ℝ) + 4 * s₀ / (d : ℝ) := add_le_add hsmall hball_t
            _ = 5 * s₀ / (d : ℝ) := by ring
        | succ k ihk =>
          intro hk p hp
          have hch_w : ∀ i : Fin (d - 1 + 1),
              InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ (i :: δ)))) := fun i => by
            simpa [List.append_assoc] using (ihk (by omega) (p ++ [i]) (by simp; omega)).1
          have hch_t : ∀ i : Fin (d - 1 + 1),
              InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ (i :: δ)))) := fun i => by
            obtain ⟨yu, _, hFtu, _, hyu_sand, _, _⟩ := hreal_int k (p ++ [i]) (by simp; omega)
            have h4 : InBall (d - 1) (4 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ (p ++ [i]) ++ δ))) :=
              hFtu.symm ▸ hsand_ball yu hyu_sand
            have h5 : InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ (p ++ [i]) ++ δ))) :=
              h4.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
            simpa [List.append_assoc] using h5
          have hlip := psiK_lip_ball hd' (by linarith : 0 ≤ 5 * s₀) h5s _ _ hch_w hch_t
          rw [hcastR] at hlip
          have hch_diff : ∀ i : Fin (d - 1 + 1),
              ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ (i :: δ))) -
                fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ (i :: δ)))‖ ≤
                γc ^ k * Mw * P8.energy lam S ((v ++ p) ++ [i]) := fun i => by
            simpa [List.append_assoc] using (ihk (by omega) (p ++ [i]) (by simp; omega)).2
          have hdown := P8.energy_down lam S (v ++ p)
          rw [hcastR] at hdown
          have hdiff_succ :
              ‖fullV (𝕜 := ℂ) (k + 1) (fun δ => F w (v ++ p ++ δ)) -
                fullV (𝕜 := ℂ) (k + 1) (fun δ => F (t : ℂ) (v ++ p ++ δ))‖ ≤
                γc ^ (k + 1) * Mw * P8.energy lam S (v ++ p) := by
            calc ‖fullV (𝕜 := ℂ) (k + 1) (fun δ => F w (v ++ p ++ δ)) -
                  fullV (𝕜 := ℂ) (k + 1) (fun δ => F (t : ℂ) (v ++ p ++ δ))‖
                ≤ (Real.exp (6 * (5 * s₀)) / (d : ℝ)) *
                    ∑ i : Fin (d - 1 + 1),
                      ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ (i :: δ))) -
                        fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ (i :: δ)))‖ := hlip
              _ ≤ (Real.exp (6 * (5 * s₀)) / (d : ℝ)) *
                    ∑ i : Fin (d - 1 + 1), (γc ^ k * Mw * P8.energy lam S ((v ++ p) ++ [i])) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hch_diff i) (by positivity)
              _ = (Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (γc ^ k * Mw) *
                    ∑ i : Fin (d - 1 + 1), P8.energy lam S ((v ++ p) ++ [i]) := by
                  rw [← Finset.mul_sum]; ring
              _ ≤ (Real.exp (6 * (5 * s₀)) / (d : ℝ)) * (γc ^ k * Mw) *
                    ((d : ℝ) ^ (1 - lam) * P8.energy lam S (v ++ p)) :=
                  mul_le_mul_of_nonneg_left hdown (by positivity)
              _ = γc ^ (k + 1) * Mw * P8.energy lam S (v ++ p) := by
                  unfold γc; rw [pow_succ']; ring
          -- Ball containment via `F t ∈ D_{4*s₀}` + `γc^(k+1) * Mw * energy ≤ s₀ / d`
          obtain ⟨yu, _, hFtu, _, hyu_sand, _, _⟩ := hreal_int (k + 1) p hp
          have hball_t : InBall (d - 1) (4 * s₀) (fullV (𝕜 := ℂ) (k + 1) (fun δ => F (t : ℂ) (v ++ p ++ δ))) :=
            hFtu.symm ▸ hsand_ball yu hyu_sand
          have hEv_le : P8.energy lam S (v ++ p) ≤ 2 * (d : ℝ) ^ Lblk := by
            have hpow_le : (d : ℝ) ^ p.length ≤ (d : ℝ) ^ Lblk :=
              pow_le_pow_right₀ (by linarith) (by omega)
            calc P8.energy lam S (v ++ p) ≤ (d : ℝ) ^ p.length * P8.energy lam S v := henergy_child v p
              _ ≤ (d : ℝ) ^ Lblk * 2 := mul_le_mul hpow_le (hs_lam v hv) (P8.energy_nn _ _ _) (by positivity)
              _ = 2 * (d : ℝ) ^ Lblk := by ring
          have hγp1 : γc ^ (k + 1) ≤ 1 := pow_le_one₀ hγc0 hγ_le1
          have hEup0 := P8.energy_nn lam S (v ++ p)
          have hsmall : ‖fullV (𝕜 := ℂ) (k + 1) (fun δ => F w (v ++ p ++ δ)) -
              fullV (𝕜 := ℂ) (k + 1) (fun δ => F (t : ℂ) (v ++ p ++ δ))‖ ≤ s₀ / (d : ℝ) := by
            calc _ ≤ γc ^ (k + 1) * Mw * P8.energy lam S (v ++ p) := hdiff_succ
              _ ≤ 1 * Mw * (2 * (d : ℝ) ^ Lblk) := by
                  gcongr
              _ = Mw * (2 * (d : ℝ) ^ Lblk) := by ring
              _ ≤ s₀ / (d : ℝ) := hMw_dom
          refine ⟨?_, hdiff_succ⟩
          unfold InBall at hball_t ⊢
          rw [hcastR] at hball_t ⊢
          calc ‖fullV (𝕜 := ℂ) (k + 1) (fun δ => F w (v ++ p ++ δ)) - ((pN (d - 1) : ℝ) : ℂ)‖
              ≤ ‖fullV (𝕜 := ℂ) (k + 1) (fun δ => F w (v ++ p ++ δ)) -
                  fullV (𝕜 := ℂ) (k + 1) (fun δ => F (t : ℂ) (v ++ p ++ δ))‖ +
                ‖fullV (𝕜 := ℂ) (k + 1) (fun δ => F (t : ℂ) (v ++ p ++ δ)) - ((pN (d - 1) : ℝ) : ℂ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ s₀ / (d : ℝ) + 4 * s₀ / (d : ℝ) := add_le_add hsmall hball_t
            _ = 5 * s₀ / (d : ℝ) := by ring
      -- Root recursion `F w v - F t v = (w - t) * (F_t - X v) + w * (F_w - F_t)`
      have htop_w := (hinner Lblk le_rfl [] (by simp)).2
      simp only [List.append_nil] at htop_w
      obtain ⟨yTop, xTop, hFt_top, hX_top, _, _, htop_real_diff⟩ := hreal_int Lblk [] (by simp)
      simp only [List.append_nil] at hFt_top hX_top htop_real_diff
      have hXv_eq : (X v : ℂ) = (xTop : ℂ) := by
        have hXrec' : X v = fullV (𝕜 := ℝ) Lblk (fun δ => X (v ++ δ)) := hXrec
        rw [hXrec', ← hfullV_ofReal]; exact hX_top
      have hsplit : F w v - F (t : ℂ) v =
          (w - (t : ℂ)) * (fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)) - (X v : ℂ)) +
          w * (fullV (𝕜 := ℂ) Lblk (fun δ => F w (v ++ δ)) -
            fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ))) := by
        have hFw : F w v = (X v : ℂ) + w * (fullV (𝕜 := ℂ) Lblk (fun δ => F w (v ++ δ)) - (X v : ℂ)) := hFrec w
        have hFt : F (t : ℂ) v = (X v : ℂ) + (t : ℂ) * (fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)) - (X v : ℂ)) := hFrec (t : ℂ)
        rw [hFw, hFt]; ring
      have ht1 : ‖(w - (t : ℂ)) * (fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)) - (X v : ℂ))‖ ≤
          (β / 20) * Mw * P8.energy lam S v := by
        rw [norm_mul, hFt_top, hXv_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        calc ‖w - (t : ℂ)‖ * |yTop - xTop|
            ≤ ‖w - (t : ℂ)‖ * ((8 * s₀ / (d : ℝ)) * P8.energy lam S v) :=
              mul_le_mul_of_nonneg_left htop_real_diff (norm_nonneg _)
          _ = (β / 20) * Mw * P8.energy lam S v := by
              unfold Mw; field_simp [hβ0.ne', hd0.ne']; ring
      have ht2 : ‖w * (fullV (𝕜 := ℂ) Lblk (fun δ => F w (v ++ δ)) -
            fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)))‖ ≤
          (1 - β / 20) * Mw * P8.energy lam S v := by
        rw [norm_mul]
        have hγL : γc ^ Lblk ≤ Real.exp (-β / 5) ^ Lblk :=
          pow_le_pow_left₀ hγc0 hγ_le Lblk
        have hEv0 := P8.energy_nn lam S v
        calc ‖w‖ * ‖fullV (𝕜 := ℂ) Lblk (fun δ => F w (v ++ δ)) -
              fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ))‖
            ≤ ‖w‖ * (γc ^ Lblk * Mw * P8.energy lam S v) :=
              mul_le_mul_of_nonneg_left htop_w (norm_nonneg _)
          _ ≤ ‖w‖ * (Real.exp (-β / 5) ^ Lblk * Mw * P8.energy lam S v) := by
              gcongr
          _ = (‖w‖ * Real.exp (-β / 5) ^ Lblk) * Mw * P8.energy lam S v := by ring
          _ ≤ (1 - β / 20) * Mw * P8.energy lam S v := by
              gcongr
      refine ⟨?_, fun k p hp => hinner k (by omega) p hp⟩
      rw [hsplit]
      calc ‖(w - (t : ℂ)) * (fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)) - (X v : ℂ)) +
            w * (fullV (𝕜 := ℂ) Lblk (fun δ => F w (v ++ δ)) -
              fullV (𝕜 := ℂ) Lblk (fun δ => F (t : ℂ) (v ++ δ)))‖
          ≤ (β / 20) * Mw * P8.energy lam S v +
              (1 - β / 20) * Mw * P8.energy lam S v :=
            (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = Mw * P8.energy lam S v := by ring
  -- Combine Step 1 and Step 2 for every active regular `v`
  intro v hv ha
  obtain ⟨yv, hFyv, hyv_sand, hyv_diff, hreal_int⟩ := hreal_aux (T0.mx - v.length) v le_rfl hv ha
  obtain ⟨hcv, hc_int⟩ := hcomplex_aux (T0.mx - v.length) v le_rfl hv ha
  have hroot_diff : ‖F w v - (X v : ℂ)‖ ≤ (9 * s₀ / (d : ℝ)) * P8.energy lam S v := by
    have h2 : ‖F (t : ℂ) v - (X v : ℂ)‖ ≤ (8 * s₀ / (d : ℝ)) * P8.energy lam S v := by
      rw [hFyv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hyv_diff
    calc ‖F w v - (X v : ℂ)‖
        ≤ ‖F w v - F (t : ℂ) v‖ + ‖F (t : ℂ) v - (X v : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Mw * P8.energy lam S v + (8 * s₀ / (d : ℝ)) * P8.energy lam S v :=
          add_le_add hcv h2
      _ ≤ (s₀ / (d : ℝ)) * P8.energy lam S v + (8 * s₀ / (d : ℝ)) * P8.energy lam S v :=
          add_le_add (mul_le_mul_of_nonneg_right hMw_le (P8.energy_nn _ _ _)) le_rfl
      _ = (9 * s₀ / (d : ℝ)) * P8.energy lam S v := by ring
  have hroot_ball : InBall (d - 1) (5 * s₀) (F w v) := by
    have hball_t : InBall (d - 1) (4 * s₀) (F (t : ℂ) v) := hFyv.symm ▸ hsand_ball yv hyv_sand
    have h2 : P8.energy lam S v ≤ 2 * (d : ℝ) ^ Lblk := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ Lblk := one_le_pow₀ (by linarith)
      linarith [hs_lam v hv]
    have hsmall : ‖F w v - F (t : ℂ) v‖ ≤ s₀ / (d : ℝ) :=
      hcv.trans ((mul_le_mul_of_nonneg_left h2 hMw_nn).trans hMw_dom)
    unfold InBall at hball_t ⊢
    rw [hcastR] at hball_t ⊢
    calc ‖F w v - ((pN (d - 1) : ℝ) : ℂ)‖
        ≤ ‖F w v - F (t : ℂ) v‖ + ‖F (t : ℂ) v - ((pN (d - 1) : ℝ) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ s₀ / (d : ℝ) + 4 * s₀ / (d : ℝ) := add_le_add hsmall hball_t
      _ = 5 * s₀ / (d : ℝ) := by ring
  refine ⟨hroot_diff, hroot_ball, fun k p hp => ?_⟩
  obtain ⟨hball_w, hcw⟩ := hc_int k p hp
  obtain ⟨yu, xu, hFtu, hXu, _, hxu_sand, hdiff_u⟩ := hreal_int k p hp
  have hγk : γc ^ k ≤ 1 := pow_le_one₀ hγc0 hγ_le1
  have hEup0 := P8.energy_nn lam S (v ++ p)
  have h2u : ‖fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ)) -
      fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))‖ ≤
      (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) := by
    rw [hFtu, hXu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hdiff_u
  refine ⟨hball_w, hXu.symm ▸ hsand_ball xu hxu_sand, ?_⟩
  calc ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ)) -
        fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))‖
      ≤ ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ)) -
          fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ))‖ +
        ‖fullV (𝕜 := ℂ) k (fun δ => F (t : ℂ) (v ++ p ++ δ)) -
          fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ γc ^ k * Mw * P8.energy lam S (v ++ p) + (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) :=
        add_le_add hcw h2u
    _ ≤ 1 * (s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) + (8 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) := by
        gcongr
    _ = (9 * s₀ / (d : ℝ)) * P8.energy lam S (v ++ p) := by ring

/-- Specialization of `z4f_ball_and_linear_le_of_rate` at `lam = D8.decay L₀`. -/
theorem z4f_ball_and_linear_le (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st σ : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let X := tf (promAt T0 st) σ ov
    let F := z4f Lblk bblk T0 f st ov σ
    ∀ v, isRegOf Lblk bblk T0 f v = true → P8.Active ov v →
      ‖F w v - (X v : ℂ)‖ ≤ (9 * s₀ / (d : ℝ)) * P8.energy dec S v ∧
      InBall (d - 1) (5 * s₀) (F w v) ∧
      ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ))) ∧
        InBall (d - 1) (4 * s₀) (fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))) ∧
        ‖fullV (𝕜 := ℂ) k (fun δ => F w (v ++ p ++ δ)) -
          fullV (𝕜 := ℂ) k (fun δ => (X (v ++ p ++ δ) : ℂ))‖ ≤
          (9 * s₀ / (d : ℝ)) * P8.energy dec S (v ++ p) := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec0 : 0 < dec := div_pos hbeta0 (by positivity)
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  exact z4f_ball_and_linear_le_of_rate hd Q ε h hdec0 le_rfl (by linarith) T0 W θ st σ ov hs hov hw

/-- **Linear-in-`energy` bound for `z4DO_f`** on ALL of `dom L₀` (replaces the `√energy` bound
of `z4DO_f_energy_le` with exact linear `energy` decay and zero `d^L` factor!). -/
theorem z4DO_f_linear_le (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀) :
    ‖SCShort.z4DO_f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st σ w‖ ≤
      (9 * s₀ / (d : ℝ)) * P8.energy dec (stopSet Lblk bblk T0 W θ) [] := by
  classical
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  unfold SCShort.z4DO_f
  by_cases hreg : isRegOf Lblk bblk T0 f [] = true
  · have hov : OvOK Lblk bblk T0 f none := fun _ _ h => by cases h
    have ha : P8.Active (none : Option (Pos (d - 1) × ℝ)) [] := fun _ _ h => by cases h
    exact (z4f_ball_and_linear_le hd Q ε h T0 W θ st σ none hs hov hw [] hreg ha).1
  · have hnr : isRegOf Lblk bblk T0 f [] = false := Bool.eq_false_iff.mpr hreg
    have h0 : z4f Lblk bblk T0 f st none σ w [] = (tf (actT bblk T0 f st) σ none [] : ℂ) := by
      unfold z4f z4fAux; rw [if_neg hreg]
    rw [h0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases h0S : [] ∈ S
    · -- Stopped at root `[] ∈ S`: `energy ≥ 1` and both values lie in `sandI d bblk`
      have hE1 : 1 ≤ P8.energy dec S [] := P8.energy_stop dec S h0S
      have hcast : d - 1 + 1 = d := by omega
      have hd' : 2 ≤ d - 1 + 1 := by omega
      have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
      have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
      -- Both `tf (actT)` and `tf (promAt)` at `[]` lie in `sandI d bblk`
      have hmn0 : Lblk + bblk + 2 ≤ T0.mn := by
        have h0_reg : [] ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp h0S).1
        simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at h0_reg
        obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := h0_reg
        by_contra hlt
        have hunf : SC.Phi.Layout2.layoutT0 Lblk bblk T0 = [([], PieceKind.last)] := by
          unfold SC.Phi.Layout2.layoutT0
          cases hmx : T0.mx with
          | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hlt]
          | succ f' => unfold SC.Phi.Layout2.layoutAux; rw [if_neg (fun h' => hlt h'.2)]
        rw [hunf] at hp; simp at hp
      have hT0_node : ∃ c, T0 = .node c := by
        cases T0 with
        | leaf => simp at hmn0
        | node c => exact ⟨c, rfl⟩
      obtain ⟨c, hc⟩ := hT0_node
      have hf0 : f [] = true := by simp [f, stoppedFn]; exact h0S
      have hact_eq : actT bblk T0 f st = promAt (PTree.cap (bblk + 1) T0) st := by
        unfold actT; rw [hc]
        simp only [shortAt, hf0, ↓reduceIte]
      have hsand1 : tf (actT bblk T0 f st) σ none [] ∈ SCAng.sandI (d - 1 + 1) bblk := by
        refine tf_mem_sandB hd' (by omega) (actT bblk T0 f st) σ none (fun _ _ h => by cases h)
          [] (fun _ _ h => by cases h) (actT bblk T0 f st) (sub_nil _) ?_
        rw [hact_eq]
        have h1 := cap_mn_eq (bblk + 1) T0 (by omega)
        have h2 := promAt_mn_le (PTree.cap (bblk + 1) T0) st
        omega
      have hsand2 : tf (promAt T0 st) σ none [] ∈ SCAng.sandI (d - 1 + 1) bblk := by
        refine tf_mem_sandB hd' (by omega) (promAt T0 st) σ none (fun _ _ h => by cases h)
          [] (fun _ _ h => by cases h) (promAt T0 st) (sub_nil _) ?_
        have h2 := promAt_mn_le T0 st; omega
      have hw1 := sandI_width_of_k5_chain hd ε h _ (by simpa [hcast] using hsand1)
      have hw2 := sandI_width_of_k5_chain hd ε h _ (by simpa [hcast] using hsand2)
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hs0_pos : 0 < s₀ := D0.small_pos hd h
      have hdiff8 : |tf (actT bblk T0 f st) σ none [] - tf (promAt T0 st) σ none []| ≤ 8 * s₀ / (d : ℝ) := by
        rw [le_div_iff₀' hd0]
        have htri := abs_sub_le (tf (actT bblk T0 f st) σ none []) (1 / (d : ℝ)) (tf (promAt T0 st) σ none [])
        rw [abs_sub_comm (1 / (d : ℝ))] at htri
        nlinarith only [htri, hw1, hw2, hd0]
      calc _ ≤ 8 * s₀ / (d : ℝ) := hdiff8
        _ ≤ 9 * s₀ / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd0.le
        _ ≤ (9 * s₀ / (d : ℝ)) * P8.energy dec S [] := le_mul_of_one_le_right (by positivity) hE1
    · -- Not regular at `[]` and not stopped at `[]`: `[] ∉ regRootsT0`, so NO node is stopped!
      have hS_empty : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun v hvS => ?_
        have h0_in : [] ∈ regRootsT0 Lblk bblk T0 := by
          have hv_reg := (Finset.mem_filter.mp hvS).1
          simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hv_reg ⊢
          obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hv_reg
          by_contra hnot
          have hlt : ¬ (Lblk + bblk + 2 ≤ T0.mn) := by
            intro hge; apply hnot
            refine ⟨([], .regular), ⟨?_, rfl⟩, rfl⟩
            have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
            have hmx : 1 ≤ T0.mx := by have := mn_le_mx T0; omega
            obtain ⟨f', hf'⟩ : ∃ f', T0.mx = f' + 1 := ⟨T0.mx - 1, by omega⟩
            unfold SC.Phi.Layout2.layoutT0
            rw [hf']; unfold SC.Phi.Layout2.layoutAux
            rw [if_pos ⟨hL1, hge⟩]; exact List.mem_cons.mpr (Or.inl rfl)
          have hunf : SC.Phi.Layout2.layoutT0 Lblk bblk T0 = [([], PieceKind.last)] := by
            unfold SC.Phi.Layout2.layoutT0
            cases hmx : T0.mx with
            | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hlt]
            | succ f' => unfold SC.Phi.Layout2.layoutAux; rw [if_neg (fun h' => hlt h'.2)]
          rw [hunf] at hp; simp at hp
        have h0_ne_v : [] ≠ v := fun he => h0S (he ▸ hvS)
        have hlt := (Finset.mem_filter.mp hvS).2.1.2 [] h0_in List.nil_prefix h0_ne_v
        -- So `[] ∈ regRootsT0` and `W [] < θ []`, hence `isRegOf [] = true`!
        apply hreg
        unfold isRegOf SC.Phi.Layout2.inheritLayout
        rw [decide_eq_true_eq, List.mem_map]
        have h0_mem : ([], PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
          simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at h0_in
          obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := h0_in; exact hp
        refine ⟨([], .regular), List.mem_filter.mpr ⟨h0_mem, ?_⟩, ?_⟩
        · rw [Bool.not_eq_true', List.any_eq_false]
          intro r _
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          rintro ⟨_, hpre⟩ hne
          exact hne (List.prefix_nil.mp hpre)
        · have hf0 : f [] = false := by simp [f, stoppedFn, S, h0S]
          simp [hf0]
      have hf_false : f = fun _ => false := by funext p; simp [f, stoppedFn, S, hS_empty]
      have hsh_id : ∀ t' : PTree (d - 1), shortAt bblk t' (fun _ => false) = t' := by
        intro t'; induction t' with
        | leaf => rfl
        | node c ih => simp only [shortAt, Bool.false_eq_true, ↓reduceIte]; congr 1; funext i; exact ih i
      have hact_id : actT bblk T0 f st = promAt T0 st := by rw [actT, hf_false, hsh_id]
      rw [hact_id, sub_self, abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (by positivity))
        (P8.energy_nn _ _ _)

end LinearZ4

end CritFPTAS.CA1V2J.P16.altAgyR2
end
