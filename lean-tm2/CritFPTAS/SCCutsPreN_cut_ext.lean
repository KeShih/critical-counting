import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [CUT-EXT] `cut_ext`: proof (the frozen type `CutExtStmt`)

Source: `proof/cuts.md:62`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.cut_ext_aux

open CritFPTAS.SCCutsPre

/-! ### Elementary numeric bounds -/

lemma inv_pow_rIdx_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v ≤ v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold SCTransport.rIdx
  set t := Real.logb d (1 / v) with ht_def
  have ht : t ≤ ((⌈t⌉₊ : ℕ) : ℝ) := Nat.le_ceil t
  have h1 : (d : ℝ) ^ t = 1 / v := Real.rpow_logb hd0 (ne_of_gt hd1) (by positivity)
  have h2 : (d : ℝ) ^ t ≤ (d : ℝ) ^ ((⌈t⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le ht
  rw [Real.rpow_natCast, h1] at h2
  rw [inv_pow]
  have hpos : 0 < (d : ℝ) ^ ⌈t⌉₊ := by positivity
  rw [inv_le_comm₀ hpos hv]
  simpa [one_div] using h2

lemma sum_inv_pow_Ico_le_one {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∑ l ∈ Ico 1 N, ((d : ℝ)⁻¹) ^ l ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv_le : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hd2
  have h1 : ∑ l ∈ Ico 1 N, ((d : ℝ)⁻¹) ^ l ≤ ∑ l ∈ Ico 1 N, (1 / 2 : ℝ) ^ l :=
    Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (by positivity) hinv_le l
  refine h1.trans ?_
  cases N with
  | zero => simp
  | succ m =>
    have hshift : ∑ l ∈ Ico 1 (m + 1), (1 / 2 : ℝ) ^ l =
        (1 / 2 : ℝ) * ∑ k ∈ range m, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun l => l - 1) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_Ico] at hl
        exact mem_range.2 (by omega)
      · intro l₁ hl₁ l₂ hl₂ heq
        simp only [mem_coe, mem_Ico] at hl₁ hl₂
        dsimp only at heq
        omega
      · intro k hk
        simp only [mem_coe, mem_range] at hk
        refine ⟨k + 1, mem_coe.2 (mem_Ico.2 ⟨by omega, by omega⟩), by simp⟩
      · intro l hl
        simp only [mem_Ico] at hl
        have e : l = (l - 1) + 1 := by omega
        conv_lhs => rw [e, pow_succ']
    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ m := by
      ring
    linarith

lemma one_add_le_ten_mul_pow (l : ℕ) :
    (1 + (l : ℝ)) ≤ 10 * (10 / 9 : ℝ) ^ l := by
  induction l with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 9
    · have hk' : (1 + ((k + 1 : ℕ) : ℝ)) ≤ 10 := by
        exact_mod_cast (by omega : 1 + (k + 1) ≤ 10)
      have hge1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    · have hk9 : (9 : ℝ) ≤ k := by exact_mod_cast (by omega : 9 ≤ k)
      have hstep : (1 + ((k + 1 : ℕ) : ℝ)) ≤ (10 / 9 : ℝ) * (1 + (k : ℝ)) := by
        push_cast; linarith
      calc (1 + ((k + 1 : ℕ) : ℝ))
          ≤ (10 / 9 : ℝ) * (1 + (k : ℝ)) := hstep
        _ ≤ (10 / 9 : ℝ) * (10 * (10 / 9 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 10 * (10 / 9 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

lemma sum_inv_pow_mul_poly_le {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6 ≤ 17000000 := by
  set r : ℝ := (1 / 2 : ℝ) * (10 / 9 : ℝ) ^ 6 with hr_def
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv_le : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hd2
  have hterm : ∀ l : ℕ, ((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6 ≤ 10 ^ 6 * r ^ l := by
    intro l
    have hp1 : ((d : ℝ)⁻¹) ^ l ≤ (1 / 2 : ℝ) ^ l := pow_le_pow_left₀ (by positivity) hinv_le l
    have hp2 : (1 + (l : ℝ)) ^ 6 ≤ (10 * (10 / 9 : ℝ) ^ l) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (one_add_le_ten_mul_pow l) 6
    have heq : (1 / 2 : ℝ) ^ l * (10 * (10 / 9 : ℝ) ^ l) ^ 6 = 10 ^ 6 * r ^ l := by
      rw [mul_pow, ← pow_mul, mul_comm l 6, pow_mul, hr_def, mul_pow]
      ring
    calc ((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6
        ≤ (1 / 2 : ℝ) ^ l * (10 * (10 / 9 : ℝ) ^ l) ^ 6 :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = 10 ^ 6 * r ^ l := heq
  calc ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6
      ≤ ∑ l ∈ range N, (10 ^ 6 * r ^ l) := Finset.sum_le_sum fun l _ => hterm l
    _ = 10 ^ 6 * ∑ l ∈ range N, r ^ l := by rw [Finset.mul_sum]
    _ = 10 ^ 6 * ((r ^ N - 1) / (r - 1)) := by
        rw [geom_sum_eq (by rw [hr_def]; norm_num)]
    _ ≤ 17000000 := by
        have hr0 : 0 ≤ r ^ N := by rw [hr_def]; positivity
        have hpos : (0 : ℝ) < 1 - r := by rw [hr_def]; norm_num
        have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
          have hne : (r - 1 : ℝ) ≠ 0 := by linarith
          have hne' : (1 - r : ℝ) ≠ 0 := by linarith
          field_simp
          ring
        rw [hrew]
        have h1 : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        have h2 : (10 : ℝ) ^ 6 * (1 / (1 - r)) ≤ 17000000 := by
          rw [hr_def]; norm_num
        nlinarith

/-! ### Cut and route helpers -/

lemma depthLe_mono {V : Type*} {d : ℕ} {pre : Option V} {T : Cut V d} {m m' : ℕ}
    (h : DepthLe d pre T m) (hm : m ≤ m') : DepthLe d pre T m' :=
  ⟨fun γ hγ => (h.1 γ hγ).trans hm, fun γ hγ hmiss => (h.2 γ hγ hmiss).trans hm⟩

lemma isGeod_of_shortening {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {Gm : SimpleGraph V} {x : V} {T T' : Cut V d}
    (hs : IsShortening d T' T) (hg : IsGeod d Gm x T) : IsGeod d Gm x T' := by
  intro γ hγ
  have hmem : γ ∈ T.S ∪ T.P := by
    rcases Finset.mem_union.1 hγ with h | h
    · exact Finset.mem_union_left _ (hs.1 h)
    · exact hs.2.1 h
  rw [hs.2.2 γ hγ]
  exact hg γ hmem

lemma route_nil {V : Type*} {d : ℕ} (T : Cut V d) : route d T [] = [T.lab []] := by
  simp [route]

lemma route_concat {V : Type*} {d : ℕ} (T : Cut V d) (γ : List (Fin (d + 1))) (i : Fin (d + 1)) :
    route d T (γ ++ [i]) = route d T γ ++ [T.lab (γ ++ [i])] := by
  simp [route, List.inits_append]

lemma route_getLast? {V : Type*} {d : ℕ} (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).getLast? = some (T.lab γ) := by
  induction γ using List.reverseRecOn with
  | nil => simp [route_nil]
  | append_singleton γ' i _ => rw [route_concat]; simp

lemma route_getLastD {V : Type*} {d : ℕ} (T : Cut V d) (x : V) (γ : List (Fin (d + 1))) :
    (route d T γ).getLastD x = T.lab γ := by
  rw [List.getLastD_eq_getLast?, route_getLast? T γ]
  rfl

lemma length_route {V : Type*} {d : ℕ} (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).length = γ.length + 1 := by
  simp [route]

lemma mem_route {V : Type*} {d : ℕ} {T : Cut V d} {γ : List (Fin (d + 1))} {v : V} :
    v ∈ route d T γ ↔ ∃ δ, δ <+: γ ∧ T.lab δ = v := by
  simp [route, List.mem_inits]

lemma dropLast_mem_S {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {γ' : List (Fin (d + 1))} {i : Fin (d + 1)}
    (h : γ' ++ [i] ∈ T.S ∪ T.P) : γ' ∈ T.S := by
  have := hT.par_mem (γ' ++ [i]) h (by simp)
  simpa using this

lemma prefix_mem_S {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) :
    ∀ (γ : List (Fin (d + 1))), γ ∈ T.S → ∀ δ, δ <+: γ → δ ∈ T.S := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _ δ hδ
    rw [List.prefix_nil.1 hδ]
    exact hT.root_mem
  | append_singleton γ' i ih =>
    intro hγ δ hδ
    have hγ' : γ' ∈ T.S := dropLast_mem_S hT (Finset.mem_union_left _ hγ)
    rcases List.prefix_concat_iff.1 hδ with h | h
    · rw [h]; exact hγ
    · exact ih hγ' δ h

lemma prefix_mem_SP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {γ δ : List (Fin (d + 1))}
    (hγ : γ ∈ T.S ∪ T.P) (hδ : δ <+: γ) : δ ∈ T.S ∪ T.P := by
  by_cases heq : δ = γ
  · rwa [heq]
  · have hne : γ ≠ [] := by
      intro h
      subst h
      exact heq (List.prefix_nil.1 hδ)
    have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hδ' : δ <+: γ.dropLast := by
      rw [hsplit] at hδ
      rcases List.prefix_concat_iff.1 hδ with h | h
      · exact absurd (h.trans hsplit.symm) heq
      · exact h
    exact Finset.mem_union_left _ (prefix_mem_S hT γ.dropLast (hT.par_mem γ hγ hne) δ hδ')

lemma route_mem_pfrom {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) :
    ∀ γ ∈ T.S ∪ T.P, route d T γ ∈ Walks.pfrom G x := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _
    rw [route_nil, hT.root_lab]
    exact Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  | append_singleton γ' i ih =>
    intro hγ
    have hγ' : γ' ∈ T.S := dropLast_mem_S hT hγ
    obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 (ih (Finset.mem_union_left _ hγ'))
    rw [route_concat]
    refine Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩
    · rw [List.head?_append, h1]; rfl
    · refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨δ, hδ, rfl⟩ := mem_route.1 ha
      have hδS : δ ∈ T.S := prefix_mem_S hT γ' hγ' δ hδ
      rcases Finset.mem_union.1 hγ with hS | hP
      · intro e
        have := hT.inj hδS hS e
        have hl1 := hδ.length_le
        rw [this] at hl1
        simp at hl1
      · exact (hT.bdry_out _ hP δ hδS).symm
    · refine List.isChain_append.2 ⟨h3, List.isChain_singleton _, ?_⟩
      intro a ha b hb
      rw [route_getLast?] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb
      simpa using hT.adj (γ' ++ [i]) hγ (by simp)

lemma route_injOn {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) :
    Set.InjOn (route d T) ((T.S ∪ T.P : Finset _) : Set _) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  induction γ₁ using List.reverseRecOn generalizing γ₂ with
  | nil =>
    have hl : γ₂.length = 0 := by
      have := congrArg List.length heq
      rw [length_route, length_route, List.length_nil] at this
      omega
    exact (List.eq_nil_of_length_eq_zero hl).symm
  | append_singleton γ₁' i ih =>
    induction γ₂ using List.reverseRecOn with
    | nil =>
      have := congrArg List.length heq
      simp [length_route] at this
    | append_singleton γ₂' j _ =>
      rw [route_concat, route_concat] at heq
      have hlen : (route d T γ₁').length = (route d T γ₂').length := by
        have := congrArg List.length heq
        simp at this
        omega
      have ⟨hr, hl⟩ := List.append_inj heq hlen
      have hlab : T.lab (γ₁' ++ [i]) = T.lab (γ₂' ++ [j]) := by simpa using hl
      have hγ₁' : γ₁' ∈ T.S := dropLast_mem_S hT hγ₁
      have hγ₂' : γ₂' ∈ T.S := dropLast_mem_S hT hγ₂
      have hpre := ih (Finset.mem_union_left _ hγ₁') (Finset.mem_union_left _ hγ₂') hr
      subst hpre
      have hij : i = j := hT.kids_inj γ₁' i j hγ₁ hγ₂ hlab
      rw [hij]

lemma length_succ_le_of_depthLe {V : Type*} {d : ℕ} (hd : 1 ≤ d) {pre : Option V} {T : Cut V d}
    {n : ℕ} (hdep : DepthLe d pre T n) :
    ∀ γ ∈ T.S, γ.length + 1 ≤ n := by
  set M := T.S.sup List.length with hM_def
  suffices ∀ k : ℕ, ∀ γ ∈ T.S, M - γ.length ≤ k → γ.length + 1 ≤ n by
    intro γ hγ
    exact this (M - γ.length) γ hγ le_rfl
  intro k
  induction k with
  | zero =>
    intro γ hγ hle
    have hMγ : γ.length ≤ M := Finset.le_sup (f := List.length) hγ
    by_cases hmiss : 0 < missing d pre T γ
    · exact hdep.2 γ hγ hmiss
    · have hslot : 1 ≤ slotCount d pre γ := by
        unfold slotCount
        split_ifs <;> omega
      have hkid : 1 ≤ kidCount d T γ := by
        unfold missing at hmiss
        omega
      have hne : (univ.filter (fun i : Fin (d + 1) => γ ++ [i] ∈ T.S ∪ T.P)).Nonempty :=
        Finset.card_pos.1 (by unfold kidCount at hkid; omega)
      obtain ⟨i, hi⟩ := hne
      have hi' : γ ++ [i] ∈ T.S ∪ T.P := (Finset.mem_filter.1 hi).2
      rcases Finset.mem_union.1 hi' with hS | hP
      · have hleM : (γ ++ [i]).length ≤ M := Finset.le_sup (f := List.length) hS
        simp at hleM
        omega
      · have := hdep.1 (γ ++ [i]) hP
        simpa using this
  | succ k ih =>
    intro γ hγ hle
    have hMγ : γ.length ≤ M := Finset.le_sup (f := List.length) hγ
    by_cases hmiss : 0 < missing d pre T γ
    · exact hdep.2 γ hγ hmiss
    · have hslot : 1 ≤ slotCount d pre γ := by
        unfold slotCount
        split_ifs <;> omega
      have hkid : 1 ≤ kidCount d T γ := by
        unfold missing at hmiss
        omega
      have hne : (univ.filter (fun i : Fin (d + 1) => γ ++ [i] ∈ T.S ∪ T.P)).Nonempty :=
        Finset.card_pos.1 (by unfold kidCount at hkid; omega)
      obtain ⟨i, hi⟩ := hne
      have hi' : γ ++ [i] ∈ T.S ∪ T.P := (Finset.mem_filter.1 hi).2
      rcases Finset.mem_union.1 hi' with hS | hP
      · have hle' : M - (γ ++ [i]).length ≤ k := by
          simp only [List.length_append, List.length_singleton]
          omega
        have := ih (γ ++ [i]) hS hle'
        simp only [List.length_append, List.length_singleton] at this
        omega
      · have := hdep.1 (γ ++ [i]) hP
        simpa using this

/-! ### Stopping a cut at a vertex set `U` -/

/-- Stop `T0` at the first non-root vertex hitting `U`. -/
def stopAt {V : Type*} [DecidableEq V] {d : ℕ} (T0 : Cut V d) (U : Finset V) : Cut V d where
  S := T0.S.filter (fun γ => ∀ δ ∈ γ.inits, δ ≠ [] → T0.lab δ ∉ U)
  P := (T0.S ∪ T0.P).filter (fun γ =>
        γ ≠ [] ∧
        (∀ δ ∈ γ.dropLast.inits, δ ≠ [] → T0.lab δ ∉ U) ∧
        (γ ∈ T0.P ∨ T0.lab γ ∈ U))
  lab := T0.lab

section stopAt_props

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} {x : V} {pre : Option V} {T0 : Cut V d} {U : Finset V}

lemma mem_stopAt_S {γ : List (Fin (d + 1))} :
    γ ∈ (stopAt T0 U).S ↔ γ ∈ T0.S ∧ ∀ δ, δ <+: γ → δ ≠ [] → T0.lab δ ∉ U := by
  simp [stopAt, List.mem_inits]

lemma mem_stopAt_P {γ : List (Fin (d + 1))} :
    γ ∈ (stopAt T0 U).P ↔ γ ∈ T0.S ∪ T0.P ∧ γ ≠ [] ∧
      (∀ δ, δ <+: γ.dropLast → δ ≠ [] → T0.lab δ ∉ U) ∧ (γ ∈ T0.P ∨ T0.lab γ ∈ U) := by
  simp [stopAt, List.mem_inits]

lemma stopAt_S_sub : (stopAt T0 U).S ⊆ T0.S := Finset.filter_subset _ _

lemma stopAt_P_sub : (stopAt T0 U).P ⊆ T0.S ∪ T0.P := Finset.filter_subset _ _

lemma stopAt_SP_sub : (stopAt T0 U).S ∪ (stopAt T0 U).P ⊆ T0.S ∪ T0.P :=
  Finset.union_subset (stopAt_S_sub.trans Finset.subset_union_left) stopAt_P_sub

lemma mem_stopAt_SP_iff_of_ne_nil (hT0 : IsCut G d x pre T0)
    {γ : List (Fin (d + 1))} (hne : γ ≠ []) :
    γ ∈ (stopAt T0 U).S ∪ (stopAt T0 U).P ↔ γ ∈ T0.S ∪ T0.P ∧ γ.dropLast ∈ (stopAt T0 U).S := by
  constructor
  · intro h
    rcases Finset.mem_union.1 h with hS | hP
    · rw [mem_stopAt_S] at hS
      refine ⟨Finset.mem_union_left _ hS.1, mem_stopAt_S.2 ⟨hT0.par_mem γ (Finset.mem_union_left _ hS.1) hne, ?_⟩⟩
      intro δ hδ hδne
      exact hS.2 δ (hδ.trans (List.dropLast_prefix γ)) hδne
    · rw [mem_stopAt_P] at hP
      exact ⟨hP.1, mem_stopAt_S.2 ⟨hT0.par_mem γ hP.1 hne, hP.2.2.1⟩⟩
  · rintro ⟨hmem, hpar⟩
    rw [mem_stopAt_S] at hpar
    rcases Finset.mem_union.1 hmem with hS | hP
    · by_cases hU : T0.lab γ ∈ U
      · exact Finset.mem_union_right _ (mem_stopAt_P.2 ⟨hmem, hne, hpar.2, Or.inr hU⟩)
      · refine Finset.mem_union_left _ (mem_stopAt_S.2 ⟨hS, ?_⟩)
        intro δ hδ hδne
        have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
        rw [hsplit] at hδ
        rcases List.prefix_concat_iff.1 hδ with rfl | hδ'
        · rwa [← hsplit]
        · exact hpar.2 δ hδ' hδne
    · exact Finset.mem_union_right _ (mem_stopAt_P.2 ⟨hmem, hne, hpar.2, Or.inl hP⟩)

lemma stopAt_isCut (hT0 : IsCut G d x pre T0) : IsCut G d x pre (stopAt T0 U) where
  root_mem := mem_stopAt_S.2 ⟨hT0.root_mem, fun δ hδ hne => absurd (List.prefix_nil.1 hδ) hne⟩
  root_lab := hT0.root_lab
  disj := Finset.disjoint_left.2 fun γ hS hP => by
    rw [mem_stopAt_S] at hS
    rw [mem_stopAt_P] at hP
    rcases hP.2.2.2 with h0P | hU
    · exact Finset.disjoint_left.1 hT0.disj hS.1 h0P
    · exact hS.2 γ List.prefix_rfl hP.2.1 hU
  par_mem := fun γ hγ hne => ((mem_stopAt_SP_iff_of_ne_nil hT0 hne).1 hγ).2
  adj := fun γ hγ hne => hT0.adj γ (stopAt_SP_sub hγ) hne
  inj := hT0.inj.mono (by exact_mod_cast stopAt_S_sub)
  bdry_out := fun γ hP γ' hS => by
    have hS0 : γ' ∈ T0.S := stopAt_S_sub hS
    have hP0 : γ ∈ T0.S ∪ T0.P := stopAt_P_sub hP
    rcases Finset.mem_union.1 hP0 with hγS | hγP
    · intro heq
      have hne : γ ≠ γ' := fun h => by
        subst h
        exact Finset.disjoint_left.1
          (Finset.disjoint_left.2 fun a ha hb => by
            rw [mem_stopAt_S] at ha; rw [mem_stopAt_P] at hb
            rcases hb.2.2.2 with h0P | hU
            · exact Finset.disjoint_left.1 hT0.disj ha.1 h0P
            · exact ha.2 a List.prefix_rfl hb.2.1 hU) hS hP
      exact hne (hT0.inj hγS hS0 heq)
    · exact hT0.bdry_out γ hγP γ' hS0
  kids_inj := fun γ i j hi hj hlab =>
    hT0.kids_inj γ i j (stopAt_SP_sub hi) (stopAt_SP_sub hj) hlab
  complete := fun γ hS z hadj => by
    rcases hT0.complete γ (stopAt_S_sub hS) z hadj with h1 | h2 | ⟨i, hi, hlab⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨i, ?_, hlab⟩)
      rw [mem_stopAt_SP_iff_of_ne_nil hT0 (by simp)]
      exact ⟨hi, by simpa using hS⟩
  no_back := fun γ i hi => hT0.no_back γ i (stopAt_SP_sub hi)
  pre_out := fun a ha γ hS => hT0.pre_out a ha γ (stopAt_S_sub hS)

lemma stopAt_kidCount (hT0 : IsCut G d x pre T0) {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (stopAt T0 U).S) :
    kidCount d (stopAt T0 U) γ = kidCount d T0 γ := by
  unfold kidCount
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [mem_stopAt_SP_iff_of_ne_nil hT0 (by simp)]
  simp [hγ]

lemma stopAt_missing (hT0 : IsCut G d x pre T0) {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (stopAt T0 U).S) :
    missing d pre (stopAt T0 U) γ = missing d pre T0 γ := by
  unfold missing
  rw [stopAt_kidCount hT0 hγ]

lemma stopAt_depthLe (hd : 1 ≤ d) (hT0 : IsCut G d x pre T0) {n : ℕ}
    (hdep : DepthLe d pre T0 n) :
    DepthLe d pre (stopAt T0 U) n := by
  refine ⟨fun γ hP => ?_, fun γ hS hmiss => ?_⟩
  · rcases Finset.mem_union.1 (stopAt_P_sub hP) with h0S | h0P
    · have := length_succ_le_of_depthLe hd hdep γ h0S
      omega
    · exact hdep.1 γ h0P
  · rw [stopAt_missing hT0 hS] at hmiss
    exact hdep.2 γ (stopAt_S_sub hS) hmiss

end stopAt_props

/-! ### Exterior `P`-avoidance and `H`-geodesicity -/

lemma lab_not_mem_P {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {P : List V} {x a : V} {T0 : Cut V d} {U : Finset V}
    (hT0 : IsCut G d x (some a) T0) (hxX : x ∈ exRoots G P) (hpiv : pivots G P x = {a})
    (hXU : exRoots G P ⊆ U) :
    ∀ γ ∈ (stopAt T0 U).S ∪ (stopAt T0 U).P, T0.lab γ ∉ P.toFinset := by
  have hT1 := stopAt_isCut (U := U) hT0
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _
    rw [hT0.root_lab]
    exact (Finset.mem_sdiff.1 hxX).2
  | append_singleton γ' i ih =>
    intro hγ hmemP
    have hγ'S : γ' ∈ (stopAt T0 U).S := dropLast_mem_S hT1 hγ
    have hγ'notP : T0.lab γ' ∉ P.toFinset := ih (Finset.mem_union_left _ hγ'S)
    have hadj : G.Adj (T0.lab γ') (T0.lab (γ' ++ [i])) := by
      simpa [stopAt] using hT1.adj (γ' ++ [i]) hγ (by simp)
    by_cases hnil : γ' = []
    · subst hnil
      rw [hT0.root_lab] at hadj
      have hmem_piv : T0.lab [i] ∈ pivots G P x :=
        Finset.mem_filter.2 ⟨hmemP, hadj⟩
      rw [hpiv, Finset.mem_singleton] at hmem_piv
      have hnb := (hT1.no_back [] i hγ).2 rfl
      exact hnb (congrArg some hmem_piv.symm)
    · have hmemA : T0.lab γ' ∈ SCTransport.setA G P := by
        unfold SCTransport.setA
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨T0.lab (γ' ++ [i]), hmemP, ?_⟩)
        exact (SimpleGraph.mem_neighborFinset G _ _).2 hadj.symm
      have hmemX : T0.lab γ' ∈ exRoots G P := Finset.mem_sdiff.2 ⟨hmemA, hγ'notP⟩
      have hnotU : T0.lab γ' ∉ U := (mem_stopAt_S.1 hγ'S).2 γ' List.prefix_rfl hnil
      exact hnotU (hXU hmemX)

lemma isChain_exG {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} :
    ∀ {l : List V}, l.IsChain G.Adj → (∀ v ∈ l, v ∉ B) → l.IsChain (Walks.exG G B).Adj
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | u :: v :: t, hch, hav => by
    rw [List.isChain_cons_cons] at hch ⊢
    refine ⟨⟨hch.1, hav u (by simp), hav v (by simp)⟩, ?_⟩
    exact isChain_exG hch.2 (fun w hw => hav w (by simp [hw]))

lemma route_mem_pfrom_exG {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {P : List V} {x a : V} {T0 : Cut V d} {U : Finset V}
    (hT0 : IsCut G d x (some a) T0) (hxX : x ∈ exRoots G P) (hpiv : pivots G P x = {a})
    (hXU : exRoots G P ⊆ U) {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (stopAt T0 U).S ∪ (stopAt T0 U).P) :
    route d (stopAt T0 U) γ ∈ Walks.pfrom (Walks.exG G P.toFinset) x := by
  have hT1 := stopAt_isCut (U := U) hT0
  obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 (route_mem_pfrom hT1 γ hγ)
  refine Walks.mem_pfrom.2 ⟨hhead, hnd, isChain_exG hch ?_⟩
  intro v hv
  obtain ⟨δ, hδ, rfl⟩ := mem_route.1 hv
  exact lab_not_mem_P hT0 hxX hpiv hXU δ (prefix_mem_SP hT1 hγ hδ)

lemma stopAt_isGeod_exG {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {P : List V} {x a : V} {T0 : Cut V d} {U : Finset V}
    (hT0 : IsCut G d x (some a) T0) (hgeo : IsGeod d G x T0)
    (hxX : x ∈ exRoots G P) (hpiv : pivots G P x = {a}) (hXU : exRoots G P ⊆ U) :
    IsGeod d (Walks.exG G P.toFinset) x (stopAt T0 U) := by
  set H := Walks.exG G P.toFinset
  intro γ hγ
  have hp := Walks.mem_pfrom.1 (route_mem_pfrom_exG hT0 hxX hpiv hXU hγ)
  set l := route d (stopAt T0 U) γ with hl_def
  have hne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hl_def, length_route] at this
  have hhead : l.head hne = x := by
    have h1 := hp.1
    rw [List.head?_eq_some_head hne] at h1
    exact Option.some.inj h1
  have hlast : l.getLast hne = (stopAt T0 U).lab γ := by
    have h1 := route_getLast? (stopAt T0 U) γ
    rw [← hl_def, List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  let w : H.Walk x ((stopAt T0 U).lab γ) :=
    (SimpleGraph.Walk.ofSupport l hne hp.2.2).copy hhead hlast
  have hw_len : w.length = γ.length := by
    simp [w, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport, hl_def, length_route]
  have hle : H.dist x ((stopAt T0 U).lab γ) ≤ γ.length := hw_len ▸ SimpleGraph.dist_le w
  have hreach : H.Reachable x ((stopAt T0 U).lab γ) := ⟨w⟩
  obtain ⟨w', hw'⟩ := hreach.exists_walk_length_eq_dist
  have hleG : G.dist x ((stopAt T0 U).lab γ) ≤ H.dist x ((stopAt T0 U).lab γ) := by
    have hsub : H ≤ G := fun _ _ h => h.1
    have h1 := SimpleGraph.dist_le (w'.mapLe hsub)
    rwa [SimpleGraph.Walk.length_mapLe, hw'] at h1
  have hGeq : G.dist x ((stopAt T0 U).lab γ) = γ.length := hgeo γ (stopAt_SP_sub hγ)
  omega

/-! ### Nonreversing path counts, `bPlus` and `bExt` -/

lemma card_nrPaths_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x a : V} (hxa : G.Adj x a) (J : ℕ) :
    ((Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l)).card ≤ d ^ J := by
  induction J with
  | zero =>
    have hsub : (Walks.pfrom G x).filter (fun l => l.length = 1 ∧ a ∉ l) ⊆ {[x]} := by
      intro l hl
      obtain ⟨hp, hlen, -⟩ := Finset.mem_filter.1 hl
      obtain ⟨hhead, -, -⟩ := Walks.mem_pfrom.1 hp
      match l, hlen with
      | [y], _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp [hhead]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    set S1 := (Walks.pfrom G x).filter (fun l => l.length = k + 2 ∧ a ∉ l)
    set S0 := (Walks.pfrom G x).filter (fun l => l.length = k + 1 ∧ a ∉ l)
    have hmaps : ∀ l ∈ S1, l.dropLast ∈ S0 := by
      intro l hl
      obtain ⟨hp, hlen, ha⟩ := Finset.mem_filter.1 hl
      obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hp
      have hne : l ≠ [] := by intro h; simp [h] at hlen
      have hsplit : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hdlen : l.dropLast.length = k + 1 := by simp [hlen]
      have hdne : l.dropLast ≠ [] := by intro h; simp [h] at hdlen
      refine Finset.mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩, hdlen, ?_⟩
      · have : l.head? = l.dropLast.head? := by
          rw [hsplit, List.head?_append]; simp [List.head?_eq_some_head hdne]
        rwa [← this]
      · rw [hsplit] at hnd
        exact (List.nodup_append.1 hnd).1
      · rw [hsplit] at hch
        exact (List.isChain_append.1 hch).1
      · intro hmem
        exact ha (List.dropLast_subset l hmem)
    rw [Finset.card_eq_sum_card_fiberwise (f := List.dropLast) (t := S0) hmaps]
    have hfib : ∀ p ∈ S0, (S1.filter (fun l => l.dropLast = p)).card ≤ d := by
      intro p hp
      obtain ⟨hp_pf, hp_len, hp_a⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp_head, hp_nd, hp_ch⟩ := Walks.mem_pfrom.1 hp_pf
      have hp_ne : p ≠ [] := by intro h; simp [h] at hp_len
      set v := p.getLast hp_ne with hv_def
      have hex_forb : ∃ u : V, G.Adj v u ∧
          ∀ l ∈ S1.filter (fun l => l.dropLast = p), l.getLastD x ≠ u := by
        cases k with
        | zero =>
          have hp_eq : p = [x] := by
            match p, hp_len with
            | [y], _ =>
              simp only [List.head?_cons, Option.some.injEq] at hp_head
              simp [hp_head]
          have hvx : v = x := by simp [hv_def, hp_eq]
          refine ⟨a, hvx ▸ hxa, fun l hl heq => ?_⟩
          obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
          obtain ⟨-, hl_len, hl_a⟩ := Finset.mem_filter.1 hl1
          have hl_ne : l ≠ [] := by intro h; simp [h] at hl_len
          have hmem : l.getLastD x ∈ l := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl_ne]
            exact List.getLast_mem hl_ne
          exact hl_a (heq ▸ hmem)
        | succ m =>
          have hpm : m + 1 < p.length := by omega
          have hpm0 : m < p.length := by omega
          set u := p[m]'hpm0 with hu_def
          have hv_eq : v = p[m + 1]'hpm := by
            rw [hv_def, List.getLast_eq_getElem]
            congr 1; omega
          have hadj_uv : G.Adj u v := by
            rw [hv_eq]
            exact (List.isChain_iff_getElem.1 hp_ch) m (by omega)
          refine ⟨u, hadj_uv.symm, fun l hl heq => ?_⟩
          obtain ⟨hl1, hld⟩ := Finset.mem_filter.1 hl
          obtain ⟨hl_pf, hl_len, -⟩ := Finset.mem_filter.1 hl1
          have hl_ne : l ≠ [] := by intro h; simp [h] at hl_len
          have hsplit : l = p ++ [l.getLast hl_ne] := by
            rw [← hld]; exact (List.dropLast_append_getLast hl_ne).symm
          have hlast_eq : l.getLast hl_ne = u := by
            have : l.getLastD x = l.getLast hl_ne := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl_ne]; rfl
            rw [← this, heq]
          have hnd := (Walks.mem_pfrom.1 hl_pf).2.1
          rw [hsplit, hlast_eq, List.nodup_append] at hnd
          exact hnd.2.2 u (List.getElem_mem hpm0) u (by simp) rfl
      obtain ⟨u, hvu, hforb⟩ := hex_forb
      have hcard_le : (S1.filter (fun l => l.dropLast = p)).card ≤
          ((G.neighborFinset v).erase u).card := by
        refine Finset.card_le_card_of_injOn (fun l => l.getLastD x) ?_ ?_
        · intro l hl
          have hl' : l ∈ S1.filter (fun l => l.dropLast = p) := hl
          obtain ⟨hl1, hld⟩ := Finset.mem_filter.1 hl'
          obtain ⟨hl_pf, hl_len, -⟩ := Finset.mem_filter.1 hl1
          have hl_ne : l ≠ [] := by intro h; simp [h] at hl_len
          have hsplit : l = p ++ [l.getLast hl_ne] := by
            rw [← hld]; exact (List.dropLast_append_getLast hl_ne).symm
          have hlastD : l.getLastD x = l.getLast hl_ne := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl_ne]; rfl
          have hch := (Walks.mem_pfrom.1 hl_pf).2.2
          rw [hsplit] at hch
          have hadj_vw : G.Adj v (l.getLast hl_ne) :=
            (List.isChain_append.1 hch).2.2 v
              (by rw [hv_def, List.getLast?_eq_some_getLast hp_ne]; rfl)
              (l.getLast hl_ne) (by simp)
          refine Finset.mem_erase.2 ⟨hforb l hl', ?_⟩
          dsimp only
          rw [hlastD]
          exact (SimpleGraph.mem_neighborFinset G v _).2 hadj_vw
        · intro l₁ hl₁ l₂ hl₂ heq
          dsimp only at heq
          obtain ⟨hl₁', hld₁⟩ := Finset.mem_filter.1 hl₁
          obtain ⟨hl₂', hld₂⟩ := Finset.mem_filter.1 hl₂
          have hne₁ : l₁ ≠ [] := by
            have := (Finset.mem_filter.1 hl₁').2.1
            intro h; simp [h] at this
          have hne₂ : l₂ ≠ [] := by
            have := (Finset.mem_filter.1 hl₂').2.1
            intro h; simp [h] at this
          have hlast₁ : l₁.getLast hne₁ = l₁.getLastD x := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne₁]; rfl
          have hlast₂ : l₂.getLast hne₂ = l₂.getLastD x := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne₂]; rfl
          rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂,
            hld₁, hld₂, hlast₁, hlast₂, heq]
      have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 hvu
      have herase : ((G.neighborFinset v).erase u).card = G.degree v - 1 := by
        rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree]
      have hdv := hdeg v
      omega
    calc ∑ p ∈ S0, (S1.filter (fun l => l.dropLast = p)).card
        ≤ ∑ _p ∈ S0, d := Finset.sum_le_sum hfib
      _ = S0.card * d := by simp
      _ ≤ d ^ k * d := Nat.mul_le_mul_right d ih
      _ = d ^ (k + 1) := by rw [pow_succ]

lemma bPlus_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {a x : V} (hxa : G.Adj x a) (J : ℕ) :
    0 ≤ bPlus G d O a x J := by
  unfold bPlus
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsub : (Walks.pfrom G x).filter
        (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O) ⊆
      (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l) := by
    intro l hl
    obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨h1, h2, h3⟩
  have hcard : (((Walks.pfrom G x).filter
        (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)).card : ℝ) ≤ (d : ℝ) ^ J := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_nrPaths_le G hdeg hxa J)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((Walks.pfrom G x).filter
        (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)).card : ℝ) *
      ((d : ℝ)⁻¹) ^ J ≤ 1 := by
    calc _ ≤ (d : ℝ) ^ J * ((d : ℝ)⁻¹) ^ J :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  linarith

lemma card_hitO_mul_inv_pow_le_bPlus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {a x : V} (hxa : G.Adj x a)
    {l : ℕ} (hl : 1 ≤ l) :
    (((Walks.pfrom G x).filter
        (fun p => p.length = l + 1 ∧ a ∉ p ∧ p.getLastD x ∈ O)).card : ℝ) *
      ((d : ℝ)⁻¹) ^ l ≤ bPlus G d O a x l := by
  set Hit := (Walks.pfrom G x).filter (fun p => p.length = l + 1 ∧ a ∉ p ∧ p.getLastD x ∈ O)
  set Surv := (Walks.pfrom G x).filter
    (fun p => p.length = l + 1 ∧ a ∉ p ∧ ∀ v ∈ p.tail, v ∉ O)
  set NR := (Walks.pfrom G x).filter (fun p => p.length = l + 1 ∧ a ∉ p)
  have hdisj : Disjoint Hit Surv := Finset.disjoint_left.2 fun p hH hS => by
    obtain ⟨-, hlen, -, hlastO⟩ := Finset.mem_filter.1 hH
    obtain ⟨-, -, -, htail⟩ := Finset.mem_filter.1 hS
    match p, hlen with
    | h :: t, hlen =>
      have htne : t ≠ [] := by
        intro ht
        rw [ht] at hlen
        simp at hlen
        omega
      have hlast_mem : (h :: t).getLastD x ∈ (h :: t).tail := by
        have hne : h :: t ≠ [] := by simp
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
        simp only [Option.getD_some, List.tail_cons, List.getLast_cons htne]
        exact List.getLast_mem htne
      exact htail _ hlast_mem hlastO
  have hunion : Hit ∪ Surv ⊆ NR := by
    refine Finset.union_subset ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨h1, h2, h3⟩
    · intro p hp
      obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨h1, h2, h3⟩
  have hcard : (Hit.card : ℝ) + (Surv.card : ℝ) ≤ (d : ℝ) ^ l := by
    have hnat : Hit.card + Surv.card ≤ d ^ l := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hunion).trans (card_nrPaths_le G hdeg hxa l)
    exact_mod_cast hnat
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmul : ((Hit.card : ℝ) + (Surv.card : ℝ)) * ((d : ℝ)⁻¹) ^ l ≤ 1 := by
    calc _ ≤ (d : ℝ) ^ l * ((d : ℝ)⁻¹) ^ l :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  unfold bPlus
  rw [Finset.sum_const, nsmul_eq_mul]
  change (Hit.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ 1 - (Surv.card : ℝ) * ((d : ℝ)⁻¹) ^ l
  linarith

lemma bExt_eq_bPlus_of_pivots_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {P : List V} {x a : V}
    (hpiv : pivots G P x = {a}) (J : ℕ) :
    bExt G d P x J = bPlus G d (P.toFinset ∪ exRoots G P) a x J := by
  unfold bExt
  rw [hpiv]
  simp

lemma hitMass_le_Wext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} {par : V → Option V} {L : ℕ} {x a : V}
    (hxX : x ∈ exRoots G P) (hpiv : pivots G P x = {a}) :
    hitMass d (Walks.exG G P.toFinset)
      (crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L) x ≤ Wext G d P par L x := by
  have hxa : G.Adj x a := (Finset.mem_filter.1 (hpiv ▸ Finset.mem_singleton_self a)).2
  unfold Wext
  rw [if_pos hxX]
  have htsum : 0 ≤ ∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1) := by
    refine tsum_nonneg fun J => mul_nonneg (by positivity) ?_
    rw [bExt_eq_bPlus_of_pivots_singleton G d hpiv]
    exact bPlus_nonneg G hd hdeg hxa (J + 1)
  linarith

end CritFPTAS.SCCutsPre.N.cut_ext_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre
open CritFPTAS.SCCutsPre.N.cut_ext_aux

/-- **[CUT-EXT]** (cuts.md:62): the (P3) cuts at singly attached exterior roots outside `S`. -/
theorem cut_ext_proof {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) (h6e : P6ExtStmt d)
    (hraw : CutRawStmt d) (hbal : CutBalStmt d) : CutExtStmt d := by
  obtain ⟨Ch, -, hCh⟩ := h4c
  obtain ⟨C6, hC6, h6⟩ := h6e
  obtain ⟨Cr, hRaw⟩ := hraw
  obtain ⟨Cb, hBal⟩ := hbal
  obtain ⟨Cv0, -, hV0B⟩ := SCTransport.v0_bundle hd Ch
  obtain ⟨Cv, -, hVB⟩ := SCTransport.v_bundle hd Ch
  intro L
  set M6 : ℕ := ⌈C6 * (17000000 : ℝ)⌉₊ with hM6_def
  refine ⟨max 1 (Cb * (2 * Cr + 1 + M6)), ?_⟩
  intro V _ _ G _ hdeg P hPsimp hPne par hBFS W hW hWW x a hxX hpiv hxS
  set H := Walks.exG G P.toFinset with hH_def
  set X := exRoots G P with hX_def
  set S := crowdSet H X par L with hS_def
  set U := S ∪ X with hU_def
  set O := P.toFinset ∪ X with hO_def
  have ha_mem_piv : a ∈ pivots G P x := hpiv ▸ Finset.mem_singleton_self a
  have haP : a ∈ P.toFinset := (Finset.mem_filter.1 ha_mem_piv).1
  have hxa : G.Adj x a := (Finset.mem_filter.1 ha_mem_piv).2
  -- Positivity and monotonicity of `V₀` and `V`
  obtain ⟨hh, hGh, -⟩ := hCh V G hdeg
  have hV0_bnd := (hV0B V G hdeg (cutCharge G d) hh hGh).1 x
  have hV_bnd := (hVB V G hdeg (cutCharge G d) hh hGh W hW).1 x
  have hV0_nn : 0 ≤ V0c G d x := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
    exact le_trans (inv_pos.mpr hcard).le hV0_bnd.1
  have hVc_pos : 0 < Vc G d W x := hV_bnd.1
  have hV0_le_Vc : V0c G d x ≤ Vc G d W x := hV_bnd.2.2
  -- Raw forward cut at cap `n = max 1 r_x`
  set r := rx G d W x with hr_def
  set n := max 1 r with hn_def
  have hn1 : 1 ≤ n := le_max_left 1 r
  obtain ⟨T0, hcut0, hgeo0, hdep0, hmass0⟩ :=
    hRaw V G hdeg x (some a) (fun b hb => by cases hb; exact hxa) n hn1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hdn_le : ((d : ℝ)⁻¹) ^ n ≤ Vc G d W x :=
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) (le_max_right 1 r)).trans
      (inv_pow_rIdx_le hd hVc_pos)
  -- Stop `T0` at the first non-root hit of `U = S ∪ X`
  set T1 := stopAt T0 U with hT1_def
  have hcut1 : IsCut G d x (some a) T1 := stopAt_isCut hcut0
  have hXU : X ⊆ U := Finset.subset_union_right
  have hgeo1 : IsGeod d H x T1 := stopAt_isGeod_exG hcut0 hgeo0 hxX hpiv hXU
  have hdep1 : DepthLe d (some a) T1 n := stopAt_depthLe (by omega) hcut0 hdep0
  have hnotP1 : ∀ γ ∈ T1.S ∪ T1.P, T1.lab γ ∉ P.toFinset :=
    lab_not_mem_P hcut0 hxX hpiv hXU
  have ha_not_route : ∀ γ ∈ T1.S ∪ T1.P, a ∉ route d T1 γ := by
    intro γ hγ hmem
    obtain ⟨δ, hδ, hlab⟩ := mem_route.1 hmem
    exact hnotP1 δ (prefix_mem_SP hcut1 hγ hδ) (hlab.symm ▸ haP)
  have hlen_lt_card : ∀ γ ∈ T1.S ∪ T1.P, γ.length < Fintype.card V := by
    intro γ hγ
    have hnd := (Walks.mem_pfrom.1 (route_mem_pfrom hcut1 γ hγ)).2.1
    have := hnd.length_le_card
    rw [length_route] at this
    omega
  -- Split `T1.P` into old leaves, new leaves hitting `S`, and new leaves hitting `X \ S`
  set Pold := T1.P.filter (fun γ => γ ∈ T0.P) with hPold_def
  set Pnew := T1.P.filter (fun γ => γ ∉ T0.P) with hPnew_def
  set PS := Pnew.filter (fun γ => T0.lab γ ∈ S) with hPS_def
  set PX := Pnew.filter (fun γ => T0.lab γ ∉ S) with hPX_def
  have hsplitP : ∑ γ ∈ T1.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
      (∑ γ ∈ Pold, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      (∑ γ ∈ PS, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      (∑ γ ∈ PX, ((d : ℝ)⁻¹) ^ (2 * γ.length)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not T1.P (fun γ => γ ∈ T0.P)
      (fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not Pnew (fun γ => T0.lab γ ∈ S)
      (fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length))).symm
    rw [h1, h2]; ring
  -- Part 1: old leaves + missing slots ≤ leafMass T0 ≤ 2 * Cr * V(x)
  have hpart_old : (∑ γ ∈ Pold, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      (∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) ≤
      (2 * Cr : ℝ) * Vc G d W x := by
    have hPsub : Pold ⊆ T0.P := fun γ hγ => (Finset.mem_filter.1 hγ).2
    have hA : ∑ γ ∈ Pold, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
        ∑ γ ∈ T0.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)
    have hB : ∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
        ∑ γ ∈ T0.S, (missing d (some a) T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
      have heq : ∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) =
          ∑ γ ∈ T1.S, (missing d (some a) T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
        Finset.sum_congr rfl fun γ hγ => by rw [stopAt_missing hcut0 hγ]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg stopAt_S_sub (fun _ _ _ => by positivity)
    have hsum_le : (∑ γ ∈ Pold, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
        (∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) ≤
        leafMass d (some a) T0 := add_le_add hA hB
    calc _ ≤ leafMass d (some a) T0 := hsum_le
      _ ≤ (Cr : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ n) := hmass0
      _ ≤ (Cr : ℝ) * (Vc G d W x + Vc G d W x) :=
          mul_le_mul_of_nonneg_left (add_le_add hV0_le_Vc hdn_le) (Nat.cast_nonneg _)
      _ = (2 * Cr : ℝ) * Vc G d W x := by ring
  -- Part 2: `PS` sum ≤ min(1, hitMass) ≤ V(x)
  have hPS_sub_P : PS ⊆ T1.P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hPS_le_one : ∑ γ ∈ PS, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ 1 := by
    have hmaps : ∀ γ ∈ PS, γ.length ∈ Ico 1 (Fintype.card V) := by
      intro γ hγ
      have h1P := hPS_sub_P hγ
      have hne : γ ≠ [] := (mem_stopAt_P.1 h1P).2.1
      have hpos : 1 ≤ γ.length := Nat.succ_le_of_lt (List.length_pos_iff.2 hne)
      exact Finset.mem_Ico.2 ⟨hpos, hlen_lt_card γ (Finset.mem_union_right _ h1P)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ l ∈ Ico 1 (Fintype.card V),
        ∑ γ ∈ PS.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
          ((d : ℝ)⁻¹) ^ l := by
      intro l _
      have heq : ∑ γ ∈ PS.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ (2 * γ.length) =
          ((PS.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * l) := by
        rw [Finset.sum_congr rfl (fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      have hcard : (PS.filter (fun γ => γ.length = l)).card ≤ d ^ l := by
        refine (Finset.card_le_card_of_injOn (route d T1) ?_ ?_).trans
          (card_nrPaths_le G hdeg hxa l)
        · intro γ hγ
          have hγ' : γ ∈ PS.filter (fun γ => γ.length = l) := hγ
          obtain ⟨hγPS, hγlen⟩ := Finset.mem_filter.1 hγ'
          have hγSP : γ ∈ T1.S ∪ T1.P := Finset.mem_union_right _ (hPS_sub_P hγPS)
          exact Finset.mem_filter.2 ⟨route_mem_pfrom hcut1 γ hγSP,
            by rw [length_route, hγlen], ha_not_route γ hγSP⟩
        · exact (route_injOn hcut1).mono fun γ hγ =>
            Finset.mem_union_right _ (hPS_sub_P (Finset.mem_filter.1 hγ).1)
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hcardR : ((PS.filter (fun γ => γ.length = l)).card : ℝ) ≤ (d : ℝ) ^ l := by
        exact_mod_cast hcard
      calc ((PS.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * l)
          ≤ (d : ℝ) ^ l * ((d : ℝ)⁻¹) ^ (2 * l) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = ((d : ℝ) ^ l * ((d : ℝ)⁻¹) ^ l) * ((d : ℝ)⁻¹) ^ l := by
            rw [two_mul, pow_add, mul_assoc]
        _ = ((d : ℝ)⁻¹) ^ l := by
            rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
    exact (Finset.sum_le_sum hfib).trans (sum_inv_pow_Ico_le_one hd _)
  have hPS_le_hit : ∑ γ ∈ PS, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ hitMass d H S x := by
    set HitF := (Walks.pfrom H x).filter (fun p => p.getLastD x ∈ S ∧ ∀ v ∈ p.dropLast, v ∉ S)
    have hmaps : ∀ γ ∈ PS, route d T1 γ ∈ HitF := by
      intro γ hγ
      have hγP := hPS_sub_P hγ
      have hγPnew := (Finset.mem_filter.1 hγ).1
      have hlabS : T0.lab γ ∈ S := (Finset.mem_filter.1 hγ).2
      obtain ⟨-, hne, hdrop, -⟩ := mem_stopAt_P.1 hγP
      refine Finset.mem_filter.2 ⟨route_mem_pfrom_exG hcut0 hxX hpiv hXU
          (Finset.mem_union_right _ hγP), ?_, ?_⟩
      · rwa [route_getLastD]
      · intro v hv
        have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
        have hdl_route : (route d T1 γ).dropLast = route d T1 γ.dropLast := by
          conv_lhs => rw [hsplit, route_concat]
          simp
        rw [hdl_route] at hv
        obtain ⟨δ, hδ, rfl⟩ := mem_route.1 hv
        by_cases hδ0 : δ = []
        · subst hδ0
          rwa [hcut1.root_lab]
        · intro hvS
          exact hdrop δ hδ hδ0 (Finset.mem_union_left _ hvS)
    have hinj : Set.InjOn (route d T1) (PS : Set _) :=
      (route_injOn hcut1).mono fun γ hγ => Finset.mem_union_right _ (hPS_sub_P hγ)
    have himg : ∑ γ ∈ PS, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
        ∑ p ∈ PS.image (route d T1), ((d : ℝ)⁻¹) ^ (2 * (p.length - 1)) := by
      rw [Finset.sum_image (fun γ₁ h₁ γ₂ h₂ h => hinj h₁ h₂ h)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [length_route]; simp
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.2 hmaps) (fun _ _ _ => by positivity)
  have hpart_S : ∑ γ ∈ PS, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ Vc G d W x := by
    unfold Vc SCTransport.Vfun
    refine le_min hPS_le_one ?_
    have h1 : hitMass d H S x ≤ Wext G d P par L x := hitMass_le_Wext G hd hdeg hxX hpiv
    have h2 : Wext G d P par L x ≤ W x := hWW x
    have h3 : W x ≤ SCTransport.Sop G d W x := self_le_sop G d hW x
    have eV0 : SCTransport.V0 G d (cutCharge G d) x = V0c G d x := rfl
    rw [eV0]
    linarith
  -- Part 3: `PX` sum ≤ M6 * V(x)
  have hPX_sub_P : PX ⊆ T1.P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hpart_X : ∑ γ ∈ PX, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ (M6 : ℝ) * Vc G d W x := by
    have hmaps : ∀ γ ∈ PX, γ.length ∈ Ico 1 (Fintype.card V) := by
      intro γ hγ
      have h1P := hPX_sub_P hγ
      have hne : γ ≠ [] := (mem_stopAt_P.1 h1P).2.1
      have hpos : 1 ≤ γ.length := Nat.succ_le_of_lt (List.length_pos_iff.2 hne)
      exact Finset.mem_Ico.2 ⟨hpos, hlen_lt_card γ (Finset.mem_union_right _ h1P)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ l ∈ Ico 1 (Fintype.card V),
        ∑ γ ∈ PX.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
          (C6 * Vc G d W x) * (((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have heq : ∑ γ ∈ PX.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ (2 * γ.length) =
          ((d : ℝ)⁻¹) ^ l * (((PX.filter (fun γ => γ.length = l)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l) := by
        rw [Finset.sum_congr rfl (fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2]),
          Finset.sum_const, nsmul_eq_mul, two_mul, pow_add]
        ring
      rw [heq]
      set HitO := (Walks.pfrom G x).filter
        (fun p => p.length = l + 1 ∧ a ∉ p ∧ p.getLastD x ∈ O)
      have hcard : (PX.filter (fun γ => γ.length = l)).card ≤ HitO.card := by
        refine Finset.card_le_card_of_injOn (route d T1) ?_ ?_
        · intro γ hγ
          have hγ' : γ ∈ PX.filter (fun γ => γ.length = l) := hγ
          obtain ⟨hγPX, hγlen⟩ := Finset.mem_filter.1 hγ'
          obtain ⟨hγPnew, hnotS⟩ := Finset.mem_filter.1 hγPX
          obtain ⟨hγP1, hnotP0⟩ := Finset.mem_filter.1 hγPnew
          have hlabU : T0.lab γ ∈ U :=
            (mem_stopAt_P.1 hγP1).2.2.2.resolve_left hnotP0
          have hlabX : T0.lab γ ∈ X := (Finset.mem_union.1 hlabU).resolve_left hnotS
          have hγSP : γ ∈ T1.S ∪ T1.P := Finset.mem_union_right _ hγP1
          refine Finset.mem_filter.2 ⟨route_mem_pfrom hcut1 γ hγSP,
            by rw [length_route, hγlen], ha_not_route γ hγSP, ?_⟩
          rw [route_getLastD]
          exact Finset.mem_union_right _ hlabX
        · exact (route_injOn hcut1).mono fun γ hγ =>
            Finset.mem_union_right _ (hPX_sub_P (Finset.mem_filter.1 hγ).1)
      have hcardR : ((PX.filter (fun γ => γ.length = l)).card : ℝ) ≤ (HitO.card : ℝ) := by
        exact_mod_cast hcard
      have hb1 : (HitO.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ bPlus G d O a x l :=
        card_hitO_mul_inv_pow_le_bPlus G hd hdeg hxa hl1
      have hb2 : bPlus G d O a x l = bExt G d P x l :=
        (bExt_eq_bPlus_of_pivots_singleton G d hpiv l).symm
      have hb3 : bExt G d P x l ≤ C6 * (1 + (l : ℝ)) ^ 6 * Vc G d W x :=
        h6 V G hdeg P par L W hW hWW x hxX l
      calc ((d : ℝ)⁻¹) ^ l * (((PX.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ l)
          ≤ ((d : ℝ)⁻¹) ^ l * ((HitO.card : ℝ) * ((d : ℝ)⁻¹) ^ l) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardR (by positivity))
              (by positivity)
        _ ≤ ((d : ℝ)⁻¹) ^ l * (C6 * (1 + (l : ℝ)) ^ 6 * Vc G d W x) :=
            mul_le_mul_of_nonneg_left (hb1.trans (hb2 ▸ hb3)) (by positivity)
        _ = (C6 * Vc G d W x) * (((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6) := by ring
    have hIco_sub : Ico 1 (Fintype.card V) ⊆ range (Fintype.card V) := by
      intro l hl
      exact Finset.mem_range.2 (Finset.mem_Ico.1 hl).2
    have hsum1 : ∑ l ∈ Ico 1 (Fintype.card V),
        ((C6 * Vc G d W x) * (((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6)) ≤
        (C6 * Vc G d W x) * 17000000 := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC6 hVc_pos.le)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun _ _ _ => by positivity)).trans
        (sum_inv_pow_mul_poly_le hd _)
    have hM6_le : C6 * (17000000 : ℝ) ≤ (M6 : ℝ) := Nat.le_ceil _
    calc ∑ l ∈ Ico 1 (Fintype.card V),
            ∑ γ ∈ PX.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ (2 * γ.length)
        ≤ ∑ l ∈ Ico 1 (Fintype.card V),
            ((C6 * Vc G d W x) * (((d : ℝ)⁻¹) ^ l * (1 + (l : ℝ)) ^ 6)) :=
          Finset.sum_le_sum hfib
      _ ≤ (C6 * Vc G d W x) * 17000000 := hsum1
      _ = (C6 * 17000000) * Vc G d W x := by ring
      _ ≤ (M6 : ℝ) * Vc G d W x := mul_le_mul_of_nonneg_right hM6_le hVc_pos.le
  -- Combine leaf mass of `T1`
  have hmass1 : leafMass d (some a) T1 ≤ ((2 * Cr + 1 + M6 : ℕ) : ℝ) * Vc G d W x := by
    unfold leafMass
    rw [hsplitP]
    push_cast
    linarith
  -- Balance `T1` using `hbal`
  obtain ⟨T2, hcut2, hsh2, hbal2, hdep2, hmass2⟩ := hBal V G hdeg x (some a) T1 hcut1
  have hgeo2 : IsGeod d H x T2 := isGeod_of_shortening hsh2 hgeo1
  have hdep2' : DepthLe d (some a) T2 (r + max 1 (Cb * (2 * Cr + 1 + M6))) := by
    refine depthLe_mono (hdep2 n hdep1) ?_
    have : 1 ≤ max 1 (Cb * (2 * Cr + 1 + M6)) := le_max_left _ _
    have : n ≤ r + 1 := max_le (by omega) (by omega)
    omega
  have hmass2' : leafMass d (some a) T2 ≤
      ((max 1 (Cb * (2 * Cr + 1 + M6)) : ℕ) : ℝ) * Vc G d W x := by
    have hCle : ((Cb * (2 * Cr + 1 + M6) : ℕ) : ℝ) ≤
        ((max 1 (Cb * (2 * Cr + 1 + M6)) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 (Cb * (2 * Cr + 1 + M6))
    calc leafMass d (some a) T2
        ≤ (Cb : ℝ) * leafMass d (some a) T1 := hmass2
      _ ≤ (Cb : ℝ) * (((2 * Cr + 1 + M6 : ℕ) : ℝ) * Vc G d W x) :=
          mul_le_mul_of_nonneg_left hmass1 (Nat.cast_nonneg _)
      _ = ((Cb * (2 * Cr + 1 + M6) : ℕ) : ℝ) * Vc G d W x := by push_cast; ring
      _ ≤ ((max 1 (Cb * (2 * Cr + 1 + M6)) : ℕ) : ℝ) * Vc G d W x :=
          mul_le_mul_of_nonneg_right hCle hVc_pos.le
  refine ⟨T2, ⟨hcut2, hgeo2, hbal2, hdep2', hmass2'⟩, fun γ hγ hne => ?_⟩
  have hγ1 : γ ∈ T1.S := hsh2.1 hγ
  rw [hsh2.2.2 γ (Finset.mem_union_left _ hγ)]
  have hnotP : T1.lab γ ∉ P.toFinset := hnotP1 γ (Finset.mem_union_left _ hγ1)
  have hnotU : T1.lab γ ∉ U := (mem_stopAt_S.1 hγ1).2 γ List.prefix_rfl hne
  intro hmem
  rcases Finset.mem_union.1 hmem with hPX | hS
  · rcases Finset.mem_union.1 hPX with hP | hX
    · exact hnotP hP
    · exact hnotU (Finset.mem_union_right _ hX)
  · exact hnotU (Finset.mem_union_left _ hS)

end CritFPTAS.SCCutsPre.N
