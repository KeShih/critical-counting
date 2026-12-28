import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node EDGE-H1: the chain-rule lower bounds for `H_ν` (walks.md lines 407–412)

Source: `proof/walks.md` lines 407–412: "The chain rule for relative entropy and the log-sum
inequality give `H_ν ≥ Σ_{v,p≠q} W_v(p,q) log(dW_v(p,q)/l_v(p))`. … By reversal the same inequality
holds with `r_v(q)` replacing `l_v(p)`." Frozen statement: `EdgeH1Stmt` (`WalksT2Stmts.lean`),
template `edgeh1_node` (`WalksT2Sub.lean`). Objects (`WalksT2SubDefs.lean`): `pathsT`, `rhoT`,
`IsLawOn`, `relEnt`, `triCount`, `transW`, `lPort`, `rPort`, `klL`, `klR`.

## Proof (variational form of the chain rule)

Write `W = transW`, `L = lPort` and, for a consecutive triple `τ = ((q, v), p)` of a newest-first
list (chronologically `p → v → q`), `κ(τ) = d W_v(p,q) / l_v(p)`. For `l ∈ pathsT G t` put
`π(l) = Π_{τ ∈ tri l} κ(τ)` (`tri l` = the consecutive triples of `l`).

1. **Mass** (`w15bEH1_mass`): `Σ_{l ∈ pathsT} liveWt(l) π(l) ≤ n`. Induction on `t`, peeling the
   newest vertex (`w15bEH1_sum_succ`): at a one-vertex list the extensions are neighbours, each of
   weight `1/(d+1)`, at most `d+1` of them; afterwards `liveWt(x::l) = liveWt(l)/d` and
   `Σ_{q ∈ N(v)∖{p}} κ((q,v),p) = d·[l_v(p) ≠ 0] ≤ d`. Hence `Σ ρ_t π ≤ 1`.
2. **Gibbs** (`w15bEH1_gibbs`): for a law `ν` on `s`, `ρ > 0`, `π ≥ 0` with `Σ ρπ ≤ 1` and
   `ν > 0 ⇒ π > 0`: `Σ ν log π ≤ H(ν|ρ)` (termwise `log x ≤ x − 1`).
3. **Identity** (`w15bEH1_ident`): `Σ_l ν(l) log π(l) = klL`. If `ν(l) > 0` every triple `τ` of `l`
   has `W(τ) ≥ ν(l) > 0` and `L ≥ W`, so `log π(l) = Σ_{τ ∈ tri l} log κ(τ)`; exchanging the sums
   gives `Σ_τ W(τ) log κ(τ)`, and `W` vanishes off the triples `p, q ∈ N(v)`, `p ≠ q`.
   Steps 1–3 give `klL ≤ H(ν|ρ_t)`: this is the chain rule plus the log-sum inequality of the source,
   in variational form (the Markov law with kernel `κ/d` is a competitor in Gibbs' inequality).
4. **Reversal** (`klR`): apply the `klL` bound to `ν ∘ reverse` (again a law on `pathsT`). Reversal
   preserves `pathsT` and `ρ_t` (`liveWt_reverse`), hence `H`; the triples of `l.reverse` are those of
   `l` with `p, q` swapped (`w15bEH1_tri_reverse`), so `W^{ν∘rev}_v(p,q) = W^ν_v(q,p)`,
   `l^{ν∘rev}_v = r^ν_v` and `klL(ν ∘ reverse) = klR(ν)`.

No hypotheses beyond those of the frozen statement; `2 ≤ d` is used only as `1 ≤ d`.

## Reused (exact names)

CritFPTAS: `Walks.freshNbrs` (`WalksT4.lean`; the extension set of the mass recursion),
`Walks.liveWt_cons_cons_cons` (`WalksPaths.lean`), `Walks.liveWt_nonneg`, `Walks.mem_shortLists`
(`WalksModel.lean`), `Walks.liveWt_reverse` (`WalksT2Help.lean`). Patterns adapted:
`Walks.sum_fresh_le` (`WalksT4.lean`; `w15bEH1_step` is its kernel-weighted form),
`W15b.w15bLam33_rhoT_pos` (`w15bN_lam33.lean`, reproved as `w15bEH1_rhoT_pos`: node files may not
import each other), `W15b.w15bDV_term` (termwise `log x ≤ x − 1`). Mathlib/core:
`Real.log_le_sub_one_of_pos`, `Real.log_mul`, `Real.log_div`, `List.count_map_of_injective`,
`List.count_reverse`, `List.count_pos_iff`, `List.count_eq_zero`, `List.count_cons`,
`List.prod_ne_zero`, `List.prod_nonneg`, `List.prod_pos`, `List.isChain_cons_cons`,
`List.IsChain.cons_cons`, `List.IsChain.tail`, `List.isChain_reverse`, `List.nodup_cons`,
`List.Nodup.length_le_card`, `List.length_eq_one_iff`, `Finset.sum_bij`, `Finset.sum_nbij'`,
`Finset.sum_sigma'`, `Finset.sum_comm`, `Finset.sum_subset`, `Fintype.sum_prod_type`,
`Finset.single_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`SimpleGraph.card_neighborFinset_eq_degree`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

/-! ### Consecutive triples of a list -/

section tri

variable {α : Type*}

/-- Consecutive triples `((x_i, x_{i+1}), x_{i+2})` of a list. -/
def w15bEH1_tri : List α → List ((α × α) × α)
  | a :: b :: c :: rest => ((a, b), c) :: w15bEH1_tri (b :: c :: rest)
  | _ => []

lemma w15bEH1_tri_cons3 (a b c : α) (rest : List α) :
    w15bEH1_tri (a :: b :: c :: rest) = ((a, b), c) :: w15bEH1_tri (b :: c :: rest) := by
  rw [w15bEH1_tri]

lemma w15bEH1_zip_eq : ∀ l : List α, (l.zip (l.drop 1)).zip (l.drop 2) = w15bEH1_tri l
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
      rw [w15bEH1_tri_cons3, ← w15bEH1_zip_eq (b :: c :: rest)]
      rfl

/-- Swap of the outer entries of a triple (reversal of the list). -/
def w15bEH1_sw (τ : (α × α) × α) : (α × α) × α := ((τ.2, τ.1.2), τ.1.1)

lemma w15bEH1_sw_sw (τ : (α × α) × α) : w15bEH1_sw (w15bEH1_sw τ) = τ := rfl

lemma w15bEH1_sw_injective : Function.Injective (w15bEH1_sw (α := α)) :=
  Function.LeftInverse.injective w15bEH1_sw_sw

lemma w15bEH1_tri_append3 (x y z : α) : ∀ l : List α,
    w15bEH1_tri (l ++ [x, y, z]) = w15bEH1_tri (l ++ [x, y]) ++ [((x, y), z)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
      have ih := w15bEH1_tri_append3 x y z (b :: c :: rest)
      simp only [List.cons_append] at ih ⊢
      rw [w15bEH1_tri_cons3, ih, w15bEH1_tri_cons3, List.cons_append]

lemma w15bEH1_tri_reverse : ∀ l : List α,
    w15bEH1_tri l.reverse = (w15bEH1_tri l).reverse.map w15bEH1_sw
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
      have ih := w15bEH1_tri_reverse (b :: c :: rest)
      have h1 : (a :: b :: c :: rest).reverse = rest.reverse ++ [c, b, a] := by simp
      have h2 : (b :: c :: rest).reverse = rest.reverse ++ [c, b] := by simp
      rw [h1, w15bEH1_tri_append3, ← h2, ih, w15bEH1_tri_cons3]
      simp [w15bEH1_sw]

lemma w15bEH1_count_tri_reverse [BEq α] [LawfulBEq α] (l : List α) (τ : (α × α) × α) :
    (w15bEH1_tri l.reverse).count τ = (w15bEH1_tri l).count (w15bEH1_sw τ) := by
  rw [w15bEH1_tri_reverse]
  conv_lhs => rw [← w15bEH1_sw_sw τ]
  rw [List.count_map_of_injective _ _ w15bEH1_sw_injective, List.count_reverse]

/-- A list sum as a sum over a finite type, weighted by multiplicities. -/
lemma w15bEH1_sum_map_eq {β : Type*} [Fintype β] [BEq β] [LawfulBEq β] (L : List β)
    (g : β → ℝ) : (L.map g).sum = ∑ τ, (L.count τ : ℝ) * g τ := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

/-- `log Π = Σ log` for nonzero factors. -/
lemma w15bEH1_log_prod {β : Type*} (L : List β) (f : β → ℝ) (h : ∀ x ∈ L, f x ≠ 0) :
    Real.log ((L.map f).prod) = (L.map (fun x => Real.log (f x))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have ha : f a ≠ 0 := h a (by simp)
    have hL : ∀ x ∈ L, f x ≠ 0 := fun x hx => h x (by simp [hx])
    have hp : (L.map f).prod ≠ 0 := List.prod_ne_zero (fun hm => by
      obtain ⟨x, hx, hx0⟩ := List.mem_map.1 hm
      exact hL x hx hx0)
    rw [Real.log_mul ha hp, ih hL]

end tri

/-! ### Paths -/

section paths

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
lemma w15bEH1_triCount (l : List V) (x y z : V) :
    triCount l x y z = (w15bEH1_tri l).count ((x, y), z) := by
  unfold triCount
  rw [w15bEH1_zip_eq]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The triples of a simple path of `G`: `G.Adj a b`, `G.Adj b c`, `a ≠ c`. -/
lemma w15bEH1_mem_tri : ∀ (l : List V), l.IsChain G.Adj → l.Nodup →
    ∀ τ ∈ w15bEH1_tri l, G.Adj τ.1.1 τ.1.2 ∧ G.Adj τ.1.2 τ.2 ∧ τ.1.1 ≠ τ.2
  | [], _, _, τ, h => by simp [w15bEH1_tri] at h
  | [_], _, _, τ, h => by simp [w15bEH1_tri] at h
  | [_, _], _, _, τ, h => by simp [w15bEH1_tri] at h
  | a :: b :: c :: rest, hc, hn, τ, h => by
      rw [w15bEH1_tri_cons3, List.mem_cons] at h
      rcases h with rfl | h
      · have h1 := List.isChain_cons_cons.1 hc
        have h2 := List.isChain_cons_cons.1 h1.2
        refine ⟨h1.1, h2.1, ?_⟩
        intro hac
        simp only at hac
        subst hac
        simp at hn
      · exact w15bEH1_mem_tri (b :: c :: rest) hc.tail (List.Nodup.of_cons hn) τ h

lemma w15bEH1_mem_pathsT {t : ℕ} {l : List V} :
    l ∈ pathsT G t ↔ l.length = t + 1 ∧ l.Nodup ∧ l.IsChain G.Adj := by
  unfold pathsT
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_shortLists h.2.1.length_le_card, h⟩⟩

/-- Peeling the newest vertex: the paths with `t + 2` vertices are the fresh one-step extensions
(`freshNbrs`, `WalksT4.lean`) of the paths with `t + 1` vertices. -/
lemma w15bEH1_sum_succ (t : ℕ) (f : List V → ℝ) :
    ∑ l ∈ pathsT G (t + 1), f l = ∑ l ∈ pathsT G t, ∑ x ∈ freshNbrs G l, f (x :: l) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => p.2 :: p.1) ?_ ?_ ?_ ?_
  · rintro ⟨l, x⟩ h
    simp only [Finset.mem_sigma] at h
    obtain ⟨hl, hx⟩ := h
    rw [w15bEH1_mem_pathsT] at hl ⊢
    obtain ⟨hlen, hnd, hch⟩ := hl
    match l, hlen, hnd, hch, hx with
    | [], hlen, _, _, _ => simp at hlen
    | v :: m, hlen, hnd, hch, hx =>
      simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx
      exact ⟨by simp [hlen], List.nodup_cons.2 ⟨hx.2, hnd⟩, List.IsChain.cons_cons hx.1.symm hch⟩
  · rintro ⟨l, x⟩ _ ⟨m, y⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro l hl
    rw [w15bEH1_mem_pathsT] at hl
    obtain ⟨hlen, hnd, hch⟩ := hl
    match l, hlen, hnd, hch with
    | [], hlen, _, _ => simp at hlen
    | [_], hlen, _, _ => simp at hlen
    | x :: v :: m, hlen, hnd, hch =>
      refine ⟨⟨v :: m, x⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      rw [w15bEH1_mem_pathsT]
      exact ⟨⟨by simpa using hlen, (List.nodup_cons.1 hnd).2, hch.tail⟩,
        (List.isChain_cons_cons.1 hch).1.symm, (List.nodup_cons.1 hnd).1⟩
  · intro _ _
    rfl

lemma w15bEH1_sum_zero (f : List V → ℝ) : ∑ l ∈ pathsT G 0, f l = ∑ v, f [v] := by
  symm
  refine Finset.sum_bij (fun v _ => [v]) ?_ ?_ ?_ ?_
  · intro v _
    rw [w15bEH1_mem_pathsT]
    simp
  · intro a _ b _ h
    simpa using h
  · intro l hl
    rw [w15bEH1_mem_pathsT] at hl
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hl.1
    exact ⟨v, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

variable {G}

/-- One step of the mass recursion: the extensions of `l` carry at most the mass of `l`. -/
lemma w15bEH1_step {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (kap : (V × V) × V → ℝ) (hk0 : ∀ τ, 0 ≤ kap τ)
    (hk1 : ∀ v p, ∑ q ∈ (G.neighborFinset v).erase p, kap ((q, v), p) ≤ d)
    (l : List V) (hne : l ≠ []) :
    ∑ x ∈ freshNbrs G l, liveWt d (x :: l) * ((w15bEH1_tri (x :: l)).map kap).prod ≤
      liveWt d l * ((w15bEH1_tri l).map kap).prod := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match l, hne with
  | [v], _ =>
    have hsub : freshNbrs G [v] ⊆ G.neighborFinset v := Finset.filter_subset _ _
    have hterm : ∀ x, liveWt d [x, v] * ((w15bEH1_tri [x, v]).map kap).prod =
        ((d : ℝ) + 1)⁻¹ := by
      intro x
      simp [liveWt, w15bEH1_tri]
    have h1 : liveWt d [v] * ((w15bEH1_tri [v]).map kap).prod = 1 := by
      simp [liveWt, w15bEH1_tri]
    simp only [hterm, h1]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((freshNbrs G [v]).card : ℝ) ≤ d + 1 := by
      have h := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h
      exact_mod_cast h.trans (hdeg v)
    calc ((freshNbrs G [v]).card : ℝ) * ((d : ℝ) + 1)⁻¹ ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  | v :: p :: rest, _ =>
    have hsub : freshNbrs G (v :: p :: rest) ⊆ (G.neighborFinset v).erase p := by
      intro x hx
      simp only [freshNbrs, Finset.mem_filter] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, hx.1⟩
      rintro rfl
      exact hx.2 (by simp)
    set P := liveWt d (v :: p :: rest) * ((w15bEH1_tri (v :: p :: rest)).map kap).prod with hPdef
    have hP : 0 ≤ P := mul_nonneg (liveWt_nonneg _ _) (List.prod_nonneg fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      exact hk0 b)
    have hterm : ∀ x, liveWt d (x :: v :: p :: rest) *
        ((w15bEH1_tri (x :: v :: p :: rest)).map kap).prod = (d : ℝ)⁻¹ * kap ((x, v), p) * P := by
      intro x
      rw [hPdef, liveWt_cons_cons_cons, w15bEH1_tri_cons3, List.map_cons, List.prod_cons]
      ring
    simp only [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hs : ∑ x ∈ freshNbrs G (v :: p :: rest), kap ((x, v), p) ≤ d :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hk0 _).trans (hk1 v p)
    calc (d : ℝ)⁻¹ * (∑ x ∈ freshNbrs G (v :: p :: rest), kap ((x, v), p)) * P
        ≤ (d : ℝ)⁻¹ * d * P := by gcongr
      _ = P := by rw [inv_mul_cancel₀ hd0.ne', one_mul]

/-- **Mass**: `Σ_{l ∈ pathsT G t} liveWt(l) Π_{τ ∈ tri l} κ(τ) ≤ n` for every kernel `κ ≥ 0` with
`Σ_{q ∈ N(v)∖{p}} κ((q,v),p) ≤ d`. -/
lemma w15bEH1_mass {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (kap : (V × V) × V → ℝ) (hk0 : ∀ τ, 0 ≤ kap τ)
    (hk1 : ∀ v p, ∑ q ∈ (G.neighborFinset v).erase p, kap ((q, v), p) ≤ d) (t : ℕ) :
    ∑ l ∈ pathsT G t, liveWt d l * ((w15bEH1_tri l).map kap).prod ≤ Fintype.card V := by
  induction t with
  | zero =>
    rw [w15bEH1_sum_zero]
    simp [liveWt, w15bEH1_tri]
  | succ t ih =>
    rw [w15bEH1_sum_succ]
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) ih
    refine w15bEH1_step hd hdeg kap hk0 hk1 l ?_
    rintro rfl
    have := ((w15bEH1_mem_pathsT G).1 hl).1
    simp at this

end paths

/-! ### Gibbs' inequality against a subprobability competitor -/

lemma w15bEH1_gibbs {ι : Type*} (s : Finset ι) (ν ρ π : ι → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i)
    (hν1 : ∑ i ∈ s, ν i = 1) (hρ : ∀ i ∈ s, 0 < ρ i) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (hπpos : ∀ i ∈ s, 0 < ν i → 0 < π i) (hsum : ∑ i ∈ s, ρ i * π i ≤ 1) :
    ∑ i ∈ s, ν i * Real.log (π i) ≤ relEnt s ν ρ := by
  have key : ∀ i ∈ s, ν i - ρ i * π i ≤ ν i * Real.log (ν i / ρ i) - ν i * Real.log (π i) := by
    intro i hi
    rcases (hν i hi).lt_or_eq with h | h
    · have hp := hπpos i hi h
      have hr := hρ i hi
      have hq : 0 < ρ i * π i / ν i := by positivity
      have hlog : Real.log (ν i / ρ i) - Real.log (π i) = -Real.log (ρ i * π i / ν i) := by
        rw [Real.log_div h.ne' hr.ne', Real.log_div (by positivity) h.ne',
          Real.log_mul hr.ne' hp.ne']
        ring
      have hle := Real.log_le_sub_one_of_pos hq
      have h3 : ν i * (ρ i * π i / ν i - 1) = ρ i * π i - ν i := by
        field_simp
      have h4 := mul_le_mul_of_nonneg_left hle h.le
      rw [h3] at h4
      have h5 : ν i * Real.log (ν i / ρ i) - ν i * Real.log (π i) =
          -(ν i * Real.log (ρ i * π i / ν i)) := by
        rw [← mul_sub, hlog]
        ring
      rw [h5]
      linarith
    · rw [← h]
      simp only [zero_mul, sub_self, zero_sub, neg_nonpos]
      exact mul_nonneg (hρ i hi).le (hπ i hi)
  have h := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hν1] at h
  unfold relEnt
  linarith

/-! ### The forward bound `klL ≤ H(ν|ρ_t)` -/

section forward

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The kernel `κ((q,v),p) = d W_v(p,q) / l_v(p)`. -/
noncomputable def w15bEH1_kap (d t : ℕ) (ν : List V → ℝ) (τ : (V × V) × V) : ℝ :=
  (d : ℝ) * transW G t ν τ.1.2 τ.2 τ.1.1 / lPort G t ν τ.1.2 τ.2

variable {G}

lemma w15bEH1_transW_nonneg {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) (v p q : V) :
    0 ≤ transW G t ν v p q :=
  Finset.sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (Nat.cast_nonneg _)

lemma w15bEH1_lPort_nonneg {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) (v p : V) :
    0 ≤ lPort G t ν v p :=
  Finset.sum_nonneg fun q _ => w15bEH1_transW_nonneg hν v p q

lemma w15bEH1_transW_eq_zero {t : ℕ} (ν : List V → ℝ) {v p q : V}
    (h : ¬ (G.Adj v p ∧ G.Adj v q ∧ q ≠ p)) : transW G t ν v p q = 0 := by
  unfold transW
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [w15bEH1_triCount, List.count_eq_zero.2, Nat.cast_zero, mul_zero]
  intro hm
  obtain ⟨_, hnd, hch⟩ := (w15bEH1_mem_pathsT G).1 hl
  obtain ⟨h1, h2, h3⟩ := w15bEH1_mem_tri G l hch hnd _ hm
  exact h ⟨h2, h1.symm, h3⟩

lemma w15bEH1_le_transW {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) {l : List V}
    (hl : l ∈ pathsT G t) {τ : (V × V) × V} (hτ : τ ∈ w15bEH1_tri l) :
    ν l ≤ transW G t ν τ.1.2 τ.2 τ.1.1 := by
  have hc : 1 ≤ triCount l τ.1.1 τ.1.2 τ.2 := by
    rw [w15bEH1_triCount]
    exact List.count_pos_iff.2 hτ
  calc ν l ≤ ν l * (triCount l τ.1.1 τ.1.2 τ.2 : ℝ) :=
        le_mul_of_one_le_right (hν.1 l hl) (by exact_mod_cast hc)
    _ ≤ transW G t ν τ.1.2 τ.2 τ.1.1 :=
        Finset.single_le_sum (f := fun l => ν l * (triCount l τ.1.1 τ.1.2 τ.2 : ℝ))
          (fun m hm => mul_nonneg (hν.1 m hm) (Nat.cast_nonneg _)) hl

lemma w15bEH1_kap_pos {d t : ℕ} (hd : 1 ≤ d) {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν)
    {l : List V} (hl : l ∈ pathsT G t) (hνl : 0 < ν l) {τ : (V × V) × V}
    (hτ : τ ∈ w15bEH1_tri l) : 0 < w15bEH1_kap G d t ν τ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hW := hνl.trans_le (w15bEH1_le_transW hν hl hτ)
  obtain ⟨_, hnd, hch⟩ := (w15bEH1_mem_pathsT G).1 hl
  obtain ⟨h1, h2, h3⟩ := w15bEH1_mem_tri G l hch hnd τ hτ
  have hq : τ.1.1 ∈ (G.neighborFinset τ.1.2).erase τ.2 := by
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨h3, h1.symm⟩
  have hL : transW G t ν τ.1.2 τ.2 τ.1.1 ≤ lPort G t ν τ.1.2 τ.2 :=
    Finset.single_le_sum (f := fun q => transW G t ν τ.1.2 τ.2 q)
      (fun q _ => w15bEH1_transW_nonneg hν _ _ q) hq
  unfold w15bEH1_kap
  exact div_pos (mul_pos hd0 hW) (hW.trans_le hL)

lemma w15bEH1_kap_nonneg {d t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν)
    (τ : (V × V) × V) : 0 ≤ w15bEH1_kap G d t ν τ := by
  unfold w15bEH1_kap
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (w15bEH1_transW_nonneg hν _ _ _))
    (w15bEH1_lPort_nonneg hν _ _)

lemma w15bEH1_kap_sum {d t : ℕ} {ν : List V → ℝ} (v p : V) :
    ∑ q ∈ (G.neighborFinset v).erase p, w15bEH1_kap G d t ν ((q, v), p) ≤ d := by
  unfold w15bEH1_kap
  simp only
  rw [← Finset.sum_div, ← Finset.mul_sum]
  change (d : ℝ) * lPort G t ν v p / lPort G t ν v p ≤ d
  rcases eq_or_ne (lPort G t ν v p) 0 with h | h
  · rw [h, div_zero]
    exact Nat.cast_nonneg _
  · rw [mul_div_assoc, div_self h, mul_one]

lemma w15bEH1_rhoT_pos {d : ℕ} (hd : 1 ≤ d) {t : ℕ} {l : List V} (hl : l ∈ pathsT G t) :
    0 < rhoT d l := by
  have hlen : l.length = t + 1 := ((w15bEH1_mem_pathsT G).1 hl).1
  have hne : l ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold rhoT liveWt
  split_ifs <;> positivity

/-- **Identity**: `Σ_l ν(l) log Π_{τ ∈ tri l} κ(τ) = klL`. -/
lemma w15bEH1_ident {d t : ℕ} (hd : 1 ≤ d) {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) :
    ∑ l ∈ pathsT G t, ν l * Real.log (((w15bEH1_tri l).map (w15bEH1_kap G d t ν)).prod) =
      klL G d t ν := by
  set κ := w15bEH1_kap G d t ν with hκ
  -- Step 1: log of the product is the sum of logs where `ν > 0`.
  have h1 : ∀ l ∈ pathsT G t, ν l * Real.log (((w15bEH1_tri l).map κ).prod) =
      ∑ τ, ν l * ((w15bEH1_tri l).count τ : ℝ) * Real.log (κ τ) := by
    intro l hl
    rcases (hν.1 l hl).lt_or_eq with h | h
    · rw [w15bEH1_log_prod _ _ fun τ hτ => (w15bEH1_kap_pos hd hν hl h hτ).ne',
        w15bEH1_sum_map_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
    · rw [← h]
      simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  -- Step 2: the inner sums are the transition counts.
  have h2 : ∀ τ : (V × V) × V, ∑ l ∈ pathsT G t, ν l * ((w15bEH1_tri l).count τ : ℝ) *
      Real.log (κ τ) = transW G t ν τ.1.2 τ.2 τ.1.1 * Real.log (κ τ) := by
    intro τ
    rw [← Finset.sum_mul]
    congr 1
    unfold transW
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w15bEH1_triCount]
  rw [Finset.sum_congr rfl fun τ _ => h2 τ]
  -- Step 3: reindex `τ = ((q, v), p)` and restrict to `p, q ∈ N(v)`, `q ≠ p`.
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  unfold klL
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_subset (Finset.subset_univ ((G.neighborFinset v).erase p))]
    · rfl
    · intro q _ hq
      rw [w15bEH1_transW_eq_zero ν, zero_mul]
      rintro ⟨hp, hq', hqp⟩
      exact hq (Finset.mem_erase.2 ⟨hqp, (SimpleGraph.mem_neighborFinset _ _ _).2 hq'⟩)
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [w15bEH1_transW_eq_zero ν, zero_mul]
    rintro ⟨hp', _, _⟩
    exact hp ((SimpleGraph.mem_neighborFinset _ _ _).2 hp')

/-- **Forward bound**: `klL ≤ H(ν|ρ_t)`. -/
theorem w15bEH1_klL_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (t : ℕ)
    (ν : List V → ℝ) (hν : IsLawOn (pathsT G t) ν) :
    klL G d t ν ≤ relEnt (pathsT G t) ν (rhoT d) := by
  rw [← w15bEH1_ident hd hν]
  set κ := w15bEH1_kap G d t ν
  refine w15bEH1_gibbs (pathsT G t) ν (rhoT d) (fun l => ((w15bEH1_tri l).map κ).prod)
    hν.1 hν.2 (fun l hl => w15bEH1_rhoT_pos hd hl) ?_ ?_ ?_
  · intro l _
    exact List.prod_nonneg fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      exact w15bEH1_kap_nonneg hν b
  · intro l hl h
    exact List.prod_pos fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact w15bEH1_kap_pos hd hν hl h hb
  · have hm := w15bEH1_mass hd hdeg κ (w15bEH1_kap_nonneg hν) (fun v p => w15bEH1_kap_sum v p) t
    have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
    calc ∑ l ∈ pathsT G t, rhoT d l * ((w15bEH1_tri l).map κ).prod
        = (Fintype.card V : ℝ)⁻¹ *
            ∑ l ∈ pathsT G t, liveWt d l * ((w15bEH1_tri l).map κ).prod := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by unfold rhoT; ring
      _ ≤ (Fintype.card V : ℝ)⁻¹ * Fintype.card V := mul_le_mul_of_nonneg_left hm hn
      _ ≤ 1 := by
          rcases eq_or_ne (Fintype.card V : ℝ) 0 with h | h
          · rw [h]; simp
          · rw [inv_mul_cancel₀ h]

end forward

/-! ### Reversal -/

section reverse

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma w15bEH1_rev_mem {t : ℕ} {l : List V} : l.reverse ∈ pathsT G t ↔ l ∈ pathsT G t := by
  have h : (fun a b => G.Adj b a) = G.Adj := by
    funext a b
    exact propext (G.adj_comm b a)
  simp only [w15bEH1_mem_pathsT, List.length_reverse, List.nodup_reverse, List.isChain_reverse, h]

lemma w15bEH1_sum_rev (t : ℕ) (f : List V → ℝ) :
    ∑ l ∈ pathsT G t, f l.reverse = ∑ l ∈ pathsT G t, f l := by
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact w15bEH1_rev_mem.2 hl
  · intro l hl
    exact w15bEH1_rev_mem.2 hl
  · intro l _
    exact List.reverse_reverse l
  · intro l _
    exact List.reverse_reverse l
  · intro l _
    rfl

lemma w15bEH1_law_rev {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) :
    IsLawOn (pathsT G t) (fun l => ν l.reverse) :=
  ⟨fun l hl => hν.1 _ (w15bEH1_rev_mem.2 hl), by rw [w15bEH1_sum_rev t ν]; exact hν.2⟩

omit [DecidableEq V] in
lemma w15bEH1_rhoT_rev (d : ℕ) (l : List V) : rhoT d l.reverse = rhoT d l := by
  unfold rhoT
  rw [liveWt_reverse]

lemma w15bEH1_relEnt_rev (d t : ℕ) (ν : List V → ℝ) :
    relEnt (pathsT G t) (fun l => ν l.reverse) (rhoT d) = relEnt (pathsT G t) ν (rhoT d) := by
  unfold relEnt
  rw [← w15bEH1_sum_rev t (fun l => ν l * Real.log (ν l / rhoT d l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w15bEH1_rhoT_rev]

lemma w15bEH1_transW_rev (t : ℕ) (ν : List V → ℝ) (v p q : V) :
    transW G t (fun l => ν l.reverse) v p q = transW G t ν v q p := by
  unfold transW
  rw [← w15bEH1_sum_rev t (fun l => ν l * (triCount l p v q : ℝ))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w15bEH1_triCount, w15bEH1_triCount, w15bEH1_count_tri_reverse]
  rfl

lemma w15bEH1_klL_rev (d t : ℕ) (ν : List V → ℝ) :
    klL G d t (fun l => ν l.reverse) = klR G d t ν := by
  unfold klL klR lPort rPort
  simp only [w15bEH1_transW_rev]

end reverse

/-- **EDGE-H1** (walks.md lines 407–412: "The chain rule for relative entropy and the log-sum
inequality give `H_ν ≥ Σ_{v,p≠q} W_v(p,q) log(dW_v(p,q)/l_v(p))`. … By reversal the same inequality
holds with `r_v(q)` replacing `l_v(p)`."). Same type as the template `edgeh1_node`. -/
theorem edgeh1_proof {d : ℕ} (hd : 2 ≤ d) : EdgeH1Stmt d := by
  intro V _ _ G _ hdeg t ν hν
  have hd1 : 1 ≤ d := by omega
  refine ⟨w15bEH1_klL_le hd1 hdeg t ν hν, ?_⟩
  rw [← w15bEH1_klL_rev d t ν, ← w15bEH1_relEnt_rev d t ν]
  exact w15bEH1_klL_le hd1 hdeg t _ (w15bEH1_law_rev hν)

/-- The template name (`WalksT2Sub.lean`), for the assembly `w15bFinal.lean`. -/
theorem edgeh1_node {d : ℕ} (hd : 2 ≤ d) : EdgeH1Stmt d := edgeh1_proof hd

end W15b
end Walks
end CritFPTAS
