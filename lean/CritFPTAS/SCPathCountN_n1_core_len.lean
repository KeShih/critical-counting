import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1 node [N1CA] `n1_core_len`: proof

`n1_core_len_proof hd : N1CAStmt d`, where `N1CAStmt d` is the Prop form of the frozen node
`SCPathCount.n1_core_len` (`SCPathCountStmts`; identity checked by `rfl` in `StmtCheck.lean`).
No `may_assume` hypothesis. Source (levels.md §1, quoted in the frozen docstring): "Direct a simple
alternative between core vertices from the later to the earlier one. Its initial run of `k`
reversed backbone steps ends strictly before reaching the earlier vertex. From this new start its
remaining length `l−k` must reach the known past. This is included in failure within `l−k` steps
even when the word continues after failure. … The initial run contributes `d^{-k}`, and for given
`k` the new start determines the original one. Sum `s ≤ l` and the geometric series in `k`."

## Proof (constant `C = 6`, chosen from `d ≥ 2` only; P16)

1. *Symmetry* (`Tlen_core_symm`, by `pl_reverse` and `seg_reverse`): `T_{ij,l} = T_{ji,l}`, so
   `corePairLen ≤ 2 Σ_j Q_j(l)` with `Q_j(r) = Σ_{i<j} T_{ji,r}` (paths oriented from the later
   vertex `X_j`).
2. *Failure words* (`rset_bound`): for a live prefix `σ`, `|σ| ≥ 2`, let `R(σ,r)` be the simple
   paths `[head σ, y₁, …, y_r]` with `y₁ ≠ σ[1]` that meet `σ` again. Then
   `π(σ) Σ_{R(σ,r)} d^{-r} ≤ ((d+1)/d) Σ_{l ⊒ σ, |l| < |σ|+r} Pr(P = l)`. Induction on `r` through
   the first step: a step into `σ` is a repeated arrival through `backs σ` (`disp_ge_backs`) with
   continuation mass `≤ (d+1)/d` (`sum_pfrom_len_le`, Kraft `survLen_le_one`); a fresh step `u`
   continues from `u :: σ` (`sufCls_split`).
3. *Group by the first failure* (`sufS_le_Lfail`): the right side is `π(σ) Σ_{s≤r} L_{σ,s}`.
4. *Backbone run* (`Tlen_step`): a path from `X_{j+1}` either leaves the backbone at once
   (then it lies in `R(P_{j+1}, r+1)`), or its first step is `X_j` and its tail is counted by
   `Q_j(r)` with weight `d^{-1}`. Hence `Q_{j+1}(r+1) ≤ ((d+1)/d) Λ_{j+1} + d^{-1} Q_j(r)`, with
   `Λ_j = Σ_{1≤s≤l} L_{j,s}` (`Q_le`).
5. *Geometric series in `k`* (`geoAcc_sum_le`): `Σ_j Q_j(l) ≤ ((d+1)/(d-1)) Σ_j Λ_j ≤ 3 Σ_j Λ_j`.

Unrolling 4–5 is the source's decomposition: `k` backbone steps (`d^{-k}`), then the first failure
from `P_{j+1-k}` within `l−k` steps, then the continuation.

Reused (root, exact names): `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.pl`, `Walks.mem_pl`,
`Walks.pl_reverse`, `Walks.wd`, `Walks.shortLists`, `Walks.mem_shortLists`, `Walks.liveSet`,
`Walks.liveWt_cons_cons_cons`, `Walks.liveWt_pos`, `Walks.survLen_le_one`, `Walks.backs`,
`Walks.disp_ge_backs`, `Walks.disp_nonneg`, `Walks.freshNbrs`, `Walks.live_cons_fresh`,
`Walks.sufCls_split`, `Walks.mem_sufCls`, `Walks.sum_le_of_inj`, `Walks.sum_biUnion_le'`,
`Walks.W15b.w15bE21_pfrom_rev_live`; `SCPathCount.Tlen_nonneg`, `SCPathCount.Lfail_nonneg`
(`SCPathCountBasic`). Helpers are in the namespace `SCPathCount.N1CAAux`.

Imports only the sorry-free `SCPathCountStmts`, `SCPathCountBasic` (and through them root modules).
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1CAAux

section general

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `R(σ, r)`: simple paths `ρ = [head σ, y₁, …, y_r]` whose first step avoids the predecessor
`σ[1]` and which meet `σ` again (failure words of the stopped walk continued from `σ`). -/
noncomputable def Rset (σ : List V) (r : ℕ) : Finset (List V) :=
  (shortLists V).filter (fun ρ => ρ.head? = σ.head? ∧ ρ.length = r + 1 ∧ ρ.Nodup ∧
    ρ.IsChain G.Adj ∧ ρ[1]? ≠ σ[1]? ∧ ∃ z ∈ ρ.tail, z ∈ σ)

variable {G}

lemma mem_Rset {σ ρ : List V} {r : ℕ} : ρ ∈ Rset G σ r ↔ (ρ.head? = σ.head? ∧ ρ.length = r + 1 ∧
    ρ.Nodup ∧ ρ.IsChain G.Adj ∧ ρ[1]? ≠ σ[1]? ∧ ∃ z ∈ ρ.tail, z ∈ σ) := by
  unfold Rset; rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_shortLists h.2.2.1.length_le_card, h⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma wd_le_liveWt_reverse {d : ℕ} (hd : 1 ≤ d) (ρ : List V) (hρ : ρ ≠ []) :
    wd d ρ ≤ ((d : ℝ) + 1) / d * liveWt d ρ.reverse := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold wd liveWt
  rw [List.length_reverse]
  have hlen : 1 ≤ ρ.length := List.length_pos_iff.2 hρ
  by_cases h1 : ρ.length ≤ 1
  · rw [if_pos h1, show ρ.length - 1 = 0 by omega, pow_zero, mul_one, le_div_iff₀ hd0]
    linarith
  · rw [if_neg h1, show ρ.length - 1 = (ρ.length - 2) + 1 by omega, pow_succ]
    apply le_of_eq
    field_simp

/-- **Continuation mass**: the simple paths of length `r` from a vertex have total weight
`Σ d^{-r} ≤ (d+1)/d` (Kraft at a fixed length, `survLen_le_one`). -/
lemma sum_pfrom_len_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) (r : ℕ) :
    ∑ ρ ∈ (pfrom G y).filter (fun ρ => ρ.length = r + 1), wd d ρ ≤ ((d : ℝ) + 1) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc ∑ ρ ∈ (pfrom G y).filter (fun ρ => ρ.length = r + 1), wd d ρ
      ≤ ∑ ρ ∈ (liveSet G y).filter (fun l => l.length = r + 1),
          ((d : ℝ) + 1) / d * liveWt d ρ := by
        refine sum_le_of_inj List.reverse
          (fun _ _ => mul_nonneg (by positivity) (liveWt_nonneg d _)) ?_ ?_ ?_
        · intro ρ hρ
          rw [mem_filter] at hρ ⊢
          exact ⟨W15b.w15bE21_pfrom_rev_live hρ.1, by simp [hρ.2]⟩
        · intro x _ y _ h; exact List.reverse_injective h
        · intro ρ hρ
          rw [mem_filter, mem_pfrom] at hρ
          exact wd_le_liveWt_reverse hd ρ (ne_nil_of_head hρ.1.1)
    _ = ((d : ℝ) + 1) / d * survLen G d y (r + 1) := by rw [survLen, mul_sum]
    _ ≤ ((d : ℝ) + 1) / d * 1 :=
        mul_le_mul_of_nonneg_left (survLen_le_one hd hdeg y _) (by positivity)
    _ = _ := mul_one _

/-- **Failure words** (step 2 of the module docstring). -/
theorem rset_bound {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∀ (r : ℕ) (σ : List V), IsLive G a σ → 2 ≤ σ.length →
      liveWt d σ * ∑ ρ ∈ Rset G σ r, wd d ρ ≤
        ((d : ℝ) + 1) / d * ∑ l ∈ (sufCls G a σ).filter (fun l => l.length < σ.length + r),
          disp G d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  intro r
  induction r with
  | zero =>
    intro σ _ _
    have hR : Rset G σ 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun ρ hρ => ?_
      obtain ⟨-, hlen, -, -, -, z, hz, -⟩ := mem_Rset.1 hρ
      match ρ, hlen, hz with
      | [_], _, hz => simp at hz
    rw [hR, sum_empty, mul_zero]
    exact mul_nonneg hc (sum_nonneg fun l hl =>
      disp_nonneg a hd hdeg (mem_sufCls.1 (mem_filter.1 hl).1).1)
  | succ r ih =>
    intro σ hσ hlen2
    rcases σ with _ | ⟨v, _ | ⟨w, t⟩⟩
    · simp at hlen2
    · simp at hlen2
    set σ := v :: w :: t with hσdef
    set R := Rset G σ (r + 1) with hRdef
    set T1 := (backs G σ).biUnion (fun y => (pfrom G y).filter (fun ρ => ρ.length = r + 1))
      with hT1def
    set T2 := (freshNbrs G σ).biUnion (fun u => Rset G (u :: σ) r) with hT2def
    -- shape of the members of `R`
    have hshape : ∀ ρ ∈ R, ∃ u ρ'', ρ = v :: u :: ρ'' := by
      intro ρ hρ
      obtain ⟨hh, hlen, -⟩ := mem_Rset.1 hρ
      match ρ, hh, hlen with
      | v' :: u :: ρ'', hh, _ =>
        simp only [List.head?_cons, hσdef, Option.some.injEq] at hh
        exact ⟨u, ρ'', by rw [hh]⟩
    have hwd : ∀ ρ ∈ R, wd d ρ = (d : ℝ)⁻¹ * wd d ρ.tail := by
      intro ρ hρ
      obtain ⟨u, ρ'', rfl⟩ := hshape ρ hρ
      simp only [wd, List.length_cons, List.tail_cons]
      rw [show ρ''.length + 1 + 1 - 1 = (ρ''.length + 1 - 1) + 1 by omega, pow_succ']
    have hinj : ∀ x ∈ R, ∀ y ∈ R, List.tail x = List.tail y → x = y := by
      intro x hx y hy h
      obtain ⟨u, ρ'', rfl⟩ := hshape x hx
      obtain ⟨u', ρ3, rfl⟩ := hshape y hy
      simp only [List.tail_cons] at h
      rw [h]
    have hsub : R.image List.tail ⊆ T1 ∪ T2 := by
      intro ρt hρt
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hρt
      obtain ⟨u, ρ'', rfl⟩ := hshape ρ hρ
      obtain ⟨-, hlen, hnd, hch, h1, z, hz, hzσ⟩ := mem_Rset.1 hρ
      simp only [List.tail_cons]
      have hadj : G.Adj v u := (List.isChain_cons_cons.1 hch).1
      have huw : u ≠ w := by
        intro h; apply h1; simp [hσdef, h]
      have hvu : v ∉ u :: ρ'' := (List.nodup_cons.1 hnd).1
      have hnd' : (u :: ρ'').Nodup := (List.nodup_cons.1 hnd).2
      have hch' : (u :: ρ'').IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
      by_cases hu : u ∈ σ
      · refine mem_union_left _ (mem_biUnion.2 ⟨u, ?_, ?_⟩)
        · have hut : u ∈ t := by
            rw [hσdef] at hu
            rcases List.mem_cons.1 hu with h | h
            · exact absurd (h ▸ List.mem_cons_self) hvu
            · rcases List.mem_cons.1 h with h | h
              · exact absurd h huw
              · exact h
          simp only [hσdef, backs, mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hadj, hut⟩
        · rw [mem_filter, mem_pfrom]
          exact ⟨⟨rfl, hnd', hch'⟩, by simpa using hlen⟩
      · refine mem_union_right _ (mem_biUnion.2 ⟨u, ?_, ?_⟩)
        · simp only [hσdef, freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hadj, by rw [← hσdef]; exact hu⟩
        · rw [mem_Rset]
          refine ⟨rfl, by simpa using hlen, hnd', hch', ?_, ?_⟩
          · rcases ρ'' with _ | ⟨x, ρ3⟩
            · simp [hσdef]
            · simp only [hσdef, List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq,
                Option.some.injEq]
              rintro rfl
              exact hvu (by simp)
          · simp only [List.tail_cons] at hz
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact absurd hzσ hu
            · exact ⟨z, hz', List.mem_cons_of_mem _ hzσ⟩
    have hnnT : ∀ ρ ∈ T1 ∪ T2, 0 ≤ wd d ρ := fun ρ _ => wd_nonneg d ρ
    -- the sum over `R`
    have h1 : ∑ ρ ∈ R, wd d ρ ≤ (d : ℝ)⁻¹ * (∑ ρ ∈ T1, wd d ρ + ∑ ρ ∈ T2, wd d ρ) := by
      rw [sum_congr rfl hwd, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sum_image (f := wd d) hinj]
      refine (sum_le_sum_of_subset_of_nonneg hsub fun ρ hρ _ => hnnT ρ hρ).trans ?_
      have := sum_union_inter (s₁ := T1) (s₂ := T2) (f := wd d)
      have h0 : 0 ≤ ∑ ρ ∈ T1 ∩ T2, wd d ρ := sum_nonneg fun ρ _ => wd_nonneg d ρ
      linarith
    have hT1 : ∑ ρ ∈ T1, wd d ρ ≤ (backs G σ).card * (((d : ℝ) + 1) / d) := by
      refine (sum_biUnion_le' _ _ _ fun _ _ ρ _ => wd_nonneg d ρ).trans ?_
      refine (sum_le_sum fun y _ => sum_pfrom_len_le hd hdeg y r).trans ?_
      rw [sum_const, nsmul_eq_mul]
    have hT2 : ∑ ρ ∈ T2, wd d ρ ≤ ∑ u ∈ freshNbrs G σ, ∑ ρ ∈ Rset G (u :: σ) r, wd d ρ :=
      sum_biUnion_le' _ _ _ fun _ _ ρ _ => wd_nonneg d ρ
    have hback := disp_ge_backs hd hdeg hσ
    have hwt : ∀ u, liveWt d (u :: σ) = liveWt d σ / d := fun u => liveWt_cons_cons_cons d u v w t
    have hIH : ∀ u ∈ freshNbrs G σ, liveWt d σ * ((d : ℝ)⁻¹ * ∑ ρ ∈ Rset G (u :: σ) r, wd d ρ) ≤
        ((d : ℝ) + 1) / d * ∑ l ∈ (sufCls G a (u :: σ)).filter
          (fun l => l.length < σ.length + (r + 1)), disp G d l := by
      intro u hu
      have hu' := live_cons_fresh hσ hu
      have := ih (u :: σ) hu' (by simp only [List.length_cons]; omega)
      rw [← mul_assoc, ← div_eq_mul_inv, ← hwt]
      refine this.trans (le_of_eq ?_)
      congr 2
      refine filter_congr fun l _ => ?_
      simp only [List.length_cons]; omega
    have hsplit : ∑ l ∈ (sufCls G a σ).filter (fun l => l.length < σ.length + (r + 1)),
        disp G d l = disp G d σ + ∑ u ∈ freshNbrs G σ, ∑ l ∈ (sufCls G a (u :: σ)).filter
          (fun l => l.length < σ.length + (r + 1)), disp G d l := by
      rw [sum_filter, sufCls_split a hσ, if_pos (by omega)]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      rw [sum_filter]
    have hL := liveWt_nonneg d σ
    calc liveWt d σ * ∑ ρ ∈ R, wd d ρ
        ≤ liveWt d σ * ((d : ℝ)⁻¹ * (∑ ρ ∈ T1, wd d ρ + ∑ ρ ∈ T2, wd d ρ)) :=
          mul_le_mul_of_nonneg_left h1 hL
      _ ≤ liveWt d σ * ((d : ℝ)⁻¹ * ((backs G σ).card * (((d : ℝ) + 1) / d) +
            ∑ u ∈ freshNbrs G σ, ∑ ρ ∈ Rset G (u :: σ) r, wd d ρ)) := by
          gcongr
      _ = ((d : ℝ) + 1) / d * (liveWt d σ * (backs G σ).card / d) +
            ∑ u ∈ freshNbrs G σ, liveWt d σ * ((d : ℝ)⁻¹ *
              ∑ ρ ∈ Rset G (u :: σ) r, wd d ρ) := by
          rw [mul_add, mul_add, mul_sum, mul_sum]
          congr 1
          field_simp
      _ ≤ ((d : ℝ) + 1) / d * disp G d σ + ∑ u ∈ freshNbrs G σ,
            ((d : ℝ) + 1) / d * ∑ l ∈ (sufCls G a (u :: σ)).filter
              (fun l => l.length < σ.length + (r + 1)), disp G d l :=
          add_le_add (mul_le_mul_of_nonneg_left hback hc) (sum_le_sum hIH)
      _ = _ := by rw [hsplit, mul_add, mul_sum]

/-- **Group by the first failure** (step 3): the failure words of length `< |τ| + r` carry
`π(τ) Σ_{1 ≤ s ≤ r} L_{τ,s}`, and `r ≤ l`. -/
lemma sufS_le_Lfail {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {τ : List V}
    (hτ : IsLive G a τ) {r l : ℕ} (hrl : r ≤ l) :
    ∑ l' ∈ (sufCls G a τ).filter (fun l' => l'.length < τ.length + r), disp G d l' ≤
      liveWt d τ * ∑ s ∈ Icc 1 l, Lfail G d τ s := by
  have hL : 0 < liveWt d τ := liveWt_pos hd τ
  have hlast : τ.getLast? = some a := hτ.1
  have hLf : ∀ s, liveWt d τ * Lfail G d τ s = ∑ l' ∈ (sufCls G a τ).filter
      (fun l' => l'.length = τ.length + s - 1), disp G d l' := by
    intro s
    simp only [Lfail, hlast]
    rw [← sum_div, mul_div_cancel₀ _ hL.ne']
  have hnn : ∀ l' ∈ sufCls G a τ, 0 ≤ disp G d l' :=
    fun l' hl' => disp_nonneg a hd hdeg (mem_sufCls.1 hl').1
  rw [mul_sum, sum_congr rfl fun s _ => hLf s]
  calc _ ≤ ∑ l' ∈ (Icc 1 l).biUnion (fun s => (sufCls G a τ).filter
          (fun l' => l'.length = τ.length + s - 1)), disp G d l' := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro l' hl'
          rw [mem_filter] at hl'
          have hge : τ.length ≤ l'.length := (mem_sufCls.1 hl'.1).2.length_le
          rw [mem_biUnion]
          exact ⟨l'.length + 1 - τ.length, mem_Icc.2 ⟨by omega, by omega⟩,
            mem_filter.2 ⟨hl'.1, by omega⟩⟩
        · intro l' hl' _
          obtain ⟨s, -, hs⟩ := mem_biUnion.1 hl'
          exact hnn l' (mem_filter.1 hs).1
    _ ≤ _ := sum_biUnion_le' _ _ _ fun s _ l' hl' => hnn l' (mem_filter.1 hl').1

end general

section path

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
lemma seg_ge (P : List V) {i j : ℕ} (h : i ≤ j) :
    seg P j i = ((P.drop i).take (j + 1 - i)).reverse := by
  unfold seg
  rcases h.lt_or_eq with h | rfl
  · rw [if_neg (by omega)]
  · rw [if_pos le_rfl, show i + 1 - i = 1 by omega]
    rcases P.drop i with _ | ⟨b, t⟩ <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The backbone segment reversed is the segment in the other direction. -/
lemma seg_reverse (P : List V) (i j : ℕ) : (seg P i j).reverse = seg P j i := by
  rcases le_total i j with h | h
  · rw [seg_ge P h]; unfold seg; rw [if_pos h]
  · rw [seg_ge P h, List.reverse_reverse]; unfold seg; rw [if_pos h]

omit [Fintype V] [DecidableEq V] in
lemma seg_succ (P : List V) {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < P.length) :
    seg P (j + 1) i = P[j + 1] :: seg P j i := by
  rw [seg_ge P (by omega : i ≤ j + 1), seg_ge P hij,
    show j + 1 + 1 - i = (j + 1 - i) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show i + (j + 1 - i) = j + 1 by omega, List.getElem?_eq_getElem hj]
  simp

omit [Fintype V] [DecidableEq V] in
lemma seg_self (P : List V) {j : ℕ} (hj : j < P.length) : seg P j j = [P[j]] := by
  rw [seg_ge P le_rfl, show j + 1 - j = 1 by omega, List.take_one, List.head?_drop,
    List.getElem?_eq_getElem hj]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma prefixAt_succ {P : List V} {j : ℕ} (hj : j + 1 < P.length) :
    prefixAt P (j + 1) = P[j + 1] :: prefixAt P j := by
  unfold prefixAt
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp

omit [Fintype V] [DecidableEq V] in
lemma prefixAt_head {P : List V} {j : ℕ} (hj : j < P.length) :
    (prefixAt P j).head? = some P[j] := by
  cases j with
  | zero =>
    unfold prefixAt
    cases P with
    | nil => simp at hj
    | cons x t => simp
  | succ j => rw [prefixAt_succ hj]; rfl

omit [Fintype V] [DecidableEq V] in
lemma prefixAt_length {P : List V} {j : ℕ} (hj : j < P.length) :
    (prefixAt P j).length = j + 1 := by
  simp [prefixAt]; omega

omit [Fintype V] [DecidableEq V] in
lemma mem_prefixAt {P : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    P[i] ∈ prefixAt P j := by
  unfold prefixAt
  rw [List.mem_reverse]
  have h : (P.take (j + 1))[i]'(by simp; omega) = P[i] := by simp
  rw [← h]
  exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The live prefix `P_j = [X_j, …, X_0]` of a simple backbone is live from `X_0`. -/
lemma prefixAt_live {P : List V} (hP : IsSimplePath G P) {j : ℕ} (hj : j < P.length) :
    IsLive G (P[0]'(by omega)) (prefixAt P j) := by
  refine ⟨?_, List.nodup_reverse.2 (hP.1.sublist (List.take_sublist _ _)),
    List.isChain_reverse.2 ((hP.2.take _).imp fun _ _ h => h.symm)⟩
  unfold prefixAt
  rw [List.getLast?_reverse, List.head?_take, if_neg (by omega)]
  cases P with
  | nil => simp at hj
  | cons x t => simp

/-- `T_{ji,r}` on core labels, as a sum over simple paths. -/
lemma Tlen_core {d : ℕ} {P : List V} {i j : ℕ} (hj : j < P.length) (hi : i < P.length)
    (r : ℕ) : Tlen G d P (j, none) (i, none) r =
      ∑ π ∈ (pl G P[j] P[i]).filter (fun π => π.length = r + 1 ∧ π ≠ seg P j i), wd d π := by
  simp [Tlen, img, natRoute, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi]

lemma Tlen_none {d : ℕ} {P : List V} {j : ℕ} (hj : P.length ≤ j) (b : Label V) (r : ℕ) :
    Tlen G d P (j, none) b r = 0 := by
  simp [Tlen, img, List.getElem?_eq_none hj]

lemma Tlen_none' {d : ℕ} {P : List V} {i : ℕ} (hi : P.length ≤ i) (a : Label V) (r : ℕ) :
    Tlen G d P a (i, none) r = 0 := by
  unfold Tlen
  split
  · rename_i x y hx hy
    simp [img, List.getElem?_eq_none hi] at hy
  · rfl

/-- **Symmetry** `T_{ij,r} = T_{ji,r}` on core labels (`pl_reverse`, `seg_reverse`). -/
lemma Tlen_core_symm {d : ℕ} (P : List V) (i j r : ℕ) :
    Tlen G d P (i, none) (j, none) r = Tlen G d P (j, none) (i, none) r := by
  by_cases hi : i < P.length
  · by_cases hj : j < P.length
    · rw [Tlen_core hi hj, Tlen_core hj hi]
      refine sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
      · intro π hπ
        rw [mem_filter] at hπ ⊢
        refine ⟨pl_reverse hπ.1, by simpa using hπ.2.1, fun h => hπ.2.2 ?_⟩
        rw [← List.reverse_reverse π, h, seg_reverse]
      · intro π hπ
        rw [mem_filter] at hπ ⊢
        refine ⟨pl_reverse hπ.1, by simpa using hπ.2.1, fun h => hπ.2.2 ?_⟩
        rw [← List.reverse_reverse π, h, seg_reverse]
      · intro π _; simp
      · intro π _; simp
      · intro π _; simp [wd]
    · rw [Tlen_none' (by omega), Tlen_none (by omega)]
  · rw [Tlen_none (by omega), Tlen_none' (by omega)]

/-- Distinct core vertices are not joined by a path of length `0`. -/
lemma Tlen_len_zero {d : ℕ} {P : List V} (hP : P.Nodup) {i j : ℕ} (hij : i ≠ j) :
    Tlen G d P (j, none) (i, none) 0 = 0 := by
  by_cases hj : j < P.length
  · by_cases hi : i < P.length
    · rw [Tlen_core hj hi]
      refine sum_eq_zero fun π hπ => ?_
      exfalso
      rw [mem_filter, mem_pl] at hπ
      obtain ⟨⟨h1, h2, -, -⟩, hlen, -⟩ := hπ
      match π, hlen with
      | [z], _ =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
        exact hij ((List.Nodup.getElem_inj_iff hP).1 (h2.symm.trans h1))
    · exact Tlen_none' (by omega) _ _
  · exact Tlen_none (by omega) _ _

/-- **Backbone run, one step** (step 4 of the module docstring). A path from `X_{j+1}` to an
earlier `X_i` either leaves the backbone at its first step, and is then a failure word from
`P_{j+1}` ending at `X_i`, or its first step is `X_j` and its tail is a path from `X_j` to
`X_i` other than the segment (impossible for `i = j`). -/
lemma Tlen_step {d : ℕ} {P : List V} {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 < P.length) (r : ℕ) :
    Tlen G d P (j + 1, none) (i, none) (r + 1) ≤
      ∑ ρ ∈ (Rset G (prefixAt P (j + 1)) (r + 1)).filter (fun ρ => ρ.getLast? = P[i]?),
          wd d ρ +
        (if i < j then (d : ℝ)⁻¹ * Tlen G d P (j, none) (i, none) r else 0) := by
  have hi : i < P.length := by omega
  have hj' : j < P.length := by omega
  rw [Tlen_core hj hi, List.getElem?_eq_getElem hi]
  set A := (pl G P[j + 1] P[i]).filter
    (fun π => π.length = r + 1 + 1 ∧ π ≠ seg P (j + 1) i) with hA
  have e := sum_filter_add_sum_filter_not A (fun π => π[1]? = some P[j]) (wd d)
  -- leaving the backbone at once
  have b1 : ∑ π ∈ A.filter (fun π => ¬ π[1]? = some P[j]), wd d π ≤
      ∑ ρ ∈ (Rset G (prefixAt P (j + 1)) (r + 1)).filter (fun ρ => ρ.getLast? = some P[i]),
        wd d ρ := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun ρ _ _ => wd_nonneg d ρ
    intro π hπ
    rw [mem_filter, hA, mem_filter, mem_pl] at hπ
    obtain ⟨⟨⟨h1, h2, hnd, hch⟩, hlen, -⟩, h3⟩ := hπ
    rw [mem_filter, mem_Rset, prefixAt_succ hj]
    refine ⟨⟨h1, hlen, hnd, hch, ?_, P[i], ?_,
      List.mem_cons_of_mem _ (mem_prefixAt hij hj')⟩, h2⟩
    · rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?, prefixAt_head hj']; exact h3
    · rcases π with _ | ⟨x', _ | ⟨u, t⟩⟩
      · simp at hlen
      · simp at hlen
      · rw [List.getLast?_cons_cons] at h2
        exact List.mem_of_getLast? h2
  -- first step along the backbone
  have b2 : ∑ π ∈ A.filter (fun π => π[1]? = some P[j]), wd d π ≤
      (if i < j then (d : ℝ)⁻¹ * Tlen G d P (j, none) (i, none) r else 0) := by
    split_ifs with hlt
    · rw [Tlen_core hj' hi, mul_sum]
      refine sum_le_of_inj List.tail (fun _ _ => mul_nonneg (by positivity) (wd_nonneg d _))
        ?_ ?_ ?_
      · intro π hπ
        rw [mem_filter, hA, mem_filter, mem_pl] at hπ
        obtain ⟨⟨⟨h1, h2, hnd, hch⟩, hlen, hne⟩, h3⟩ := hπ
        rcases π with _ | ⟨x', _ | ⟨u, t⟩⟩
        · simp at hlen
        · simp at hlen
        · simp only [List.head?_cons, Option.some.injEq] at h1
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
          subst h1 h3
          rw [mem_filter, mem_pl]
          refine ⟨⟨rfl, by rwa [List.getLast?_cons_cons] at h2, (List.nodup_cons.1 hnd).2,
            (List.isChain_cons_cons.1 hch).2⟩, by simpa using hlen, fun h => hne ?_⟩
          rw [seg_succ P hij hj]
          simp only [List.tail_cons] at h
          rw [h]
      · intro π₁ hπ₁ π₂ hπ₂ h
        have h₁ := ((mem_pl.1 (mem_filter.1 (mem_filter.1 hπ₁).1).1).1)
        have h₂ := ((mem_pl.1 (mem_filter.1 (mem_filter.1 hπ₂).1).1).1)
        rw [← List.cons_head?_tail h₁, ← List.cons_head?_tail h₂, h]
      · intro π hπ
        have hlen := (mem_filter.1 (mem_filter.1 hπ).1).2.1
        unfold wd
        rw [List.length_tail, hlen, show r + 1 + 1 - 1 = r + 1 by omega,
          show r + 1 - 1 = r by omega, pow_succ']
    · have hij' : i = j := by omega
      subst hij'
      refine (sum_eq_zero fun π hπ => ?_).le
      exfalso
      rw [mem_filter, hA, mem_filter, mem_pl] at hπ
      obtain ⟨⟨⟨h1, h2, hnd, -⟩, hlen, hne⟩, h3⟩ := hπ
      rcases π with _ | ⟨x', _ | ⟨u, _ | ⟨z, t⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [List.head?_cons, Option.some.injEq] at h1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
        apply hne
        rw [seg_succ P le_rfl hj, seg_self P hj', h1, h3]
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at h2
        have hmem := List.mem_of_getLast? h2
        rw [← h3] at hmem
        exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 hmem
  linarith

end path

/-- Accumulated geometric bound: `B_0 = c Λ_0`, `B_{j+1} = c Λ_{j+1} + q B_j`. -/
noncomputable def geoAcc (c q : ℝ) (Λ : ℕ → ℝ) : ℕ → ℝ
  | 0 => c * Λ 0
  | j + 1 => c * Λ (j + 1) + q * geoAcc c q Λ j

lemma geoAcc_nonneg {c q : ℝ} {Λ : ℕ → ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hΛ : ∀ j, 0 ≤ Λ j) :
    ∀ j, 0 ≤ geoAcc c q Λ j
  | 0 => mul_nonneg hc (hΛ 0)
  | j + 1 => add_nonneg (mul_nonneg hc (hΛ _)) (mul_nonneg hq (geoAcc_nonneg hc hq hΛ j))

lemma geoAcc_sum_eq (c q : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), geoAcc c q Λ j =
      c * ∑ j ∈ range (n + 1), Λ j + q * ∑ j ∈ range n, geoAcc c q Λ j := by
  induction n with
  | zero => simp [geoAcc]
  | succ n ih =>
    have e1 := sum_range_succ (geoAcc c q Λ) (n + 1)
    have e2 := sum_range_succ Λ (n + 1)
    have e3 : geoAcc c q Λ (n + 1) = c * Λ (n + 1) + q * geoAcc c q Λ n := rfl
    have e4 := sum_range_succ (geoAcc c q Λ) n
    linear_combination e1 + ih - c * e2 + e3 - q * e4

/-- **Geometric series in `k`** (step 5): `(1-q) Σ_{j<n} B_j ≤ c Σ_{j<n} Λ_j`. -/
lemma geoAcc_sum_le {c q : ℝ} {Λ : ℕ → ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hΛ : ∀ j, 0 ≤ Λ j)
    (n : ℕ) : (1 - q) * ∑ j ∈ range n, geoAcc c q Λ j ≤ c * ∑ j ∈ range n, Λ j := by
  cases n with
  | zero => simp
  | succ n =>
    have h := geoAcc_sum_eq c q Λ n
    have h2 : ∑ j ∈ range (n + 1), geoAcc c q Λ j =
        ∑ j ∈ range n, geoAcc c q Λ j + geoAcc c q Λ n := sum_range_succ _ _
    have h3 := mul_nonneg hq (geoAcc_nonneg hc hq hΛ n)
    have e : (1 - q) * ∑ j ∈ range (n + 1), geoAcc c q Λ j =
        c * ∑ j ∈ range (n + 1), Λ j - q * geoAcc c q Λ n := by
      linear_combination h - q * h2
    linarith

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The backbone recursion** (step 4): `Q_j(r) = Σ_{i<j} T_{ji,r} ≤ B_j` for all `r ≤ l`,
with `Λ_j = Σ_{1≤s≤l} L_{j,s}`, `c = (d+1)/d`, `q = 1/d`. -/
theorem Q_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V}
    (hP : IsSimplePath G P) (l : ℕ) :
    ∀ j, ∀ r ≤ l, ∑ i ∈ range j, Tlen G d P (j, none) (i, none) r ≤
      geoAcc (((d : ℝ) + 1) / d) (d : ℝ)⁻¹
        (fun j => ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P j) s) j := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hΛ : ∀ j, 0 ≤ ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P j) s :=
    fun j => sum_nonneg fun s _ => Lfail_nonneg hd hdeg _ s
  have hB := geoAcc_nonneg (c := ((d : ℝ) + 1) / d) (q := (d : ℝ)⁻¹) (by positivity)
    (by positivity) hΛ
  intro j
  induction j with
  | zero => intro r _; rw [range_zero, sum_empty]; exact hB 0
  | succ j ih =>
    intro r hr
    by_cases hj : j + 1 < P.length
    · cases r with
      | zero =>
        rw [sum_eq_zero fun i hi => Tlen_len_zero hP.1 (by simp at hi; omega)]
        exact hB _
      | succ r =>
        have hstep : ∀ i ∈ range (j + 1), Tlen G d P (j + 1, none) (i, none) (r + 1) ≤
            ∑ ρ ∈ (Rset G (prefixAt P (j + 1)) (r + 1)).filter (fun ρ => ρ.getLast? = P[i]?),
              wd d ρ +
            (if i < j then (d : ℝ)⁻¹ * Tlen G d P (j, none) (i, none) r else 0) :=
          fun i hi => Tlen_step (Nat.lt_succ_iff.1 (mem_range.1 hi)) hj r
        have hsec : ∑ i ∈ range (j + 1),
            (if i < j then (d : ℝ)⁻¹ * Tlen G d P (j, none) (i, none) r else 0) =
            (d : ℝ)⁻¹ * ∑ i ∈ range j, Tlen G d P (j, none) (i, none) r := by
          rw [sum_range_succ, if_neg (lt_irrefl j), add_zero, mul_sum]
          exact sum_congr rfl fun i hi => if_pos (mem_range.1 hi)
        refine (sum_le_sum hstep).trans ?_
        rw [sum_add_distrib, hsec]
        -- the fibres over the endpoint are disjoint
        have hfib : ∑ i ∈ range (j + 1), ∑ ρ ∈ (Rset G (prefixAt P (j + 1)) (r + 1)).filter
            (fun ρ => ρ.getLast? = P[i]?), wd d ρ ≤
            ∑ ρ ∈ Rset G (prefixAt P (j + 1)) (r + 1), wd d ρ := by
          rw [← sum_biUnion]
          · exact sum_le_sum_of_subset_of_nonneg
              (biUnion_subset.2 fun i _ => filter_subset _ _) fun ρ _ _ => wd_nonneg d ρ
          · intro i hi i' _ hii'
            simp only [Function.onFun]
            rw [disjoint_left]
            intro ρ h1 h2
            rw [mem_filter] at h1 h2
            have := h1.2.symm.trans h2.2
            exact hii' ((List.getElem?_inj (by simp at hi; omega) hP.1).1 this)
        -- the failure words from `P_{j+1}`
        have hτ := prefixAt_live hP hj
        have hlen : 2 ≤ (prefixAt P (j + 1)).length := by rw [prefixAt_length hj]; omega
        have hR := rset_bound hd hdeg _ (r + 1) _ hτ hlen
        have hS := sufS_le_Lfail hd hdeg hτ hr
        have hL : 0 < liveWt d (prefixAt P (j + 1)) := liveWt_pos hd _
        have hRΛ : ∑ ρ ∈ Rset G (prefixAt P (j + 1)) (r + 1), wd d ρ ≤
            ((d : ℝ) + 1) / d * ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P (j + 1)) s := by
          have h := hR.trans (mul_le_mul_of_nonneg_left hS (by positivity))
          rw [mul_left_comm] at h
          exact le_of_mul_le_mul_left h hL
        have hih := mul_le_mul_of_nonneg_left (ih r (by omega))
          (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
        simp only [geoAcc]
        linarith
    · rw [sum_eq_zero fun i _ => Tlen_none (by omega) _ _]
      exact hB _

/-- **[N1CA], core inequality** with `C = 6`. -/
theorem core_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V}
    (hP : IsSimplePath G P) (l : ℕ) :
    corePairLen G d P l ≤
      6 * ∑ j ∈ range P.length, ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P j) s := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinj : Function.Injective (fun i : ℕ => ((i, none) : Label V)) :=
    fun i i' h => by simpa using h
  have hT0 : ∀ i i', 0 ≤ Tlen G d P (i, none) (i', none) l := fun i i' => Tlen_nonneg P _ _ l
  -- index form
  have h1 : corePairLen G d P l = ∑ i ∈ range P.length, ∑ i' ∈ (range P.length).erase i,
      Tlen G d P (i, none) (i', none) l := by
    unfold corePairLen pairLenOn coreLabels
    rw [sum_image fun x _ y _ h => hinj h]
    refine sum_congr rfl fun i _ => ?_
    rw [← image_erase hinj, sum_image fun x _ y _ h => hinj h]
  -- orient from the later vertex
  have h2 : ∀ i ∈ range P.length, ∑ i' ∈ (range P.length).erase i,
      Tlen G d P (i, none) (i', none) l ≤ ∑ i' ∈ range P.length,
        ((if i' < i then Tlen G d P (i, none) (i', none) l else 0) +
          (if i < i' then Tlen G d P (i', none) (i, none) l else 0)) := by
    intro i _
    refine (sum_le_sum fun i' hi' => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) fun i' _ _ => add_nonneg ?_ ?_)
    · have hne : i' ≠ i := (mem_erase.1 hi').1
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_pos h, if_neg (by omega), add_zero]
      · rw [if_neg (by omega), if_pos h, zero_add]
        exact (Tlen_core_symm P i i' l).le
    · split_ifs
      · exact hT0 _ _
      · exact le_rfl
    · split_ifs
      · exact hT0 _ _
      · exact le_rfl
  have h3 : ∑ i ∈ range P.length, ∑ i' ∈ range P.length,
      ((if i' < i then Tlen G d P (i, none) (i', none) l else 0) +
        (if i < i' then Tlen G d P (i', none) (i, none) l else 0)) =
      2 * ∑ i ∈ range P.length, ∑ i' ∈ range i, Tlen G d P (i, none) (i', none) l := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i i' => if i < i' then Tlen G d P (i', none) (i, none) l else 0)]
    have h4 : ∀ i ∈ range P.length, ∑ i' ∈ range P.length,
        (if i' < i then Tlen G d P (i, none) (i', none) l else 0) =
        ∑ i' ∈ range i, Tlen G d P (i, none) (i', none) l := by
      intro i hi
      rw [← sum_filter]
      congr 1
      ext i'
      simp only [mem_filter, mem_range] at hi ⊢
      omega
    rw [sum_congr rfl h4, two_mul]
  -- the backbone recursion and the geometric series
  set Λ : ℕ → ℝ := fun j => ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P j) s with hΛdef
  have hΛ : ∀ j, 0 ≤ Λ j := fun j => sum_nonneg fun s _ => Lfail_nonneg hd1 hdeg _ s
  have hQ : ∑ i ∈ range P.length, ∑ i' ∈ range i, Tlen G d P (i, none) (i', none) l ≤
      ∑ i ∈ range P.length, geoAcc (((d : ℝ) + 1) / d) (d : ℝ)⁻¹ Λ i :=
    sum_le_sum fun i _ => Q_le hd1 hdeg hP l i l le_rfl
  have hgeo := geoAcc_sum_le (c := ((d : ℝ) + 1) / d) (q := (d : ℝ)⁻¹) (by positivity)
    (by positivity) hΛ P.length
  have hB0 : 0 ≤ ∑ i ∈ range P.length, geoAcc (((d : ℝ) + 1) / d) (d : ℝ)⁻¹ Λ i :=
    sum_nonneg fun i _ => geoAcc_nonneg (by positivity) (by positivity) hΛ i
  have hΛ0 : 0 ≤ ∑ j ∈ range P.length, Λ j := sum_nonneg fun j _ => hΛ j
  have hq : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hd0 (by norm_num)]; linarith
  have hc : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
    rw [div_le_iff₀ hd0]; linarith
  have hB : ∑ i ∈ range P.length, geoAcc (((d : ℝ) + 1) / d) (d : ℝ)⁻¹ Λ i ≤
      3 * ∑ j ∈ range P.length, Λ j := by
    nlinarith
  rw [h1]
  refine (sum_le_sum h2).trans ?_
  rw [h3]
  show _ ≤ 6 * ∑ j ∈ range P.length, Λ j
  linarith

end main

end N1CAAux

/-- **[N1CA] `n1_core_len`** (levels.md §1, quoted in the frozen docstring), with `C = 6`: for
every simple backbone, `Σ_{i≠j core} T_{ij,l} ≤ 6 Σ_j Σ_{1≤s≤l} L_{j,s}`. -/
theorem n1_core_len_proof {d : ℕ} (hd : 2 ≤ d) : N1CAStmt d :=
  ⟨6, by norm_num, fun _ _ _ _ _ hdeg _ hP l => N1CAAux.core_le hd hdeg hP l⟩

end SCPathCount
end CritFPTAS
