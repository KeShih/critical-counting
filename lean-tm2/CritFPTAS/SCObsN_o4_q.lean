import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCGenAPI
import CritFPTAS.WalksDefs

/-!
# SC-OBS (obligation `scobs`): node `o4_q` (node file)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o4_q).
Frozen statement: `SCObsSubNodes.lean:102` (`CritFPTAS.SCObs.o4_q : O4QStmt`), proposition
`O4QStmt` in the sorry-free `SCObsDefsPlan.lean:348`. May assume: `o4_pin`, `o4_slots`, `o4_core`,
`o4_inj` (explicit hypotheses `H_o4_pin`, `H_o4_slots`, `H_o4_core`, `H_o4_inj`, verbatim the
frozen propositions).

Source (observations.md §2): "To prove the last bound, the conditional covariance divided by
`√p_z(t,h)` has a positive majorant `C Σ_{γ:i→z} d^{-|γ|}W_γ` on positive lengths. For paths
stopped on the `j`-th visit to `D`, the sum with `W_γ^{p_*}` is at most `Ce^{-cj min(t,1)-ct}` …
On scale `k`, by Cauchy–Schwarz and then Hölder, the squared norm of the endpoint vector of these
positive majorants is at most … `C k N_k(M_k)^{1+1/b} e^{-ck min(t,1)-ct}` … The diagonal
contribution is at most `Ce^{-t}`, covered by scale one at `i∈D`. Take `q_i` to be the square of
the sum of the square roots of the right sides."

## Proof (expansion from `i`)

Fix the canonical slot order. For `z ≠ i` in `T` with `p_z > 0`,
`p_z u_i^z = Cov(σ_i,σ_z) = p_i(1−p_i)Δ_T(i,z)` (`o4_pin` (1), `SCGen.covf_eq_one_step`), and
`Δ_T(i,z) = −Σ_k p^{T_k}(u_k)Δ_{T_k}(u_k,z)` over the (at most `d+1`) children of the root
(`SCGen.opDelta_rec`); each child has at most `d` slots, so `o4_slots` expands `|Δ_{T_k}(u_k,z)|`
into live slot words `γ` hitting `z`. Along such a word, with `q_m` the node occupancies,
`q_0 q_1 ⋯ q_n = d^{-n} W_γ √(q_0 q_n)` (`o4_q_prod_eq`). With the comparability
`q_n = p^{T_n}(z) ≤ (1+Λ)^{d+2} p_z` (`o4_q_occf_lower`) and the last-edge decay
`W_γ √q_0 ≤ d√Λ e^{-t/2} maxW_γ` (`p^{·}(z) ≤ b_z ≤ Λe^{-t}`, `z ∈ D`), the geometric mean of the two
bounds gives the majorant `√p_z|u_i^z| ≤ c₀ e^{-t/4} Σ_{(k,γ) hits z} d^{-(|γ|+1)} √(W_γ maxW_γ)`.

Per dyadic scale `2^j` of `dVis(i :: path)`: weighted Hölder in the descents (exponent
`p_* = 2b/(b−1)`), Hölder over `z ∈ D` (exponents `b`, `b/(b−1)`); the nominal mass to `z` is at most
`M_{2^j}(z)` (`o4_inj` and the injection `(k, l) ↦ i :: l` into `pl H i z`); the `p_*`-moments of
`√(W maxW)` over all endpoints in `D` split by kid and exact visit count into prefix-free sets
(`o4_q_prefixFree`), each bounded by `Cm e^{-(p_*/2a) c t (count−1)}` from `o4_core` (2), `o4_core` (1)
via `o4_q_pf_le`, and the weighted AM–GM inequality (`o4_q_stop_core`). The diagonal `p_i(1−p_i)² ≤
Λe^{-t}` sits in scale `0` (`M_1(i) ≥ 1`). Minkowski over scales (`o4_q_minkowski`) gives `qObs`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCClock

/-! ## Words over `Fin d` -/

section o4qwords

variable {d : ℕ}

/-- The words of length `< L` over `Fin d`. -/
def o4_q_WL (d L : ℕ) : Finset (List (Fin d)) :=
  (range L).biUnion (fun n => (univ : Finset (Fin n → Fin d)).image List.ofFn)

theorem o4_q_mem_WL {L : ℕ} {γ : List (Fin d)} : γ ∈ o4_q_WL d L ↔ γ.length < L := by
  unfold o4_q_WL
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨n, hn, f, rfl⟩
    simpa using hn
  · intro h
    exact ⟨γ.length, h, γ.get, List.ofFn_get γ⟩

theorem o4_q_sum_WL (L : ℕ) (g : List (Fin d) → ℝ) :
    ∑ n ∈ range L, ∑ f : Fin n → Fin d, g (List.ofFn f) = ∑ γ ∈ o4_q_WL d L, g γ := by
  unfold o4_q_WL
  rw [sum_biUnion]
  · refine sum_congr rfl fun n _ => ?_
    rw [sum_image]
    intro f _ f' _ h
    exact List.ofFn_injective h
  · intro n _ m _ hnm
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h1 h2
    simp only [mem_image, mem_univ, true_and] at h1 h2
    obtain ⟨f, rfl⟩ := h1
    obtain ⟨f', hf'⟩ := h2
    have := congrArg List.length hf'
    simp only [List.length_ofFn] at this
    exact hnm this.symm

theorem o4_q_WL_mono {L L' : ℕ} (h : L ≤ L') : o4_q_WL d L ⊆ o4_q_WL d L' := fun γ hγ => by
  rw [o4_q_mem_WL] at hγ ⊢; omega

theorem o4_q_mass_one (hd : 1 ≤ d) (L : ℕ) : ∑ _f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L = 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ hd0, one_pow]

/-- **Prefix-free sums against the full walk**: for `g ≥ 0` nondecreasing along prefixes, a
prefix-free set of words of length `≤ L` has nominal `g`-sum at most the full length-`L`
average. -/
theorem o4_q_pf_le (hd : 1 ≤ d) : ∀ (L : ℕ) (g : List (Fin d) → ℝ), (∀ γ, 0 ≤ g γ) →
    (∀ σ τ, σ <+: τ → g σ ≤ g τ) → ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
    (∀ σ ∈ S, σ.length ≤ L) →
    ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * g σ ≤
      ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L * g (List.ofFn f) := by
  intro L
  induction L with
  | zero =>
    intro g hg _ S _ hlen
    have hsub : S ⊆ {[]} := fun σ hσ => by
      have := hlen σ hσ
      rw [mem_singleton]; exact List.eq_nil_of_length_eq_zero (by omega)
    calc ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * g σ
        ≤ ∑ σ ∈ ({[]} : Finset (List (Fin d))), ((d : ℝ)⁻¹) ^ σ.length * g σ :=
          sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => mul_nonneg (by positivity) (hg σ)
      _ = ∑ f : Fin 0 → Fin d, ((d : ℝ)⁻¹) ^ 0 * g (List.ofFn f) := by
          simp
  | succ L ih =>
    intro g hg hmono S hS hlen
    by_cases h0 : ([] : List (Fin d)) ∈ S
    · rw [SCAng.eq_singleton_nil hS h0, sum_singleton]
      calc ((d : ℝ)⁻¹) ^ ([] : List (Fin d)).length * g []
          = ∑ _f : Fin (L + 1) → Fin d, ((d : ℝ)⁻¹) ^ (L + 1) * g [] := by
            rw [← sum_mul, o4_q_mass_one hd]; simp
        _ ≤ _ := sum_le_sum fun f _ =>
            mul_le_mul_of_nonneg_left (hmono _ _ List.nil_prefix) (by positivity)
    · rw [SCAng.sum_split h0, SCAng.sum_ofFn_succ L (fun γ => ((d : ℝ)⁻¹) ^ (L + 1) * g γ)]
      refine sum_le_sum fun i _ => ?_
      have := ih (fun τ => g (i :: τ)) (fun τ => hg _)
        (fun σ τ h => hmono _ _ (List.cons_prefix_cons.2 ⟨rfl, h⟩)) (SCAng.sub S i)
        (SCAng.sub_prefixFree hS i) (SCAng.sub_length hlen i)
      calc ∑ τ ∈ SCAng.sub S i, ((d : ℝ)⁻¹) ^ (i :: τ).length * g (i :: τ)
          = (d : ℝ)⁻¹ * ∑ τ ∈ SCAng.sub S i, ((d : ℝ)⁻¹) ^ τ.length * g (i :: τ) := by
            rw [mul_sum]; refine sum_congr rfl fun τ _ => ?_
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (d : ℝ)⁻¹ * ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L * g (i :: List.ofFn f) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ (L + 1) * g (i :: List.ofFn f) := by
            rw [mul_sum]; refine sum_congr rfl fun f _ => ?_
            rw [pow_succ]; ring

end o4qwords

/-! ## The ordered-deletion tree: states, vertex paths, visit counts -/

section o4qstate

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}

theorem o4_q_opState_append (ord : Finset V → V → List V) :
    ∀ (γ δ : List (Fin d)) (p : Finset V × V), SCGen.opState ord p (γ ++ δ) =
      (SCGen.opState ord p γ).bind (fun q => SCGen.opState ord q δ)
  | [], δ, p => by simp [SCGen.opState]
  | k :: γ, δ, p => by
    simp only [List.cons_append, SCGen.opState]
    cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rfl
    | some p' => exact o4_q_opState_append ord γ δ p'

theorem o4_q_live_prefix (ord : Finset V → V → List V) {p q : Finset V × V}
    {γ τ : List (Fin d)} (hτ : τ <+: γ) (h : SCGen.opState ord p γ = some q) :
    ∃ q', SCGen.opState ord p τ = some q' := by
  obtain ⟨δ, rfl⟩ := hτ
  rw [o4_q_opState_append] at h
  cases h' : SCGen.opState ord p τ with
  | none => rw [h'] at h; simp at h
  | some q' => exact ⟨q', rfl⟩

/-- The node sets shrink by at least one vertex per step. -/
theorem o4_q_card_live {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 → SCGen.opState ord p γ = some q →
      q.1.card + γ.length ≤ p.1.card
  | [], p, q, _, h => by
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h; simp
  | k :: γ, p, q, hp, h => by
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hroot : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord p.1 p.2).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      have ih := o4_q_card_live hord γ p' q hroot h
      have hc := card_le_card (SCGen.mem_kids hmem).1
      rw [card_erase_of_mem hp] at hc
      have hpos : 0 < p.1.card := card_pos.2 ⟨_, hp⟩
      simp only [List.length_cons]
      omega

/-- The vertices of a live descent lie in the root set. -/
theorem o4_q_opPath_mem {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {u : V} (hu : u ∈ T) {γ : List (Fin d)} {q : Finset V × V}
    (h : SCGen.opState ord (T, u) γ = some q) : ∀ v ∈ opPath ord T u γ, v ∈ T := by
  intro v hv
  unfold opPath at hv
  rw [List.mem_map] at hv
  obtain ⟨m, _, rfl⟩ := hv
  obtain ⟨q', hq'⟩ := o4_q_live_prefix ord (List.take_prefix m γ) h
  obtain ⟨h1, h2⟩ := SCGen.opState_inv hord (γ.take m) (T, u) q' hu hq'
  rw [hq']
  exact h2 h1

theorem o4_q_opPath_eq (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) :
    opPath ord T u γ = (List.range γ.length).map
        (fun m => ((SCGen.opState ord (T, u) (γ.take m)).map Prod.snd).getD u) ++
      [((SCGen.opState ord (T, u) γ).map Prod.snd).getD u] := by
  unfold opPath
  rw [List.range_succ, List.map_append, List.map_singleton, List.take_length]

theorem o4_q_opPath_getLast (ord : Finset V → V → List V) (T : Finset V) (u : V)
    {γ : List (Fin d)} {q : Finset V × V} (h : SCGen.opState ord (T, u) γ = some q) :
    (opPath ord T u γ).getLast? = some q.2 := by
  rw [o4_q_opPath_eq, List.getLast?_append, h]
  simp

theorem o4_q_opPath_append (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ δ : List (Fin d)) :
    ∃ R, opPath ord T u (γ ++ δ) = opPath ord T u γ ++ R ∧ R.length = δ.length := by
  unfold opPath
  rw [List.length_append, show γ.length + δ.length + 1 = (γ.length + 1) + δ.length by ring,
    List.range_add, List.map_append]
  refine ⟨List.map (fun m => ((SCGen.opState ord (T, u) ((γ ++ δ).take m)).map Prod.snd).getD u)
    (List.map (fun x => γ.length + 1 + x) (List.range δ.length)), ?_, by simp⟩
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.mem_range] at hm
  rw [List.take_append_of_le_length (by omega)]

theorem o4_q_dVis_append (D : Finset V) (l₁ l₂ : List V) :
    dVis D (l₁ ++ l₂) = dVis D l₁ + dVis D l₂ := by
  unfold dVis; simp [List.filter_append]

theorem o4_q_dVis_cons (D : Finset V) (x : V) (l : List V) :
    dVis D (x :: l) = (if x ∈ D then 1 else 0) + dVis D l := by
  unfold dVis
  by_cases hx : x ∈ D
  · simp [hx]; omega
  · simp [hx]

theorem o4_q_dVis_pos (D : Finset V) {l : List V} {x : V} (hx : x ∈ l) (hxD : x ∈ D) :
    1 ≤ dVis D l := by
  unfold dVis
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simpa using hxD⟩)

theorem o4_q_dVis_le_length (D : Finset V) (l : List V) : dVis D l ≤ l.length :=
  List.length_filter_le _ _

/-- Visits to `D` along a live descent: at most the `D`-parents plus the endpoint. -/
theorem o4_q_dVis_le_opDPar (ord : Finset V → V → List V) (D : Finset V) (T : Finset V) (u : V)
    {σ : List (Fin d)} {q : Finset V × V} (h : SCGen.opState ord (T, u) σ = some q) :
    dVis D (opPath ord T u σ) ≤ opDPar D ord T u σ + 1 := by
  classical
  set g : ℕ → V := fun m => ((SCGen.opState ord (T, u) (σ.take m)).map Prod.snd).getD u with hg
  have hP : opPath ord T u σ = (List.range σ.length).map g ++ [g σ.length] := by
    rw [o4_q_opPath_eq, hg]
    simp only [List.take_length]
  have hcard : dVis D ((List.range σ.length).map g) = opDPar D ord T u σ := by
    unfold dVis opDPar
    rw [List.filter_map, List.length_map]
    have e : ((Finset.range σ.length).filter (fun m => g m ∈ D)).card =
        ((List.range σ.length).filter ((fun x => decide (x ∈ D)) ∘ g)).length := by
      simp [Finset.card, Finset.range, Multiset.range]
      rfl
    rw [← e]
    congr 1
    refine Finset.filter_congr fun m hm => ?_
    rw [Finset.mem_range] at hm
    obtain ⟨q', hq'⟩ := o4_q_live_prefix ord (List.take_prefix m σ) h
    simp only [hg, hq', Option.map_some, Option.getD_some]
    constructor
    · intro hm'; exact ⟨q', rfl, hm'⟩
    · rintro ⟨p, hp, hpD⟩
      rw [Option.some.injEq] at hp
      rw [hp]; exact hpD
  rw [hP, o4_q_dVis_append, hcard]
  have : dVis D [g σ.length] ≤ 1 := by
    have := o4_q_dVis_le_length D [g σ.length]; simpa using this
  omega

/-- Live descents with endpoint in `D` and a fixed number of `D`-visits form a prefix-free set. -/
theorem o4_q_prefixFree (ord : Finset V → V → List V) (D : Finset V) (T : Finset V) (u : V)
    (c : ℕ) (S : Finset (List (Fin d)))
    (hS : ∀ σ ∈ S, ∃ q, SCGen.opState ord (T, u) σ = some q ∧ q.2 ∈ D ∧
      dVis D (opPath ord T u σ) = c) : SCAng.PrefixFree S := by
  intro σ₁ h₁ σ₂ h₂ hpre
  obtain ⟨q₁, hq₁, hD₁, hc₁⟩ := hS σ₁ h₁
  obtain ⟨q₂, hq₂, hD₂, hc₂⟩ := hS σ₂ h₂
  obtain ⟨δ, rfl⟩ := hpre
  by_contra hne
  have hδ : δ ≠ [] := by rintro rfl; exact hne (List.append_nil _).symm
  obtain ⟨R, hR, hRlen⟩ := o4_q_opPath_append ord T u σ₁ δ
  have hRne : R ≠ [] := by
    intro h; rw [h] at hRlen; exact hδ (List.eq_nil_of_length_eq_zero hRlen.symm)
  have hlast := o4_q_opPath_getLast ord T u hq₂
  rw [hR, List.getLast?_append, List.getLast?_eq_some_getLast hRne] at hlast
  simp only [Option.some_or, Option.some.injEq] at hlast
  have hmem : q₂.2 ∈ R := hlast ▸ List.getLast_mem hRne
  have h1 := o4_q_dVis_pos D hmem hD₂
  have h2 := o4_q_dVis_append D (opPath ord T u σ₁) R
  rw [← hR, hc₂, hc₁] at h2
  omega

/-- The second components of the children are the slot list. -/
theorem o4_q_kids_map_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

/-- Facts on a child of the root `(T, i)`. -/
theorem o4_q_kid {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {T : Finset V}
    {i : V} {p : Finset V × V} (hp : p ∈ SCGen.kids (T.erase i) (ord T i)) :
    p.1 ⊆ T.erase i ∧ p.2 ∈ p.1 ∧ H.Adj i p.2 ∧ i ∉ p.1 := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
      have := ((hord T i).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp
  refine ⟨h1, hroot, (((hord T i).2 p.2).1 h2).2.2, fun h => ?_⟩
  exact (mem_erase.1 (h1 h)).1 rfl

theorem o4_q_kids_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (T : Finset V) (i : V) : (SCGen.kids (T.erase i) (ord T i)).Nodup := by
  have := (hord T i).1
  rw [← o4_q_kids_map_snd (T.erase i) (ord T i)] at this
  exact this.of_map _

theorem o4_q_kids_inj {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {i : V} {p p' : Finset V × V} (hp : p ∈ SCGen.kids (T.erase i) (ord T i))
    (hp' : p' ∈ SCGen.kids (T.erase i) (ord T i)) (h : p.2 = p'.2) : p = p' := by
  have := (hord T i).1
  rw [← o4_q_kids_map_snd (T.erase i) (ord T i)] at this
  exact List.inj_on_of_nodup_map this hp hp' h

variable [Fintype V]

theorem o4_q_ord_len {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (T : Finset V) (v : V) : (ord T v).length ≤ d + 1 := by
  rw [← List.toFinset_card_of_nodup (hord T v).1]
  have hs : (ord T v).toFinset ⊆ H.neighborFinset v := fun x hx => by
    rw [List.mem_toFinset, (hord T v).2 x] at hx
    exact (H.mem_neighborFinset _ _).2 hx.2.2
  have := card_le_card hs
  rw [H.card_neighborFinset_eq_degree] at this
  exact this.trans (hdeg v)

/-- A child of the root has at most `d` slots (its parent is deleted). -/
theorem o4_q_kid_len {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {T : Finset V} {i : V} {p : Finset V × V}
    (hp : p ∈ SCGen.kids (T.erase i) (ord T i)) : (ord p.1 p.2).length ≤ d := by
  obtain ⟨-, -, hadj, hip⟩ := o4_q_kid hord hp
  rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
  have hs : (ord p.1 p.2).toFinset ⊆ (H.neighborFinset p.2).erase i := by
    intro x hx
    rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
    exact mem_erase.2 ⟨fun h => hip (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
    H.card_neighborFinset_eq_degree] at hc
  have := hdeg p.2
  omega

end o4qstate

/-! ## Occupancies at real nonnegative activities -/

section o4qocc

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

theorem o4_q_Zf_pos {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (S : Finset V) : 0 < SCGen.Zf H b S :=
  lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb S)

theorem o4_q_Zf_mono {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {S T : Finset V} (h : S ⊆ T) :
    SCGen.Zf H b S ≤ SCGen.Zf H b T := by
  unfold SCGen.Zf
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun v _ => hb v)
  rw [SCGen.op_mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans h, hJ.2⟩

theorem o4_q_occf_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z : V) :
    0 ≤ SCGen.occf H b T z := by
  unfold SCGen.occf
  exact div_nonneg (sum_nonneg fun J _ => prod_nonneg fun v _ => hb v) (o4_q_Zf_pos hb T).le

theorem o4_q_occf_add_vacf {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {R : Finset V} {v : V} (hv : v ∈ R) :
    SCGen.occf H b R v + SCGen.vacf H b R v = 1 := by
  have hZ := (o4_q_Zf_pos (H := H) hb R).ne'
  have e := SCGen.Zf_delete (G := H) b hv
  rw [SCGen.occf_self b hv, SCGen.vacf, ← add_div, div_eq_one_iff_eq hZ, e]
  ring

theorem o4_q_vacf_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    0 ≤ SCGen.vacf H b R v ∧ SCGen.vacf H b R v ≤ 1 := by
  unfold SCGen.vacf
  have h1 := o4_q_Zf_pos (H := H) hb (R.erase v)
  have h2 := o4_q_Zf_pos (H := H) hb R
  exact ⟨div_nonneg h1.le h2.le, (div_le_one h2).2 (o4_q_Zf_mono hb (erase_subset v R))⟩

theorem o4_q_occf_le_b {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (z : V) :
    SCGen.occf H b R z ≤ b z := by
  by_cases hz : z ∈ R
  · rw [SCGen.occf_self b hz, mul_div_assoc]
    have h2 := o4_q_Zf_pos (H := H) hb R
    have : SCGen.Zf H b (delN H R z) / SCGen.Zf H b R ≤ 1 :=
      (div_le_one h2).2 (o4_q_Zf_mono hb SCGen.delN_subset)
    calc b z * (SCGen.Zf H b (delN H R z) / SCGen.Zf H b R) ≤ b z * 1 :=
          mul_le_mul_of_nonneg_left this (hb z)
      _ = b z := mul_one _
  · rw [SCGen.occf_of_notMem b hz]; exact hb z

theorem o4_q_occf_le_one {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (z : V) :
    SCGen.occf H b R z ≤ 1 := by
  by_cases hz : z ∈ R
  · have h1 := o4_q_occf_add_vacf (H := H) hb hz
    have h2 := (o4_q_vacf_mem (H := H) hb R z).1
    linarith
  · rw [SCGen.occf_of_notMem b hz]; exact zero_le_one

theorem o4_q_list_prod_ge {α : Type*} (l : List α) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ l, c ≤ f x) : c ^ l.length ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    calc c ^ l.length * c = c * c ^ l.length := mul_comm _ _
      _ ≤ f a * (l.map f).prod := mul_le_mul h1 h2 (pow_nonneg hc _) (hc.trans h1)

/-- **Comparability** (lower bound): `p_T(z) ≥ b_z/(1+Λ)^{d+2}` at activities in `[0, Λ]` on graphs
of maximum degree `≤ d+1`. -/
theorem o4_q_occf_lower [Fintype V] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) {Λ : ℝ} (hbΛ : ∀ v, b v ≤ Λ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {T : Finset V} {z : V} (hz : z ∈ T) :
    b z / (1 + Λ) ^ (d + 2) ≤ SCGen.occf H b T z := by
  have hΛ : 0 ≤ Λ := (hb z).trans (hbΛ z)
  have hZ : ∀ R ⊆ T, SCGen.Zf H b R ≠ 0 := fun R _ => (o4_q_Zf_pos hb R).ne'
  have hprod := SCGen.vacf_kids_prod b (ord T z) (SCGen.sdiff_ord_eq_delN hord T z) hZ
  have hc0 : (0 : ℝ) ≤ 1 / (1 + Λ) := by positivity
  have hc1 : 1 / (1 + Λ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hP : (1 / (1 + Λ)) ^ (d + 1) ≤
      ((SCGen.kids (T.erase z) (ord T z)).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
    have h1 := o4_q_list_prod_ge (SCGen.kids (T.erase z) (ord T z))
      (fun p => SCGen.vacf H b p.1 p.2) hc0 (fun x _ => (SCGen.vacf_bounds hb hbΛ x.1 x.2).1)
    rw [SCGen.length_kids] at h1
    exact (pow_le_pow_of_le_one hc0 hc1 (o4_q_ord_len hord hdeg T z)).trans h1
  have hZT := o4_q_Zf_pos (H := H) hb T
  have hdel := SCGen.Zf_delete (G := H) b hz
  have hdle : SCGen.Zf H b (delN H T z) ≤ SCGen.Zf H b (T.erase z) :=
    o4_q_Zf_mono hb (fun x hx => by
      unfold delN at hx; exact (mem_filter.1 hx).1)
  have hZTle : SCGen.Zf H b T ≤ (1 + Λ) * SCGen.Zf H b (T.erase z) := by
    rw [hdel]
    have := mul_le_mul (hbΛ z) hdle (o4_q_Zf_pos hb _).le hΛ
    linarith
  rw [SCGen.occf_self b hz, hprod]
  have hPpos : 0 < (1 + Λ) ^ (d + 2) := by positivity
  rw [div_le_div_iff₀ hPpos hZT]
  have hP' : 1 ≤ ((SCGen.kids (T.erase z) (ord T z)).map (fun p => SCGen.vacf H b p.1 p.2)).prod *
      (1 + Λ) ^ (d + 1) := by
    have := mul_le_mul_of_nonneg_right hP (pow_nonneg (by linarith : (0:ℝ) ≤ 1 + Λ) (d + 1))
    rwa [div_pow, one_pow, div_mul_cancel₀ _ (by positivity)] at this
  calc b z * SCGen.Zf H b T ≤ b z * ((1 + Λ) * SCGen.Zf H b (T.erase z)) :=
        mul_le_mul_of_nonneg_left hZTle (hb z)
    _ ≤ b z * ((1 + Λ) * SCGen.Zf H b (T.erase z)) *
          (((SCGen.kids (T.erase z) (ord T z)).map (fun p => SCGen.vacf H b p.1 p.2)).prod *
            (1 + Λ) ^ (d + 1)) :=
        le_mul_of_one_le_right (mul_nonneg (hb z) (mul_nonneg (by linarith)
          (o4_q_Zf_pos hb _).le)) hP'
    _ = b z * (SCGen.Zf H b (T.erase z) *
          ((SCGen.kids (T.erase z) (ord T z)).map (fun p => SCGen.vacf H b p.1 p.2)).prod) *
          (1 + Λ) ^ (d + 2) := by ring

variable {d : ℕ}

theorem o4_q_opOcc_live (b : V → ℝ) (ord : Finset V → V → List V) {R : Finset V} {u : V}
    {γ : List (Fin d)} {q : Finset V × V} (h : SCGen.opState ord (R, u) γ = some q) :
    opOcc H b ord R u γ = 1 - SCGen.vacf H b q.1 q.2 := by
  unfold opOcc SCGen.opZ; rw [h]

theorem o4_q_opOcc_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (ord : Finset V → V → List V)
    (R : Finset V) (u : V) (γ : List (Fin d)) :
    0 ≤ opOcc H b ord R u γ ∧ opOcc H b ord R u γ ≤ 1 := by
  unfold opOcc SCGen.opZ
  cases SCGen.opState ord (R, u) γ with
  | none => simp
  | some q =>
    have := o4_q_vacf_mem (H := H) hb q.1 q.2
    constructor <;> simp only <;> linarith [this.1, this.2]

theorem o4_q_opOcc_eq_occf {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {R : Finset V} {u : V} (hu : u ∈ R) {γ : List (Fin d)}
    {q : Finset V × V} (h : SCGen.opState ord (R, u) γ = some q) :
    opOcc H b ord R u γ = SCGen.occf H b q.1 q.2 := by
  rw [o4_q_opOcc_live b ord h]
  have := o4_q_occf_add_vacf (H := H) hb (SCGen.opState_inv hord γ (R, u) q hu h).1
  linarith

theorem o4_q_opW_nonneg (b : V → ℝ) (ord : Finset V → V → List V) (R : Finset V) (u : V) :
    ∀ (γ : List (Fin d)) (k : Fin d), 0 ≤ opW H b ord R u γ k := fun γ k => by
  unfold opW; positivity

end o4qocc

/-! ## Path products along a descent -/

section o4qprod

variable {d : ℕ}

/-- `q_0 q_1 ⋯ q_n = d^{-n} W_γ √(q_0 q_n)` with `W_γ = ∏ d√(q_m q_{m+1})`. -/
theorem o4_q_prod_eq (hd : 1 ≤ d) (q : List (Fin d) → ℝ) (hq : ∀ γ, 0 ≤ q γ)
    (γ : List (Fin d)) :
    ∏ m ∈ range (γ.length + 1), q (γ.take m) =
      ((d : ℝ)⁻¹) ^ γ.length *
        SCAng.pathW (fun δ k => (d : ℝ) * Real.sqrt (q δ * q (δ ++ [k]))) γ *
        Real.sqrt (q [] * q γ) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  induction γ using List.reverseRecOn with
  | nil => simp [Real.sqrt_mul_self (hq [])]
  | append_singleton γ k ih =>
    rw [List.length_append, List.length_singleton, prod_range_succ]
    have htake : ∀ m ∈ range (γ.length + 1), q ((γ ++ [k]).take m) = q (γ.take m) :=
      fun m hm => by rw [List.take_append_of_le_length (by rw [mem_range] at hm; omega)]
    rw [prod_congr rfl htake, ih,
      List.take_of_length_le (by simp : (γ ++ [k]).length ≤ γ.length + 1),
      SCAng.pathW_append_single]
    rw [Real.sqrt_mul (hq _), Real.sqrt_mul (hq _), Real.sqrt_mul (hq _)]
    have hs := Real.mul_self_sqrt (hq (γ ++ [k]))
    set s0 := Real.sqrt (q [])
    set sg := Real.sqrt (q γ)
    set sk := Real.sqrt (q (γ ++ [k]))
    rw [← hs, pow_succ]
    field_simp

/-- **Pointwise majorant** (geometric mean of the two bounds of a descent term). -/
theorem o4_q_point (hd : 1 ≤ d) {pi pz q0 qn W M Cc K e4 : ℝ} (n : ℕ)
    (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ 1) (hpz : 0 < pz) (hq0 : 0 ≤ q0) (hq01 : q0 ≤ 1)
    (hqn : 0 ≤ qn) (hcomp : qn ≤ Cc * pz) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (he4 : 0 ≤ e4) (hdec : W * Real.sqrt q0 ≤ K * e4 ^ 2 * M) :
    pi * (1 - pi) * (((d : ℝ)⁻¹) ^ n * W * Real.sqrt (q0 * qn)) / Real.sqrt pz ≤
      (d : ℝ) * Real.sqrt (K * Cc) * e4 * (((d : ℝ)⁻¹) ^ (n + 1) * Real.sqrt (W * M)) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hCc : 0 ≤ Cc := by
    by_contra h
    push Not at h
    nlinarith
  have hspz : 0 < Real.sqrt pz := Real.sqrt_pos.2 hpz
  have hr : Real.sqrt qn ≤ Real.sqrt Cc * Real.sqrt pz := by
    rw [← Real.sqrt_mul hCc]; exact Real.sqrt_le_sqrt hcomp
  have hpp : 0 ≤ pi * (1 - pi) := mul_nonneg hpi0 (by linarith)
  have hpp1 : pi * (1 - pi) ≤ 1 := by nlinarith
  have hsq0 : Real.sqrt q0 ≤ 1 := (Real.sqrt_le_sqrt hq01).trans_eq Real.sqrt_one
  have hdn : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ n := by positivity
  have hrat : Real.sqrt qn / Real.sqrt pz ≤ Real.sqrt Cc := by
    rw [div_le_iff₀ hspz]; exact hr
  have hrat0 : 0 ≤ Real.sqrt qn / Real.sqrt pz := by positivity
  have hxe : pi * (1 - pi) * (((d : ℝ)⁻¹) ^ n * W * Real.sqrt (q0 * qn)) / Real.sqrt pz =
      pi * (1 - pi) * ((d : ℝ)⁻¹) ^ n * W * Real.sqrt q0 * (Real.sqrt qn / Real.sqrt pz) := by
    rw [Real.sqrt_mul hq0]; ring
  rw [hxe]
  have hx0 : 0 ≤ pi * (1 - pi) * ((d : ℝ)⁻¹) ^ n * W * Real.sqrt q0 *
      (Real.sqrt qn / Real.sqrt pz) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpp hdn) hW) (Real.sqrt_nonneg _)) hrat0
  have hA : pi * (1 - pi) * ((d : ℝ)⁻¹) ^ n * W * Real.sqrt q0 *
      (Real.sqrt qn / Real.sqrt pz) ≤ ((d : ℝ)⁻¹) ^ n * W * Real.sqrt Cc := by
    calc pi * (1 - pi) * ((d : ℝ)⁻¹) ^ n * W * Real.sqrt q0 * (Real.sqrt qn / Real.sqrt pz)
        = (pi * (1 - pi) * Real.sqrt q0) * (((d : ℝ)⁻¹) ^ n * W) *
            (Real.sqrt qn / Real.sqrt pz) := by ring
      _ ≤ 1 * (((d : ℝ)⁻¹) ^ n * W) * Real.sqrt Cc := by
        refine mul_le_mul ?_ hrat hrat0 (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hdn hW)
        calc pi * (1 - pi) * Real.sqrt q0 ≤ 1 * 1 :=
              mul_le_mul hpp1 hsq0 (Real.sqrt_nonneg _) zero_le_one
          _ = 1 := by ring
      _ = ((d : ℝ)⁻¹) ^ n * W * Real.sqrt Cc := by ring
  have hB : pi * (1 - pi) * ((d : ℝ)⁻¹) ^ n * W * Real.sqrt q0 *
      (Real.sqrt qn / Real.sqrt pz) ≤ ((d : ℝ)⁻¹) ^ n * (K * e4 ^ 2 * M) * Real.sqrt Cc := by
    calc pi * (1 - pi) * ((d : ℝ)⁻¹) ^ n * W * Real.sqrt q0 * (Real.sqrt qn / Real.sqrt pz)
        = (pi * (1 - pi)) * ((d : ℝ)⁻¹) ^ n * (W * Real.sqrt q0) *
            (Real.sqrt qn / Real.sqrt pz) := by ring
      _ ≤ 1 * ((d : ℝ)⁻¹) ^ n * (K * e4 ^ 2 * M) * Real.sqrt Cc := by
        refine mul_le_mul ?_ hrat hrat0 (by positivity)
        refine mul_le_mul ?_ hdec (mul_nonneg hW (Real.sqrt_nonneg _)) (by positivity)
        exact mul_le_mul_of_nonneg_right hpp1 hdn
      _ = ((d : ℝ)⁻¹) ^ n * (K * e4 ^ 2 * M) * Real.sqrt Cc := by ring
  have hsq := mul_le_mul hA hB hx0 (by positivity)
  have htgt : (((d : ℝ)⁻¹) ^ n * W * Real.sqrt Cc) *
      (((d : ℝ)⁻¹) ^ n * (K * e4 ^ 2 * M) * Real.sqrt Cc) =
      ((d : ℝ) * Real.sqrt (K * Cc) * e4 * (((d : ℝ)⁻¹) ^ (n + 1) * Real.sqrt (W * M))) ^ 2 := by
    have h1 : Real.sqrt (K * Cc) ^ 2 = K * Cc := Real.sq_sqrt (mul_nonneg hK hCc)
    have h2 : Real.sqrt (W * M) ^ 2 = W * M := Real.sq_sqrt (mul_nonneg hW hM)
    have h3 : Real.sqrt Cc * Real.sqrt Cc = Cc := Real.mul_self_sqrt hCc
    calc (((d : ℝ)⁻¹) ^ n * W * Real.sqrt Cc) *
          (((d : ℝ)⁻¹) ^ n * (K * e4 ^ 2 * M) * Real.sqrt Cc)
        = (((d : ℝ)⁻¹) ^ n) ^ 2 * K * e4 ^ 2 * (W * M) * (Real.sqrt Cc * Real.sqrt Cc) := by ring
      _ = (((d : ℝ)⁻¹) ^ n) ^ 2 * (K * Cc) * e4 ^ 2 * (W * M) := by rw [h3]; ring
      _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ 2 * (((d : ℝ)⁻¹) ^ n) ^ 2 * Real.sqrt (K * Cc) ^ 2 * e4 ^ 2 *
            Real.sqrt (W * M) ^ 2 := by rw [mul_inv_cancel₀ hd0, h1, h2]; ring
      _ = _ := by ring
  rw [htgt] at hsq
  exact (sq_le_sq₀ hx0 (by positivity)).1 (by rw [sq]; exact hsq)

end o4qprod

/-! ## The majorant of `√p_z |u_i^z|` (expansion from `i`) -/

section o4qmajor

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}

theorem o4_q_list_abs_sum {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map (fun x => |f x|)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem o4_q_abs_opathW {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    |SCGen.opathW H b Γ| = (Γ.map (fun p => hcOcc H b p.1 p.2)).prod := by
  unfold SCGen.opathW
  induction Γ with
  | nil => simp
  | cons a Γ ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, abs_neg, ih]
    rw [abs_of_nonneg (o4_q_occf_nonneg hb a.1 a.2), SCGen.occf_eq_hcOcc]

open Classical in
/-- **The majorant** (observations.md §2: "the conditional covariance divided by `√p_z(t,h)` has a
positive majorant `C Σ_{γ:i→z} d^{-|γ|}W_γ`"), in the form
`√p_z |u_i^z| ≤ c₀ e₄ Σ_{(k,γ) hitting z} d^{-(|γ|+1)} √(W_γ maxW_γ)` with `e₄^4 ≥ b_z/Λ`. -/
theorem o4_q_major (Hpin : O4PinStmt) (Hslots : O4SlotsStmt) (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {Λ0 : ℝ}
    (hbΛ : ∀ v, b v ≤ Λ0) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {i z : V} (hi : i ∈ T) (hiz : i ≠ z) {e4 : ℝ} (he4 : 0 ≤ e4)
    (hbz : b z ≤ Λ0 * e4 ^ 4) (hpz : 0 < hcOcc H b T z) :
    Real.sqrt (hcOcc H b T z) * |inflObs H b T z i| ≤
      (d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2)) * e4 *
        ∑ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∑ γ ∈ o4_q_WL d (T.card + 1),
          (if opHit ord p.1 p.2 γ z then ((d : ℝ)⁻¹) ^ (γ.length + 1) *
            Real.sqrt (SCAng.pathW (opW H b ord p.1 p.2) γ * SCAng.maxW (opW H b ord p.1 p.2) γ)
            else 0) := by
  have hd1 : 1 ≤ d := by omega
  have hΛ0 : 0 ≤ Λ0 := (hb z).trans (hbΛ z)
  have hZ : ∀ R ⊆ T, SCGen.Zf H b R ≠ 0 := fun R _ => (o4_q_Zf_pos hb R).ne'
  have hcov : hcOcc H b T z * inflObs H b T z i =
      hcOcc H b T i * (1 - hcOcc H b T i) * SCGen.opDelta H b T i z := by
    rw [(Hpin H b hb T z i).1, ← SCGen.covf_eq_hcCov, SCGen.covf_eq_one_step b hi z hZ]
    unfold SCGen.varf
    rw [SCGen.occf_eq_hcOcc]
  have hpi0 : 0 ≤ hcOcc H b T i := by rw [← SCGen.occf_eq_hcOcc]; exact o4_q_occf_nonneg hb T i
  have hpi1 : hcOcc H b T i ≤ 1 := by rw [← SCGen.occf_eq_hcOcc]; exact o4_q_occf_le_one hb T i
  have hpp : 0 ≤ hcOcc H b T i * (1 - hcOcc H b T i) := mul_nonneg hpi0 (by linarith)
  -- comparability constant
  have hzT : z ∈ T := by
    by_contra hzT
    have : hcOcc H b T z = 0 := by rw [← SCGen.occf_eq_hcOcc]; exact SCGen.occf_of_notMem b hzT
    linarith
  have hcompz : b z ≤ (1 + Λ0) ^ (d + 2) * hcOcc H b T z := by
    have := o4_q_occf_lower hdeg hb hbΛ hord hzT
    rw [SCGen.occf_eq_hcOcc, div_le_iff₀ (by positivity)] at this
    linarith
  -- expansion over the children of the root
  have hrec := SCGen.opDelta_rec b hord hi hiz hZ
  rw [← List.sum_toFinset _ (o4_q_kids_nodup hord T i)] at hrec
  have hkid : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset,
      |SCGen.opDelta H b p.1 p.2 z| ≤
      ∑ γ ∈ o4_q_WL d (p.1.card + 1), (if opHit ord p.1 p.2 γ z then
        ∏ m ∈ range γ.length, opOcc H b ord p.1 p.2 (γ.take (m + 1)) else 0) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨-, hp2, -, -⟩ := o4_q_kid hord hp
    have hZp : ∀ R ⊆ p.1, SCGen.Zf H b R ≠ 0 := fun R _ => (o4_q_Zf_pos hb R).ne'
    rw [SCGen.opDelta_eq_paths b hord hp2 z hZp]
    refine (o4_q_list_abs_sum _ _).trans (le_of_eq ?_)
    have hsl := Hslots H hdeg b hb ord hord p.1 p.2 hp2 (o4_q_kid_len hord hdeg hp) z
    have e1 : (SCGen.opaths ord p.1 p.2 z).map (fun x => |SCGen.opathW H b x|) =
        (SCGen.opaths ord p.1 p.2 z).map (fun Γ => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod) :=
      List.map_congr_left (fun Γ _ => o4_q_abs_opathW hb Γ)
    rw [e1, hsl, ← o4_q_sum_WL]
    refine sum_congr rfl fun n _ => sum_congr rfl fun f _ => ?_
    simp only [List.length_ofFn]
  -- the term of one hitting descent
  have hterm : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∀ γ : List (Fin d),
      opHit ord p.1 p.2 γ z →
      hcOcc H b T i * (1 - hcOcc H b T i) * (SCGen.occf H b p.1 p.2 *
        ∏ m ∈ range γ.length, opOcc H b ord p.1 p.2 (γ.take (m + 1))) ≤
      (d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2)) * e4 *
        (((d : ℝ)⁻¹) ^ (γ.length + 1) *
          Real.sqrt (SCAng.pathW (opW H b ord p.1 p.2) γ * SCAng.maxW (opW H b ord p.1 p.2) γ)) *
        Real.sqrt (hcOcc H b T z) := by
    intro p hp γ hγ
    rw [List.mem_toFinset] at hp
    obtain ⟨-, hp2, -, -⟩ := o4_q_kid hord hp
    obtain ⟨q, hq, hq2⟩ := hγ
    have hocc : ∀ δ : List (Fin d), 0 ≤ opOcc H b ord p.1 p.2 δ := fun δ =>
      (o4_q_opOcc_mem hb ord p.1 p.2 δ).1
    have h0 : opOcc H b ord p.1 p.2 ([] : List (Fin d)) = SCGen.occf H b p.1 p.2 :=
      o4_q_opOcc_eq_occf (γ := ([] : List (Fin d))) (q := (p.1, p.2)) hb hord hp2
        (by simp [SCGen.opState])
    have hprod : SCGen.occf H b p.1 p.2 *
        ∏ m ∈ range γ.length, opOcc H b ord p.1 p.2 (γ.take (m + 1)) =
        ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (opW H b ord p.1 p.2) γ *
          Real.sqrt (opOcc H b ord p.1 p.2 ([] : List (Fin d)) * opOcc H b ord p.1 p.2 γ) := by
      have hsucc := prod_range_succ' (fun m => opOcc H b ord p.1 p.2 (γ.take m)) γ.length
      simp only [List.take_zero] at hsucc
      rw [← h0, mul_comm, ← hsucc, o4_q_prod_eq hd1 _ hocc γ]
      rfl
    have hqn : opOcc H b ord p.1 p.2 γ = SCGen.occf H b q.1 z := by
      rw [o4_q_opOcc_eq_occf hb hord hp2 hq, hq2]
    have hqn_le : opOcc H b ord p.1 p.2 γ ≤ Λ0 * e4 ^ 4 := by
      rw [hqn]; exact (o4_q_occf_le_b hb _ _).trans hbz
    have hsq : Real.sqrt (Λ0 * e4 ^ 4) = Real.sqrt Λ0 * e4 ^ 2 := by
      rw [Real.sqrt_mul hΛ0, show e4 ^ 4 = (e4 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hW0 : 0 ≤ SCAng.pathW (opW H b ord p.1 p.2) γ :=
      SCAng.pathW_nonneg (o4_q_opW_nonneg b ord p.1 p.2) γ
    have hM1 := SCAng.one_le_maxW (opW H b ord p.1 p.2) γ
    have hdec : SCAng.pathW (opW H b ord p.1 p.2) γ * Real.sqrt (opOcc H b ord p.1 p.2 ([] : List (Fin d))) ≤
        ((d : ℝ) * Real.sqrt Λ0) * e4 ^ 2 * SCAng.maxW (opW H b ord p.1 p.2) γ := by
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rcases List.eq_nil_or_concat γ with rfl | ⟨γ', k, rfl⟩
      · simp only [SCAng.pathW_nil, SCAng.maxW_nil, one_mul, mul_one]
        calc Real.sqrt (opOcc H b ord p.1 p.2 ([] : List (Fin d))) ≤ Real.sqrt (Λ0 * e4 ^ 4) :=
              Real.sqrt_le_sqrt hqn_le
          _ = 1 * (Real.sqrt Λ0 * e4 ^ 2) := by rw [hsq, one_mul]
          _ ≤ (d : ℝ) * (Real.sqrt Λ0 * e4 ^ 2) :=
              mul_le_mul_of_nonneg_right hd1' (by positivity)
          _ = (d : ℝ) * Real.sqrt Λ0 * e4 ^ 2 := by ring
      · simp only [List.concat_eq_append] at hqn_le ⊢
        rw [SCAng.pathW_append_single]
        have h1 : SCAng.pathW (opW H b ord p.1 p.2) γ' ≤
            SCAng.maxW (opW H b ord p.1 p.2) (γ' ++ [k]) :=
          SCAng.pathW_le_maxW (o4_q_opW_nonneg b ord p.1 p.2) (List.prefix_append γ' [k])
        have h2 : opW H b ord p.1 p.2 γ' k ≤ (d : ℝ) * (Real.sqrt Λ0 * e4 ^ 2) := by
          unfold opW
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          calc Real.sqrt (opOcc H b ord p.1 p.2 γ' * opOcc H b ord p.1 p.2 (γ' ++ [k]))
              ≤ Real.sqrt (1 * (Λ0 * e4 ^ 4)) :=
                Real.sqrt_le_sqrt (mul_le_mul (o4_q_opOcc_mem hb ord p.1 p.2 γ').2 hqn_le
                  (hocc _) zero_le_one)
            _ = Real.sqrt Λ0 * e4 ^ 2 := by rw [one_mul, hsq]
        have h3 : Real.sqrt (opOcc H b ord p.1 p.2 ([] : List (Fin d))) ≤ 1 :=
          (Real.sqrt_le_sqrt (o4_q_opOcc_mem hb ord p.1 p.2 ([] : List (Fin d))).2).trans_eq Real.sqrt_one
        calc SCAng.pathW (opW H b ord p.1 p.2) γ' * opW H b ord p.1 p.2 γ' k *
              Real.sqrt (opOcc H b ord p.1 p.2 ([] : List (Fin d)))
            ≤ SCAng.maxW (opW H b ord p.1 p.2) (γ' ++ [k]) *
                ((d : ℝ) * (Real.sqrt Λ0 * e4 ^ 2)) * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (o4_q_opW_nonneg b ord p.1 p.2 γ' k)
                (SCAng.maxW_nonneg _ _)) h3 (Real.sqrt_nonneg _)
                (mul_nonneg (SCAng.maxW_nonneg _ _) (by positivity))
          _ = (d : ℝ) * Real.sqrt Λ0 * e4 ^ 2 *
                SCAng.maxW (opW H b ord p.1 p.2) (γ' ++ [k]) := by ring
    have hcomp : opOcc H b ord p.1 p.2 γ ≤ (1 + Λ0) ^ (d + 2) * hcOcc H b T z := by
      rw [hqn]; exact (o4_q_occf_le_b hb _ _).trans hcompz
    have hpt := o4_q_point hd1 γ.length hpi0 hpi1 hpz (hocc []) (o4_q_opOcc_mem hb ord p.1 p.2 ([] : List (Fin d))).2
      (hocc γ) hcomp hW0 (zero_le_one.trans hM1) (by positivity) he4 hdec
    rw [div_le_iff₀ (Real.sqrt_pos.2 hpz)] at hpt
    rw [hprod]
    calc hcOcc H b T i * (1 - hcOcc H b T i) * (((d : ℝ)⁻¹) ^ γ.length *
          SCAng.pathW (opW H b ord p.1 p.2) γ *
          Real.sqrt (opOcc H b ord p.1 p.2 ([] : List (Fin d)) * opOcc H b ord p.1 p.2 γ)) ≤ _ := hpt
      _ = _ := by ring
  -- assemble
  have hspz : 0 < Real.sqrt (hcOcc H b T z) := Real.sqrt_pos.2 hpz
  have hmain : Real.sqrt (hcOcc H b T z) * |inflObs H b T z i| * Real.sqrt (hcOcc H b T z) =
      hcOcc H b T i * (1 - hcOcc H b T i) * |SCGen.opDelta H b T i z| := by
    rw [mul_right_comm, Real.mul_self_sqrt hpz.le,
      show hcOcc H b T z * |inflObs H b T z i| = |hcOcc H b T z * inflObs H b T z i| by
        rw [abs_mul, abs_of_pos hpz], hcov, abs_mul, abs_of_nonneg hpp]
  rw [← mul_le_mul_iff_of_pos_right hspz, hmain, hrec, abs_neg]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hpp).trans ?_
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hp' := List.mem_toFinset.1 hp
  obtain ⟨hp1, -, -, -⟩ := o4_q_kid hord hp'
  rw [abs_mul, abs_of_nonneg (o4_q_occf_nonneg hb _ _)]
  have hsub : o4_q_WL d (p.1.card + 1) ⊆ o4_q_WL d (T.card + 1) := o4_q_WL_mono (by
    have := card_le_card (hp1.trans (erase_subset i T)); omega)
  calc hcOcc H b T i * (1 - hcOcc H b T i) * (SCGen.occf H b p.1 p.2 *
        |SCGen.opDelta H b p.1 p.2 z|)
      ≤ hcOcc H b T i * (1 - hcOcc H b T i) * (SCGen.occf H b p.1 p.2 *
        ∑ γ ∈ o4_q_WL d (p.1.card + 1), (if opHit ord p.1 p.2 γ z then
          ∏ m ∈ range γ.length, opOcc H b ord p.1 p.2 (γ.take (m + 1)) else 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hkid p hp)
          (o4_q_occf_nonneg hb _ _)) hpp
    _ = ∑ γ ∈ o4_q_WL d (p.1.card + 1), (if opHit ord p.1 p.2 γ z then
          hcOcc H b T i * (1 - hcOcc H b T i) * (SCGen.occf H b p.1 p.2 *
            ∏ m ∈ range γ.length, opOcc H b ord p.1 p.2 (γ.take (m + 1))) else 0) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun γ _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ γ ∈ o4_q_WL d (p.1.card + 1),
          (d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2)) * e4 *
          (if opHit ord p.1 p.2 γ z then ((d : ℝ)⁻¹) ^ (γ.length + 1) *
            Real.sqrt (SCAng.pathW (opW H b ord p.1 p.2) γ * SCAng.maxW (opW H b ord p.1 p.2) γ)
            else 0) * Real.sqrt (hcOcc H b T z) := by
        refine sum_le_sum fun γ _ => ?_
        split_ifs with hγ
        · exact hterm p hp γ hγ
        · simp
    _ ≤ ∑ γ ∈ o4_q_WL d (T.card + 1),
          (d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2)) * e4 *
          (if opHit ord p.1 p.2 γ z then ((d : ℝ)⁻¹) ^ (γ.length + 1) *
            Real.sqrt (SCAng.pathW (opW H b ord p.1 p.2) γ * SCAng.maxW (opW H b ord p.1 p.2) γ)
            else 0) * Real.sqrt (hcOcc H b T z) := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ => ?_
        refine mul_nonneg (mul_nonneg (by positivity) ?_) (Real.sqrt_nonneg _)
        split_ifs
        · positivity
        · exact le_rfl
    _ = (d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2)) * e4 *
          (∑ γ ∈ o4_q_WL d (T.card + 1),
          (if opHit ord p.1 p.2 γ z then ((d : ℝ)⁻¹) ^ (γ.length + 1) *
            Real.sqrt (SCAng.pathW (opW H b ord p.1 p.2) γ * SCAng.maxW (opW H b ord p.1 p.2) γ)
            else 0)) * Real.sqrt (hcOcc H b T z) := by
        rw [mul_sum, sum_mul]

end o4qmajor

/-! ## Real-analysis lemmas: Minkowski, Hölder per scale, the stopped AM–GM bound -/

section o4qanalysis

/-- Minkowski's inequality in `ℓ²(s)` over the index set `r` (via Cauchy–Schwarz). -/
theorem o4_q_minkowski {ι Z : Type*} (s : Finset Z) (r : Finset ι) (A : ι → Z → ℝ) :
    ∑ z ∈ s, (∑ j ∈ r, A j z) ^ 2 ≤ (∑ j ∈ r, Real.sqrt (∑ z ∈ s, A j z ^ 2)) ^ 2 := by
  have hcs : ∀ j j', ∑ z ∈ s, A j z * A j' z ≤
      Real.sqrt (∑ z ∈ s, A j z ^ 2) * Real.sqrt (∑ z ∈ s, A j' z ^ 2) := by
    intro j j'
    rw [← Real.sqrt_mul (sum_nonneg fun z _ => sq_nonneg _)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq s _ _))
  calc ∑ z ∈ s, (∑ j ∈ r, A j z) ^ 2 = ∑ j ∈ r, ∑ j' ∈ r, ∑ z ∈ s, A j z * A j' z := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
    _ ≤ ∑ j ∈ r, ∑ j' ∈ r, Real.sqrt (∑ z ∈ s, A j z ^ 2) * Real.sqrt (∑ z ∈ s, A j' z ^ 2) :=
        sum_le_sum fun j _ => sum_le_sum fun j' _ => hcs j j'
    _ = _ := by rw [sq, sum_mul_sum]

/-- **Hölder per scale** (observations.md §2: "by Cauchy–Schwarz and then Hölder"): weighted
Hölder with exponent `p_* = 2b/(b−1)` in the descents, then Hölder with exponents `b`, `b/(b−1)`
over the endpoints. -/
theorem o4_q_holder_scale {ι Z : Type*} (Ω : Finset ι) (D : Finset Z) (wt : Z → ι → ℝ)
    (Y : ι → ℝ) (Mz : Z → ℝ) {b E : ℝ} (hb : 1 < b) (hwt : ∀ z ω, 0 ≤ wt z ω)
    (hY : ∀ ω, 0 ≤ Y ω) (hm : ∀ z ∈ D, ∑ ω ∈ Ω, wt z ω ≤ Mz z)
    (hE : ∑ z ∈ D, ∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1)) ≤ E) :
    ∑ z ∈ D, (∑ ω ∈ Ω, wt z ω * Y ω) ^ 2 ≤
      (∑ z ∈ D, Mz z ^ (1 + b)) ^ (1 / b) * E ^ (1 - 1 / b) := by
  have hb1 : 0 < b - 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hP1 : 1 ≤ 2 * b / (b - 1) := by rw [le_div_iff₀ hb1]; linarith
  have hPinv : (2 * b / (b - 1))⁻¹ = (b - 1) / (2 * b) := by rw [inv_div]
  have hm0 : ∀ z, 0 ≤ ∑ ω ∈ Ω, wt z ω := fun z => sum_nonneg fun ω _ => hwt z ω
  have hY0 : ∀ z, 0 ≤ ∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1)) := fun z =>
    sum_nonneg fun ω _ => mul_nonneg (hwt z ω) (Real.rpow_nonneg (hY ω) _)
  have hMz0 : ∀ z ∈ D, 0 ≤ Mz z := fun z hz => (hm0 z).trans (hm z hz)
  have hz : ∀ z ∈ D, (∑ ω ∈ Ω, wt z ω * Y ω) ^ 2 ≤
      Mz z ^ (1 + 1 / b) * (∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1))) ^ (1 - 1 / b) := by
    intro z hzD
    have h1 := Real.inner_le_weight_mul_Lp_of_nonneg Ω hP1 (wt z) Y (hwt z) hY
    have h0 : 0 ≤ ∑ ω ∈ Ω, wt z ω * Y ω := sum_nonneg fun ω _ => mul_nonneg (hwt z ω) (hY ω)
    have h2 := pow_le_pow_left₀ h0 h1 2
    have ea : (1 - (2 * b / (b - 1))⁻¹) * ((2 : ℕ) : ℝ) = 1 + 1 / b := by
      rw [hPinv]; field_simp; ring
    have eb : (2 * b / (b - 1))⁻¹ * ((2 : ℕ) : ℝ) = 1 - 1 / b := by
      rw [hPinv]; field_simp; ring
    rw [mul_pow, ← Real.rpow_mul_natCast (hm0 z), ← Real.rpow_mul_natCast (hY0 z), ea, eb] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hY0 z) _))
    exact Real.rpow_le_rpow (hm0 z) (hm z hzD) (by positivity)
  have hconj : b.HolderConjugate (b / (b - 1)) := Real.HolderConjugate.conjExponent hb
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg D hconj (f := fun z => Mz z ^ (1 + 1 / b))
    (g := fun z => (∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1))) ^ (1 - 1 / b))
    (fun z hz => Real.rpow_nonneg (hMz0 z hz) _) (fun z _ => Real.rpow_nonneg (hY0 z) _)
  beta_reduce at hH
  have e1 : ∀ z ∈ D, (Mz z ^ (1 + 1 / b)) ^ b = Mz z ^ (1 + b) := fun z hz => by
    rw [← Real.rpow_mul (hMz0 z hz)]; congr 1; field_simp; ring
  have e2 : ∀ z ∈ D, ((∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1))) ^ (1 - 1 / b)) ^ (b / (b - 1)) =
      ∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1)) := fun z _ => by
    rw [← Real.rpow_mul (hY0 z)]
    have : (1 - 1 / b) * (b / (b - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have e3 : 1 / (b / (b - 1)) = 1 - 1 / b := by field_simp
  rw [sum_congr rfl e1, sum_congr rfl e2, e3] at hH
  calc ∑ z ∈ D, (∑ ω ∈ Ω, wt z ω * Y ω) ^ 2
      ≤ ∑ z ∈ D, Mz z ^ (1 + 1 / b) *
          (∑ ω ∈ Ω, wt z ω * Y ω ^ (2 * b / (b - 1))) ^ (1 - 1 / b) := sum_le_sum hz
    _ ≤ _ := hH
    _ ≤ (∑ z ∈ D, Mz z ^ (1 + b)) ^ (1 / b) * E ^ (1 - 1 / b) := by
        refine mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg (sum_nonneg fun z hz => Real.rpow_nonneg (hMz0 z hz) _) _)
        have : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
        exact Real.rpow_le_rpow (sum_nonneg fun z _ => hY0 z) hE (by linarith)

/-- **Stopped moment with decay** (observations.md §2: "For paths stopped on the `j`-th visit to
`D`, the sum with `W_γ^{p_*}` is at most `Ce^{-cj min(t,1)-ct}`"): the weighted AM–GM
inequality between the `D`-weighted stopped `a`-moment and the maximal `a`-moment. -/
theorem o4_q_stop_core {ι : Type*} (S : Finset ι) (μ W M Dp : ι → ℝ) {a P Cm x κ : ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hW : ∀ σ, 0 ≤ W σ) (hM : ∀ σ, 1 ≤ M σ) (hP : 0 < P) (hPa : P ≤ a)
    (hκ : 0 ≤ κ)
    (h2 : ∑ σ ∈ S, μ σ * W σ ^ a * Real.exp (κ * Dp σ) ≤ Cm)
    (h1 : ∑ σ ∈ S, μ σ * M σ ^ a ≤ Cm) (hx : ∀ σ ∈ S, x ≤ Dp σ) :
    ∑ σ ∈ S, μ σ * (W σ * M σ) ^ (P / 2) ≤ Cm * Real.exp (-(P / (2 * a)) * κ * x) := by
  have ha : 0 < a := lt_of_lt_of_le hP hPa
  have hs0 : 0 ≤ P / (2 * a) := by positivity
  have hs1 : P / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpt : ∀ σ ∈ S, μ σ * (W σ * M σ) ^ (P / 2) ≤
      Real.exp (-(P / (2 * a)) * κ * x) * ((P / (2 * a)) * (μ σ * W σ ^ a * Real.exp (κ * Dp σ)) +
        (1 - P / (2 * a)) * (μ σ * M σ ^ a)) := by
    intro σ hσ
    have hM0 : 0 ≤ M σ := zero_le_one.trans (hM σ)
    have hWa : 0 ≤ W σ ^ a := Real.rpow_nonneg (hW σ) a
    have hMa : 0 ≤ M σ ^ a := Real.rpow_nonneg hM0 a
    have hE0 : 0 < Real.exp (κ * Dp σ) := Real.exp_pos _
    have e1 : (W σ * M σ) ^ (P / 2) = W σ ^ (P / 2) * M σ ^ (P / 2) := Real.mul_rpow (hW σ) hM0
    have e2 : W σ ^ (P / 2) = (W σ ^ a) ^ (P / (2 * a)) := by
      rw [← Real.rpow_mul (hW σ)]; congr 1; field_simp
    have e3 : M σ ^ (P / 2) ≤ (M σ ^ a) ^ (1 - P / (2 * a)) := by
      rw [← Real.rpow_mul hM0]
      apply Real.rpow_le_rpow_of_exponent_le (hM σ)
      have : a * (1 - P / (2 * a)) = a - P / 2 := by field_simp
      rw [this]; linarith
    have hgm := Real.geom_mean_le_arith_mean2_weighted hs0 (by linarith : 0 ≤ 1 - P / (2 * a))
      (mul_nonneg hWa hE0.le) hMa (by ring : P / (2 * a) + (1 - P / (2 * a)) = 1)
    have e4 : (W σ ^ a * Real.exp (κ * Dp σ)) ^ (P / (2 * a)) =
        (W σ ^ a) ^ (P / (2 * a)) * Real.exp (P / (2 * a) * κ * Dp σ) := by
      rw [Real.mul_rpow hWa hE0.le, ← Real.exp_mul]; ring_nf
    have hexp : Real.exp (P / (2 * a) * κ * Dp σ) * Real.exp (-(P / (2 * a) * κ * Dp σ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hdecay : Real.exp (-(P / (2 * a) * κ * Dp σ)) ≤ Real.exp (-(P / (2 * a)) * κ * x) := by
      apply Real.exp_le_exp.2
      have := hx σ hσ
      have hsk : 0 ≤ P / (2 * a) * κ := mul_nonneg hs0 hκ
      nlinarith
    calc μ σ * (W σ * M σ) ^ (P / 2) = μ σ * ((W σ ^ a) ^ (P / (2 * a)) * M σ ^ (P / 2)) := by
          rw [e1, e2]
      _ ≤ μ σ * ((W σ ^ a) ^ (P / (2 * a)) * (M σ ^ a) ^ (1 - P / (2 * a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (Real.rpow_nonneg hWa _)) (hμ σ)
      _ = μ σ * ((W σ ^ a * Real.exp (κ * Dp σ)) ^ (P / (2 * a)) *
            (M σ ^ a) ^ (1 - P / (2 * a))) * Real.exp (-(P / (2 * a) * κ * Dp σ)) := by
          rw [e4]
          linear_combination (-(μ σ * (W σ ^ a) ^ (P / (2 * a)) * (M σ ^ a) ^ (1 - P / (2 * a)))) *
            hexp
      _ ≤ μ σ * ((P / (2 * a)) * (W σ ^ a * Real.exp (κ * Dp σ)) +
            (1 - P / (2 * a)) * M σ ^ a) * Real.exp (-(P / (2 * a)) * κ * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgm (hμ σ)) hdecay (Real.exp_pos _).le
            (mul_nonneg (hμ σ) (add_nonneg (mul_nonneg hs0 (mul_nonneg hWa hE0.le))
              (mul_nonneg (by linarith) hMa)))
      _ = _ := by ring
  calc ∑ σ ∈ S, μ σ * (W σ * M σ) ^ (P / 2)
      ≤ ∑ σ ∈ S, Real.exp (-(P / (2 * a)) * κ * x) *
          ((P / (2 * a)) * (μ σ * W σ ^ a * Real.exp (κ * Dp σ)) +
            (1 - P / (2 * a)) * (μ σ * M σ ^ a)) := sum_le_sum hpt
    _ = Real.exp (-(P / (2 * a)) * κ * x) *
          ((P / (2 * a)) * ∑ σ ∈ S, μ σ * W σ ^ a * Real.exp (κ * Dp σ) +
            (1 - P / (2 * a)) * ∑ σ ∈ S, μ σ * M σ ^ a) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ Real.exp (-(P / (2 * a)) * κ * x) * ((P / (2 * a)) * Cm + (1 - P / (2 * a)) * Cm) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 hs0)
          (mul_le_mul_of_nonneg_left h1 (by linarith))) (Real.exp_pos _).le
    _ = Cm * Real.exp (-(P / (2 * a)) * κ * x) := by ring

/-- The decay exponents: `t/2 + κ₁ t (k−2)⁺ ≥ (κ/4)(k min(t,1) + t)` for `κ ≤ min(1/2, κ₁)`. -/
theorem o4_q_exp_cmp {t κ κ₁ k : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hκ1 : κ ≤ κ₁) :
    Real.exp (-(t / 2) - κ₁ * t * max (k - 2) 0) ≤
      Real.exp (-(κ / 4 * k * min t 1 + κ / 4 * t)) := by
  apply Real.exp_le_exp.2
  have hmax0 : 0 ≤ max (k - 2) 0 := le_max_right _ _
  have hmaxk : k - 2 ≤ max (k - 2) 0 := le_max_left _ _
  have hmin : min t 1 ≤ t := min_le_left _ _
  have h1 : κ * t * max (k - 2) 0 ≤ κ₁ * t * max (k - 2) 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ1 ht) hmax0
  have h2 : κ * t ≤ t / 2 := by nlinarith
  have h3 : k / 2 ≤ 1 + max (k - 2) 0 := by
    rcases le_total k 2 with hk2 | hk2
    · linarith
    · linarith
  have h4 : κ * t * (k / 2) ≤ κ * t * (1 + max (k - 2) 0) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ0 ht)
  have h5 : k * min t 1 ≤ k * t := mul_le_mul_of_nonneg_left hmin (by linarith)
  have h6 : t ≤ k * t := by nlinarith
  have h7 : κ / 4 * k * min t 1 + κ / 4 * t ≤ κ * t * (k / 2) := by nlinarith
  nlinarith

theorem o4_q_Nk_pow {V : Type} [Fintype V] [DecidableEq V] (D : Finset V) {b : ℝ} (hb : 0 < b)
    (k : ℕ) (f : V → ℝ) :
    Nk D b k f ^ (1 + 1 / b) = ((k : ℝ)⁻¹ * ∑ z ∈ D, |f z| ^ (1 + b)) ^ (1 / b) := by
  unfold Nk
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp
  ring

end o4qanalysis

/-! ## The scale sums: nominal mass (`o4_inj`) and stopped moments (`o4_core`) -/

section o4qscale

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
/-- Nominal weight `d^{-(|γ|+1)}` of the descent `ω = (child, γ)` of the root `(T, i)` if it hits
`z` and the full path `i :: opPath` has its number of `D`-visits in the dyadic window
`[2^j, 2^{j+1})`; `0` otherwise. -/
def o4_q_wt (ord : Finset V → V → List V) (D : Finset V) (i : V) (j : ℕ) (z : V)
    (ω : (Finset V × V) × List (Fin d)) : ℝ :=
  if opHit ord ω.1.1 ω.1.2 ω.2 z ∧ 2 ^ j ≤ dVis D (i :: opPath ord ω.1.1 ω.1.2 ω.2) ∧
      dVis D (i :: opPath ord ω.1.1 ω.1.2 ω.2) < 2 * 2 ^ j
  then ((d : ℝ)⁻¹) ^ (ω.2.length + 1) else 0

/-- `√(W_γ maxW_γ)` on the descent `ω = (child, γ)`. -/
def o4_q_Y (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ) (ord : Finset V → V → List V)
    (ω : (Finset V × V) × List (Fin d)) : ℝ :=
  Real.sqrt (SCAng.pathW (opW H b ord ω.1.1 ω.1.2) ω.2 * SCAng.maxW (opW H b ord ω.1.1 ω.1.2) ω.2)

theorem o4_q_wt_nonneg (ord : Finset V → V → List V) (D : Finset V) (i : V) (j : ℕ) (z : V)
    (ω : (Finset V × V) × List (Fin d)) : 0 ≤ o4_q_wt ord D i j z ω := by
  unfold o4_q_wt; split_ifs <;> positivity

theorem o4_q_Y_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (ω : (Finset V × V) × List (Fin d)) : 0 ≤ o4_q_Y H b ord ω :=
  Real.sqrt_nonneg _

variable {H : SimpleGraph V} [DecidableRel H.Adj]

open Classical in
/-- **Nominal mass to `z` at scale `2^j`** (observations.md §2: "Hölder against the nominal mass
to `z`"): via `o4_inj` at every child and the injection `(child, l) ↦ i :: l` into the simple
paths `i → z` counted by `M_{2^j}(z)`. -/
theorem o4_q_mass (Hinj : O4InjStmt) (hd : 1 ≤ d) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (i : V) (D : Finset V) {z : V} (hzD : z ∈ D)
    (j L : ℕ) :
    ∑ ω ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ o4_q_WL d L, o4_q_wt ord D i j z ω ≤
      Mk H d D i (2 ^ j) z := by
  set Fc : List V → Prop := fun l => i ∉ l ∧ l.getLast? = some z ∧ 2 ^ j ≤ dVis D (i :: l) ∧
    dVis D (i :: l) < 2 * 2 ^ j with hFc
  set F : List V → ℝ := fun l => if Fc l then 1 else 0 with hF
  have hF0 : ∀ l, 0 ≤ F l := fun l => by simp only [hF]; split_ifs <;> norm_num
  have hkid : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset,
      ∑ γ ∈ o4_q_WL d L, o4_q_wt ord D i j z (p, γ) ≤
        (d : ℝ)⁻¹ * ∑ l ∈ pfrom H p.2, wd d l * F l := by
    intro p hp
    obtain ⟨-, hp2, -, hip⟩ := o4_q_kid hord (List.mem_toFinset.1 hp)
    have hinj := Hinj H d ord hord p.1 p.2 F hF0 L
    have hinj' : ∑ γ ∈ o4_q_WL d L, (if (SCGen.opState ord (p.1, p.2) γ).isSome then
        ((d : ℝ)⁻¹) ^ γ.length * F (opPath ord p.1 p.2 γ) else 0) ≤
        ∑ l ∈ pfrom H p.2, wd d l * F l := by
      rw [← o4_q_sum_WL]
      refine le_trans (le_of_eq ?_) hinj
      refine sum_congr rfl fun n _ => sum_congr rfl fun f _ => ?_
      simp only [List.length_ofFn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hinj' (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun γ _ => ?_
    unfold o4_q_wt
    dsimp only
    split_ifs with h1 h2 h2
    · obtain ⟨⟨q, hq, hq2⟩, hsc⟩ := h1
      have hF1 : F (opPath ord p.1 p.2 γ) = 1 := by
        simp only [hF, hFc]
        rw [if_pos ⟨fun hi' => hip (o4_q_opPath_mem hord hp2 hq _ hi'), by
          rw [o4_q_opPath_getLast ord p.1 p.2 hq, hq2], hsc⟩]
      rw [hF1, pow_succ]
      exact le_of_eq (by ring)
    · exfalso
      obtain ⟨⟨q, hq, -⟩, -⟩ := h1
      exact h2 (by rw [hq]; rfl)
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hF0 _))
    · simp
  rw [sum_product]
  calc ∑ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∑ γ ∈ o4_q_WL d L,
        o4_q_wt ord D i j z (p, γ)
      ≤ ∑ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset,
          (d : ℝ)⁻¹ * ∑ l ∈ pfrom H p.2, wd d l * F l := sum_le_sum hkid
    _ = ∑ x ∈ ((SCGen.kids (T.erase i) (ord T i)).toFinset.sigma fun p => pfrom H p.2).filter
          (fun x => Fc x.2), (d : ℝ)⁻¹ * wd d x.2 := by
        rw [sum_filter, sum_sigma]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        simp only [hF]
        split_ifs <;> ring
    _ ≤ ∑ l ∈ (pl H i z).filter (fun l => 2 ^ j ≤ dVis D l ∧ dVis D l < 2 * 2 ^ j), wd d l := by
        refine Walks.sum_le_of_inj (fun x => i :: x.2) (fun l _ => wd_nonneg d l) ?_ ?_ ?_
        · intro x hx
          rw [mem_filter, mem_sigma] at hx
          obtain ⟨⟨hp, hl⟩, hix, hlast, hsc⟩ := hx
          obtain ⟨-, -, hadj, -⟩ := o4_q_kid hord (List.mem_toFinset.1 hp)
          rw [mem_pfrom] at hl
          obtain ⟨hhead, hnd, hch⟩ := hl
          rw [mem_filter, mem_pl]
          refine ⟨⟨rfl, ?_, List.nodup_cons.2 ⟨hix, hnd⟩, ?_⟩, hsc⟩
          · revert hhead hlast
            cases x.2 with
            | nil => intro _ hhead; simp at hhead
            | cons a l' => intro hlast _; simpa using hlast
          · revert hhead hch
            cases x.2 with
            | nil => intro hhead; simp at hhead
            | cons a l' =>
              intro hhead hch
              simp only [List.head?_cons, Option.some.injEq] at hhead
              exact List.isChain_cons_cons.2 ⟨hhead ▸ hadj, hch⟩
        · intro x hx y hy hxy
          rw [mem_filter, mem_sigma] at hx hy
          have h2 : x.2 = y.2 := (List.cons.inj hxy).2
          have hxh := (mem_pfrom.1 hx.1.2).1
          have hyh := (mem_pfrom.1 hy.1.2).1
          rw [h2] at hxh
          have h1 : x.1 = y.1 := o4_q_kids_inj hord (List.mem_toFinset.1 hx.1.1)
            (List.mem_toFinset.1 hy.1.1) (Option.some.inj (hxh.symm.trans hyh))
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro x hx
          rw [mem_filter, mem_sigma] at hx
          have hne : x.2 ≠ [] := ne_nil_of_head (mem_pfrom.1 hx.1.2).1
          apply le_of_eq
          unfold wd
          obtain ⟨n, hn⟩ : ∃ n, x.2.length = n + 1 :=
            ⟨x.2.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
          simp only [List.length_cons, hn, Nat.add_sub_cancel, pow_succ]
          ring
    _ = Mk H d D i (2 ^ j) z := by unfold Mk; rw [if_pos hzD]

open Classical in
/-- **Stopped moments over all endpoints in `D` at scale `2^j`** (observations.md §2: "For paths
stopped on the `j`-th visit to `D`, the sum with `W_γ^{p_*}` is at most `Ce^{-cj min(t,1)-ct}`"):
split by child and by the exact visit count (prefix-free sets, `o4_q_prefixFree`), then
`o4_q_stop_core` with `o4_core` (1) (through `o4_q_pf_le`) and (2). -/
theorem o4_q_Ebound (hd : 1 ≤ d) {b : V → ℝ} {ord : Finset V → V → List V}
    (T : Finset V) (i : V) (D : Finset V) (j L : ℕ)
    {a P Cm κ : ℝ} (hP : 0 < P) (hPa : P ≤ a) (hκ : 0 ≤ κ)
    (hc1 : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∑ f : Fin L → Fin d,
      ((d : ℝ)⁻¹) ^ L * SCAng.maxW (opW H b ord p.1 p.2) (List.ofFn f) ^ a ≤ Cm)
    (hc2 : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∀ S : Finset (List (Fin d)),
      SCAng.PrefixFree S → ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
        SCAng.pathW (opW H b ord p.1 p.2) σ ^ a * Real.exp (κ * (opDPar D ord p.1 p.2 σ : ℝ)) ≤
        Cm) :
    ∑ z ∈ D, ∑ ω ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ o4_q_WL d L,
        o4_q_wt ord D i j z ω * o4_q_Y H b ord ω ^ P ≤
      ((SCGen.kids (T.erase i) (ord T i)).toFinset.card : ℝ) * 2 ^ j *
        ((d : ℝ)⁻¹ * (Cm * Real.exp (-(P / (2 * a)) * κ * max ((2 : ℝ) ^ j - 2) 0))) := by
  have he1 : (if i ∈ D then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hK : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hYP : ∀ ω : (Finset V × V) × List (Fin d), o4_q_Y H b ord ω ^ P =
      (SCAng.pathW (opW H b ord ω.1.1 ω.1.2) ω.2 * SCAng.maxW (opW H b ord ω.1.1 ω.1.2) ω.2) ^
        (P / 2) := fun ω => by
    unfold o4_q_Y
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg
      (SCAng.pathW_nonneg (o4_q_opW_nonneg b ord _ _) _) (SCAng.maxW_nonneg _ _))]
    congr 1; ring
  rw [sum_comm]
  have hω : ∀ ω ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ o4_q_WL d L,
      ∑ z ∈ D, o4_q_wt ord D i j z ω * o4_q_Y H b ord ω ^ P =
      ∑ c ∈ Ico (2 ^ j - (if i ∈ D then 1 else 0)) (2 * 2 ^ j - (if i ∈ D then 1 else 0)),
        (if ∃ q, SCGen.opState ord (ω.1.1, ω.1.2) ω.2 = some q ∧ q.2 ∈ D ∧
            dVis D (opPath ord ω.1.1 ω.1.2 ω.2) = c
         then ((d : ℝ)⁻¹) ^ (ω.2.length + 1) * o4_q_Y H b ord ω ^ P else 0) := by
    intro ω _
    cases hs : SCGen.opState ord (ω.1.1, ω.1.2) ω.2 with
    | none =>
      have h0 : ∀ z, o4_q_wt ord D i j z ω = 0 := fun z => by
        unfold o4_q_wt; rw [if_neg]; rintro ⟨⟨q, hq, -⟩, -⟩; rw [hs] at hq; cases hq
      simp only [h0, zero_mul, sum_const_zero]
      refine (sum_eq_zero fun c _ => ?_).symm
      rw [if_neg]; rintro ⟨q, hq, -⟩; cases hq
    | some q =>
      have hhit : ∀ z, opHit ord ω.1.1 ω.1.2 ω.2 z ↔ q.2 = z := fun z => by
        unfold opHit; rw [hs]
        constructor
        · rintro ⟨p, hp, rfl⟩; rw [Option.some.injEq] at hp; rw [hp]
        · rintro rfl; exact ⟨q, rfl, rfl⟩
      have hsc : (2 ^ j ≤ dVis D (i :: opPath ord ω.1.1 ω.1.2 ω.2) ∧
          dVis D (i :: opPath ord ω.1.1 ω.1.2 ω.2) < 2 * 2 ^ j) ↔
          dVis D (opPath ord ω.1.1 ω.1.2 ω.2) ∈
            Ico (2 ^ j - (if i ∈ D then 1 else 0)) (2 * 2 ^ j - (if i ∈ D then 1 else 0)) := by
        rw [o4_q_dVis_cons, mem_Ico]; omega
      have hex : ∀ c, (∃ q', some q = some q' ∧ q'.2 ∈ D ∧
          dVis D (opPath ord ω.1.1 ω.1.2 ω.2) = c) ↔
          (q.2 ∈ D ∧ dVis D (opPath ord ω.1.1 ω.1.2 ω.2) = c) := fun c => by
        constructor
        · rintro ⟨q', hq', h1, h2⟩; rw [Option.some.injEq] at hq'; subst hq'; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨q, rfl, h1, h2⟩
      unfold o4_q_wt
      simp_rw [hhit, hsc, hex, ite_and, ite_mul, zero_mul]
      rw [sum_ite_eq]
      by_cases hqD : q.2 ∈ D
      · simp only [hqD, if_true]
        rw [sum_ite_eq]
      · simp only [hqD, if_false, sum_const_zero]
  rw [sum_congr rfl hω, sum_product]
  rw [show ((SCGen.kids (T.erase i) (ord T i)).toFinset.card : ℝ) * 2 ^ j *
      ((d : ℝ)⁻¹ * (Cm * Real.exp (-(P / (2 * a)) * κ * max ((2 : ℝ) ^ j - 2) 0))) =
      ∑ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset,
        ∑ c ∈ Ico (2 ^ j - (if i ∈ D then 1 else 0)) (2 * 2 ^ j - (if i ∈ D then 1 else 0)),
          ((d : ℝ)⁻¹ * (Cm * Real.exp (-(P / (2 * a)) * κ * max ((2 : ℝ) ^ j - 2) 0))) by
    rw [sum_const, sum_const, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul]
    have : 2 * 2 ^ j - (if i ∈ D then 1 else 0) - (2 ^ j - (if i ∈ D then 1 else 0)) = 2 ^ j := by
      omega
    rw [this]; push_cast; ring]
  refine sum_le_sum fun p hp => ?_
  rw [sum_comm]
  refine sum_le_sum fun c hc => ?_
  set S := (o4_q_WL d L).filter (fun γ => ∃ q, SCGen.opState ord (p.1, p.2) γ = some q ∧
    q.2 ∈ D ∧ dVis D (opPath ord p.1 p.2 γ) = c) with hSdef
  rw [← sum_filter]
  have hpf : SCAng.PrefixFree S :=
    o4_q_prefixFree ord D p.1 p.2 c S (fun σ hσ => (mem_filter.1 hσ).2)
  have h1 : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.maxW (opW H b ord p.1 p.2) σ ^ a ≤ Cm := by
    refine le_trans (o4_q_pf_le hd L (fun σ => SCAng.maxW (opW H b ord p.1 p.2) σ ^ a)
      (fun σ => Real.rpow_nonneg (SCAng.maxW_nonneg _ _) _) (fun σ τ hστ => ?_) S hpf
      (fun σ hσ => le_of_lt (o4_q_mem_WL.1 (mem_filter.1 hσ).1))) (hc1 p hp)
    refine Real.rpow_le_rpow (SCAng.maxW_nonneg _ _) ?_ (by linarith)
    exact SCAng.maxW_le (o4_q_opW_nonneg b ord _ _) fun ρ hρ =>
      SCAng.pathW_le_maxW (o4_q_opW_nonneg b ord _ _) (hρ.trans hστ)
  have hx : ∀ σ ∈ S, max ((2 : ℝ) ^ j - 2) 0 ≤ (opDPar D ord p.1 p.2 σ : ℝ) := by
    intro σ hσ
    obtain ⟨-, q, hq, -, hν⟩ := mem_filter.1 hσ
    have hle := o4_q_dVis_le_opDPar ord D p.1 p.2 hq
    rw [hν] at hle
    rw [mem_Ico] at hc
    have hnat : 2 ^ j ≤ opDPar D ord p.1 p.2 σ + 2 := by omega
    have hreal : (2 : ℝ) ^ j ≤ (opDPar D ord p.1 p.2 σ : ℝ) + 2 := by exact_mod_cast hnat
    exact max_le (by linarith) (Nat.cast_nonneg _)
  have hcore := o4_q_stop_core S (fun σ => ((d : ℝ)⁻¹) ^ σ.length)
    (fun σ => SCAng.pathW (opW H b ord p.1 p.2) σ) (fun σ => SCAng.maxW (opW H b ord p.1 p.2) σ)
    (fun σ => (opDPar D ord p.1 p.2 σ : ℝ)) (fun σ => by positivity)
    (fun σ => SCAng.pathW_nonneg (o4_q_opW_nonneg b ord _ _) σ)
    (fun σ => SCAng.one_le_maxW _ σ) hP hPa hκ (hc2 p hp S hpf) h1 hx
  calc ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ ((p, γ).2.length + 1) * o4_q_Y H b ord (p, γ) ^ P
      = (d : ℝ)⁻¹ * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
          (SCAng.pathW (opW H b ord p.1 p.2) σ * SCAng.maxW (opW H b ord p.1 p.2) σ) ^ (P / 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun γ _ => ?_
        rw [hYP]; dsimp only; rw [pow_succ]; ring
    _ ≤ (d : ℝ)⁻¹ * (Cm * Real.exp (-(P / (2 * a)) * κ * max ((2 : ℝ) ^ j - 2) 0)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)

end o4qscale

/-! ## The fourth bound of (O4) -/

section o4qmain

open Classical in
/-- The dyadic scale partition of a hitting descent: the number of `D`-visits of the full path
`i :: opPath` lies in `[1, |V|]`, hence in exactly one window `[2^j, 2^{j+1})`, `j ≤ |V|`. -/
theorem o4_q_partition {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {i : V} (hi : i ∈ T) {D : Finset V} {z : V} (hzD : z ∈ D)
    {p : Finset V × V} (hp : p ∈ SCGen.kids (T.erase i) (ord T i)) (γ : List (Fin d)) (X : ℝ) :
    (if opHit ord p.1 p.2 γ z then ((d : ℝ)⁻¹) ^ (γ.length + 1) * X else 0) =
      ∑ j ∈ range (Fintype.card V + 1), o4_q_wt ord D i j z (p, γ) * X := by
  unfold o4_q_wt
  dsimp only
  by_cases hh : opHit ord p.1 p.2 γ z
  · obtain ⟨hp1, hp2, -, -⟩ := o4_q_kid hord hp
    obtain ⟨q, hq, hq2⟩ := hh
    have hx1 : 1 ≤ dVis D (i :: opPath ord p.1 p.2 γ) := by
      have hmem : z ∈ opPath ord p.1 p.2 γ :=
        List.mem_of_getLast? (by rw [o4_q_opPath_getLast ord p.1 p.2 hq, hq2])
      rw [o4_q_dVis_cons]
      have := o4_q_dVis_pos D hmem hzD
      omega
    have hxV : dVis D (i :: opPath ord p.1 p.2 γ) ≤ Fintype.card V := by
      have h1 := o4_q_dVis_le_length D (i :: opPath ord p.1 p.2 γ)
      have h2 : (i :: opPath ord p.1 p.2 γ).length = γ.length + 2 := by simp [opPath]
      have h3 := o4_q_card_live hord γ (p.1, p.2) q hp2 hq
      have h4 : 1 ≤ q.1.card :=
        card_pos.2 ⟨_, (SCGen.opState_inv hord γ (p.1, p.2) q hp2 hq).1⟩
      have h5 := card_le_card hp1
      rw [card_erase_of_mem hi] at h5
      have h6 := card_le_univ T
      have h7 : 1 ≤ T.card := card_pos.2 ⟨i, hi⟩
      simp only at h3
      omega
    have hiff : ∀ j, (opHit ord p.1 p.2 γ z ∧ 2 ^ j ≤ dVis D (i :: opPath ord p.1 p.2 γ) ∧
        dVis D (i :: opPath ord p.1 p.2 γ) < 2 * 2 ^ j) ↔
        j = Nat.log 2 (dVis D (i :: opPath ord p.1 p.2 γ)) := fun j => by
      rw [and_iff_right ⟨q, hq, hq2⟩, eq_comm, Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩),
        pow_succ, mul_comm (2 ^ j) 2]
    rw [if_pos ⟨q, hq, hq2⟩]
    simp_rw [hiff, ite_mul, zero_mul]
    rw [sum_ite_eq', if_pos (mem_range.2 (by
      have := Nat.log_le_self 2 (dVis D (i :: opPath ord p.1 p.2 γ)); omega))]
  · rw [if_neg hh]
    refine (sum_eq_zero fun j _ => ?_).symm
    rw [if_neg (fun h => hh h.1), zero_mul]

theorem o4_q_Mk_self {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) {D : Finset V} {i : V} (hiD : i ∈ D) : 1 ≤ Mk H d D i 1 i := by
  unfold Mk
  rw [if_pos hiD]
  have hmem : [i] ∈ (pl H i i).filter (fun l => 1 ≤ dVis D l ∧ dVis D l < 2 * 1) := by
    rw [mem_filter, mem_pl]
    have : dVis D [i] = 1 := by unfold dVis; simp [hiD]
    refine ⟨⟨rfl, rfl, List.nodup_singleton i, List.isChain_singleton i⟩, by omega, by omega⟩
  have := single_le_sum (f := fun l => wd d l) (fun l _ => wd_nonneg d l) hmem
  simpa [wd] using this

theorem o4_q_Mk_nonneg {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (D : Finset V) (i : V) (k : ℕ) (z : V) : 0 ≤ Mk H d D i k z := by
  unfold Mk; split_ifs
  · exact sum_nonneg fun l _ => wd_nonneg d l
  · exact le_rfl

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The scale sums `O_j(z) = Σ_{(child, γ)} wt_j(z) √(W maxW)` (words of length `≤ |T|`). -/
def o4_q_O (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (i : V) (D : Finset V) (j : ℕ) (z : V) : ℝ :=
  ∑ ω ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ o4_q_WL d (T.card + 1),
    o4_q_wt ord D i j z ω * o4_q_Y H b ord ω

/-- The endpoint vector at scale `j`: `A_j(z) = c₀ e₄ O_j(z)`, plus the diagonal `s` at
`(j, z) = (0, i)` ("covered by scale one at `i ∈ D`"). -/
def o4_q_A (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (i : V) (D : Finset V) (c₀ e4 s : ℝ) (j : ℕ)
    (z : V) : ℝ :=
  c₀ * e4 * o4_q_O d H b ord T i D j z + (if j = 0 ∧ z = i then s else 0)

theorem o4_q_O_nonneg (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (i : V) (D : Finset V) (j : ℕ) (z : V) :
    0 ≤ o4_q_O d H b ord T i D j z :=
  sum_nonneg fun _ _ => mul_nonneg (o4_q_wt_nonneg _ _ _ _ _ _) (o4_q_Y_nonneg _ _ _ _)

theorem o4_q_A_nonneg (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (i : V) (D : Finset V) {c₀ e4 s : ℝ}
    (hc₀ : 0 ≤ c₀) (he4 : 0 ≤ e4) (hs : 0 ≤ s) (j : ℕ) (z : V) :
    0 ≤ o4_q_A d H b ord T i D c₀ e4 s j z := by
  unfold o4_q_A
  refine add_nonneg (mul_nonneg (mul_nonneg hc₀ he4) (o4_q_O_nonneg _ _ _ _ _ _ _ _ _)) ?_
  split_ifs
  · exact hs
  · exact le_rfl

variable {H : SimpleGraph V} [DecidableRel H.Adj]

open Classical in
/-- **Step 1** (pointwise in `z ∈ D`): `p_z (u_i^z)² ≤ (Σ_j A_j(z))²`. -/
theorem o4_q_pointwise (Hpin : O4PinStmt) (Hslots : O4SlotsStmt) (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {Λ0 : ℝ}
    (hbΛ : ∀ v, b v ≤ Λ0) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (T : Finset V) (i : V) (D : Finset V) {e4 : ℝ} (he4 : 0 ≤ e4)
    (hbz : ∀ z ∈ D, b z ≤ Λ0 * e4 ^ 4) {z : V} (hzD : z ∈ D) :
    hcOcc H b T z * inflObs H b T z i ^ 2 ≤
      (∑ j ∈ range (Fintype.card V + 1), o4_q_A d H b ord T i D
        ((d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2))) e4
        (Real.sqrt Λ0 * e4 ^ 2) j z) ^ 2 := by
  have hΛ0 : 0 ≤ Λ0 := (hb z).trans (hbΛ z)
  have hc₀0 : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2)) := by
    positivity
  have hA0 := o4_q_A_nonneg d H b ord T i D hc₀0 he4 (by positivity : 0 ≤ Real.sqrt Λ0 * e4 ^ 2)
  have hsum0 : 0 ≤ ∑ j ∈ range (Fintype.card V + 1), o4_q_A d H b ord T i D
      ((d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2))) e4
      (Real.sqrt Λ0 * e4 ^ 2) j z := sum_nonneg fun j _ => hA0 j z
  have hocc_nn : ∀ v, 0 ≤ hcOcc H b T v := fun v => by
    rw [← SCGen.occf_eq_hcOcc]; exact o4_q_occf_nonneg hb T v
  have hocc_le : ∀ v, hcOcc H b T v ≤ b v := fun v => by
    rw [← SCGen.occf_eq_hcOcc]; exact o4_q_occf_le_b hb T v
  by_cases hzT : z ∈ T
  swap
  · have : inflObs H b T z i = 0 := by unfold inflObs; rw [if_neg hzT]
    rw [this, sq, mul_zero, mul_zero]
    positivity
  by_cases hzi : z = i
  · rw [hzi] at hzD hzT ⊢
    have hu : inflObs H b T i i = 1 - hcOcc H b T i := by
      unfold inflObs; rw [if_pos hzT, if_pos rfl]
    rw [hu]
    have hL : hcOcc H b T i * (1 - hcOcc H b T i) ^ 2 ≤ Λ0 * e4 ^ 4 := by
      have hp1 : hcOcc H b T i ≤ 1 := by
        rw [← SCGen.occf_eq_hcOcc]; exact o4_q_occf_le_one hb T i
      have h1 : hcOcc H b T i * (1 - hcOcc H b T i) ^ 2 ≤ hcOcc H b T i := by
        have h0 := hocc_nn i
        have h2 : (1 - hcOcc H b T i) ^ 2 ≤ 1 := by nlinarith
        calc hcOcc H b T i * (1 - hcOcc H b T i) ^ 2 ≤ hcOcc H b T i * 1 :=
              mul_le_mul_of_nonneg_left h2 h0
          _ = hcOcc H b T i := mul_one _
      exact h1.trans ((hocc_le i).trans (hbz i hzD))
    have hA0i : Real.sqrt Λ0 * e4 ^ 2 ≤ o4_q_A d H b ord T i D
        ((d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2))) e4
        (Real.sqrt Λ0 * e4 ^ 2) 0 i := by
      unfold o4_q_A
      rw [if_pos ⟨rfl, rfl⟩]
      have := mul_nonneg (mul_nonneg hc₀0 he4) (o4_q_O_nonneg d H b ord T i D 0 i)
      linarith
    have hsing := single_le_sum (f := fun j => o4_q_A d H b ord T i D
        ((d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt Λ0 * (1 + Λ0) ^ (d + 2))) e4
        (Real.sqrt Λ0 * e4 ^ 2) j i) (fun j _ => hA0 j i)
        (mem_range.2 (by omega : 0 < Fintype.card V + 1))
    have hsq : Λ0 * e4 ^ 4 = (Real.sqrt Λ0 * e4 ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hΛ0]; ring
    rw [hsq] at hL
    exact hL.trans (pow_le_pow_left₀ (by positivity) (hA0i.trans hsing) 2)
  by_cases hiT : i ∈ T
  swap
  · have : inflObs H b T z i = 0 := by
      unfold inflObs
      rw [if_pos hzT, if_neg (Ne.symm hzi), ← SCGen.occf_eq_hcOcc, ← SCGen.occf_eq_hcOcc,
        SCGen.occf_of_notMem b hiT,
        SCGen.occf_of_notMem b (fun h => hiT (SCGen.delN_subset h)), sub_zero]
    rw [this, sq, mul_zero, mul_zero]
    positivity
  rcases (hocc_nn z).eq_or_lt with hpz | hpz
  · rw [← hpz, zero_mul]; positivity
  have hmaj := o4_q_major Hpin Hslots hd hdeg hb hbΛ hord hiT (Ne.symm hzi) he4 (hbz z hzD) hpz
  have hpart : ∑ j ∈ range (Fintype.card V + 1), o4_q_O d H b ord T i D j z =
      ∑ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∑ γ ∈ o4_q_WL d (T.card + 1),
        (if opHit ord p.1 p.2 γ z then ((d : ℝ)⁻¹) ^ (γ.length + 1) *
          Real.sqrt (SCAng.pathW (opW H b ord p.1 p.2) γ * SCAng.maxW (opW H b ord p.1 p.2) γ)
          else 0) := by
    unfold o4_q_O
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun p hp => sum_congr rfl fun γ _ => ?_
    exact (o4_q_partition hord hiT hzD (List.mem_toFinset.1 hp) γ (o4_q_Y H b ord (p, γ))).symm
  rw [← hpart] at hmaj
  have hLHS : hcOcc H b T z * inflObs H b T z i ^ 2 =
      (Real.sqrt (hcOcc H b T z) * |inflObs H b T z i|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpz.le, sq_abs]
  rw [hLHS]
  refine pow_le_pow_left₀ (by positivity) (hmaj.trans ?_) 2
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold o4_q_A
  have : (0 : ℝ) ≤ if j = 0 ∧ z = i then Real.sqrt Λ0 * e4 ^ 2 else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  linarith

/-- **Step 2** (one dyadic scale): `Σ_{z∈D} A_j(z)² ≤ C₂ 2^j N_{2^j}(M_{2^j})^{1+1/b}
e^{-(c 2^j min(t,1) + c t)}` with `c = κ/4`. -/
theorem o4_q_scale_bound (Hinj : O4InjStmt) (hd1 : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (T : Finset V)
    (i : V) (D : Finset V) {a c₁ Cm t bb Λ0 c₀ e4 κ : ℝ} (j : ℕ) (hbb : 1 < bb)
    (hP0 : 0 < 2 * bb / (bb - 1)) (hPa : 2 * bb / (bb - 1) ≤ a) (hc₁ : 0 ≤ c₁) (ht : 0 ≤ t)
    (hCm : 0 ≤ Cm) (hΛ0 : 0 ≤ Λ0)
    (he4sq : e4 ^ 2 = Real.exp (-(t / 2))) (he44 : e4 ^ 4 = Real.exp (-t)) (hκ0 : 0 < κ)
    (hκh : κ ≤ 1 / 2) (hκκ₁ : κ ≤ (1 - 1 / bb) * (2 * bb / (bb - 1) / (2 * a)) * c₁)
    (hc1 : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∀ L : ℕ, ∑ f : Fin L → Fin d,
      ((d : ℝ)⁻¹) ^ L * SCAng.maxW (opW H b ord p.1 p.2) (List.ofFn f) ^ a ≤ Cm)
    (hc2 : ∀ p ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset, ∀ S : Finset (List (Fin d)),
      SCAng.PrefixFree S → ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
        SCAng.pathW (opW H b ord p.1 p.2) σ ^ a *
        Real.exp (c₁ * t * (opDPar D ord p.1 p.2 σ : ℝ)) ≤ Cm) :
    ∑ z ∈ D, o4_q_A d H b ord T i D c₀ e4 (Real.sqrt Λ0 * e4 ^ 2) j z ^ 2 ≤
      (2 * c₀ ^ 2 * (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) + 2 * Λ0) * 2 ^ j *
        Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
        Real.exp (-(κ / 4 * 2 ^ j * min t 1 + κ / 4 * t)) := by
  have hb0 : 0 < bb := by linarith
  have hEc0 : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm) := by positivity
  have hKLcard : ((SCGen.kids (T.erase i) (ord T i)).toFinset.card : ℝ) ≤ d + 1 := by
    have := (List.toFinset_card_le (SCGen.kids (T.erase i) (ord T i))).trans
      (show (SCGen.kids (T.erase i) (ord T i)).length ≤ d + 1 by
        rw [SCGen.length_kids]; exact o4_q_ord_len hord hdeg T i)
    exact_mod_cast this
  have hm : ∀ z ∈ D, ∑ ω ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ o4_q_WL d (T.card + 1),
      o4_q_wt ord D i j z ω ≤ Mk H d D i (2 ^ j) z :=
    fun z hz => o4_q_mass Hinj hd1 hord T i D hz j (T.card + 1)
  have hE := o4_q_Ebound (H := H) hd1 (b := b) (ord := ord) T i D j (T.card + 1) hP0 hPa
    (mul_nonneg hc₁ ht) (fun p hp => hc1 p hp _) hc2
  have hk0 : (0 : ℝ) < 2 ^ j := by positivity
  have hexp0 : 0 < Real.exp (-(2 * bb / (bb - 1) / (2 * a)) * (c₁ * t) *
      max ((2 : ℝ) ^ j - 2) 0) := Real.exp_pos _
  have hE' : ∑ z ∈ D, ∑ ω ∈ (SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ o4_q_WL d (T.card + 1),
      o4_q_wt ord D i j z ω * o4_q_Y H b ord ω ^ (2 * bb / (bb - 1)) ≤
      ((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm) * 2 ^ j *
        Real.exp (-(2 * bb / (bb - 1) / (2 * a)) * (c₁ * t) * max ((2 : ℝ) ^ j - 2) 0) := by
    refine hE.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKLcard hk0.le) (by positivity)) ?_)
    ring
  have hH := o4_q_holder_scale ((SCGen.kids (T.erase i) (ord T i)).toFinset ×ˢ
      o4_q_WL d (T.card + 1)) D (fun z ω => o4_q_wt ord D i j z ω) (o4_q_Y H b ord)
    (fun z => Mk H d D i (2 ^ j) z) hbb (fun z ω => o4_q_wt_nonneg _ _ _ _ _ _)
    (fun ω => o4_q_Y_nonneg _ _ _ _) hm hE'
  have hNk : (∑ z ∈ D, Mk H d D i (2 ^ j) z ^ (1 + bb)) ^ (1 / bb) =
      ((2 : ℝ) ^ j) ^ (1 / bb) * Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) := by
    rw [o4_q_Nk_pow D hb0, ← Real.mul_rpow hk0.le (by positivity)]
    congr 1
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [abs_of_nonneg (o4_q_Mk_nonneg H d D i _ z)]
  have hEpow : (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm) * 2 ^ j *
      Real.exp (-(2 * bb / (bb - 1) / (2 * a)) * (c₁ * t) * max ((2 : ℝ) ^ j - 2) 0)) ^
        (1 - 1 / bb) = (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) *
          ((2 : ℝ) ^ j) ^ (1 - 1 / bb) * Real.exp (-((1 - 1 / bb) *
            (2 * bb / (bb - 1) / (2 * a)) * c₁ * t * max ((2 : ℝ) ^ j - 2) 0)) := by
    rw [Real.mul_rpow (by positivity) hexp0.le, Real.mul_rpow hEc0 hk0.le, ← Real.exp_mul]
    congr 2; ring
  have hkk : ((2 : ℝ) ^ j) ^ (1 / bb) * ((2 : ℝ) ^ j) ^ (1 - 1 / bb) = 2 ^ j := by
    rw [← Real.rpow_add hk0]; norm_num
  have hO2 : ∑ z ∈ D, o4_q_O d H b ord T i D j z ^ 2 ≤
      (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) * 2 ^ j *
        Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
        Real.exp (-((1 - 1 / bb) * (2 * bb / (bb - 1) / (2 * a)) * c₁ * t *
          max ((2 : ℝ) ^ j - 2) 0)) := by
    have h := hH
    rw [hNk, hEpow] at h
    refine le_of_le_of_eq h ?_
    linear_combination ((((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) *
      Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
      Real.exp (-((1 - 1 / bb) * (2 * bb / (bb - 1) / (2 * a)) * c₁ * t *
        max ((2 : ℝ) ^ j - 2) 0))) * hkk
  have hδ : ∑ z ∈ D, (if j = 0 ∧ z = i then Real.sqrt Λ0 * e4 ^ 2 else 0) ^ 2 =
      if j = 0 ∧ i ∈ D then Λ0 * e4 ^ 4 else 0 := by
    by_cases hj : j = 0
    · simp only [hj, true_and]
      have : ∀ z, (if z = i then Real.sqrt Λ0 * e4 ^ 2 else 0) ^ 2 =
          if z = i then Λ0 * e4 ^ 4 else 0 := fun z => by
        split_ifs
        · rw [mul_pow, Real.sq_sqrt hΛ0]; ring
        · ring
      simp_rw [this]
      rw [sum_ite_eq']
    · simp [hj]
  have hNk0 : 0 ≤ Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) :=
    Real.rpow_nonneg (by unfold Nk; positivity) _
  have hX := o4_q_exp_cmp (k := (2 : ℝ) ^ j) ht (one_le_pow₀ (by norm_num)) hκ0.le hκh hκκ₁
  have hX0 : 0 ≤ Real.exp (-(κ / 4 * 2 ^ j * min t 1 + κ / 4 * t)) := (Real.exp_pos _).le
  have hT1 : 2 * (c₀ * e4) ^ 2 * ∑ z ∈ D, o4_q_O d H b ord T i D j z ^ 2 ≤
      2 * c₀ ^ 2 * (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) * 2 ^ j *
        Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
        Real.exp (-(κ / 4 * 2 ^ j * min t 1 + κ / 4 * t)) := by
    calc 2 * (c₀ * e4) ^ 2 * ∑ z ∈ D, o4_q_O d H b ord T i D j z ^ 2
        ≤ 2 * (c₀ * e4) ^ 2 * ((((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) * 2 ^ j *
            Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
            Real.exp (-((1 - 1 / bb) * (2 * bb / (bb - 1) / (2 * a)) * c₁ * t *
              max ((2 : ℝ) ^ j - 2) 0))) := mul_le_mul_of_nonneg_left hO2 (by positivity)
      _ = 2 * c₀ ^ 2 * (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / bb) * 2 ^ j *
            Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
            Real.exp (-(t / 2) - (1 - 1 / bb) * (2 * bb / (bb - 1) / (2 * a)) * c₁ * t *
              max ((2 : ℝ) ^ j - 2) 0) := by
          rw [mul_pow, he4sq, show -(t / 2) - (1 - 1 / bb) * (2 * bb / (bb - 1) / (2 * a)) * c₁ *
            t * max ((2 : ℝ) ^ j - 2) 0 = -(t / 2) + -((1 - 1 / bb) * (2 * bb / (bb - 1) /
            (2 * a)) * c₁ * t * max ((2 : ℝ) ^ j - 2) 0) by ring, Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  have hT2 : 2 * (if j = 0 ∧ i ∈ D then Λ0 * e4 ^ 4 else 0) ≤
      2 * Λ0 * 2 ^ j * Nk D bb (2 ^ j) (Mk H d D i (2 ^ j)) ^ (1 + 1 / bb) *
        Real.exp (-(κ / 4 * 2 ^ j * min t 1 + κ / 4 * t)) := by
    split_ifs with hj
    · obtain ⟨rfl, hiD⟩ := hj
      have hN1 : 1 ≤ Nk D bb (2 ^ 0) (Mk H d D i (2 ^ 0)) ^ (1 + 1 / bb) := by
        rw [o4_q_Nk_pow D hb0]
        refine Real.one_le_rpow ?_ (by positivity)
        simp only [pow_zero, Nat.cast_one, inv_one, one_mul]
        have h1 : (1 : ℝ) ≤ |Mk H d D i 1 i| ^ (1 + bb) := by
          rw [abs_of_nonneg (o4_q_Mk_nonneg H d D i 1 i)]
          exact Real.one_le_rpow (o4_q_Mk_self H d hiD) (by linarith)
        exact h1.trans (single_le_sum (f := fun z => |Mk H d D i 1 z| ^ (1 + bb))
          (fun z _ => by positivity) hiD)
      have hXt : Real.exp (-t) ≤ Real.exp (-(κ / 4 * 2 ^ 0 * min t 1 + κ / 4 * t)) := by
        apply Real.exp_le_exp.2
        have : min t 1 ≤ t := min_le_left _ _
        have : κ / 4 * min t 1 ≤ κ / 4 * t := mul_le_mul_of_nonneg_left this (by positivity)
        simp only [pow_zero, mul_one]
        nlinarith
      rw [he44, pow_zero, mul_one]
      calc 2 * (Λ0 * Real.exp (-t))
          ≤ 2 * Λ0 * 1 * Real.exp (-(κ / 4 * 2 ^ 0 * min t 1 + κ / 4 * t)) := by
            have := mul_le_mul_of_nonneg_left hXt hΛ0; linarith
        _ ≤ 2 * Λ0 * Nk D bb (2 ^ 0) (Mk H d D i (2 ^ 0)) ^ (1 + 1 / bb) *
              Real.exp (-(κ / 4 * 2 ^ 0 * min t 1 + κ / 4 * t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by positivity))
              (Real.exp_pos _).le
    · rw [mul_zero]; positivity
  calc ∑ z ∈ D, o4_q_A d H b ord T i D c₀ e4 (Real.sqrt Λ0 * e4 ^ 2) j z ^ 2
      ≤ ∑ z ∈ D, (2 * (c₀ * e4) ^ 2 * o4_q_O d H b ord T i D j z ^ 2 +
          2 * (if j = 0 ∧ z = i then Real.sqrt Λ0 * e4 ^ 2 else 0) ^ 2) := by
        refine sum_le_sum fun z _ => ?_
        unfold o4_q_A
        nlinarith [sq_nonneg (c₀ * e4 * o4_q_O d H b ord T i D j z -
          (if j = 0 ∧ z = i then Real.sqrt Λ0 * e4 ^ 2 else 0))]
    _ = 2 * (c₀ * e4) ^ 2 * ∑ z ∈ D, o4_q_O d H b ord T i D j z ^ 2 +
          2 * (if j = 0 ∧ i ∈ D then Λ0 * e4 ^ 4 else 0) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hδ]
    _ ≤ _ := by
        refine (add_le_add hT1 hT2).trans (le_of_eq ?_)
        ring

open Classical in
/-- **O4-Q** (observations.md §2: "To prove the last bound, the conditional covariance divided by
`√p_z(t,h)` has a positive majorant `C Σ_{γ:i→z} d^{-|γ|}W_γ` on positive lengths. For paths
stopped on the `j`-th visit to `D`, the sum with `W_γ^{p_*}` is at most `Ce^{-cj min(t,1)-ct}` …
On scale `k`, by Cauchy–Schwarz and then Hölder, the squared norm of the endpoint vector of these
positive majorants is at most … `C k N_k(M_k)^{1+1/b} e^{-ck min(t,1)-ct}` … The diagonal
contribution is at most `Ce^{-t}`, covered by scale one at `i∈D`. Take `q_i` to be the square of
the sum of the square roots of the right sides"). Frozen statement `SCObsSubNodes.lean:102`
(`O4QStmt`, `SCObsDefsPlan.lean:348`); may assume `o4_pin`, `o4_slots`, `o4_core`, `o4_inj`. -/
theorem o4_q (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt) (H_o4_core : O4CoreStmt)
    (H_o4_inj : O4InjStmt) : O4QStmt := by
  intro d hd C₀
  obtain ⟨h₀, a, c₁, Cm, hh₀, ha, hc₁, hCm, hcore⟩ := H_o4_core hd C₀
  refine ⟨h₀, max 3 (a / (a - 2)), hh₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro b hb
  have hd1 : 1 ≤ d := by omega
  have hb3 : 3 < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hba : a / (a - 2) < b := lt_of_le_of_lt (le_max_right _ _) hb
  have ha2 : 0 < a - 2 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hP0 : 0 < 2 * b / (b - 1) := by positivity
  have hPa : 2 * b / (b - 1) ≤ a := by
    rw [div_lt_iff₀ ha2] at hba
    rw [div_le_iff₀ hb1]; nlinarith
  have hlamc : 0 ≤ lamc d := by
    unfold lamc
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    exact div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hΛ0nn : 0 ≤ lamc d * Real.exp (h₀ * max C₀ 0) := mul_nonneg hlamc (Real.exp_pos _).le
  have hbinv : 0 < 1 - 1 / b := by rw [sub_pos, div_lt_one hb0]; linarith
  have hκ₁pos : 0 < (1 - 1 / b) * (2 * b / (b - 1) / (2 * a)) * c₁ := by positivity
  have hκpos : 0 < min (1 / 2) ((1 - 1 / b) * (2 * b / (b - 1) / (2 * a)) * c₁) :=
    lt_min (by norm_num) hκ₁pos
  refine ⟨min (1 / 2) ((1 - 1 / b) * (2 * b / (b - 1) / (2 * a)) * c₁) / 4,
    2 * ((d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt (lamc d * Real.exp (h₀ * max C₀ 0)) *
      (1 + lamc d * Real.exp (h₀ * max C₀ 0)) ^ (d + 2))) ^ 2 *
      (((d : ℝ) + 1) * ((d : ℝ)⁻¹ * Cm)) ^ (1 - 1 / b) +
      2 * (lamc d * Real.exp (h₀ * max C₀ 0)), by positivity, by positivity, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hGw T t h ht hbox i
  have hord : SCGen.IsSlotOrder H (fun T v => ((T.erase v).filter (H.Adj v)).toList) :=
    SCGen.isSlotOrder_canon
  have hβ0 : ∀ v, 0 ≤ actObs lam D t h v := fun v => mul_nonneg (hlam v).1 (Real.exp_pos _).le
  have hwC : ∀ v, w v ≤ max C₀ 0 := by
    intro v
    have h2 : greenFn H d v v * w v ≤ ∑ y, greenFn H d v y * w y :=
      single_le_sum (f := fun y => greenFn H d v y * w y)
        (fun y _ => mul_nonneg (greenFn_nonneg H d v y) (hw y)) (mem_univ v)
    have h4 : w v ≤ greenFn H d v v * w v :=
      le_mul_of_one_le_left (hw v) (one_le_greenFn_self H d v)
    exact (h4.trans (h2.trans (hGw v))).trans (le_max_left _ _)
  have hhv : ∀ v, h v ≤ h₀ * max C₀ 0 := fun v =>
    (le_abs_self _).trans ((hbox v).trans (mul_le_mul_of_nonneg_left (hwC v) hh₀.le))
  have hβΛ : ∀ v, actObs lam D t h v ≤ lamc d * Real.exp (h₀ * max C₀ 0) := by
    intro v
    unfold actObs
    refine mul_le_mul (hlam v).2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hlamc
    have := hhv v
    split_ifs <;> linarith
  have he40 : 0 ≤ Real.exp (-t / 4) := (Real.exp_pos _).le
  have he4sq : Real.exp (-t / 4) ^ 2 = Real.exp (-(t / 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he44 : Real.exp (-t / 4) ^ 4 = Real.exp (-t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hβz : ∀ z ∈ D, actObs lam D t h z ≤
      lamc d * Real.exp (h₀ * max C₀ 0) * Real.exp (-t / 4) ^ 4 := by
    intro z hz
    unfold actObs
    rw [if_pos hz, he44, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (hlam z).2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hlamc
    have := hhv z; linarith
  have hc₀0 : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt ((d : ℝ) *
      Real.sqrt (lamc d * Real.exp (h₀ * max C₀ 0)) *
      (1 + lamc d * Real.exp (h₀ * max C₀ 0)) ^ (d + 2)) := by positivity
  calc ∑ z ∈ D, hcOcc H (actObs lam D t h) T z * inflObs H (actObs lam D t h) T z i ^ 2
      ≤ ∑ z ∈ D, (∑ j ∈ range (Fintype.card V + 1), o4_q_A d H (actObs lam D t h)
          (fun T v => ((T.erase v).filter (H.Adj v)).toList) T i D
          ((d : ℝ) * Real.sqrt ((d : ℝ) * Real.sqrt (lamc d * Real.exp (h₀ * max C₀ 0)) *
            (1 + lamc d * Real.exp (h₀ * max C₀ 0)) ^ (d + 2))) (Real.exp (-t / 4))
          (Real.sqrt (lamc d * Real.exp (h₀ * max C₀ 0)) * Real.exp (-t / 4) ^ 2) j z) ^ 2 :=
        sum_le_sum fun z hz => o4_q_pointwise H_o4_pin H_o4_slots hd hdeg hβ0 hβΛ hord T i D
          he40 hβz hz
    _ ≤ _ := o4_q_minkowski D (range (Fintype.card V + 1)) _
    _ ≤ _ := by
        refine pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_) 2
        refine o4_q_scale_bound H_o4_inj hd1 hdeg hord T i D j (by linarith) hP0 hPa hc₁.le ht hCm
          hΛ0nn he4sq he44 hκpos (min_le_left _ _) (min_le_right _ _) ?_ ?_
        · intro p hp L
          have hp' := List.mem_toFinset.1 hp
          exact (hcore H hdeg lam hlam D w hw hGw _ hord p.1 t h ht hbox p.2
            (o4_q_kid hord hp').2.1 (o4_q_kid_len hord hdeg hp')).1 L
        · intro p hp
          have hp' := List.mem_toFinset.1 hp
          exact (hcore H hdeg lam hlam D w hw hGw _ hord p.1 t h ht hbox p.2
            (o4_q_kid hord hp').2.1 (o4_q_kid_len hord hdeg hp')).2
    _ = _ := rfl

/-- `o4_q` under the name requested by the prover task (same type: the frozen `O4QStmt` from the
four `may_assume` statements). -/
theorem o4_q_proof (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt) (H_o4_core : O4CoreStmt)
    (H_o4_inj : O4InjStmt) : O4QStmt :=
  o4_q H_o4_pin H_o4_slots H_o4_core H_o4_inj

end o4qmain

end CritFPTAS.SCObs.N
