import CriticalCounting.Walks.Prop31.Wire9.CalProbe1

/-!
# Walks Prop 3.1, lane L17 (Wire9): the outer prefix in the probe classification (B4.3.2)

Paper (§9.3): "On either recursion the remaining first failures have mass at most a constant
times (eq:markers)." Blueprint B4.3.2 class (7): `w ∈ E_p`, a strict-prefix pivot of `p` or an
earlier slot neighbour of one (`q_p`).

## Main statements
* `pSet_eq`: the alive set of a live outer prefix is `S_st ∖ wErase`.
* `outer_cover`: a vertex of `S_*` dead after the outer prefix is the initial predecessor or a
  pivot of `p` or a neighbour of one.
* `pPiv_sub`, `pPiv_dead`, `pEnd_not_pPiv`: the pivots of `p` are in `S_*`, are erased, and the end
  vertex `v_p` is not one of them.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

lemma runF_st_eta (p : Pref d) :
    P.runF c0.st p.1 p.2 = P.runF ⟨c0.st.S, c0.st.x, c0.st.inc⟩ p.1 p.2 := rfl

lemma live_of_mem_prefTree {p : Pref d} (hp : p ∈ prefTree P c0.st) :
    Live P c0.st.S (some (c0.st.x, c0.st.inc)) p.2 := by
  have hlive : (P.runF c0.st p.1 p.2).isSome := by
    simp only [prefTree, mem_sigma, mem_filter] at hp; exact hp.2.2
  rw [runF_st_eta] at hlive
  exact (runF_isSome_iff P _ _ _ _).1 hlive

lemma pSet_eq {p : Pref d} (hp : p ∈ prefTree P c0.st) :
    pSet P c0.st p = c0.st.S \ wErase P (some (c0.st.x, c0.st.inc)) p.2 := by
  have hL := live_of_mem_prefTree P ρ c0 hp
  unfold pSet
  rw [runF_st_eta, runF_of_live P hL]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL p.1)
  rw [hb]; rfl

/-- The departing vertices of `p` are its pivots. -/
lemma mem_pPiv {p : Pref d} {i : ℕ} (hi : i < p.1) {b : Dart V d}
    (hb : drt P (some (c0.st.x, c0.st.inc)) p.2 i = some b) : b.1 ∈ pPiv P ρ c0 p := by
  simp only [pPiv, mem_biUnion, mem_range]
  exact ⟨i, hi, by simp [hb]⟩

lemma pPiv_cases {p : Pref d} {z : V} (hz : z ∈ pPiv P ρ c0 p) :
    ∃ i < p.1, ∃ b : Dart V d, drt P (some (c0.st.x, c0.st.inc)) p.2 i = some b ∧ b.1 = z := by
  simp only [pPiv, mem_biUnion, mem_range] at hz
  obtain ⟨i, hi, hz⟩ := hz
  rcases hb : drt P (some (c0.st.x, c0.st.inc)) p.2 i with _ | b
  · simp [hb] at hz
  · simp [hb] at hz; exact ⟨i, hi, b, hb, hz.symm⟩

/-- Pivots are erased by the prefix. -/
lemma pPiv_erased {p : Pref d} {z : V} (hz : z ∈ pPiv P ρ c0 p) :
    z ∈ wErase P (some (c0.st.x, c0.st.inc)) p.2 := by
  obtain ⟨i, hi, b, hb, rfl⟩ := pPiv_cases P ρ c0 hz
  rw [wErase, mem_erUp]
  refine ⟨i, hi, ?_⟩
  rw [stepEr_of_lt P _ p.2 hi, hb]
  exact mem_er_self P b _

lemma pPiv_dead {p : Pref d} (hp : p ∈ prefTree P c0.st) {z : V} (hz : z ∈ pPiv P ρ c0 p) :
    z ∉ pSet P c0.st p := by
  rw [pSet_eq P ρ c0 hp]
  exact fun h => (mem_sdiff.1 h).2 (pPiv_erased P ρ c0 hz)

lemma pPiv_sub (hst : P.Good c0.st) {p : Pref d} (hp : p ∈ prefTree P c0.st) {Sst : Finset V}
    (hS : c0.st.S ⊆ Sst) : pPiv P ρ c0 p ⊆ Sst := by
  intro z hz
  obtain ⟨i, hi, b, hb, rfl⟩ := pPiv_cases P ρ c0 hz
  have hL := live_of_mem_prefTree P ρ c0 hp
  rcases i with _ | i
  · simp only [drt_zero, Option.some.injEq] at hb; subst hb; exact hS hst.1
  · obtain ⟨y, hy, hyS, -⟩ := hL i (by omega)
    rw [hb] at hy; cases hy; exact hS hyS

lemma pEnd_not_pPiv (hst : P.Good c0.st) {p : Pref d} (hp : p ∈ prefTree P c0.st) :
    pEnd P c0.st p ∉ pPiv P ρ c0 p := by
  have hlive : (P.runF c0.st p.1 p.2).isSome := by
    simp only [prefTree, mem_sigma, mem_filter] at hp; exact hp.2.2
  exact fun h => pPiv_dead P ρ c0 hp h (pEnd_mem_pSet P c0.st hst hlive)

/-- **Dead vertices after the outer prefix** (`S_* ∖ S_p ⊆ {u₀} ∪ E_p`). -/
lemma outer_cover {Sst : Finset V} {u₀ : V} (hS : c0.st.S = Sst.erase u₀) {p : Pref d}
    (hp : p ∈ prefTree P c0.st) {z : V} (hzS : z ∈ Sst) (hz : z ∉ pSet P c0.st p) :
    z = u₀ ∨ z ∈ pPiv P ρ c0 p ∨ ∃ c ∈ pPiv P ρ c0 p, G.Adj z c := by
  rw [pSet_eq P ρ c0 hp, hS] at hz
  by_cases hzu : z = u₀
  · exact Or.inl hzu
  have hE : z ∈ wErase P (some (c0.st.x, c0.st.inc)) p.2 := by
    by_contra hE
    exact hz (mem_sdiff.2 ⟨mem_erase.2 ⟨hzu, hzS⟩, hE⟩)
  obtain ⟨i, hi, b, hb, hzb⟩ := erUp_cover P hE
  have hbP := mem_pPiv P ρ c0 hi hb
  rcases hzb with rfl | hadj
  · exact Or.inr (Or.inl hbP)
  · exact Or.inr (Or.inr ⟨b.1, hbP, hadj.symm⟩)

end CriticalCounting.Walks.Prop31.Wire9
