import CriticalCounting.Walks.Prop31.Final.JWCore
import CriticalCounting.Walks.Prop31.Final.JCont

/-!
# Walks Prop 3.1, lane L18-J: facts for the return integrand (I7(b), B4.3.5–B4.3.6)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.3 "The two return terms"):

> Both bounds in (eq:twohazards) are independent of the split at `v`. They can thus multiply the
> entire sum in (eq:sharing).

## Contents
* `pivs`, **`pivs_eq`**: the strict pivots of a live outer prefix (L17's `pPiv`) are the tail of
  its vertex list (L9's `vlist`).
* `gtail_sites`: the entries of the continuation state `g_γ` other than its head are the sites
  `y_i`, `i < s`; `vtx_mem_erUp`: these are erased by the continuation before `s`.
* `site_mem_pSet`, `cutOK_of_goodP`: consequences of L17's `goodP` (no stop up to `s`).
* `qp_le`, `retM_nonneg`, `retM_le`, `phiR` (the weight `[ω ∈ SP] max(Fret(g, ω), 0)`), `phiR_le`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk
  CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Pivots of the outer prefix -/

/-- The pivots of the first `t` departures of a word from `st` (L17's `pPiv`). -/
def pivs (st : HState V d) (t : ℕ) (w : Word d t) : Finset V :=
  (range t).biUnion fun i => ((drt P (some (st.x, st.inc)) w i).map Prod.fst).toFinset

lemma drt_x_of_live {st : HState V d} {t : ℕ} {w : Word d t} (h : Join.Live P st t w) :
    (drt P (some (st.x, st.inc)) w t).map Prod.fst = some (Join.stOf P st t w).x := by
  obtain ⟨S, x, ι⟩ := st
  have hL := (runF_isSome_iff P S x ι w).1 h
  have hrun := runF_of_live P hL
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL t)
  unfold Join.stOf
  rw [hrun, hb]
  rfl

lemma pivs_succ (st : HState V d) (t : ℕ) (w : Word d (t + 1)) :
    pivs P st (t + 1) w = pivs P st t (Fin.init w) ∪
      ((drt P (some (st.x, st.inc)) (Fin.init w) t).map Prod.fst).toFinset := by
  unfold pivs
  rw [range_add_one, biUnion_insert, union_comm]
  congr 1
  · refine biUnion_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [drt_congr P _ (v := w) (v' := Fin.init w) i (by omega) (by omega)
      (fun k h h' _ => rfl)]
  · rw [drt_congr P _ (v := w) (v' := Fin.init w) t (by omega) le_rfl (fun k h h' _ => rfl)]

/-- **The strict pivots of a live prefix are the tail of its vertex list.** -/
theorem pivs_eq (st : HState V d) : ∀ (t : ℕ) (w : Word d t), Join.Live P st t w →
    pivs P st t w = ((Join.vlist P st t w).tail).toFinset
  | 0, w, _ => by simp [pivs, Join.vlist]
  | t + 1, w, h => by
    have hli := Join.live_init h
    rw [pivs_succ, pivs_eq st t (Fin.init w) hli, drt_x_of_live P hli, Join.vlist_succ,
      List.tail_cons]
    conv_rhs => rw [Join.vlist_tail t (Fin.init w)]
    rw [List.toFinset_cons, Option.toFinset_some, union_comm, ← insert_eq]

lemma pPiv_eq {m : ℕ} {ℓ : Fin m → ℕ} (ρ : Anova.PW (fun j => Word d (ℓ j)))
    (c0 : Ctx V d (Supp ρ)) {p : Pref d} (h : Join.Live P c0.st p.1 p.2) :
    pPiv P ρ c0 p = ((Join.vlist P c0.st p.1 p.2).tail).toFinset :=
  pivs_eq P c0.st p.1 p.2 h

/-! ### The continuation state -/

/-- The entries of `g_γ` other than its head are the sites `y_i`, `i < s`. -/
theorem gtail_sites {Rc : Finset V} {a qf : V} {ι : Fin (d + 1)} (ha : a ∈ Rc)
    (hq : P.nbr a ι = some qf) (hqR : qf ∉ Rc) {s : ℕ} {γ : Word d s} {s₁ : HState V d}
    (h₁ : P.runF ⟨Rc, a, ι⟩ s γ = some s₁) :
    ∀ v ∈ (eOf P a qf ι s γ ++ [a]).tail, ∃ i < s,
      (drt P (some (a, ι)) γ i).map Prod.fst = some v := by
  obtain ⟨e, hn, hl, hnd, -, -, hhead, -⟩ := live_data P ha hq hqR h₁
  rw [eOf_eq P hn hl]
  have hL := (runF_isSome_iff P Rc a ι γ).1 (by rw [h₁]; rfl)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL s)
  obtain ⟨l, hl', -, -, htake, -⟩ := nomW_drt P a ι qf hq s γ b hb
  rw [hn] at hl'
  obtain ⟨hb1, hl2⟩ := Prod.mk.inj (Option.some.inj hl')
  have htk : l.take s = e := by
    rw [← hl2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  intro v hv
  rcases e with _ | ⟨e0, e'⟩
  · simp at hv
  · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hv
    have hs1 : 1 ≤ s := by simp at hl; omega
    rcases hv with hv | rfl
    · obtain ⟨i, -, his, hvi⟩ := htake v (by rw [htk]; exact List.mem_cons_of_mem _ hv)
      refine ⟨i, lt_of_le_of_ne his ?_, hvi⟩
      rintro rfl
      have h1 : vtx P (some (a, ι)) γ i = some s₁.x := by
        simp only [vtx, hb, ← hb1, Option.map_some]
      rw [h1] at hvi
      have hv' : v = s₁.x := (Option.some.inj hvi).symm
      have he0 : e0 = s₁.x := by simpa using hhead
      simp only [List.cons_append, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_append_left _ (he0 ▸ hv' ▸ hv))
    · exact ⟨0, by omega, rfl⟩

/-- Sites before `s` are erased by the continuation before `s`. -/
lemma vtx_mem_erUp {β : Option (Dart V d)} {s : ℕ} {γ : Word d s} {i : ℕ} (hi : i < s) {z : V}
    (hz : (drt P β γ i).map Prod.fst = some z) : z ∈ erUp P β γ s := by
  rw [mem_erUp]
  refine ⟨i, hi, ?_⟩
  rw [stepEr_of_lt P β γ hi]
  rcases hd : drt P β γ i with _ | b
  · rw [hd] at hz; cases hz
  · rw [hd] at hz
    simp only [Option.map_some, Option.some.injEq] at hz
    subst hz
    exact mem_er_self P b _

/-! ### Consequences of `goodP` -/

variable {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ} {σ : Fin m → Dart V d}
  {ρ : Anova.PW (fun j => Word d (ℓ j))} {c0 : Ctx V d (Supp ρ)}

/-- No stop up to `s`: every site up to `s` is alive for the outer prefix. -/
lemma site_mem_pSet {p : Pref d} {j : Fin m} {χ : Word d (ℓ j)} {t s : ℕ} {γ : Word d s}
    (hg : goodP P σ ρ c0 p j χ t s γ) {i : ℕ} (hi : i ≤ s) {z : V}
    (hz : (drt P (wDart P (σ j) χ t) γ i).map Prod.fst = some z) : z ∈ pSet P c0.st p := by
  have h := hg i hi
  simp only [Ctx.cStop, Exc, not_or] at h
  obtain ⟨z', hz', hzR⟩ := site_of_not_stopA h.1.1
  have hzz : z' = z := by
    have : (ctxOf σ ρ c0 p j).cSite P χ t γ i = some z := hz
    rw [this] at hz'; exact (Option.some.inj hz').symm
  subst hzz
  have h1 := cR_subset P (ctxOf σ ρ c0 p j) χ t γ i hzR
  exact (mem_sdiff.1 (Rt_subset P (ctxOf σ ρ c0 p j) χ t h1)).1

/-- No stop up to `s` passes the cutoff. -/
lemma cutOK_of_goodP {p : Pref d} {j : Fin m} {χ : Word d (ℓ j)} {t s : ℕ} {γ : Word d s}
    (hg : goodP P σ ρ c0 p j χ t s γ) : cutOK P σ ρ c0 j χ t s γ := by
  intro s' hs'
  have h := hg s' hs'.le
  simp only [Ctx.cStop, not_or, not_not] at h
  exact h.2

/-! ### Bounds of the weights -/

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- `q_p(y) ≤ 2(W+1)`. -/
lemma qp_le (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (Pp : Finset V) (v : V) (W : ℕ)
    (y : V) : qp H d Pp v W y ≤ 2 * ((W : ℝ) + 1) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj : ∀ j, qpJ H d Pp v j y ≤ 2 := by
    intro j
    calc qpJ H d Pp v j y ≤ ∑ l ∈ spaths H j y, ((d : ℝ) ^ j)⁻¹ :=
          sum_le_sum fun l _ => by split_ifs <;> [exact le_rfl; positivity]
      _ = ∑ z, greenJ H d j y z := by rw [HardCore.Walk.sum_greenJ, sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) / d := HardCore.Walk.sum_greenJ_le (G := H) hd1 hdeg j y
      _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  unfold qp
  calc ∑ j ∈ range (W + 1), qpJ H d Pp v j y ≤ ∑ _j ∈ range (W + 1), (2 : ℝ) :=
        sum_le_sum fun j _ => hj j
    _ = 2 * ((W : ℝ) + 1) := by rw [sum_const, card_range]; push_cast; ring

/-- The weight `[ω ∈ SP] max(Fret(g, ω), 0)`. -/
def phiR (W : ℕ) (g : List V) (ω : List V) : ℝ :=
  if ω ∈ SP H then max (Fret H d W g ω) 0 else 0

lemma phiR_nonneg (W : ℕ) (g ω : List V) : 0 ≤ phiR (H := H) (d := d) W g ω := by
  unfold phiR; split_ifs <;> simp

lemma Fret_le_three (hd : 2 ≤ d) (W : ℕ) (g ω : List V) : Fret H d W g ω ≤ 3 := by
  have hd1 : 1 ≤ d := by omega
  unfold Fret
  split_ifs
  · have h1 := Geom.hz_le_one (G := H) hd1 g W
    have h2 : ∑ h ∈ range (ω.length - 1), ((d : ℝ) ^ h)⁻¹ * Geom.hz H d (ω.drop h) W ≤
        ∑ h ∈ range (ω.length - 1), ((d : ℝ) ^ h)⁻¹ :=
      sum_le_sum fun h _ => mul_le_of_le_one_right (by positivity) (Geom.hz_le_one hd1 _ W)
    have h3 := geom_le_two hd (ω.length - 1)
    linarith
  · norm_num

lemma phiR_le (hd : 2 ≤ d) (W : ℕ) (g ω : List V) : phiR (H := H) (d := d) W g ω ≤ 3 := by
  unfold phiR
  split_ifs
  · exact max_le (Fret_le_three hd W g ω) (by norm_num)
  · norm_num

/-- `Fret(g, ω) ≥ 0` for simple `g` and `ω`. -/
lemma Fret_nonneg (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (W : ℕ) {g ω : List V}
    (hg : g ∈ SP H) (hω : ω ∈ SP H) : 0 ≤ Fret H d W g ω := by
  have hd1 : 1 ≤ d := by omega
  unfold Fret
  split_ifs
  · refine add_nonneg (Geom.hz_nonneg hd1 hdeg hg W) (sum_nonneg fun h hh => mul_nonneg
      (by positivity) (Geom.hz_nonneg hd1 hdeg (Away.drop_mem_SP hω (by simp at hh; omega)) W))
  · exact le_rfl

end CriticalCounting.Walks.Prop31.Final
