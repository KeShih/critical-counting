import CriticalCounting.Ising.SpineMicro

/-!
# Exact micro-slot disintegration and support

Projection onto main positions recovers the original law; conditioned on the
main word, the individual micro choices factor. The injection used for this
identity is onto the nonzero support, not onto all strings.

Integration notes (review). Scope (review 2026-12-13). SpineMicroLaw proves exact identities for `Micro.chain T K` with any MarkovForest T and stochastic micro rows K. `pack` is injective, and every string of nonzero law is `pack (mains u) (reads u)` (`unpack`). `law_pack` is law (pack q r) = T.law q · ∏_{(i,j)} K.prob i j (q i) (r(i,j)), a joint factorization; no conditional law is defined. `disintegrate` is the corresponding finite-sum identity for every real test F, with no division or normalisation. `forget` shows that integrands reading main slots only have the same integral as under T. The physical instances use Base = the raw Physical.chain and micro rows `conditional C i j (Emit.readSite … (q i))`, read at the same main station. physical_support also gives the copy property on Aug-support, which is SpineAssemble.recover's `hcopy` up to the definitional identification of Micro.mains/atPos with Bundle.mains/finProdFinEquiv (no bridge lemma is stated). The review of this module was joint with SpineMicroActive.lean; see the open items listed there.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-microlaw-active (sha256 3370356f...; three proof-local letI replaced by let); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Micro

open Proposal PortEvents Retain Station
variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  {n m : ℕ}

abbrev Choices (n m : ℕ) (ι : Type*) := Fin (n+1) × Fin m → Option ι

def mains (m : ℕ) (u : Pos n m → Cell σ ι) (i : Fin (n+1)) : σ :=
  (u (atPos i 0)).1

def reads (u : Pos n m → Cell σ ι) : Choices n m ι :=
  fun p => (u (atPos p.1 p.2.succ)).2

def pack (q : Fin (n+1) → σ) (r : Choices n m ι) (k : Pos n m) : Cell σ ι :=
  (q (pair k).1, Fin.cases (motive := fun _ => Option ι)
    none (fun j => r ((pair k).1, j)) (pair k).2)

theorem pack_fst (q : Fin (n+1) → σ) (r : Choices n m ι)
    (i : Fin (n+1)) (j : Fin (m+1)) :
    (pack q r (atPos i j)).1 = q i := by
  simp only [pack, pair_at]

theorem pack_main (q : Fin (n+1) → σ) (r : Choices n m ι) (i : Fin (n+1)) :
    pack q r (atPos i 0) = (q i, none) := by
  simp only [pack, pair_at, Fin.cases_zero]

theorem pack_extra (q : Fin (n+1) → σ) (r : Choices n m ι)
    (i : Fin (n+1)) (j : Fin m) :
    pack q r (atPos i j.succ) = (q i, r (i,j)) := by
  simp only [pack, pair_at, Fin.cases_succ]

theorem mains_pack (q : Fin (n+1) → σ) (r : Choices n m ι) :
    mains m (pack q r) = q := by
  funext i
  exact pack_fst q r i 0

theorem reads_pack (q : Fin (n+1) → σ) (r : Choices n m ι) :
    reads (pack q r) = r := by
  funext p
  simp only [reads, pack_extra]

theorem pack_injective : Function.Injective
    (fun p : (Fin (n+1) → σ) × Choices n m ι => pack p.1 p.2) := by
  intro a b h
  apply Prod.ext
  · have hh := congrArg (mains m) h
    simpa only [mains_pack] using hh
  · have hh := congrArg reads h
    simpa only [reads_pack] using hh

variable (T : MarkovForest (n+1) σ) (K : Draws n m σ ι)

theorem row_live (u : Pos n m → Cell σ ι) (hu : (chain T K).law u ≠ 0) (k : Pos n m) :
    trans T K k ((par T m k).map u) (u k) ≠ 0 := by
  intro h
  apply hu
  rw [MarkovForest.law]
  exact prod_eq_zero (mem_univ k) h

theorem copy (u : Pos n m → Cell σ ι) (hu : (chain T K).law u ≠ 0)
    (i : Fin (n+1)) (j : Fin (m+1)) :
    (u (atPos i j)).1 = (u (atPos i 0)).1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hh := row_live T K u hu (atPos i j.succ)
    simp only [par_draw, Option.map_some, trans, pair_at, Fin.cases_succ, microRow] at hh
    have hp : (u (atPos i j.succ)).1 = (u (atPos i j.castSucc)).1 := by
      by_contra h
      exact hh (if_neg h)
    exact hp.trans ih

theorem main_none (u : Pos n m → Cell σ ι) (hu : (chain T K).law u ≠ 0)
    (i : Fin (n+1)) : (u (atPos i 0)).2 = none := by
  have hh := row_live T K u hu (atPos i 0)
  simp only [trans, pair_at, Fin.cases_zero, mainRow] at hh
  by_contra h
  exact hh (if_neg h)

theorem unpack (u : Pos n m → Cell σ ι) (hu : (chain T K).law u ≠ 0) :
    pack (mains m u) (reads u) = u := by
  funext k
  obtain ⟨i,j,rfl⟩ := cover k
  apply Prod.ext
  · rw [pack_fst]
    exact (copy T K u hu i j).symm
  · refine Fin.cases ?_ (fun l => ?_) j
    · rw [pack_main]
      exact (main_none T K u hu i).symm
    · rw [pack_extra]
      rfl

def mass (q : Fin (n+1) → σ) (r : Choices n m ι) : ℝ :=
  ∏ p : Fin (n+1) × Fin m, K.prob p.1 p.2 (q p.1) (r p)

theorem mass_sum (q : Fin (n+1) → σ) : ∑ r, mass K q r = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin (n+1) × Fin m => Option ι)
    (fun p x => K.prob p.1 p.2 (q p.1) x)]
  simp only [K.mass, prod_const_one]

theorem main_factor (q : Fin (n+1) → σ) (r : Choices n m ι)
    (i : Fin (n+1)) :
    (chain T K).κ (atPos i 0) ((chain T K).pst (atPos i 0) (pack q r))
      (pack q r (atPos i 0)) = T.κ i (T.pst i q) (q i) := by
  change trans T K (atPos i 0) ((par T m (atPos i 0)).map (pack q r))
    (pack q r (atPos i 0)) = _
  rw [par_main, pack_main]
  cases hp : T.par i <;> simp [trans, pair_at, mainRow, MarkovForest.pst, hp, pack_fst]

theorem draw_factor (q : Fin (n+1) → σ) (r : Choices n m ι)
    (i : Fin (n+1)) (j : Fin m) :
    (chain T K).κ (atPos i j.succ) ((chain T K).pst (atPos i j.succ) (pack q r))
      (pack q r (atPos i j.succ)) = K.prob i j (q i) (r (i,j)) := by
  change trans T K (atPos i j.succ) ((par T m (atPos i j.succ)).map (pack q r))
    (pack q r (atPos i j.succ)) = _
  rw [par_draw, pack_extra]
  simp [trans, pair_at, microRow, pack_fst]

theorem law_pack (q : Fin (n+1) → σ) (r : Choices n m ι) :
    (chain T K).law (pack q r) = T.law q * mass K q r := by
  let f : Pos n m → ℝ := fun k =>
    (chain T K).κ k ((chain T K).pst k (pack q r)) (pack q r k)
  have h : (chain T K).law (pack q r) =
      ∏ i : Fin (n+1), ∏ j : Fin (m+1), f (atPos i j) := by
    change ∏ k, f k = _
    let e := (finProdFinEquiv : Fin (n+1) × Fin (m+1) ≃ Pos n m)
    exact (Equiv.prod_comp e f).symm.trans (Fintype.prod_prod_type (fun p => f (e p)))
  rw [h, MarkovForest.law, mass, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_succ]
  exact congrArg₂ (· * ·) (main_factor T K q r i)
    (prod_congr rfl (fun j _ => draw_factor T K q r i j))

theorem support (u : Pos n m → Cell σ ι) (hu : (chain T K).law u ≠ 0) :
    T.law (mains m u) ≠ 0 ∧
    ∀ i j, K.prob i j (mains m u i) (u (atPos i j.succ)).2 ≠ 0 := by
  have hp := law_pack T K (mains m u) (reads u)
  rw [unpack T K u hu] at hp
  rw [hp] at hu
  refine ⟨left_ne_zero_of_mul hu, fun i j => ?_⟩
  have h := right_ne_zero_of_mul hu
  unfold mass at h
  exact prod_ne_zero_iff.mp h (i,j) (mem_univ _)

/-- No condition on the test F is required, even off support. -/
theorem disintegrate (F : (Pos n m → Cell σ ι) → ℝ) :
    (chain T K).integral F =
      ∑ q, T.law q * ∑ r, mass K q r * F (pack q r) := by
  rw [MarkovForest.integral]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type' (fun q r => T.law q * (mass K q r * F (pack q r)))]
  symm
  refine Fintype.sum_of_injective
    (fun p : (Fin (n+1) → σ) × Choices n m ι => pack p.1 p.2)
    pack_injective _ _ (fun u hu => ?_) (fun p => ?_)
  · have h : (chain T K).law u = 0 := by
      by_contra hne
      exact hu ⟨(mains m u, reads u), unpack T K u hne⟩
    exact mul_eq_zero_of_left h _
  · rw [law_pack, mul_assoc]

theorem forget (F : (Fin (n+1) → σ) → ℝ) :
    (chain T K).integral (fun u => F (mains m u)) = T.integral F := by
  rw [disintegrate, MarkovForest.integral]
  exact sum_congr rfl (fun q _ => by
    simp only [mains_pack, ← sum_mul, mass_sum, one_mul])

section Child

variable {V : Type*} (C : Pool m V ι)

theorem active_live (i : Fin (n+1)) (j : Fin m) (a : Site V)
    (h : active i j a) (hm : ∑ x, C.prob j a.label x = 1)
    (z : Option ι) (hz : conditional C i j a z ≠ 0) :
    ∃ k, z = some k ∧ C.prob j a.label k ≠ 0 := by
  cases z with
  | none => exact (hz (conditional_total C i j a h hm)).elim
  | some k =>
    refine ⟨k, rfl, ?_⟩
    simpa only [conditional, if_pos h] using hz

theorem idle_live (i : Fin (n+1)) (j : Fin m) (a : Site V)
    (h : ¬ active i j a) (z : Option ι) (hz : conditional C i j a z ≠ 0) :
    z = none := by
  rw [conditional_idle C i j a h] at hz
  by_contra hz'
  exact hz (if_neg hz')

end Child

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Proposal.Batch.Valid (table b s v) (S v))
  (owner n : ℕ) (C : Pool (arity s) (V × Fin Δ) ι)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Base" => Physical.chain G pf ps U x hΔ hinj s B b S hv n
local notation "Aug" => physical G pf ps U x hΔ hinj s B b S hv owner n C
local notation "Gate" => Emit.readSite G pf ps x owner (owner+1) s

theorem physical_support (u : Pos n (arity s) → Cell Letter ι) (hu : (Aug).law u ≠ 0) :
    (Base).law (mains (arity s) u) ≠ 0 ∧
    (∀ (i : Fin (n+1)) (j : Fin (arity s+1)), (u (atPos i j)).1 = mains (arity s) u i) ∧
    (∀ (i : Fin (n+1)) (j : Fin (arity s)), conditional C i j (Gate (mains (arity s) u i)) (u (atPos i j.succ)).2 ≠ 0) := by
  let _ : DecidableEq Letter := symbolEq V E Δ (arity s) B
  have hh := support Base (actual G pf ps x s B owner n C) u hu
  exact ⟨hh.1, copy Base (actual G pf ps x s B owner n C) u hu, hh.2⟩

theorem physical_disintegrate (F : (Pos n (arity s) → Cell Letter ι) → ℝ) :
    (Aug).integral F =
    ∑ q, (Base).law q * ∑ r : Choices n (arity s) ι,
      (∏ p : Fin (n+1) × Fin (arity s), conditional C p.1 p.2 (Gate (q p.1)) (r p)) *
        F (pack q r) := by
  let _ : DecidableEq Letter := symbolEq V E Δ (arity s) B
  exact disintegrate Base (actual G pf ps x s B owner n C) F

theorem physical_forget (F : (Fin (n+1) → Letter) → ℝ) :
    (Aug).integral (fun u => F (mains (arity s) u)) = (Base).integral F := by
  let _ : DecidableEq Letter := symbolEq V E Δ (arity s) B
  exact forget Base (actual G pf ps x s B owner n C) F

end Graph
end CriticalCounting.Ising.Spine.Micro
