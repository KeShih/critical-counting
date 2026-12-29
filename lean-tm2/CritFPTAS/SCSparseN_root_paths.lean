import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCForestForeDefs

/-!
# SPARSE-CORE node [RPC] `root_paths` (`proof/sparse.md:84`, `SCSparseDefs.lean:444`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse
namespace RPC

open Finset SimpleGraph SCForest SCForest.N

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
  (par : V → Option V) (T : Finset V) (d : ℕ) (t : ℝ)

/-- Down mode at `x` with predecessor `prev`: the last step was a forest step down (`par x = prev`). -/
def IsDown (prev : Option V) (x : V) : Prop := ∃ p, prev = some p ∧ par x = some p

open Classical in
/-- `0` in down mode, `1` otherwise (exponent of the turn penalty). -/
def indT (prev : Option V) (x : V) : ℕ := if IsDown par prev x then 0 else 1

open Classical in
/-- Weighted step of `H[T]` (`proof/sparse.md:84`): `0` backtrack, `d⁻¹√d` up, `d⁻¹(√d)⁻¹t^{indT}` down, `d⁻¹√d·t` chord. -/
def stepW (prev : Option V) (x y : V) : ℝ :=
  if prev = some y then 0
  else if par x = some y then (d : ℝ)⁻¹ * Real.sqrt d
  else if par y = some x then
    (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x
  else if IsChord H X par s(x, y) then (d : ℝ)⁻¹ * Real.sqrt d * t
  else 0

/-- Weight of a walk in `H[T]` as the product of step weights. -/
def walkW {x z : V} : Option V → (SCClkRows.restr H T).Walk x z → ℝ
  | _, .nil => 1
  | prev, @Walk.cons _ _ _ y _ _ q => stepW H X par d t prev x y * walkW (some x) q

open Classical in
/-- Number of chord steps along a walk in `H[T]`. -/
def cc {x z : V} : (SCClkRows.restr H T).Walk x z → ℕ
  | .nil => 0
  | @Walk.cons _ _ _ y _ _ q => (if IsChord H X par s(x, y) then 1 else 0) + cc q

open Classical in
/-- Position of the first chord step (length if none). -/
def fp {x z : V} : (SCClkRows.restr H T).Walk x z → ℕ
  | .nil => 0
  | @Walk.cons _ _ _ y _ _ q => if IsChord H X par s(x, y) then 0 else fp q + 1

/-- Non-backtracking condition relative to a previous vertex `prev`. -/
def NB {G : SimpleGraph V} : ∀ {x z : V}, Option V → G.Walk x z → Prop
  | _, _, _, .nil => True
  | x, _, prev, @Walk.cons _ _ _ y _ _ q => prev ≠ some y ∧ NB (some x) q

/-- Total weighted sum of `l`-step walks in `H[T]` from `x` with previous vertex `prev`. -/
def totalW [DecidableRel H.Adj] : Option V → V → ℕ → ℝ
  | _, _, 0 => 1
  | prev, x, l + 1 =>
      ∑ y ∈ (SCClkRows.restr H T).neighborFinset x,
        stepW H X par d t prev x y * totalW (some x) y l

end defs

/-! ## Forest facts -/

section forest

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V} {T : Finset V}

lemma par_some (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    H.Adj x y ∧ depth H X y + 1 = depth H X x := by
  have hx : Rooted H X x ∧ x ∉ X := by
    by_contra hc
    have h' : x ∈ X ∨ ¬ Rooted H X x := by tauto
    rw [(hpar x).2 h'] at h
    simp at h
  obtain ⟨y', hy', hadj, hdep⟩ := (hpar x).1 hx
  obtain rfl := Option.some.inj (h.symm.trans hy')
  exact ⟨hadj, hdep⟩

lemma par_not_swap (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    par y ≠ some x := by
  intro h'
  have := (par_some hpar h).2
  have := (par_some hpar h').2
  omega

lemma not_isChord_of_par {x y : V} (h : par x = some y) : ¬ IsChord H X par s(x, y) :=
  fun hc => hc.2.2 ⟨x, y, rfl, h⟩

lemma not_isChord_of_par' {x y : V} (h : par y = some x) : ¬ IsChord H X par s(x, y) :=
  fun hc => hc.2.2 ⟨y, x, Sym2.eq_swap, h⟩

lemma isChord_of {x y : V} (h : H.Adj x y) (hx : Rooted H X x) (hy : Rooted H X y)
    (h1 : par x ≠ some y) (h2 : par y ≠ some x) : IsChord H X par s(x, y) := by
  refine ⟨(SimpleGraph.mem_edgeSet _).2 h, ?_, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
  · rintro ⟨a, b, hab, hpab⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 hpab
    · exact h2 hpab

lemma mem_chords_iff {e : Sym2 V} : e ∈ chords H X par ↔ IsChord H X par e := by
  unfold chords; simp

lemma rooted_of_restr_walk : ∀ {x i : V}, i ∈ X → (SCClkRows.restr H T).Walk x i → Rooted H X x
  | x, _, hi, .nil => ⟨x, hi, Reachable.refl x⟩
  | _, _, hi, .cons hxy q => fd_rooted_of_adj (rooted_of_restr_walk hi q) hxy.1

end forest

/-! ## Nonnegativity -/

section nonneg

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V} {T : Finset V} {d : ℕ} {t : ℝ}

lemma stepW_nonneg (ht : 0 ≤ t) (prev : Option V) (x y : V) :
    0 ≤ stepW H X par d t prev x y := by
  unfold stepW
  split_ifs
  · exact le_rfl
  · positivity
  · exact mul_nonneg (by positivity) (pow_nonneg ht _)
  · exact mul_nonneg (by positivity) ht
  · exact le_rfl

lemma walkW_nonneg (ht : 0 ≤ t) : ∀ {x z : V} (prev : Option V)
    (p : (SCClkRows.restr H T).Walk x z), 0 ≤ walkW H X par T d t prev p
  | _, _, _, .nil => by simp [walkW]
  | _, _, _, .cons _ q => by
      simp only [walkW]
      exact mul_nonneg (stepW_nonneg ht _ _ _) (walkW_nonneg ht _ q)

end nonneg

/-! ## Chords along trails of `H[T]`, `T ∩ D = ∅` -/

section chords

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V} {T : Finset V} {L : ℕ}

/-- At most one chord at a vertex outside `D` (`proof/sparse.md:84`). -/
lemma chord_unique (hT : ∀ v ∈ T, v ∉ SCArms.crowdSet H X par L) {x y₁ y₂ : V} (hx : x ∈ T)
    (h1 : IsChord H X par s(x, y₁)) (h2 : IsChord H X par s(x, y₂)) : y₁ = y₂ := by
  by_contra hne
  apply hT x hx
  unfold SCArms.crowdSet
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨s(x, y₁), mem_chords_iff.2 h1, ⟨s(x, y₂), mem_chords_iff.2 h2, ?_, ?_⟩,
    Sym2.mem_mk_left _ _⟩
  · intro h; exact hne (Sym2.congr_right.1 h).symm
  · exact ⟨x, Sym2.mem_mk_left _ _, x, Sym2.mem_mk_left _ _, Walk.nil, Nat.zero_le _⟩

/-- First chord step of a walk is reached by an `H`-walk of length `fp`. -/
lemma first_chord : ∀ {x z : V} (p : (SCClkRows.restr H T).Walk x z), 0 < cc H X par T p →
    ∃ f ∈ p.edges, IsChord H X par f ∧ ∃ b ∈ f, ∃ w : H.Walk x b, w.length = fp H X par T p
  | _, _, .nil, h => by simp [cc] at h
  | x, _, @Walk.cons _ _ _ y _ hxy q, h => by
      by_cases hc : IsChord H X par s(x, y)
      · exact ⟨s(x, y), by simp, hc, x, Sym2.mem_mk_left _ _, Walk.nil, by simp [fp, hc]⟩
      · have hq : 0 < cc H X par T q := by simpa [cc, hc] using h
        obtain ⟨f, hf, hfc, b, hb, w, hw⟩ := first_chord q hq
        refine ⟨f, by simp [hf], hfc, b, hb, Walk.cons hxy.1 w, ?_⟩
        simp [fp, hc, hw]

/-- Chord spacing along a trail in `H[T]` (`proof/sparse.md:84`). -/
lemma chord_spacing (hT : ∀ v ∈ T, v ∉ SCArms.crowdSet H X par L) :
    ∀ {x z : V} (p : (SCClkRows.restr H T).Walk x z), p.IsTrail →
      cc H X par T p = 0 ∨ (L + 2) * (cc H X par T p - 1) + fp H X par T p + 1 ≤ p.length
  | _, _, .nil, _ => Or.inl (by simp [cc])
  | x, _, @Walk.cons _ _ _ y _ hxy q, hp => by
      rw [Walk.isTrail_cons] at hp
      have ih := chord_spacing hT q hp.1
      by_cases hc : IsChord H X par s(x, y)
      · right
        have e1 : cc H X par T (Walk.cons hxy q) = cc H X par T q + 1 := by
          simp [cc, hc]; omega
        have e2 : fp H X par T (Walk.cons hxy q) = 0 := by simp [fp, hc]
        rw [e1, e2, Walk.length_cons, Nat.add_sub_cancel]
        by_cases h0 : cc H X par T q = 0
        · rw [h0]; omega
        · have hpos : 0 < cc H X par T q := Nat.pos_of_ne_zero h0
          have hfp : L + 1 ≤ fp H X par T q := by
            by_contra hlt
            push Not at hlt
            obtain ⟨f, hf, hfc, b, hb, w, hw⟩ := first_chord q hpos
            apply hT x hxy.2.1
            unfold SCArms.crowdSet
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨s(x, y), mem_chords_iff.2 hc, ⟨f, mem_chords_iff.2 hfc, ?_, ?_⟩,
              Sym2.mem_mk_left _ _⟩
            · rintro rfl; exact hp.2 hf
            · exact ⟨y, Sym2.mem_mk_right _ _, b, hb, w, by omega⟩
          rcases ih with h | ih
          · exact absurd h h0
          · obtain ⟨c, hc'⟩ : ∃ c, cc H X par T q = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
            rw [hc'] at ih ⊢
            rw [Nat.add_sub_cancel] at ih
            have : (L + 2) * (c + 1) = (L + 2) * c + (L + 2) := by ring
            rw [this]
            omega
      · have e1 : cc H X par T (Walk.cons hxy q) = cc H X par T q := by simp [cc, hc]
        have e2 : fp H X par T (Walk.cons hxy q) = fp H X par T q + 1 := by simp [fp, hc]
        rw [e1, e2, Walk.length_cons]
        rcases ih with h | h
        · exact Or.inl h
        · right; omega

end chords

/-! ## Lower bound on `walkW` for simple paths ending at a root -/

section lower

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V} {T : Finset V} {d : ℕ} {t : ℝ}

lemma nb_of_nodup {G : SimpleGraph V} :
    ∀ {x z : V} (prev : Option V) (p : G.Walk x z),
      p.support.Nodup → (∀ u, prev = some u → u ∉ p.support) → NB prev p
  | _, _, _, .nil, _, _ => trivial
  | x, _, prev, @Walk.cons _ _ _ y _ _ q, hnd, hprev => by
      rw [Walk.support_cons, List.nodup_cons] at hnd
      refine ⟨?_, nb_of_nodup (some x) q hnd.2 fun u hu => ?_⟩
      · rintro rfl
        exact hprev y rfl (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x q.start_mem_support)
      · obtain rfl := Option.some.inj hu
        exact hnd.1

open Classical in
/-- Potential lower bound on `walkW` for any non-backtracking walk in `H[T]` ending at a root (`proof/sparse.md:84`). -/
lemma walkW_lower (hd : 2 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpar : IsBFSForest H X par) :
    ∀ {x i : V} (prev : Option V) (p : (SCClkRows.restr H T).Walk x i),
      i ∈ X → NB prev p →
      ((d : ℝ)⁻¹) ^ p.length * (Real.sqrt d) ^ depth H X x * t ^ (2 * cc H X par T p) ≤
        (if IsDown par prev x then t else 1) * walkW H X par T d t prev p
  | x, _, prev, .nil, hi, _ => by
      have hparx : par x = none := (hpar x).2 (Or.inl hi)
      have hndn : ¬ IsDown par prev x := fun ⟨p, _, hp⟩ => by simp [hparx] at hp
      simp [walkW, cc, hndn, fd_depth_mem hi]
  | x, i, prev, @Walk.cons _ _ _ y _ hxy q, hi, hnb => by
      have hd_pos : (0 : ℝ) < d := by positivity
      have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
      have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d :=
        Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
      have ih := walkW_lower hd ht0 ht1 hpar (some x) q hi hnb.2
      have hy_root : Rooted H X y := rooted_of_restr_walk hi q
      have hx_root : Rooted H X x := fd_rooted_of_adj hy_root hxy.1
      simp only [walkW, Walk.length_cons]
      by_cases hup : par x = some y
      · have hndn_x : ¬ IsDown par prev x := by
          rintro ⟨p, rfl, hp⟩
          rw [hup] at hp
          exact hnb.1 (congrArg some (Option.some.inj hp).symm)
        have hndn_y : ¬ IsDown par (some x) y := by
          rintro ⟨p, h1, h2⟩
          obtain rfl := Option.some.inj h1
          exact par_not_swap hpar hup h2
        have hnc : ¬ IsChord H X par s(x, y) := not_isChord_of_par hup
        have hstep : stepW H X par d t prev x y = (d : ℝ)⁻¹ * Real.sqrt d := by
          simp [stepW, hnb.1, hup]
        have hcc : cc H X par T (Walk.cons hxy q) = cc H X par T q := by simp [cc, hnc]
        have hdep : depth H X y + 1 = depth H X x := (par_some hpar hup).2
        rw [if_neg hndn_y, one_mul] at ih
        rw [if_neg hndn_x, one_mul, hstep, hcc, ← hdep]
        have hmul := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (d : ℝ)⁻¹ * Real.sqrt d)
        calc ((d : ℝ)⁻¹) ^ (q.length + 1) * (Real.sqrt d) ^ (depth H X y + 1) *
              t ^ (2 * cc H X par T q)
            = (d : ℝ)⁻¹ * Real.sqrt d *
                (((d : ℝ)⁻¹) ^ q.length * (Real.sqrt d) ^ depth H X y * t ^ (2 * cc H X par T q)) := by
              rw [pow_succ, pow_succ]; ring
          _ ≤ (d : ℝ)⁻¹ * Real.sqrt d * walkW H X par T d t (some x) q := hmul
      · by_cases hdn : par y = some x
        · have hdn_y : IsDown par (some x) y := ⟨x, rfl, hdn⟩
          have hnc : ¬ IsChord H X par s(x, y) := not_isChord_of_par' hdn
          have hstep : stepW H X par d t prev x y =
              (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x := by
            simp [stepW, hnb.1, hup, hdn]
          have hcc : cc H X par T (Walk.cons hxy q) = cc H X par T q := by simp [cc, hnc]
          have hdep : depth H X x + 1 = depth H X y := (par_some hpar hdn).2
          have ht_eq : (if IsDown par prev x then t else 1) * t ^ indT par prev x = t := by
            unfold indT; split_ifs <;> ring
          rw [if_pos hdn_y] at ih
          rw [hstep, hcc]
          have hmul := mul_le_mul_of_nonneg_left ih
            (by positivity : 0 ≤ (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹)
          have hcancel : (Real.sqrt d)⁻¹ * (Real.sqrt d) ^ depth H X y =
              (Real.sqrt d) ^ depth H X x := by
            rw [← hdep, pow_succ]
            field_simp [hsd_pos.ne']
          calc ((d : ℝ)⁻¹) ^ (q.length + 1) * (Real.sqrt d) ^ depth H X x *
                t ^ (2 * cc H X par T q)
              = (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ *
                  (((d : ℝ)⁻¹) ^ q.length * (Real.sqrt d) ^ depth H X y *
                    t ^ (2 * cc H X par T q)) := by
                rw [pow_succ, ← hcancel]; ring
            _ ≤ (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * (t * walkW H X par T d t (some x) q) := hmul
            _ = (if IsDown par prev x then t else 1) *
                  ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x *
                    walkW H X par T d t (some x) q) := by
                calc (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * (t * walkW H X par T d t (some x) q)
                    = (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ *
                        (((if IsDown par prev x then t else 1) * t ^ indT par prev x) *
                          walkW H X par T d t (some x) q) := by rw [ht_eq]
                  _ = _ := by ring
        · have hch : IsChord H X par s(x, y) := isChord_of hxy.1 hx_root hy_root hup hdn
          have hndn_y : ¬ IsDown par (some x) y := by
            rintro ⟨p, h1, h2⟩
            obtain rfl := Option.some.inj h1
            exact hdn h2
          have hstep : stepW H X par d t prev x y = (d : ℝ)⁻¹ * Real.sqrt d * t := by
            simp [stepW, hnb.1, hup, hdn, hch]
          have hcc : cc H X par T (Walk.cons hxy q) = 1 + cc H X par T q := by simp [cc, hch]
          have hdep : depth H X x ≤ depth H X y + 1 := fd_depth_adj_le hy_root hxy.1
          have hpow_dep : (Real.sqrt d) ^ depth H X x ≤ (Real.sqrt d) ^ (depth H X y + 1) :=
            pow_le_pow_right₀ hsd_ge1 hdep
          have ht_le : t ^ 2 ≤ (if IsDown par prev x then t else 1) * t := by
            split_ifs
            · nlinarith
            · nlinarith
          rw [if_neg hndn_y, one_mul] at ih
          rw [hstep, hcc]
          have h1 : ((d : ℝ)⁻¹) ^ (q.length + 1) * (Real.sqrt d) ^ depth H X x *
              t ^ (2 * (1 + cc H X par T q)) ≤
              ((d : ℝ)⁻¹) ^ (q.length + 1) * (Real.sqrt d) ^ (depth H X y + 1) *
              t ^ (2 * (1 + cc H X par T q)) := by
            gcongr
          have h2 : ((d : ℝ)⁻¹ * Real.sqrt d * t ^ 2) *
              (((d : ℝ)⁻¹) ^ q.length * (Real.sqrt d) ^ depth H X y * t ^ (2 * cc H X par T q)) ≤
              ((if IsDown par prev x then t else 1) * ((d : ℝ)⁻¹ * Real.sqrt d * t)) *
              walkW H X par T d t (some x) q := by
            refine mul_le_mul ?_ ih (by positivity) (by split_ifs <;> positivity)
            have hcoeff : 0 ≤ (d : ℝ)⁻¹ * Real.sqrt d := by positivity
            calc (d : ℝ)⁻¹ * Real.sqrt d * t ^ 2
                ≤ (d : ℝ)⁻¹ * Real.sqrt d * ((if IsDown par prev x then t else 1) * t) :=
                  mul_le_mul_of_nonneg_left ht_le hcoeff
              _ = (if IsDown par prev x then t else 1) * ((d : ℝ)⁻¹ * Real.sqrt d * t) := by ring
          calc ((d : ℝ)⁻¹) ^ (q.length + 1) * (Real.sqrt d) ^ depth H X x *
                t ^ (2 * (1 + cc H X par T q))
              ≤ ((d : ℝ)⁻¹) ^ (q.length + 1) * (Real.sqrt d) ^ (depth H X y + 1) *
                t ^ (2 * (1 + cc H X par T q)) := h1
            _ = ((d : ℝ)⁻¹ * Real.sqrt d * t ^ 2) *
                (((d : ℝ)⁻¹) ^ q.length * (Real.sqrt d) ^ depth H X y *
                  t ^ (2 * cc H X par T q)) := by
                have hexp : 2 * (1 + cc H X par T q) = 2 + 2 * cc H X par T q := by omega
                rw [hexp, pow_add, pow_succ, pow_succ]; ring
            _ ≤ ((if IsDown par prev x then t else 1) * ((d : ℝ)⁻¹ * Real.sqrt d * t)) *
                walkW H X par T d t (some x) q := h2
            _ = (if IsDown par prev x then t else 1) *
                ((d : ℝ)⁻¹ * Real.sqrt d * t * walkW H X par T d t (some x) q) := by ring

lemma walkW_lower_path (hd : 2 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpar : IsBFSForest H X par) {v i : V} (hi : i ∈ X)
    (p : (SCClkRows.restr H T).Path v i) :
    ((d : ℝ)⁻¹) ^ p.1.length * t ^ (2 * cc H X par T p.1) ≤ walkW H X par T d t none p.1 := by
  have hnb : NB none p.1 := nb_of_nodup none p.1 p.2.support_nodup (fun _ h => by simp at h)
  have hlow := walkW_lower hd ht0 ht1 hpar none p.1 hi hnb
  have hndn : ¬ IsDown par none v := fun ⟨_, h, _⟩ => by simp at h
  rw [if_neg hndn, one_mul] at hlow
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d :=
    Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hpow1 : (1 : ℝ) ≤ (Real.sqrt d) ^ depth H X v := one_le_pow₀ hsd_ge1
  calc ((d : ℝ)⁻¹) ^ p.1.length * t ^ (2 * cc H X par T p.1)
      = ((d : ℝ)⁻¹) ^ p.1.length * 1 * t ^ (2 * cc H X par T p.1) := by ring
    _ ≤ ((d : ℝ)⁻¹) ^ p.1.length * (Real.sqrt d) ^ depth H X v * t ^ (2 * cc H X par T p.1) := by
        gcongr
    _ ≤ walkW H X par T d t none p.1 := hlow

end lower

/-! ## Row-sum bound and upper bound via `totalW` -/

section upper

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V} {T : Finset V} {L d : ℕ} {t : ℝ}

/-- Row sum of `stepW` from any `(prev, x)` is at most `(√d)⁻¹ (1 + 2t)` (`proof/sparse.md:84`). -/
lemma row_sum_le (hd : 2 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, v ∉ SCArms.crowdSet H X par L) (prev : Option V) (x : V) :
    ∑ y ∈ (SCClkRows.restr H T).neighborFinset x, stepW H X par d t prev x y ≤
      (Real.sqrt d)⁻¹ * (1 + 2 * t) := by
  classical
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  have hinv_sd : (d : ℝ)⁻¹ * Real.sqrt d = (Real.sqrt d)⁻¹ := by
    apply mul_right_cancel₀ hsd_pos.ne'
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d), inv_mul_cancel₀ hd_pos.ne',
      inv_mul_cancel₀ hsd_pos.ne']
  by_cases hx : x ∈ T
  · set N := (SCClkRows.restr H T).neighborFinset x
    have hpt : ∀ y ∈ N, stepW H X par d t prev x y ≤
        (if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) +
        (if par y = some x then (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x else 0) +
        (if IsChord H X par s(x, y) then (Real.sqrt d)⁻¹ * t else 0) := by
      intro y _
      have ha : 0 ≤ (if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) := by
        split_ifs <;> positivity
      have hb : 0 ≤ (if par y = some x then (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x else 0) := by
        split_ifs <;> positivity
      have hc : 0 ≤ (if IsChord H X par s(x, y) then (Real.sqrt d)⁻¹ * t else 0) := by
        split_ifs <;> positivity
      unfold stepW
      by_cases h1 : prev = some y
      · rw [if_pos h1]; linarith
      · rw [if_neg h1]
        by_cases h2 : par x = some y
        · rw [if_pos h2, if_pos ⟨h1, h2⟩, hinv_sd]; linarith
        · rw [if_neg h2]
          by_cases h3 : par y = some x
          · rw [if_pos h3, if_pos h3]; linarith
          · rw [if_neg h3]
            by_cases h4 : IsChord H X par s(x, y)
            · rw [if_pos h4, if_pos h4, hinv_sd]; linarith
            · rw [if_neg h4]; linarith
    have hsplit : ∑ y ∈ N, stepW H X par d t prev x y ≤
        (∑ y ∈ N, if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) +
        (∑ y ∈ N, if par y = some x then (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x else 0) +
        (∑ y ∈ N, if IsChord H X par s(x, y) then (Real.sqrt d)⁻¹ * t else 0) := by
      calc ∑ y ∈ N, stepW H X par d t prev x y
          ≤ ∑ y ∈ N, ((if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) +
              (if par y = some x then (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x else 0) +
              (if IsChord H X par s(x, y) then (Real.sqrt d)⁻¹ * t else 0)) :=
            Finset.sum_le_sum hpt
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Term 3: at most one chord neighbor at `x ∈ T`
    have hS3 : (∑ y ∈ N, if IsChord H X par s(x, y) then (Real.sqrt d)⁻¹ * t else 0) ≤
        (Real.sqrt d)⁻¹ * t := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (N.filter (fun y => IsChord H X par s(x, y))).card ≤ 1 :=
        Finset.card_le_one.2 fun y₁ hy₁ y₂ hy₂ =>
          chord_unique hT hx (mem_filter.1 hy₁).2 (mem_filter.1 hy₂).2
      have hcard' : ((N.filter (fun y => IsChord H X par s(x, y))).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      calc ((N.filter (fun y => IsChord H X par s(x, y))).card : ℝ) * ((Real.sqrt d)⁻¹ * t)
          ≤ 1 * ((Real.sqrt d)⁻¹ * t) := mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = (Real.sqrt d)⁻¹ * t := one_mul _
    cases hp : par x with
    | none =>
      have hS1 : (∑ y ∈ N, if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hp]
      have hndn : ¬ IsDown par prev x := fun ⟨_, _, h⟩ => by simp [hp] at h
      have hind : indT par prev x = 1 := by simp [indT, hndn]
      have hS2 : (∑ y ∈ N, if par y = some x then
          (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x else 0) ≤ 2 * (Real.sqrt d)⁻¹ * t := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hind, pow_one]
        have hsub : N.filter (fun y => par y = some x) ⊆ H.neighborFinset x := by
          intro y hy
          exact (SimpleGraph.mem_neighborFinset ..).2
            (SCClkRows.restr_le H T ((SimpleGraph.mem_neighborFinset ..).1 (mem_filter.1 hy).1))
        have hcard : (N.filter (fun y => par y = some x)).card ≤ d + 1 :=
          le_trans (Finset.card_le_card hsub) (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg x)
        have hcard' : ((N.filter (fun y => par y = some x)).card : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast hcard
        have hd1 : ((d : ℝ) + 1) * (d : ℝ)⁻¹ ≤ 2 := by
          rw [mul_inv_le_iff₀ hd_pos]
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        calc ((N.filter (fun y => par y = some x)).card : ℝ) * ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t)
            ≤ ((d : ℝ) + 1) * ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t) :=
              mul_le_mul_of_nonneg_right hcard' (by positivity)
          _ = (((d : ℝ) + 1) * (d : ℝ)⁻¹) * ((Real.sqrt d)⁻¹ * t) := by ring
          _ ≤ 2 * ((Real.sqrt d)⁻¹ * t) := mul_le_mul_of_nonneg_right hd1 (by positivity)
          _ = 2 * (Real.sqrt d)⁻¹ * t := by ring
      have h3t : (Real.sqrt d)⁻¹ * (3 * t) ≤ (Real.sqrt d)⁻¹ * (1 + 2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    | some p =>
      have hp_adj : H.Adj x p := (par_some hpar hp).1
      have hsub_dn : N.filter (fun y => par y = some x) ⊆ (H.neighborFinset x).erase p := by
        intro y hy
        rw [Finset.mem_erase]
        refine ⟨?_, (SimpleGraph.mem_neighborFinset ..).2
          (SCClkRows.restr_le H T ((SimpleGraph.mem_neighborFinset ..).1 (mem_filter.1 hy).1))⟩
        rintro rfl
        exact par_not_swap hpar hp (mem_filter.1 hy).2
      have hcard_dn : (N.filter (fun y => par y = some x)).card ≤ d := by
        have h1 := Finset.card_le_card hsub_dn
        have hp_mem : p ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset ..).2 hp_adj
        rw [Finset.card_erase_of_mem hp_mem, SimpleGraph.card_neighborFinset_eq_degree] at h1
        have := hdeg x
        omega
      have hS2 : (∑ y ∈ N, if par y = some x then
          (d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x else 0) ≤
          (Real.sqrt d)⁻¹ * t ^ indT par prev x := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard' : ((N.filter (fun y => par y = some x)).card : ℝ) ≤ d := by exact_mod_cast hcard_dn
        calc ((N.filter (fun y => par y = some x)).card : ℝ) *
              ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x)
            ≤ (d : ℝ) * ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * t ^ indT par prev x) :=
              mul_le_mul_of_nonneg_right hcard' (by positivity)
          _ = (Real.sqrt d)⁻¹ * t ^ indT par prev x := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
      by_cases hdn : IsDown par prev x
      · have hS1 : (∑ y ∈ N, if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [if_neg]
          rintro ⟨hne, hy⟩
          obtain ⟨q, rfl, hq⟩ := hdn
          rw [hp] at hq hy
          obtain rfl := Option.some.inj hq
          obtain rfl := Option.some.inj hy
          exact hne rfl
        have hind : indT par prev x = 0 := by simp [indT, hdn]
        rw [hind, pow_zero, mul_one] at hS2 hsplit
        have hle : (Real.sqrt d)⁻¹ * (1 + t) ≤ (Real.sqrt d)⁻¹ * (1 + 2 * t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · have hS1 : (∑ y ∈ N, if prev ≠ some y ∧ par x = some y then (Real.sqrt d)⁻¹ else 0) ≤
            (Real.sqrt d)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (N.filter (fun y => prev ≠ some y ∧ par x = some y)).card ≤ 1 :=
            Finset.card_le_one.2 fun y₁ hy₁ y₂ hy₂ =>
              Option.some.inj ((mem_filter.1 hy₁).2.2.symm.trans (mem_filter.1 hy₂).2.2)
          have hcard' : ((N.filter (fun y => prev ≠ some y ∧ par x = some y)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          calc ((N.filter (fun y => prev ≠ some y ∧ par x = some y)).card : ℝ) * (Real.sqrt d)⁻¹
              ≤ 1 * (Real.sqrt d)⁻¹ := mul_le_mul_of_nonneg_right hcard' (by positivity)
            _ = (Real.sqrt d)⁻¹ := one_mul _
        have hind : indT par prev x = 1 := by simp [indT, hdn]
        rw [hind, pow_one] at hS2 hsplit
        linarith
  · have hemp : (SCClkRows.restr H T).neighborFinset x = ∅ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun h => hx h.2.1
    rw [hemp, Finset.sum_empty]
    positivity

lemma totalW_le (hd : 2 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, v ∉ SCArms.crowdSet H X par L) :
    ∀ (l : ℕ) (prev : Option V) (x : V),
      totalW H X par T d t prev x l ≤ ((Real.sqrt d)⁻¹ * (1 + 2 * t)) ^ l
  | 0, _, _ => by simp [totalW]
  | l + 1, prev, x => by
      simp only [totalW]
      calc ∑ y ∈ (SCClkRows.restr H T).neighborFinset x,
              stepW H X par d t prev x y * totalW H X par T d t (some x) y l
          ≤ ∑ y ∈ (SCClkRows.restr H T).neighborFinset x,
              stepW H X par d t prev x y * ((Real.sqrt d)⁻¹ * (1 + 2 * t)) ^ l :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (totalW_le hd ht0 ht1 hdeg hpar hT l (some x) y)
                (stepW_nonneg ht0 _ _ _)
        _ = (∑ y ∈ (SCClkRows.restr H T).neighborFinset x, stepW H X par d t prev x y) *
              ((Real.sqrt d)⁻¹ * (1 + 2 * t)) ^ l := (Finset.sum_mul ..).symm
        _ ≤ ((Real.sqrt d)⁻¹ * (1 + 2 * t)) * ((Real.sqrt d)⁻¹ * (1 + 2 * t)) ^ l :=
            mul_le_mul_of_nonneg_right (row_sum_le hd ht0 ht1 hdeg hpar hT prev x) (by positivity)
        _ = ((Real.sqrt d)⁻¹ * (1 + 2 * t)) ^ (l + 1) := by rw [pow_succ']

/-- Sum of `walkW` over length-`l` simple paths ending in `X` is bounded by `totalW`. -/
lemma sum_walkW_le_totalW (ht0 : 0 ≤ t) :
    ∀ (l : ℕ) (prev : Option V) (x : V),
      ∑ i ∈ X, ∑ p ∈ (univ : Finset ((SCClkRows.restr H T).Path x i)).filter
          (fun p => p.1.length = l), walkW H X par T d t prev p.1 ≤
        totalW H X par T d t prev x l
  | 0, prev, x => by
      simp only [totalW]
      have hterm : ∀ i ∈ X,
          ∑ p ∈ (univ : Finset ((SCClkRows.restr H T).Path x i)).filter
            (fun p => p.1.length = 0), walkW H X par T d t prev p.1 = if i = x then 1 else 0 := by
        intro i _
        by_cases hix : i = x
        · subst hix
          rw [if_pos rfl]
          have hset : (univ : Finset ((SCClkRows.restr H T).Path i i)).filter
              (fun p => p.1.length = 0) = {Path.nil} := by
            ext ⟨w, hw⟩
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro hl
              cases w with
              | nil => rfl
              | cons _ _ => simp at hl
            · intro h
              have hw' : w = Walk.nil := congrArg Subtype.val h
              simp [hw']
          rw [hset, Finset.sum_singleton]
          rfl
        · rw [if_neg hix]
          refine Finset.sum_eq_zero fun ⟨w, hw⟩ hmem => ?_
          have hl : w.length = 0 := (mem_filter.1 hmem).2
          exact absurd (Walk.eq_of_length_eq_zero hl).symm hix
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> norm_num
  | l + 1, prev, x => by
      set G := SCClkRows.restr H T
      have hstep : ∀ i ∈ X,
          ∑ p ∈ (univ : Finset (G.Path x i)).filter (fun p => p.1.length = l + 1),
            walkW H X par T d t prev p.1 ≤
          ∑ y ∈ G.neighborFinset x, stepW H X par d t prev x y *
            ∑ q ∈ (univ : Finset (G.Path y i)).filter (fun q => q.1.length = l),
              walkW H X par T d t (some x) q.1 := by
        intro i _
        set S := (univ : Finset (G.Path x i)).filter (fun p => p.1.length = l + 1)
        have hmaps : ∀ p ∈ S, p.1.snd ∈ G.neighborFinset x := by
          intro ⟨w, hw⟩ hp
          have hl : w.length = l + 1 := (mem_filter.1 hp).2
          cases w with
          | nil => simp at hl
          | cons hxy q => simpa [Walk.snd_cons] using (SimpleGraph.mem_neighborFinset G x _).2 hxy
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun y hy => ?_
        have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset ..).1 hy
        set Q := (univ : Finset (G.Path y i)).filter (fun q => q.1.length = l)
        set Q' := Q.filter (fun q => x ∉ q.1.support)
        have hbij : ∑ q ∈ Q', stepW H X par d t prev x y * walkW H X par T d t (some x) q.1 =
            ∑ p ∈ S.filter (fun p => p.1.snd = y), walkW H X par T d t prev p.1 := by
          refine Finset.sum_bij
            (fun q hq => ⟨Walk.cons hxy q.1,
              (Walk.cons_isPath_iff hxy q.1).2 ⟨q.2, (mem_filter.1 hq).2⟩⟩)
            ?_ ?_ ?_ ?_
          · intro q hq
            have hql : q.1.length = l := (mem_filter.1 (mem_filter.1 hq).1).2
            simp [S, hql]
          · intro q₁ _ q₂ _ h
            let tailOf : G.Walk x i → Option (Σ v, G.Walk v i)
              | .nil => none
              | @Walk.cons _ _ _ v _ _ q => some ⟨v, q⟩
            have hsig : (⟨y, q₁.1⟩ : Σ v, G.Walk v i) = ⟨y, q₂.1⟩ :=
              Option.some.inj (congrArg tailOf (congrArg Subtype.val h))
            exact Subtype.ext (eq_of_heq (Sigma.mk.inj hsig).2)
          · intro ⟨w, hw⟩ hp
            obtain ⟨hpS, hsnd⟩ := mem_filter.1 hp
            have hl : w.length = l + 1 := (mem_filter.1 hpS).2
            cases w with
            | nil => simp at hl
            | cons h' q =>
              simp only [Walk.snd_cons] at hsnd
              subst hsnd
              obtain ⟨hq_path, hxq⟩ := (Walk.cons_isPath_iff h' q).1 hw
              have hql : q.length = l := by simpa using hl
              refine ⟨⟨q, hq_path⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hql⟩, hxq⟩, ?_⟩
              exact Subtype.ext rfl
          · intro _ _; rfl
        rw [← hbij, Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun q _ _ => mul_nonneg (stepW_nonneg ht0 _ _ _) (walkW_nonneg ht0 _ _)
      calc ∑ i ∈ X, ∑ p ∈ (univ : Finset (G.Path x i)).filter (fun p => p.1.length = l + 1),
              walkW H X par T d t prev p.1
          ≤ ∑ i ∈ X, ∑ y ∈ G.neighborFinset x, stepW H X par d t prev x y *
              ∑ q ∈ (univ : Finset (G.Path y i)).filter (fun q => q.1.length = l),
                walkW H X par T d t (some x) q.1 := Finset.sum_le_sum hstep
        _ = ∑ y ∈ G.neighborFinset x, ∑ i ∈ X, stepW H X par d t prev x y *
              ∑ q ∈ (univ : Finset (G.Path y i)).filter (fun q => q.1.length = l),
                walkW H X par T d t (some x) q.1 := Finset.sum_comm
        _ = ∑ y ∈ G.neighborFinset x, stepW H X par d t prev x y *
              ∑ i ∈ X, ∑ q ∈ (univ : Finset (G.Path y i)).filter (fun q => q.1.length = l),
                walkW H X par T d t (some x) q.1 := by
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
        _ ≤ ∑ y ∈ G.neighborFinset x, stepW H X par d t prev x y *
              totalW H X par T d t (some x) y l :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (sum_walkW_le_totalW ht0 l (some x) y)
                (stepW_nonneg ht0 _ _ _)
        _ = totalW H X par T d t prev x (l + 1) := rfl

end upper

/-! ## Numerical inequalities -/

section arith

lemma two_rpow_neg_tenth_pow : ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ (10 : ℕ) = (2 : ℝ)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  norm_num

lemma const_pow_bound {L h l : ℕ} (hL : 98 ≤ L) (hh : h = 0 ∨ (L + 2) * (h - 1) ≤ l) :
    (1 / 1024 : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ l ≤ (1 / 32 : ℝ) ^ (2 * h) := by
  have h100 : 100 * h ≤ 100 + l := by
    rcases hh with rfl | hh
    · omega
    · have : 100 * (h - 1) ≤ (L + 2) * (h - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
  have hlhs : ((1 / 1024 : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ l) ^ (10 : ℕ) =
      ((2 : ℝ)⁻¹) ^ (100 + l) := by
    rw [mul_pow, ← pow_mul, mul_comm l 10, pow_mul, two_rpow_neg_tenth_pow, pow_add]
    norm_num
  have hrhs : ((1 / 32 : ℝ) ^ (2 * h)) ^ (10 : ℕ) = ((2 : ℝ)⁻¹) ^ (100 * h) := by
    have h32 : (1 / 32 : ℝ) = ((2 : ℝ)⁻¹) ^ (5 : ℕ) := by norm_num
    rw [h32, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [hlhs, hrhs]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) h100

lemma base_bound {d : ℕ} (hd : 2 ≤ d) :
    (Real.sqrt d)⁻¹ * (17 / 16 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 10 : ℝ)) * (d : ℝ) ^ (-(3 / 10 : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
  have hsd10 : ((Real.sqrt d)⁻¹) ^ (10 : ℕ) = ((d : ℝ)⁻¹) ^ (5 : ℕ) := by
    have h2 : ((Real.sqrt d)⁻¹) ^ (2 : ℕ) = (d : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ((Real.sqrt d)⁻¹) ^ (10 : ℕ) = (((Real.sqrt d)⁻¹) ^ (2 : ℕ)) ^ (5 : ℕ) := by ring
      _ = ((d : ℝ)⁻¹) ^ (5 : ℕ) := by rw [h2]
  have hd10 : ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ (10 : ℕ) = ((d : ℝ)⁻¹) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
    have h3 : (-(3 / 10 : ℝ)) * (10 : ℕ) = (-3 : ℤ) := by norm_num
    rw [h3, Real.rpow_intCast]
    simp [zpow_neg, inv_pow]
  rw [mul_pow, mul_pow, hsd10, two_rpow_neg_tenth_pow, hd10]
  have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hnum : (2 : ℝ) * (17 / 16 : ℝ) ^ (10 : ℕ) ≤ 4 := by norm_num
  have h5 : (0 : ℝ) < 2 * (d : ℝ) ^ (5 : ℕ) := by positivity
  rw [inv_pow, inv_pow]
  have hle : (2 : ℝ) * (17 / 16 : ℝ) ^ (10 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) := le_trans hnum hd2
  have hdiv : ((17 / 16 : ℝ) ^ (10 : ℕ)) * (d : ℝ) ^ (3 : ℕ) * 2 ≤ (d : ℝ) ^ (5 : ℕ) := by
    calc ((17 / 16 : ℝ) ^ (10 : ℕ)) * (d : ℝ) ^ (3 : ℕ) * 2
        = ((2 : ℝ) * (17 / 16 : ℝ) ^ (10 : ℕ)) * (d : ℝ) ^ (3 : ℕ) := by ring
      _ ≤ (d : ℝ) ^ (2 : ℕ) * (d : ℝ) ^ (3 : ℕ) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (d : ℝ) ^ (5 : ℕ) := by ring
  have hd3 : (0 : ℝ) < (d : ℝ) ^ (3 : ℕ) := by positivity
  have hd5 : (0 : ℝ) < (d : ℝ) ^ (5 : ℕ) := by positivity
  rw [div_eq_mul_inv] at *
  field_simp [hd_pos.ne']
  linarith

end arith

end RPC

/-- **[RPC]** `root_paths_proof` (`proof/sparse.md:84`, `SCSparseDefs.lean:444`). -/
theorem root_paths_proof {d : ℕ} (hd : 2 ≤ d) : RPCStmt d := by
  refine ⟨98, 1024, by norm_num, fun L hL V _ _ H _ X par hdeg hpar T hT v l => ?_⟩
  set t : ℝ := 1 / 32
  set b : ℝ := (2 : ℝ) ^ (-(1 / 10 : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by norm_num [t]
  have hb_pos : 0 < b := by positivity
  have hstep1 : (1 / 1024 : ℝ) * b ^ l * ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      ∑ i ∈ X, ∑ p ∈ (Finset.univ : Finset ((SCClkRows.restr H T).Path v i)).filter
        (fun p => p.1.length = l), RPC.walkW H X par T d t none p.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold Walks.greenLen
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlen : p.1.length = l := (Finset.mem_filter.1 hp).2
    have hsp : RPC.cc H X par T p.1 = 0 ∨ (L + 2) * (RPC.cc H X par T p.1 - 1) ≤ l := by
      rcases RPC.chord_spacing hT p.1 p.2.isTrail with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by omega)
    have hcb : (1 / 1024 : ℝ) * b ^ l ≤ t ^ (2 * RPC.cc H X par T p.1) :=
      RPC.const_pow_bound hL hsp
    calc (1 / 1024 : ℝ) * b ^ l * ((d : ℝ)⁻¹) ^ p.1.length
        = ((d : ℝ)⁻¹) ^ p.1.length * ((1 / 1024 : ℝ) * b ^ l) := by ring
      _ ≤ ((d : ℝ)⁻¹) ^ p.1.length * t ^ (2 * RPC.cc H X par T p.1) :=
          mul_le_mul_of_nonneg_left hcb (by positivity)
      _ ≤ RPC.walkW H X par T d t none p.1 := RPC.walkW_lower_path hd ht0 ht1 hpar hi p
  have hstep2 : (1 / 1024 : ℝ) * b ^ l * ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      ((Real.sqrt d)⁻¹ * (17 / 16 : ℝ)) ^ l := by
    have h17 : (1 : ℝ) + 2 * t = 17 / 16 := by norm_num [t]
    calc (1 / 1024 : ℝ) * b ^ l * ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i
        ≤ ∑ i ∈ X, ∑ p ∈ (Finset.univ : Finset ((SCClkRows.restr H T).Path v i)).filter
            (fun p => p.1.length = l), RPC.walkW H X par T d t none p.1 := hstep1
      _ ≤ RPC.totalW H X par T d t none v l := RPC.sum_walkW_le_totalW ht0 l none v
      _ ≤ ((Real.sqrt d)⁻¹ * (1 + 2 * t)) ^ l := RPC.totalW_le hd ht0 ht1 hdeg hpar hT l none v
      _ = ((Real.sqrt d)⁻¹ * (17 / 16 : ℝ)) ^ l := by rw [h17]
  have hstep3 : ((Real.sqrt d)⁻¹ * (17 / 16 : ℝ)) ^ l ≤
      b ^ l * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (RPC.base_bound hd) l
  have hcomb : (1 / 1024 : ℝ) * b ^ l * ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      b ^ l * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l := le_trans hstep2 hstep3
  have hbl : 0 < b ^ l := pow_pos hb_pos l
  have hdiv : (1 / 1024 : ℝ) * ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l := by
    nlinarith
  linarith

namespace N

/-- **[RPC]** `N.root_paths` (`PlanSigs.lean:30`, `proof/sparse.md:84`). -/
theorem root_paths {d : ℕ} (hd : 2 ≤ d) :
    RPCStmt d :=
  root_paths_proof hd

end N

end SCSparse
end CritFPTAS
