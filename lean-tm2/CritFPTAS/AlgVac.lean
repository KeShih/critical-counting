import CritFPTAS.AlgSpec

/-!
# Why the optimum and the learner live on the radius-`ρ` ball (formal justification)

Ported from the non-vacuity review of 2026-12-22 (scratch `VacLinR.lean`, by the reviewer), restated
for the revised definitions.  On the path problem `PR ρ` (`d = 2`: a root joined to two paths
`a_0 … a_{ρ+1}` and `b_0 … b_{ρ+1}`, with `b_{ρ+1}` outside `S`) the states after the first moves
`α` (to `a_0`) and `β` (to `b_0`) have the **same radius-`ρ` view** (`view_AB`) but different
radius-`(ρ+1)` views (`view_A`, `view_B`).  For the "Hadamard" objective `o ρ` (width 4,
view-blind rational cores, weights `+1, +1, +1, −1` on `αα, αβ, βα, ββ` at level 2):

* `reading_bound`, `optAt_le_three`: every **radius-`ρ`** contact reading (real data, any test
  space) has value `≤ 3` in modulus (parallelogram law: `‖x+y‖ + ‖x−y‖ ≤ 2√2`), so the optimum over
  the radius-`ρ` unit gauge ball is `≤ 3`;
* `four_le_optAll`: a radius-`(ρ+1)` reading of width 1 has value `4`, so the optimum over the
  all-radius ball `InGauge` is `≥ 4`;
* `not_linOracleSpecAll`: hence the previous form of the linear-oracle spec (optimum over the
  all-radius ball, `LinOracleSpecAll`) is **unsatisfiable** for every `(ρ, k)` — the review's
  finding — while the revised `LinOracleSpec` (optimum over `InGaugeAt P ρ 1`) compares outputs with
  the class they live in.

All of this is proved (no `sorry`).
-/

namespace CritFPTAS.AlgVac

open CritFPTAS Finset
open scoped RealInnerProductSpace

variable (ρ : ℕ)

/-- Vertices: `none` = root, `some (false, i)` = `a_i`, `some (true, i)` = `b_i`, `i ≤ ρ+1`. -/
abbrev VV := Option (Bool × Fin (ρ + 2))

def adjR : VV ρ → VV ρ → Prop
  | none, none => False
  | none, some (_, i) => i.val = 0
  | some (_, i), none => i.val = 0
  | some (x, i), some (y, j) => x = y ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)

instance : DecidableRel (adjR ρ) := fun a b => by
  rcases a with _ | ⟨x, i⟩ <;> rcases b with _ | ⟨y, j⟩ <;> unfold adjR <;> infer_instance

def GR : SimpleGraph (VV ρ) where
  Adj := adjR ρ
  symm := ⟨fun a b h => by
    rcases a with _ | ⟨x, i⟩ <;> rcases b with _ | ⟨y, j⟩ <;> simp only [adjR] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases a with _ | ⟨x, i⟩ <;> simp only [adjR] at h
    omega⟩

instance : DecidableRel (GR ρ).Adj := inferInstanceAs (DecidableRel (adjR ρ))

def prv (x : Bool) (i : Fin (ρ + 2)) : VV ρ :=
  if h : i.val = 0 then none else some (x, ⟨i.val - 1, by omega⟩)

def nxt (x : Bool) (i : Fin (ρ + 2)) : Option (VV ρ) :=
  if h : i.val + 1 < ρ + 2 then some (some (x, ⟨i.val + 1, h⟩)) else none

def slotsR : VV ρ → Option (VV ρ) → Fin 2 → Option (VV ρ)
  | none, none, j => if j = 0 then some (some (false, 0)) else some (some (true, 0))
  | none, some (some (x, i)), j => if j = 0 ∧ i.val = 0 then some (some (!x, 0)) else none
  | none, some none, _ => none
  | some (x, i), p, j =>
    if j = 0 then
      (if p = some (prv ρ x i) then nxt ρ x i
       else if p.isSome ∧ p = nxt ρ x i then some (prv ρ x i) else none)
    else none

theorem adj_some_iff (x : Bool) (i : Fin (ρ + 2)) (w : VV ρ) :
    adjR ρ (some (x, i)) w ↔ w = prv ρ x i ∨ some w = nxt ρ x i := by
  rcases w with _ | ⟨y, j⟩
  · simp only [adjR, prv, nxt]
    constructor
    · intro h; left; simp [h]
    · rintro (h | h)
      · split_ifs at h with h1
        · exact h1
      · (split_ifs at h with h1; simp at h)
  · simp only [adjR, prv, nxt]
    constructor
    · rintro ⟨rfl, h | h⟩
      · right; rw [dif_pos (by omega)]; congr; ext; simp [h]
      · left; rw [dif_neg (by omega)]; congr; ext; simp; omega
    · rintro (h | h)
      · split_ifs at h with h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, Or.inr (by simp; omega)⟩
      · split_ifs at h with h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, Or.inl rfl⟩

theorem prv_ne_nxt (x : Bool) (i : Fin (ρ + 2)) : some (prv ρ x i) ≠ nxt ρ x i := by
  unfold prv nxt
  split_ifs <;> simp [Fin.ext_iff]

def PR : DirectedProblem (VV ρ) 2 where
  G := GR ρ
  decAdj := inferInstance
  S := Finset.univ.erase (some (true, Fin.last (ρ + 1)))
  root := none
  root_mem := by simp
  slots := slotsR ρ
  slot_adj := by
    intro v p j u h
    rcases v with _ | ⟨x, i⟩
    · rcases p with _ | _ | ⟨y, k⟩
      · simp only [slotsR] at h
        split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
          exact ⟨by simp [GR, adjR], by simp⟩
      · simp [slotsR] at h
      · simp only [slotsR] at h
        split_ifs at h with h1
        simp only [Option.some.injEq] at h; subst h
        refine ⟨by simp [GR, adjR], ?_⟩
        simp
    · show adjR ρ _ u ∧ _
      rw [adj_some_iff]
      simp only [slotsR] at h
      split_ifs at h with h0 h1 h2
      · subst h1
        refine ⟨Or.inr h.symm, ?_⟩
        intro hpu
        simp only [Option.some.injEq] at hpu
        exact prv_ne_nxt ρ x i (by rw [hpu, h])
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨Or.inl rfl, h1⟩
  slot_inj := by
    intro v p j k u hj hk
    fin_cases j <;> fin_cases k
    · rfl
    · exfalso
      rcases v with _ | ⟨x, i⟩
      · rcases p with _ | _ | ⟨y, m⟩ <;> simp [slotsR] at hj hk
        rw [← hj] at hk; simp at hk
      · simp [slotsR] at hk
    · exfalso
      rcases v with _ | ⟨x, i⟩
      · rcases p with _ | _ | ⟨y, m⟩ <;> simp [slotsR] at hj hk
        rw [← hj] at hk; simp at hk
      · simp [slotsR] at hj
    · rfl
  slot_cover := by
    intro v p u _ hvu hpu hroot hadj
    rcases v with _ | ⟨x, i⟩
    · rcases u with _ | ⟨xu, iu⟩
      · exact absurd hvu (by simp [GR])
      have hiu : iu.val = 0 := hvu
      rcases p with _ | _ | ⟨y, m⟩
      · cases xu
        · exact ⟨0, by simp [slotsR]; ext; simp [hiu]⟩
        · exact ⟨1, by simp [slotsR]; ext; simp [hiu]⟩
      · exact absurd (hadj none rfl) (by simp [GR])
      · have hm : m.val = 0 := hadj _ rfl
        refine ⟨0, ?_⟩
        simp only [slotsR, true_and, if_pos hm, Option.some.injEq]
        have hne : (y, m) ≠ (xu, iu) := fun h => hpu (by rw [h])
        have hmi : m = iu := by ext; omega
        subst hmi
        have : xu = !y := by
          cases xu <;> cases y <;> simp_all
        rw [this]
        exact Prod.ext rfl (Fin.ext (by simp [hm]))
    · rcases p with _ | y
      · exact absurd (hroot rfl) (by simp)
      have hy : adjR ρ (some (x, i)) y := hadj y rfl
      have hu : adjR ρ (some (x, i)) u := hvu
      rw [adj_some_iff] at hy hu
      refine ⟨0, ?_⟩
      simp only [slotsR, if_true]
      rcases hy with rfl | hy
      · rw [if_pos rfl]
        rcases hu with rfl | hu
        · exact absurd rfl hpu
        · exact hu.symm
      · have hne : some y ≠ some (prv ρ x i) := by
          rw [hy]; exact (prv_ne_nxt ρ x i).symm
        rw [if_neg hne, if_pos ⟨rfl, hy⟩]
        rcases hu with rfl | hu
        · rfl
        · exact absurd (hy.trans hu.symm) hpu


/-! ## States after the first move, and the exploration -/

def α : Letter 2 := (1, 0)
def β : Letter 2 := (Equiv.swap 0 1, 0)

theorem α_ne_β : α ≠ β := by decide

def R1 : Finset (VV ρ) := (PR ρ).S.erase none

def st0 : WalkState (VV ρ) := ⟨(PR ρ).S, none, none⟩
def stA : WalkState (VV ρ) := ⟨R1 ρ, some (false, 0), some none⟩
def stB : WalkState (VV ρ) := ⟨R1 ρ, some (true, 0), some none⟩

theorem earlier_zero (st : WalkState (VV ρ)) (π : Equiv.Perm (Fin 2)) :
    (PR ρ).earlier st π 0 = ∅ := by
  simp [DirectedProblem.earlier]

theorem run_root' : (PR ρ).run (hroot 2) = some (st0 ρ) := (PR ρ).run_root

theorem run_α : (PR ρ).run (Fin.cons α (hroot 2) : Word 2 1) = some (stA ρ) := by
  have : (PR ρ).run (Fin.cons α (hroot 2) : Word 2 1) = (PR ρ).step (st0 ρ) α := by
    simp only [DirectedProblem.run, Fin.cons_zero]; rfl
  rw [this]
  unfold DirectedProblem.step
  have h1 : (PR ρ).slots (st0 ρ).cur (st0 ρ).pred (α.1 α.2) = some (some (false, 0)) := by
    simp [PR, slotsR, st0, α]
  rw [h1]
  simp only
  have hm : some (false, (0 : Fin (ρ + 2))) ∈ (st0 ρ).R := by simp [PR, st0, Fin.ext_iff]
  rw [if_pos hm]
  have he : (PR ρ).earlier ⟨(PR ρ).S, none, none⟩ α.1 α.2 = ∅ := earlier_zero ρ _ _
  simp [stA, st0, R1, he]

theorem run_β : (PR ρ).run (Fin.cons β (hroot 2) : Word 2 1) = some (stB ρ) := by
  have : (PR ρ).run (Fin.cons β (hroot 2) : Word 2 1) = (PR ρ).step (st0 ρ) β := by
    simp only [DirectedProblem.run, Fin.cons_zero]; rfl
  rw [this]
  unfold DirectedProblem.step
  have h1 : (PR ρ).slots (st0 ρ).cur (st0 ρ).pred (β.1 β.2) = some (some (true, 0)) := by
    simp [PR, slotsR, st0, β]
  rw [h1]
  simp only
  have hm : some (true, (0 : Fin (ρ + 2))) ∈ (st0 ρ).R := by simp [PR, st0, Fin.ext_iff]
  rw [if_pos hm]
  have he : (PR ρ).earlier ⟨(PR ρ).S, none, none⟩ β.1 β.2 = ∅ := earlier_zero ρ _ _
  simp [stB, st0, R1, he]

theorem live1 : ∀ w : Word 2 1, ((PR ρ).run w).isSome = true := by
  intro w
  have hw : w = Fin.cons (w 0) (hroot 2) := by
    funext i; fin_cases i; rfl
  rw [hw]
  have : (PR ρ).run (Fin.cons (w 0) (hroot 2) : Word 2 1) = (PR ρ).step (st0 ρ) (w 0) := by
    simp only [DirectedProblem.run, Fin.cons_zero]; rfl
  rw [this]
  simp only [DirectedProblem.step, st0]
  generalize (w 0).1 (w 0).2 = j
  fin_cases j
  · simp [PR, slotsR, Fin.ext_iff]
  · simp [PR, slotsR, Fin.ext_iff]

/-- Swap the two branches. -/
def ψ : VV ρ → VV ρ
  | none => none
  | some (x, i) => some (!x, i)

theorem ψ_inj : Function.Injective (ψ ρ) := by
  intro a b h
  rcases a with _ | ⟨x, i⟩ <;> rcases b with _ | ⟨y, j⟩ <;> simp_all [ψ]

def smap : Seen (VV ρ) → Seen (VV ρ)
  | .blocked => .blocked
  | .missing => .missing
  | .absent => .absent
  | .present v => .present (ψ ρ v)

theorem forget_smap (s : Seen (VV ρ)) : (smap ρ s).forget = s.forget := by
  cases s <;> rfl

theorem same_smap (s s' : Seen (VV ρ)) : Seen.same (smap ρ s) (smap ρ s') = Seen.same s s' := by
  cases s <;> cases s' <;> simp [smap, Seen.same, (ψ_inj ρ).eq_iff]

theorem prv_zero (x : Bool) : prv ρ x 0 = none := by simp [prv]

theorem prv_succ (x : Bool) (i : ℕ) (h : i + 1 < ρ + 2) :
    prv ρ x ⟨i + 1, h⟩ = some (x, ⟨i, by omega⟩) := by
  simp [prv]

theorem mem_R1 (x : Bool) (i : Fin (ρ + 2)) (hi : i.val ≤ ρ) : some (x, i) ∈ R1 ρ := by
  simp only [R1, PR, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨by simp, ?_⟩
  intro h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  have := congrArg Fin.val h.2
  simp at this; omega

/-- Exploration from `b_i` is the branch-swap of exploration from `a_i`, within depth `ρ`. -/
theorem explore (L : List (Fin 2)) :
    ∀ (i : ℕ) (hi : i + L.length ≤ ρ),
      (PR ρ).seen (R1 ρ) (some (true, ⟨i, by omega⟩)) (some (prv ρ true ⟨i, by omega⟩)) L =
        smap ρ ((PR ρ).seen (R1 ρ) (some (false, ⟨i, by omega⟩))
          (some (prv ρ false ⟨i, by omega⟩)) L) := by
  induction L with
  | nil => intro i hi; simp [DirectedProblem.seen, smap, ψ]
  | cons j rest ih =>
    intro i hi
    simp only [List.length_cons] at hi
    have hn : ∀ x : Bool, nxt ρ x ⟨i, by omega⟩ = some (some (x, ⟨i + 1, by omega⟩)) := by
      intro x; simp [nxt]; omega
    fin_cases j
    · simp only [DirectedProblem.seen, PR, slotsR, if_true, Fin.zero_eta, Fin.isValue]
      rw [hn, hn]
      simp only
      rw [if_pos (mem_R1 ρ _ _ (by simp; omega)), if_pos (mem_R1 ρ _ _ (by simp; omega))]
      have e1 := ih (i + 1) (by omega)
      rw [prv_succ ρ true i (by omega), prv_succ ρ false i (by omega)] at e1
      exact e1
    · simp only [DirectedProblem.seen, PR, slotsR]
      simp
      split_ifs <;> rfl

theorem view_AB : (PR ρ).ballView ρ (stA ρ) = (PR ρ).ballView ρ (stB ρ) := by
  have key : ∀ p : SlotPath 2 ρ, (PR ρ).seen (R1 ρ) (some (true, 0)) (some none) (List.ofFn p.2) =
      smap ρ ((PR ρ).seen (R1 ρ) (some (false, 0)) (some none) (List.ofFn p.2)) := by
    intro p
    have := explore ρ (List.ofFn p.2) 0 (by simp; omega)
    simpa [prv_zero] using this
  refine Prod.ext (funext fun p => ?_) (funext fun p => funext fun p' => ?_)
  · simp only [DirectedProblem.ballView, stA, stB]
    rw [key, forget_smap]
  · simp only [DirectedProblem.ballView, stA, stB]
    rw [key, key, same_smap]


/-! ## The zero path of length `ρ+1`: present from the root and from `a_0`, absent from `b_0` -/

theorem slots_PR : (PR ρ).slots = slotsR ρ := rfl
theorem S_PR : (PR ρ).S = Finset.univ.erase (some (true, Fin.last (ρ + 1))) := rfl

theorem zpathF (R : Finset (VV ρ)) (hR : ∀ j : Fin (ρ + 2), some (false, j) ∈ R) :
    ∀ (m i : ℕ) (h : i + m ≤ ρ + 1),
      (PR ρ).seen R (some (false, ⟨i, by omega⟩)) (some (prv ρ false ⟨i, by omega⟩))
        (List.replicate m 0) = .present (some (false, ⟨i + m, by omega⟩)) := by
  intro m
  induction m with
  | zero => intro i h; simp [DirectedProblem.seen]
  | succ m ih =>
    intro i h
    have hn : nxt ρ false ⟨i, by omega⟩ = some (some (false, ⟨i + 1, by omega⟩)) := by
      simp [nxt]; omega
    rw [List.replicate_succ, DirectedProblem.seen, slots_PR]
    simp only [slotsR, if_true]
    rw [hn]
    simp only
    rw [if_pos (hR _)]
    have e := ih (i + 1) (by omega)
    rw [prv_succ ρ false i (by omega)] at e
    rw [e]
    simp only [Seen.present.injEq, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega

theorem zpathT : ∀ (m i : ℕ) (h : i + m = ρ),
    (PR ρ).seen (R1 ρ) (some (true, ⟨i, by omega⟩)) (some (prv ρ true ⟨i, by omega⟩))
      (List.replicate (m + 1) 0) = .absent := by
  intro m
  induction m with
  | zero =>
    intro i h
    have hn : nxt ρ true ⟨i, by omega⟩ = some (some (true, ⟨i + 1, by omega⟩)) := by
      simp [nxt]; omega
    rw [List.replicate_succ, List.replicate_zero, DirectedProblem.seen, slots_PR]
    simp only [slotsR, if_true]
    rw [hn]
    simp only
    have hnot : some (true, (⟨i + 1, by omega⟩ : Fin (ρ + 2))) ∉ R1 ρ := by
      simp only [R1, S_PR, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not]
      intro _
      simp [Fin.ext_iff]; omega
    rw [if_neg hnot]
  | succ m ih =>
    intro i h
    have hn : nxt ρ true ⟨i, by omega⟩ = some (some (true, ⟨i + 1, by omega⟩)) := by
      simp [nxt]; omega
    rw [List.replicate_succ, DirectedProblem.seen, slots_PR]
    simp only [slotsR, if_true]
    rw [hn]
    simp only
    rw [if_pos (mem_R1 ρ _ _ (by simp; omega))]
    have e := ih (i + 1) (by omega)
    rw [prv_succ ρ true i (by omega)] at e
    exact e

def pstar : SlotPath 2 (ρ + 1) := ⟨Fin.last (ρ + 1), fun _ => 0⟩

theorem ofFn_pstar : List.ofFn (pstar ρ).2 = List.replicate (ρ + 1) 0 :=
  List.ofFn_const (ρ + 1) (0 : Fin 2)

theorem mem_S_false (j : Fin (ρ + 2)) : some (false, j) ∈ (PR ρ).S := by simp [S_PR]

theorem view_root : ((PR ρ).ballView (ρ + 1) (st0 ρ)).1 (pstar ρ) = .present := by
  show ((PR ρ).seen (PR ρ).S none none (List.ofFn (pstar ρ).2)).forget = _
  rw [ofFn_pstar, List.replicate_succ, DirectedProblem.seen, slots_PR]
  simp only [slotsR, if_true]
  rw [if_pos (mem_S_false ρ 0)]
  have e := zpathF ρ (PR ρ).S (mem_S_false ρ) ρ 0 (by omega)
  simp only at e
  have e' : (PR ρ).seen (PR ρ).S (some (false, 0)) (some none) (List.replicate ρ 0) =
      .present (some (false, ⟨0 + ρ, by omega⟩)) := e
  rw [e']
  rfl

theorem mem_R1_false (j : Fin (ρ + 2)) : some (false, j) ∈ R1 ρ := by
  simp [R1, S_PR]

theorem view_A : ((PR ρ).ballView (ρ + 1) (stA ρ)).1 (pstar ρ) = .present := by
  show ((PR ρ).seen (R1 ρ) (some (false, 0)) (some none) (List.ofFn (pstar ρ).2)).forget = _
  rw [ofFn_pstar]
  have e := zpathF ρ (R1 ρ) (mem_R1_false ρ) (ρ + 1) 0 (by omega)
  simp only at e
  have e' : (PR ρ).seen (R1 ρ) (some (false, 0)) (some none) (List.replicate (ρ + 1) 0) =
      .present (some (false, ⟨0 + (ρ + 1), by omega⟩)) := e
  rw [e']
  rfl

theorem view_B : ((PR ρ).ballView (ρ + 1) (stB ρ)).1 (pstar ρ) = .absent := by
  show ((PR ρ).seen (R1 ρ) (some (true, 0)) (some none) (List.ofFn (pstar ρ).2)).forget = _
  rw [ofFn_pstar]
  have e := zpathT ρ ρ 0 (by omega)
  simp only at e
  have e' : (PR ρ).seen (R1 ρ) (some (true, 0)) (some none) (List.replicate (ρ + 1) 0) =
      .absent := e
  rw [e']
  rfl


/-! ## The objective (radius `ρ`, view-blind cores) -/

def ia (ℓ : Letter 2) : ℚ := if ℓ = α then 1 else 0
def ib (ℓ : Letter 2) : ℚ := if ℓ = β then 1 else 0
def sa (ℓ : Letter 2) : ℚ := if ℓ = α ∨ ℓ = β then 1 else 0
def sb (ℓ : Letter 2) : ℚ := if ℓ = α then 1 else if ℓ = β then -1 else 0

def Cm (ℓ : Letter 2) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 0; ia ℓ, 0, 0, 0; ib ℓ, 0, 0, 0; 0, sa ℓ, sb ℓ, 0]

def o : ObjRep 2 ρ := ⟨4, fun _ ℓ => Cm ℓ, ![1, 0, 0, 0], ![0, 0, 0, 1]⟩

theorem vec1 (w : Word 2 1) : (o ρ).vec (PR ρ) 1 w = ![0, ia (w 0), ib (w 0), 0] := by
  have hw : (PR ρ).run (Fin.tail w) = some ⟨(PR ρ).S, (PR ρ).root, none⟩ := by
    rw [word_zero_eq (Fin.tail w)]; exact (PR ρ).run_root
  simp only [ObjRep.vec, hw]
  ext i; fin_cases i <;> simp [o, Cm, Matrix.mulVec, dotProduct] <;> erw [Fin.sum_univ_four] <;> simp

theorem vec2 (w : Word 2 2) :
    (o ρ).vec (PR ρ) 2 w = ![0, 0, 0, sa (w 0) * ia (w 1) + sb (w 0) * ib (w 1)] := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (live1 ρ (Fin.tail w))
  simp only [ObjRep.vec] at *
  rw [hst]
  have h1 := vec1 ρ (Fin.tail w)
  simp only [ObjRep.vec] at h1
  rw [h1]
  ext i; fin_cases i <;> simp [o, Cm, Matrix.mulVec, dotProduct, Fin.tail] <;>
    erw [Fin.sum_univ_four] <;> simp

theorem vec3 (w : Word 2 3) : (o ρ).vec (PR ρ) 3 w = 0 := by
  have h2 := vec2 ρ (Fin.tail w)
  conv_lhs => unfold ObjRep.vec
  split
  · rw [h2]
    ext i; fin_cases i <;> simp [o, Cm, Matrix.mulVec, dotProduct] <;> erw [Fin.sum_univ_four] <;> simp
  · rfl

theorem vec_ge : ∀ (t : ℕ) (w : Word 2 (t + 3)), (o ρ).vec (PR ρ) (t + 3) w = 0
  | 0, w => vec3 ρ w
  | t + 1, w => by
    have ih := vec_ge t (Fin.tail w)
    conv_lhs => unfold ObjRep.vec
    split
    · rw [ih, Matrix.mulVec_zero]
    · rfl

def w2 (x y : Letter 2) : Word 2 2 := ext (ext (hroot 2) x) y

theorem w2_eq_iff (w : Word 2 2) (x y : Letter 2) : w = w2 x y ↔ w 1 = x ∧ w 0 = y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h0⟩
    funext i; fin_cases i
    · simpa [w2, ext] using h0
    · simpa [w2, ext] using h1

theorem wt2_eq (w : Word 2 2) :
    sa (w 0) * ia (w 1) + sb (w 0) * ib (w 1) =
      (if w = w2 α α then 1 else 0) + (if w = w2 α β then 1 else 0) +
        (if w = w2 β α then 1 else 0) - (if w = w2 β β then 1 else 0) := by
  simp only [w2_eq_iff, sa, sb, ia, ib]
  have hab := α_ne_β
  by_cases h0a : w 0 = α <;> by_cases h0b : w 0 = β <;> by_cases h1a : w 1 = α <;>
    by_cases h1b : w 1 = β <;> simp_all

theorem wt2_eqR (w : Word 2 2) :
    ((sa (w 0) * ia (w 1) + sb (w 0) * ib (w 1) : ℚ) : ℝ) =
      (if w = w2 α α then 1 else 0) + (if w = w2 α β then 1 else 0) +
        (if w = w2 β α then 1 else 0) - (if w = w2 β β then 1 else 0) := by
  rw [wt2_eq]
  split_ifs <;> simp

theorem card_S : 3 ≤ (PR ρ).S.card := by
  rw [S_PR, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

theorem val_eq (g : Fn 2) :
    (o ρ).val (PR ρ) g = g 2 (w2 α α) + g 2 (w2 α β) + g 2 (w2 β α) - g 2 (w2 β β) := by
  unfold ObjRep.val
  rw [Finset.sum_eq_single 2]
  · have h2 : ∀ w : Word 2 2, (o ρ).wt (PR ρ) 2 w = sa (w 0) * ia (w 1) + sb (w 0) * ib (w 1) :=
      fun w => by
        rw [ObjRep.wt, vec2]; (simp [o, dotProduct]; erw [Fin.sum_univ_four]; simp)
    simp only [h2, wt2_eqR]
    simp only [add_mul, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  · intro t _ ht
    refine Finset.sum_eq_zero fun w _ => ?_
    have : (o ρ).wt (PR ρ) t w = 0 := by
      rcases t with _ | _ | _ | t
      · (simp [ObjRep.wt, ObjRep.vec, o, dotProduct]; erw [Fin.sum_univ_four]; simp)
      · rw [ObjRep.wt, vec1]; (simp [o, dotProduct]; erw [Fin.sum_univ_four]; simp)
      · exact absurd rfl ht
      · rw [ObjRep.wt, vec_ge]; simp
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_range.2 (by have := card_S ρ; omega)) h

/-! ## Radius-`ρ` readings: `a_0` and `b_0` have the same view, so the value is `≤ 3` -/

theorem localStep_eq {α E : Type} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (M : BallView 2 r → Letter 2 → α → E →L[ℝ] E) (law : BallView 2 r → Letter 2 → α → ℝ)
    {t : ℕ} (w : Word 2 t) (st : WalkState (VV ρ)) (hst : (PR ρ).run w = some st) (ℓ : Letter 2) :
    localStep (PR ρ) r M law w ℓ =
      ∑ a, law ((PR ρ).ballView r st) ℓ a • M ((PR ρ).ballView r st) ℓ a := by
  unfold localStep
  rw [hst]

theorem agg2 {α E : Type} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    (u : E) (M : BallView 2 r → Letter 2 → α → E →L[ℝ] E) (law : BallView 2 r → Letter 2 → α → ℝ)
    (x y : Letter 2) (sx : WalkState (VV ρ))
    (hx : (PR ρ).run (Fin.cons x (hroot 2) : Word 2 1) = some sx) :
    localAgg (PR ρ) r u M law 2 (w2 x y) =
      (∑ a, law ((PR ρ).ballView r sx) y a • M ((PR ρ).ballView r sx) y a)
        ((∑ a, law ((PR ρ).ballView r (st0 ρ)) x a • M ((PR ρ).ballView r (st0 ρ)) x a) u) := by
  simp only [localAgg, w2, ext, Fin.tail_cons, Fin.cons_zero]
  rw [localStep_eq ρ M law _ sx hx, localStep_eq ρ M law _ (st0 ρ) (run_root' ρ)]

theorem hadamard_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {A1 A2 B1 B2 : E →L[ℝ] E} (hA1 : ‖A1‖ ≤ 1) (hA2 : ‖A2‖ ≤ 1)
    (hB1 : ‖B1‖ ≤ 1) (hB2 : ‖B2‖ ≤ 1) :
    |⟪v, A1 (B1 u)⟫ + ⟪v, A2 (B1 u)⟫ + ⟪v, A1 (B2 u)⟫ - ⟪v, A2 (B2 u)⟫| ≤ 3 := by
  set xa := B1 u
  set xb := B2 u
  have e : ⟪v, A1 xa⟫ + ⟪v, A2 xa⟫ + ⟪v, A1 xb⟫ - ⟪v, A2 xb⟫ =
      ⟪v, A1 (xa + xb)⟫ + ⟪v, A2 (xa - xb)⟫ := by
    rw [map_add, map_sub, inner_add_right, inner_sub_right]; ring
  have hT : ∀ (T : E →L[ℝ] E), ‖T‖ ≤ 1 → ∀ y, |⟪v, T y⟫| ≤ ‖y‖ := by
    intro T hT y
    calc |⟪v, T y⟫| ≤ ‖v‖ * ‖T y‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖T‖ * ‖y‖) := mul_le_mul hv (T.le_opNorm y) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖y‖) := by gcongr
      _ = ‖y‖ := by ring
  have hxa : ‖xa‖ ≤ 1 := (B1.le_opNorm u).trans (by nlinarith [norm_nonneg u, norm_nonneg B1])
  have hxb : ‖xb‖ ≤ 1 := (B2.le_opNorm u).trans (by nlinarith [norm_nonneg u, norm_nonneg B2])
  rw [e]
  have h1 := hT A1 hA1 (xa + xb)
  have h2 := hT A2 hA2 (xa - xb)
  have hpar : ‖xa + xb‖ ^ 2 + ‖xa - xb‖ ^ 2 = 2 * ‖xa‖ ^ 2 + 2 * ‖xb‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hP := norm_nonneg (xa + xb)
  have hQ := norm_nonneg (xa - xb)
  have hsq : (‖xa + xb‖ + ‖xa - xb‖) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (‖xa + xb‖ - ‖xa - xb‖), norm_nonneg xa, norm_nonneg xb]
  have hlt : ‖xa + xb‖ + ‖xa - xb‖ ≤ 3 := by nlinarith
  calc |⟪v, A1 (xa + xb)⟫ + ⟪v, A2 (xa - xb)⟫|
      ≤ |⟪v, A1 (xa + xb)⟫| + |⟪v, A2 (xa - xb)⟫| := abs_add_le _ _
    _ ≤ ‖xa + xb‖ + ‖xa - xb‖ := add_le_add h1 h2
    _ ≤ 3 := hlt

/-! ## A radius-`(ρ+1)` reading attaining the value `4` -/

noncomputable def cf (view : BallView 2 (ρ + 1)) (ℓ : Letter 2) : ℝ :=
  if view.1 (pstar ρ) ≠ SlotSeen.present ∧ ℓ = β then -1 else 1

noncomputable def Mf : BallView 2 (ρ + 1) → Letter 2 → Unit → ℝ →L[ℝ] ℝ :=
  fun view ℓ _ => cf ρ view ℓ • ContinuousLinearMap.id ℝ ℝ

def lawf : BallView 2 (ρ + 1) → Letter 2 → Unit → ℝ := fun _ _ _ => 1

noncomputable def gf : Fn 2 := fun t w => ⟪(1 : ℝ), localAgg (PR ρ) (ρ + 1) (1 : ℝ) (Mf ρ) (lawf ρ) t w⟫

theorem gf_reading : IsContactReading (PR ρ) (gf ρ) := by
  refine ⟨ρ + 1, Unit, ℝ, inferInstance, inferInstance, inferInstance, 1, 1, Mf ρ, lawf ρ, by simp,
    by simp, fun view ℓ a => ?_, fun view ℓ => ⟨fun a => zero_le_one, by simp [lawf]⟩,
    fun t w => rfl⟩
  have hc : ‖cf ρ view ℓ‖ = 1 := by unfold cf; split_ifs <;> simp
  show ‖cf ρ view ℓ • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [show (cf ρ view ℓ • ContinuousLinearMap.id ℝ ℝ) x = cf ρ view ℓ • x from rfl, norm_smul, hc,
    one_mul]

theorem gf_w2 (x y : Letter 2) (sx : WalkState (VV ρ))
    (hx : (PR ρ).run (Fin.cons x (hroot 2) : Word 2 1) = some sx) :
    gf ρ 2 (w2 x y) = cf ρ ((PR ρ).ballView (ρ + 1) sx) y * cf ρ ((PR ρ).ballView (ρ + 1) (st0 ρ)) x := by
  simp only [gf]
  rw [agg2 ρ _ _ _ x y sx hx]
  simp [Mf, lawf]

theorem val_gf : (o ρ).val (PR ρ) (gf ρ) = 4 := by
  rw [val_eq, gf_w2 ρ _ _ _ (run_α ρ), gf_w2 ρ _ _ _ (run_α ρ), gf_w2 ρ _ _ _ (run_β ρ),
    gf_w2 ρ _ _ _ (run_β ρ)]
  have hab := α_ne_β
  simp [cf, view_root, view_A, view_B, hab]
  norm_num


/-- **Every radius-`ρ` contact reading has Hadamard value `≤ 3` in modulus** on `PR ρ`. -/
theorem reading_bound {g : Fn 2} (hg : IsContactReadingAt (PR ρ) ρ g) :
    |g 2 (w2 α α) + g 2 (w2 α β) + g 2 (w2 β α) - g 2 (w2 β β)| ≤ 3 := by
  obtain ⟨A, E, hA, hE, hI, u, v, M, law, hu, hv, hM, hlaw, hge⟩ := hg
  have hS : ∀ {t : ℕ} (w : Word 2 t) (st : WalkState (VV ρ)) (hst : (PR ρ).run w = some st) ℓ,
      ‖∑ a, law ((PR ρ).ballView ρ st) ℓ a • M ((PR ρ).ballView ρ st) ℓ a‖ ≤ 1 := by
    intro t w st hst ℓ
    rw [← localStep_eq ρ M law w st hst ℓ]
    exact localStep_norm_le (PR ρ) ρ hM hlaw _ ℓ
  rw [hge, hge, hge, hge, agg2 ρ _ _ _ α α _ (run_α ρ), agg2 ρ _ _ _ α β _ (run_α ρ),
    agg2 ρ _ _ _ β α _ (run_β ρ), agg2 ρ _ _ _ β β _ (run_β ρ), ← view_AB ρ]
  exact hadamard_bound hu hv (hS _ _ (run_α ρ) α) (hS _ _ (run_α ρ) β)
    (hS _ _ (run_root' ρ) α) (hS _ _ (run_root' ρ) β)

/-- On the radius-`ρ` unit gauge ball the Hadamard objective is `≤ 3`. -/
theorem val_le_three {g : Fn 2} (hg : InGaugeAt (PR ρ) ρ 1 g) : (o ρ).val (PR ρ) g ≤ 3 := by
  obtain ⟨ι, _, c, gs, hc, hgs, hge⟩ := hg
  rw [val_eq, hge, hge, hge, hge]
  have e : ∑ i, c i * gs i 2 (w2 α α) + ∑ i, c i * gs i 2 (w2 α β) +
      ∑ i, c i * gs i 2 (w2 β α) - ∑ i, c i * gs i 2 (w2 β β) =
      ∑ i, c i * (gs i 2 (w2 α α) + gs i 2 (w2 α β) + gs i 2 (w2 β α) - gs i 2 (w2 β β)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e]
  calc ∑ i, c i * (gs i 2 (w2 α α) + gs i 2 (w2 α β) + gs i 2 (w2 β α) - gs i 2 (w2 β β))
      ≤ ∑ i, |c i| * 3 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (reading_bound ρ (hgs i)) (abs_nonneg _)
    _ = (∑ i, |c i|) * 3 := by rw [Finset.sum_mul]
    _ ≤ 1 * 3 := mul_le_mul_of_nonneg_right hc (by norm_num)
    _ = 3 := by norm_num

/-- **The optimum over the radius-`ρ` ball is `≤ 3`.** -/
theorem optAt_le_three : (o ρ).optAt (PR ρ) ρ ≤ 3 := by
  unfold ObjRep.optAt
  refine csSup_le (Set.Nonempty.image _ ⟨fun _ _ => 0, (inGaugeAt_zero (PR ρ) ρ).mono zero_le_one⟩) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact val_le_three ρ hg

/-- The previous (all-radius) optimum. -/
noncomputable def optAll {V : Type*} [DecidableEq V] {d ρo : ℕ} (P : DirectedProblem V d)
    (ob : ObjRep d ρo) : ℝ :=
  sSup (ob.val P '' {g | InGauge P 1 g})

/-- **The all-radius optimum is `≥ 4`** (a radius-`(ρ+1)` reading attains `4`). -/
theorem four_le_optAll : 4 ≤ optAll (PR ρ) (o ρ) := by
  rw [← val_gf ρ]
  refine le_csSup ?_ ⟨gf ρ, (gf_reading ρ).inGauge_one, rfl⟩
  refine ⟨∑ t ∈ Finset.range (PR ρ).S.card, ∑ w : Word 2 t, |((o ρ).wt (PR ρ) t w : ℝ)|, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => ?_
  calc ((o ρ).wt (PR ρ) t w : ℝ) * g t w ≤ |((o ρ).wt (PR ρ) t w : ℝ) * g t w| := le_abs_self _
    _ = |((o ρ).wt (PR ρ) t w : ℝ)| * |g t w| := abs_mul _ _
    _ ≤ |((o ρ).wt (PR ρ) t w : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left (hg.abs_le t w) (abs_nonneg _)
    _ = _ := mul_one _

/-- The previous form of LIN-ORACLE: optimum over the **all-radius** ball. -/
def LinOracleSpecAll {d ρ k ρo : ℕ} (linOracle : LinOracleProc d ρ k ρo) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ob : ObjRep d ρo)
    (η₀ : ℚ), 0 < η₀ →
      (linOracle V P ob η₀).Admissible ∧ (linOracle V P ob η₀).gauge ≤ 1 ∧
      optAll P ob - η₀ ≤ ob.val P ((linOracle V P ob η₀).eval P) ∧
      (linOracle V P ob η₀).size ≤ (Fintype.card V + ob.size + ⌈η₀⁻¹⌉₊ + 2) ^ C

/-- **The all-radius linear-oracle spec is unsatisfiable** for every table shape (review finding,
restated): outputs lie in the radius-`ρ` ball (AlgRep (a)), where the objective is `≤ 3`, while the
all-radius optimum is `≥ 4`. -/
theorem not_linOracleSpecAll (k : ℕ) (linOracle : LinOracleProc 2 ρ k ρ) :
    ¬ LinOracleSpecAll linOracle := by
  rintro ⟨C, hC⟩
  obtain ⟨ha, hg, hopt, -⟩ := hC (VV ρ) (PR ρ) (o ρ) (1 / 2) (by norm_num)
  have h4 := four_le_optAll ρ
  have h3 := val_le_three ρ ((linOracle (VV ρ) (PR ρ) (o ρ) (1 / 2)).inGaugeAt_eval (PR ρ) ha
    (by exact_mod_cast hg))
  have : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [this] at hopt
  linarith

/-- On the same instance, the revised optimum is strictly below the all-radius one. -/
theorem optAt_lt_optAll : (o ρ).optAt (PR ρ) ρ < optAll (PR ρ) (o ρ) := by
  have := optAt_le_three ρ
  have := four_le_optAll ρ
  linarith

end CritFPTAS.AlgVac
