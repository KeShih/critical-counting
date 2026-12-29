import CriticalCounting.Walks.HardCore.Moments

/-!
# Walks/HardCore/SampleRun: a computable directed query, the nominal chain, suffixes

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3
("Histories") and §3.1 ("Computing the sample", `paper/critical-counting-walks.tex` l. 252–270):

> The nominal chain chooses a uniform nonreverse slot, ignoring earlier deletions. A missing slot
> goes to a dummy. A history is live until a missing or erased arrival.

> Here is the vector used at depth `s ≤ t` for a live prefix `P` ending at the fixed dart. Let
> `D_P` contain the initial predecessor and all erasures through the departure just before `s`.
> Use the nominal random suffix from the current dart through time `t`. …
> 1. the suffix makes all its moves and no later arrival is in `D_P`,
> 2. the requested final slots in `I` exist and their endpoints avoid `D_P`.

> For any test product including liveness, take `R` to be its prescribed prefix positions. The
> untested conditions involve only the current dart and suffix. These include all conflicts
> caused by departures at or after `s`, since the slot order is fixed independently of deletions.

This file provides the combinatorial infrastructure for the sample (`SampleGram`, `SampleFactor`,
`SampleAlgo`, `SampleMain`).

## Computable directed query

`PortNumbering.backPort` (`HardCore/History.lean`) is defined by `Classical.choose`, so
`PortNumbering.runF` and `Hist.dart` are not computable.  We define

* `bport P u x`: the *first* port of `u` carrying `x` (computable);
* `nomC`, `childC`, `runC`, `muC`, `dartC`, `agreeC`, `stepC`, `walkC`: computable copies of the
  nominal move, the child, `runF`, `Hist.mu`, `Hist.dart`, `agree`, and the nominal walk avoiding
  a set;
* under `PortInj P` (distinct ports of a vertex carry distinct neighbours; the same proposition as
  `PortNumbering.PortInj` of `HardCore/Seeds/Nominal.lean`) they agree with the noncomputable
  versions: `bport_eq`, `nomC_eq`, `childC_eq`, `runC_eq`, `muC_eq`, `dartC_eq`, `agreeC_eq`,
  `walkC_eq`.

## Nominal chain and masking

* `nom P a k`: the nominal move from the dart `a = (x, inc)` through slot `k` (to `none`, the
  dummy, if the slot is missing); `stepS P S k e`: the same move, killed if the arrival is not in
  `S`; `walkS P S a r ω`: the nominal walk along the slot word `ω` killed at the first arrival
  outside `S` (the paper's `A(D)` with `D` the complement of `S`).
* `maskS S st = (S ∩ st.S, st.x, st.inc)` and `runF_mask`: running from the masked state is
  running from `st` and additionally requiring all arrivals in `S`.  Taking `st` with alive set
  `univ` separates the conflicts of a suffix with the prefix (arrivals in `D_P`) from the conflicts
  of the suffix with itself (`runF_eq_mask_univ`, `isSome_runF_iff`).

## Concatenation

* `cat w ω h : Word d t` (`h : s + r = t`) is the word `w` followed by the suffix `ω`;
  `runF_cat`: the run along `cat w ω` is the run along `w` followed by the run along `ω` from the
  reached state; `dart_cat_of_le`, `dart_cat_of_ge`, `snoc_cat`, `cat_cons`.
* `sufE h F w = ∑_ω d^{-r} F(cat w ω)`: the expectation of `F` over the nominal (uniform) suffix;
  `sufE_succ`: one step of the suffix splits off.

## Deviations

* Darts are pairs (vertex, incoming port).  The algorithm computes incoming ports with `bport`;
  agreement with the paper's process (`runF`) is proved under `PortInj P`.
* The paper's forbidden set `D_P` is encoded by its complement, the alive set `S` of the reached
  state (it contains the initial predecessor and all earlier fixed deletions, which are outside
  the initial alive set); `D' = D_P ∪ D_{P'}` becomes `S_P ∩ S_{P'}`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Injective port numbering: distinct ports of a vertex carry distinct neighbours (literally the
proposition `PortNumbering.PortInj` of `HardCore/Seeds/Nominal.lean`). -/
def PortInj (P : PortNumbering G d) : Prop :=
  ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j

namespace Sample

variable (P : PortNumbering G d)

/-! ### Computable back ports, children and runs -/

/-- The first port of `u` carrying `x` (`0` if there is none). -/
def bport (u x : V) : Fin (d + 1) :=
  ((List.finRange (d + 1)).find? fun i => P.nbr u i = some x).getD 0

lemma bport_eq (hP : PortInj P) (u x : V) : bport P u x = P.backPort u x := by
  classical
  by_cases h : ∃ i, P.nbr u i = some x
  · have h1 := P.nbr_backPort h
    obtain ⟨i, hi⟩ := h
    have hf : ((List.finRange (d + 1)).find? fun i => P.nbr u i = some x).isSome := by
      rw [List.find?_isSome]
      exact ⟨i, List.mem_finRange i, by simpa using hi⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hf
    have hj' : P.nbr u j = some x := by simpa using List.find?_some hj
    rw [bport, hj, Option.getD_some]
    exact hP u j _ x hj' h1
  · have hn : ((List.finRange (d + 1)).find? fun i => P.nbr u i = some x) = none := by
      rw [List.find?_eq_none]
      intro i _ hi
      exact h ⟨i, by simpa using hi⟩
    rw [bport, hn, Option.getD_none]
    unfold PortNumbering.backPort
    rw [dif_neg h]

/-- The nominal move from the dart `a` through nonreverse slot `k` (`none`: missing slot). -/
noncomputable def nom (a : Dart V d) (k : Fin d) : Option (Dart V d) :=
  (P.nbr a.1 (a.2.succAbove k)).map fun u => (u, P.backPort u a.1)

/-- Computable nominal move. -/
def nomC (a : Dart V d) (k : Fin d) : Option (Dart V d) :=
  (P.nbr a.1 (a.2.succAbove k)).map fun u => (u, bport P u a.1)

lemma nomC_eq (hP : PortInj P) : nomC P = nom P := by
  funext a k
  simp [nomC, nom, bport_eq P hP]

/-- Computable child. -/
def childC (st : HState V d) (k : Fin d) : Option (HState V d) :=
  (P.slotNbr st k).bind fun u =>
    if u ∈ P.childSet st k then some ⟨P.childSet st k, u, bport P u st.x⟩ else none

lemma childC_eq (hP : PortInj P) : childC P = P.child := by
  funext st k
  simp [childC, PortNumbering.child, bport_eq P hP]

/-- Computable run along a slot word. -/
def runC (st : HState V d) : (t : ℕ) → Word d t → Option (HState V d)
  | 0, _ => some st
  | t + 1, w => (runC st t (Fin.init w)).bind fun st' => childC P st' (w (Fin.last t))

lemma runC_eq (hP : PortInj P) (st : HState V d) : ∀ t (w : Word d t), runC P st t w = P.runF st t w
  | 0, _ => rfl
  | t + 1, w => by
    simp only [runC, PortNumbering.runF, runC_eq hP st t, childC_eq P hP]

/-- Computable live law `µ_t` (rational): `d^{-t}` on live words. -/
def muC (st : HState V d) (t : ℕ) (w : Word d t) : ℚ :=
  if (runC P st t w).isSome then ((d : ℚ)⁻¹) ^ t else 0

lemma muC_eq (hP : PortInj P) (st : HState V d) (t : ℕ) (w : Word d t) :
    (muC P st t w : ℝ) = Hist.mu P st t w := by
  unfold muC Hist.mu
  rw [runC_eq P hP]
  split_ifs <;> push_cast <;> rfl

/-- Computable darts. -/
def dartC (st : HState V d) {t : ℕ} (w : Word d t) (j : Fin (t + 1)) : Option (Dart V d) :=
  (runC P st j (pre w j (Nat.lt_succ_iff.mp j.isLt))).map fun st' => (st'.x, st'.inc)

lemma dartC_eq (hP : PortInj P) (st : HState V d) {t : ℕ} (w : Word d t) (j : Fin (t + 1)) :
    dartC P st w j = Hist.dart P st w j := by
  simp [dartC, Hist.dart, runC_eq P hP]

/-- Computable number of agreeing positions. -/
def agreeC (st : HState V d) {t : ℕ} (w w' : Word d t) : ℕ :=
  #{j : Fin (t + 1) | (dartC P st w j).isSome ∧ dartC P st w j = dartC P st w' j}

lemma agreeC_eq (hP : PortInj P) (st : HState V d) {t : ℕ} (w w' : Word d t) :
    agreeC P st w w' = #(agree P st w w') := by
  simp [agreeC, agree, dartC_eq P hP]

/-! ### The nominal walk avoiding a set -/

/-- The nominal move, killed if the arrival is outside `S`. -/
noncomputable def stepS (S : Finset V) (k : Fin d) (e : Dart V d) : Option (Dart V d) :=
  (nom P e k).bind fun c => if c.1 ∈ S then some c else none

/-- The nominal walk from `a` along `ω`, killed at a missing move or an arrival outside `S`. -/
noncomputable def walkS (S : Finset V) (a : Dart V d) : (r : ℕ) → Word d r → Option (Dart V d)
  | 0, _ => some a
  | r + 1, ω => (walkS S a r (Fin.init ω)).bind (stepS P S (ω (Fin.last r)))

/-- Computable `stepS`. -/
def stepC (S : Finset V) (k : Fin d) (e : Dart V d) : Option (Dart V d) :=
  (nomC P e k).bind fun c => if c.1 ∈ S then some c else none

/-- Computable `walkS`. -/
def walkC (S : Finset V) (a : Dart V d) : (r : ℕ) → Word d r → Option (Dart V d)
  | 0, _ => some a
  | r + 1, ω => (walkC S a r (Fin.init ω)).bind (stepC P S (ω (Fin.last r)))

lemma stepC_eq (hP : PortInj P) : stepC P = stepS P := by
  funext S k e
  simp [stepC, stepS, nomC_eq P hP]

lemma walkC_eq (hP : PortInj P) (S : Finset V) (a : Dart V d) :
    ∀ r (ω : Word d r), walkC P S a r ω = walkS P S a r ω
  | 0, _ => rfl
  | r + 1, ω => by simp only [walkC, walkS, walkC_eq hP S a r, stepC_eq P hP]

lemma walkS_snoc (S : Finset V) (a : Dart V d) (r : ℕ) (ω : Word d r) (k : Fin d) :
    walkS P S a (r + 1) (Fin.snoc ω k) = (walkS P S a r ω).bind (stepS P S k) := by
  simp [walkS, Fin.init_snoc, Fin.snoc_last]

lemma stepS_univ (k : Fin d) (e : Dart V d) : stepS P univ k e = nom P e k := by
  simp [stepS]

lemma stepS_inter (S S' : Finset V) (k : Fin d) (e : Dart V d) :
    stepS P (S ∩ S') k e = (stepS P S k e).bind fun c => if c.1 ∈ S' then some c else none := by
  unfold stepS
  rcases nom P e k with _ | c
  · rfl
  · by_cases h1 : c.1 ∈ S <;> by_cases h2 : c.1 ∈ S' <;> simp [h1, h2]

lemma stepS_eq_some {S : Finset V} {k : Fin d} {e c : Dart V d} (h : stepS P S k e = some c) :
    nom P e k = some c ∧ c.1 ∈ S := by
  unfold stepS at h
  rcases h1 : nom P e k with _ | c'
  · rw [h1] at h; cases h
  · rw [h1] at h
    simp only [Option.bind_some] at h
    split_ifs at h with h2
    · cases h; exact ⟨rfl, h2⟩

/-- A walk avoiding a set is the walk avoiding nothing (the nominal walk), when it survives. -/
lemma walkS_univ_of_eq_some {S : Finset V} {a : Dart V d} :
    ∀ {r} {ω : Word d r} {e}, walkS P S a r ω = some e → walkS P univ a r ω = some e
  | 0, _, _, h => h
  | r + 1, ω, e, h => by
    simp only [walkS] at h ⊢
    rcases h1 : walkS P S a r (Fin.init ω) with _ | e'
    · rw [h1] at h; cases h
    · rw [h1] at h
      rw [walkS_univ_of_eq_some h1, Option.bind_some, stepS_univ]
      exact (stepS_eq_some P h).1

lemma walkS_inter (S S' : Finset V) (a : Dart V d) :
    ∀ r (ω : Word d r), walkS P (S ∩ S') a r ω
      = (walkS P S a r ω).bind fun e => if (walkS P S' a r ω).isSome then some e else none
  | 0, _ => by simp [walkS]
  | r + 1, ω => by
    simp only [walkS]
    rw [walkS_inter S S' a r (Fin.init ω)]
    rcases h1 : walkS P S a r (Fin.init ω) with _ | e1
    · simp
    · simp only [Option.bind_some]
      obtain ⟨o, h2⟩ : ∃ o, walkS P S' a r (Fin.init ω) = o := ⟨_, rfl⟩
      rcases o with _ | e2
      · simp [h2]
      · have he : e1 = e2 := by
          have := (walkS_univ_of_eq_some P h1).symm.trans (walkS_univ_of_eq_some P h2)
          exact Option.some_injective _ this
        subst he
        simp only [h2, Option.isSome_some, if_true, Option.bind_some]
        rw [stepS_inter]
        rcases h3 : stepS P S (ω (Fin.last r)) e1 with _ | c
        · simp
        · have hc := (stepS_eq_some P h3).1
          simp only [Option.bind_some]
          unfold stepS
          rw [hc]
          by_cases h4 : c.1 ∈ S' <;> simp [h4]

/-! ### Children and runs follow the nominal chain -/

lemma child_eq_some_nom {st c : HState V d} {k : Fin d} (h : P.child st k = some c) :
    nom P (st.x, st.inc) k = some (c.x, c.inc) := by
  unfold PortNumbering.child at h
  unfold nom
  rcases hu : P.slotNbr st k with _ | u
  · rw [hu] at h; cases h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    split_ifs at h
    · cases h
      unfold PortNumbering.slotNbr at hu
      simp [hu]

lemma child_eq_none_of_nom {st : HState V d} {k : Fin d} (h : nom P (st.x, st.inc) k = none) :
    P.child st k = none := by
  unfold nom at h
  unfold PortNumbering.child PortNumbering.slotNbr
  simp only [Option.map_eq_none_iff] at h
  rw [h]; rfl

/-- A live run ends at the dart of the nominal walk. -/
lemma runF_walkS_univ {st : HState V d} :
    ∀ {r} {ω : Word d r} {st'}, P.runF st r ω = some st' →
      walkS P univ (st.x, st.inc) r ω = some (st'.x, st'.inc)
  | 0, _, st', h => by cases h; rfl
  | r + 1, ω, st', h => by
    simp only [PortNumbering.runF] at h
    simp only [walkS]
    rcases h1 : P.runF st r (Fin.init ω) with _ | st1
    · rw [h1] at h; cases h
    · rw [h1] at h
      rw [runF_walkS_univ h1, Option.bind_some, stepS_univ]
      exact child_eq_some_nom P h

/-! ### Masking -/

/-- Restrict the alive set of a state to `S`. -/
def maskS (S : Finset V) (st : HState V d) : HState V d := ⟨S ∩ st.S, st.x, st.inc⟩

@[simp] lemma maskS_x (S : Finset V) (st : HState V d) : (maskS S st).x = st.x := rfl
@[simp] lemma maskS_inc (S : Finset V) (st : HState V d) : (maskS S st).inc = st.inc := rfl
@[simp] lemma maskS_S (S : Finset V) (st : HState V d) : (maskS S st).S = S ∩ st.S := rfl

lemma childSet_maskS (S : Finset V) (st : HState V d) (k : Fin d) :
    P.childSet (maskS S st) k = S ∩ P.childSet st k := by
  have hs : P.slots (maskS S st) = P.slots st := rfl
  unfold PortNumbering.childSet
  rw [hs]
  ext y
  simp only [maskS_S, maskS_x, mem_sdiff, mem_erase, mem_inter]
  tauto

lemma child_maskS (S : Finset V) (st : HState V d) (k : Fin d) :
    P.child (maskS S st) k = (P.child st k).bind fun c =>
      if (stepS P S k (st.x, st.inc)).isSome then some (maskS S c) else none := by
  unfold PortNumbering.child stepS nom
  rw [childSet_maskS]
  have hsl : P.slotNbr (maskS S st) k = P.slotNbr st k := rfl
  rw [hsl]
  unfold PortNumbering.slotNbr
  rcases hu : P.nbr st.x (st.inc.succAbove k) with _ | u
  · simp
  · simp only [Option.bind_some, Option.map_some, maskS_x, mem_inter]
    by_cases h1 : u ∈ P.childSet st k <;> by_cases h2 : u ∈ S <;> simp [h1, h2, maskS]

/-- **Masking.** Running from the masked state = running from `st` and requiring every arrival of
the nominal walk to lie in `S`. -/
theorem runF_maskS (S : Finset V) (st : HState V d) : ∀ (r : ℕ) (ω : Word d r),
    P.runF (maskS S st) r ω = (P.runF st r ω).bind fun st' =>
      if (walkS P S (st.x, st.inc) r ω).isSome then some (maskS S st') else none
  | 0, ω => by simp [PortNumbering.runF, walkS]
  | r + 1, ω => by
    simp only [PortNumbering.runF, walkS]
    rw [runF_maskS S st r (Fin.init ω)]
    rcases h1 : P.runF st r (Fin.init ω) with _ | st1
    · simp
    · simp only [Option.bind_some]
      obtain ⟨o, h2⟩ : ∃ o, walkS P S (st.x, st.inc) r (Fin.init ω) = o := ⟨_, rfl⟩
      rcases o with _ | e
      · simp [h2]
      · have he : e = (st1.x, st1.inc) := by
          have := (walkS_univ_of_eq_some P h2).symm.trans (runF_walkS_univ P h1)
          exact Option.some_injective _ this
        subst he
        simp only [h2, Option.isSome_some, if_true, Option.bind_some]
        rw [child_maskS]

/-- The state with all vertices alive at the dart `a`. -/
def univSt (a : Dart V d) : HState V d := ⟨univ, a.1, a.2⟩

lemma maskS_univSt (st : HState V d) : maskS st.S (univSt (st.x, st.inc)) = st := by
  simp [maskS, univSt]

/-- The run from `st` is the run from the same dart with everything alive, killed at the first
arrival outside `st.S`. -/
theorem runF_eq_mask_univ (st : HState V d) (r : ℕ) (ω : Word d r) :
    P.runF st r ω = (P.runF (univSt (st.x, st.inc)) r ω).bind fun st' =>
      if (walkS P st.S (st.x, st.inc) r ω).isSome then some (maskS st.S st') else none := by
  conv_lhs => rw [← maskS_univSt st]
  rw [runF_maskS]
  rfl

theorem isSome_runF_iff (st : HState V d) (r : ℕ) (ω : Word d r) :
    (P.runF st r ω).isSome ↔
      (P.runF (univSt (st.x, st.inc)) r ω).isSome ∧ (walkS P st.S (st.x, st.inc) r ω).isSome := by
  rw [runF_eq_mask_univ]
  rcases P.runF (univSt (st.x, st.inc)) r ω with _ | st' <;>
    rcases walkS P st.S (st.x, st.inc) r ω with _ | e <;> simp

/-! ### Concatenation of words -/

/-- The word `w` followed by the suffix `ω`. -/
def cat {s r t : ℕ} (w : Word d s) (ω : Word d r) (_h : s + r = t) : Word d t :=
  fun i => if hi : (i : ℕ) < s then w ⟨i, hi⟩ else ω ⟨i - s, by have := i.isLt; omega⟩

lemma cat_zero {s : ℕ} (w : Word d s) (ω : Word d 0) : cat w ω (Nat.add_zero s) = w := by
  funext i
  simp [cat, i.isLt]

lemma cat_of_zero {r : ℕ} (w : Word d 0) (ω : Word d r) : cat w ω (Nat.zero_add r) = ω := by
  funext i
  simp [cat]

lemma cat_succ {s r : ℕ} (w : Word d s) (ω : Word d (r + 1)) :
    (cat w ω (rfl : s + (r + 1) = s + (r + 1)) : Word d (s + r + 1))
      = Fin.snoc (cat w (Fin.init ω) (rfl : s + r = s + r) : Word d (s + r)) (ω (Fin.last r)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    simp only [cat, Fin.val_last]
    rw [dif_neg (by omega)]
    congr 1
    ext; simp
  · rw [Fin.snoc_castSucc]
    simp only [cat, Fin.val_castSucc, Fin.init]
    split_ifs <;> rfl

theorem runF_cat (s0 : HState V d) {s : ℕ} (w : Word d s) :
    ∀ (r t : ℕ) (ω : Word d r) (h : s + r = t),
      P.runF s0 t (cat w ω h) = (P.runF s0 s w).bind fun st => P.runF st r ω
  | 0, t, ω, h => by
    subst h
    rw [cat_zero]
    cases P.runF s0 s w <;> rfl
  | r + 1, t, ω, h => by
    subst h
    show P.runF s0 (s + r + 1) (cat w ω rfl) = _
    rw [cat_succ, PortNumbering.runF_snoc, runF_cat s0 w r (s + r) (Fin.init ω) rfl,
      Option.bind_assoc]
    rfl

lemma pre_cat_of_le {s r t : ℕ} (w : Word d s) (ω : Word d r) (h : s + r = t) (j : ℕ)
    (hj : j ≤ t) (hjs : j ≤ s) : pre (cat w ω h) j hj = pre w j hjs := by
  funext i
  simp only [pre, cat, Fin.val_castLE]
  rw [dif_pos (by omega)]
  rfl

lemma pre_cat_of_ge {s r t : ℕ} (w : Word d s) (ω : Word d r) (h : s + r = t) (j : ℕ)
    (hj : j ≤ t) (hjs : s ≤ j) :
    pre (cat w ω h) j hj = cat w (pre ω (j - s) (by omega)) (by omega : s + (j - s) = j) := by
  funext i
  simp only [pre, cat, Fin.val_castLE]
  split_ifs <;> rfl

lemma dart_cat_of_le (s0 : HState V d) {s r t : ℕ} (w : Word d s) (ω : Word d r) (h : s + r = t)
    (j : Fin (t + 1)) (hjs : (j : ℕ) ≤ s) :
    Hist.dart P s0 (cat w ω h) j = Hist.dart P s0 w ⟨j, by omega⟩ := by
  unfold Hist.dart
  rw [pre_cat_of_le w ω h j _ hjs]

lemma dart_cat_of_ge (s0 : HState V d) {s r t : ℕ} (w : Word d s) (ω : Word d r) (h : s + r = t)
    (j : Fin (t + 1)) (hjs : s ≤ (j : ℕ)) :
    Hist.dart P s0 (cat w ω h) j
      = (P.runF s0 s w).bind fun st => Hist.dart P st ω ⟨j - s, by omega⟩ := by
  unfold Hist.dart
  rw [pre_cat_of_ge w ω h j _ hjs, runF_cat]
  cases P.runF s0 s w <;> simp

lemma snoc_cat {s r t : ℕ} (w : Word d s) (ω : Word d r) (h : s + r = t) (i : Fin d) :
    (Fin.snoc (cat w ω h) i : Word d (t + 1))
      = cat w (Fin.snoc ω i : Word d (r + 1)) (by omega) := by
  subst h
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last]
    simp only [cat, Fin.val_last]
    rw [dif_neg (by omega)]
    have : (⟨s + r - s, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
    rw [this, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    simp only [cat, Fin.val_castSucc]
    split_ifs with h1
    · rfl
    · have : (⟨j - s, by omega⟩ : Fin (r + 1)) = (⟨j - s, by omega⟩ : Fin r).castSucc := rfl
      rw [this, Fin.snoc_castSucc]

lemma cat_cons {s r t : ℕ} (w : Word d s) (k : Fin d) (ω : Word d r) (h : s + (r + 1) = t) :
    cat w (Fin.cons k ω : Word d (r + 1)) h
      = cat (Fin.snoc w k : Word d (s + 1)) ω (by omega) := by
  funext i
  simp only [cat]
  by_cases h1 : (i : ℕ) < s
  · rw [dif_pos h1, dif_pos (by omega)]
    have : (⟨i, by omega⟩ : Fin (s + 1)) = (⟨i, h1⟩ : Fin s).castSucc := rfl
    rw [this, Fin.snoc_castSucc]
  · rw [dif_neg h1]
    by_cases h2 : (i : ℕ) = s
    · rw [dif_pos (by omega)]
      have e1 : (⟨i - s, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp; omega
      have e2 : (⟨i, by omega⟩ : Fin (s + 1)) = Fin.last s := by ext; simp; omega
      rw [e1, e2, Fin.cons_zero, Fin.snoc_last]
    · rw [dif_neg (by omega)]
      have e1 : (⟨i - s, by omega⟩ : Fin (r + 1)) = (⟨i - (s + 1), by omega⟩ : Fin r).succ := by
        ext; simp; omega
      rw [e1, Fin.cons_succ]

/-! ### Sums over suffixes -/

lemma sum_word_cons {M : Type*} [AddCommMonoid M] {r : ℕ} (f : Word d (r + 1) → M) :
    ∑ ω, f ω = ∑ k : Fin d, ∑ ω' : Word d r, f (Fin.cons k ω') := by
  rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The expectation of `F` over the uniform suffix of length `r` after `w`. -/
noncomputable def sufE {s r t : ℕ} (h : s + r = t) (F : Word d t → ℝ) (w : Word d s) : ℝ :=
  ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * F (cat w ω h)

lemma sufE_succ {s r t : ℕ} (h : s + (r + 1) = t) (F : Word d t → ℝ) (w : Word d s) :
    sufE h F w = (d : ℝ)⁻¹ * ∑ k : Fin d, sufE (by omega : (s + 1) + r = t) F (Fin.snoc w k) := by
  unfold sufE
  rw [sum_word_cons, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [cat_cons, pow_succ]
  ring

lemma sufE_eq {s r r' t : ℕ} (h : s + r = t) (h' : (s + 1) + r' = t) (hr : r = r' + 1)
    (F : Word d t → ℝ) (w : Word d s) :
    sufE h F w = (d : ℝ)⁻¹ * ∑ k : Fin d, sufE h' F (Fin.snoc w k) := by
  subst hr
  exact sufE_succ h F w

lemma sufE_zero {s : ℕ} (F : Word d s → ℝ) (w : Word d s) :
    sufE (Nat.add_zero s) F w = F w := by
  unfold sufE
  rw [Fintype.sum_unique, pow_zero, one_mul, cat_zero]

lemma sufE_of_zero {r : ℕ} (F : Word d r → ℝ) (w : Word d 0) :
    sufE (Nat.zero_add r) F w = ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * F ω := by
  unfold sufE
  simp only [cat_of_zero]

end Sample

end CriticalCounting.Walks.HardCore
