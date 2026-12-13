import CriticalCounting.HardCore.Seeds.Dyadic
import CriticalCounting.HardCore.Main
import Mathlib.Data.Nat.Log

/-!
# The nominal Markov path of directed histories and its seed generation

Paper, §2: "At each step choose uniformly one of the `d` ordered nonreverse slots, including
missing slots. Erase the departing vertex and all earlier physical neighbors. A missing edge or
an unavailable arrival kills the history. The nominal Markov path ignores erasures and uses a
cemetery for missing edges." ... "For each time `t` generate the nominal path by independent
seeds: pad by deterministic stays to a power of two, draw the endpoint, then recursively draw
midpoints given interval endpoints. Quantile partitions refined over all possible endpoint pairs
give polynomial-size rational alphabets by Markov transition powers."

## The nominal chain (deliverable (a))

* `NState V d = Option (V × Fin (d+1))`: a dart (current vertex, incoming port) or the cemetery
  `none`.  `nomMove q k`: the move through nonreverse slot `k` — to the dart
  `(u, backPort u x)` if the slot carries the neighbour `u`, to the cemetery if the slot is
  missing; the cemetery is absorbing.  Erasures are ignored.
* `nomStep q q' = #{k | nomMove q k = q'} / d`: uniform slot choice; `nomKer t`: its `t`-step
  kernels (`Seeds.kprod`); `nomLaw q0 t p = [p 0 = q0] ∏_{i<t} nomStep(p i, p (i+1))`.
* `word_nomPath_law`: the nominal path of a uniform padded slot word (the records `Rec H d` of
  `Main.lean`) has law `nomLaw`.
* `runF_nomRun`, `nomPathRec_of_recState`: while a directed history is alive, its darts are the
  nominal states (the nominal path "ignores erasures").

## Seeds (deliverable (b))

* `padQ t`: the nominal kernel for steps `< t`, deterministic stays afterwards; `padExp t`: the
  least `m` with `t ≤ 2^m`.  `NomSeeds q0 t`, `nomSeedLaw q0 t`, `nomDecode q0 t` instantiate the
  dyadic construction of `Dyadic.lean` (endpoint law: `kprod_padQ_eq_nomKer`, the `t`-th
  transition power of the nominal kernel).
* `seed_nomPath_law` (**main theorem**): the pushforward of the product seed law under decoding
  is the nominal path law on `[0, t]`.
* `seed_eq_word`, `pexp_nomDecode_eq_words`: seeds and uniform slot words give the same law of
  the nominal path on `[0, t]` (for every function of it).

## Histories along nominal paths

* `PortInj`: distinct ports of a vertex carry distinct neighbours (true for the port numbering of
  a simple graph in the paper; *not* required by `PortNumbering`).
* `histOf s p t`: the directed history obtained by replaying a nominal path `p` from `s`.
* `histOf_nomPathRec`: under `PortInj`, replaying the nominal path of a padded word gives the
  history of the record: `histOf s (nomPathRec w) t = recState s H (t, w)`.

## Deviations

* The nominal chain is defined for a given port numbering `P` of the graph of the call; for a
  call on the current graph `G − D` (deleted set `D`) one uses the numbering of `G − D`, in which
  ports to deleted vertices are missing slots.  With the numbering of `G` itself such edges are
  unavailable arrivals instead (the history dies in both cases).
* Without `PortInj` (allowed by `PortNumbering`), two slots can lead to the same dart, and the
  history is then not a function of the nominal path.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Nominal states: a dart (current vertex, incoming port) or the cemetery `none`. -/
abbrev NState (V : Type*) (d : ℕ) := Option (V × Fin (d + 1))

namespace PortNumbering

variable (P : PortNumbering G d)

/-! ### The nominal chain -/

/-- The nominal move through nonreverse slot `k`: to the dart `(u, backPort u x)` of the
neighbour `u` on that slot, or to the cemetery if the slot is missing (erasures are ignored). -/
def nomMove : NState V d → Fin d → NState V d
  | none, _ => none
  | some q, k => (P.nbr q.1 (q.2.succAbove k)).map fun u => (u, P.backPort u q.1)

/-- The nominal step kernel: uniform choice of one of the `d` nonreverse slots. -/
def nomStep (q q' : NState V d) : ℝ :=
  ((univ.filter fun k => P.nomMove q k = q').card : ℝ) / d

/-- The nominal chain as a (time-homogeneous) sequence of step kernels. -/
def nomQ : ℕ → NState V d → NState V d → ℝ := fun _ => P.nomStep

/-- The `t`-step transition kernels of the nominal chain (Markov transition powers). -/
def nomKer (t : ℕ) : NState V d → NState V d → ℝ := Seeds.kprod P.nomQ 0 t

/-- The law of the nominal path on `[0, t]` started at `q0`. -/
def nomLaw (q0 : NState V d) (t : ℕ) (p : ℕ → NState V d) : ℝ :=
  (if p 0 = q0 then 1 else 0) * Seeds.pathW P.nomQ 0 t p

lemma nomStep_nonneg (q q' : NState V d) : 0 ≤ P.nomStep q q' :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma sum_nomStep (hd : 1 ≤ d) (q : NState V d) : ∑ q', P.nomStep q q' = 1 := by
  unfold nomStep
  rw [← Finset.sum_div]
  have h : ∑ q', ((univ.filter fun k => P.nomMove q k = q').card : ℝ) = d := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun k _ => mem_univ (P.nomMove q k))]
    simp
  rw [h, div_self (by positivity)]

/-! ### Nominal paths of slot words -/

/-- The nominal state after the slot word `w` of length `t`. -/
def nomRun (q0 : NState V d) : (t : ℕ) → (Fin t → Fin d) → NState V d
  | 0, _ => q0
  | t + 1, w => P.nomMove (nomRun q0 t (Fin.init w)) (w (Fin.last t))

/-- The nominal path of a padded word `w : Fin H → Fin d` (a record of `Main.lean`): its state
at time `i ≤ H` reads the first `i` letters. -/
def nomPathRec (q0 : NState V d) {H : ℕ} (w : Fin H → Fin d) (i : ℕ) : NState V d :=
  if h : i ≤ H then P.nomRun q0 i (pre w i h) else none

lemma nomPathRec_zero (q0 : NState V d) {H : ℕ} (w : Fin H → Fin d) :
    P.nomPathRec q0 w 0 = q0 := by
  simp [nomPathRec, nomRun]

lemma nomPathRec_succ (q0 : NState V d) {H : ℕ} (w : Fin H → Fin d) {t : ℕ} (ht : t < H) :
    P.nomPathRec q0 w (t + 1) = P.nomMove (P.nomPathRec q0 w t) (w ⟨t, ht⟩) := by
  unfold nomPathRec
  rw [dif_pos (by omega), dif_pos ht.le]
  rfl

lemma nomPathRec_update (q0 : NState V d) {H : ℕ} (w : Fin H → Fin d) {t : ℕ} (ht : t < H)
    (k : Fin d) {i : ℕ} (hi : i ≤ t) :
    P.nomPathRec q0 (Function.update w ⟨t, ht⟩ k) i = P.nomPathRec q0 w i := by
  unfold nomPathRec
  rw [dif_pos (by omega), dif_pos (by omega)]
  congr 1
  funext j
  simp only [pre]
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- **The nominal path of uniform slot words** has the law `nomLaw`: for every `t ≤ H` and every
path `p`, `Σ_w d^{-H} [nomPath(w) = p on [0, t]] = [p 0 = q0] ∏_{i<t} nomStep(p i, p (i+1))`. -/
theorem word_nomPath_law (hd : 1 ≤ d) (q0 : NState V d) (H : ℕ) (p : ℕ → NState V d) :
    ∀ t ≤ H, ∑ w : Fin H → Fin d,
      ((d : ℝ)⁻¹) ^ H * (if ∀ i ≤ t, P.nomPathRec q0 w i = p i then 1 else 0)
        = P.nomLaw q0 t p := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  intro t
  induction t with
  | zero =>
    intro _
    have hev : ∀ w : Fin H → Fin d, (∀ i ≤ 0, P.nomPathRec q0 w i = p i) ↔ p 0 = q0 := by
      intro w
      constructor
      · intro h; rw [← h 0 le_rfl, nomPathRec_zero]
      · intro h i hi
        rw [show i = 0 by omega, nomPathRec_zero, h]
    simp_rw [hev]
    rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, nomLaw, Seeds.pathW_zero, mul_one, ← mul_assoc]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ hd0, one_pow, one_mul]
  | succ t ih =>
    intro ht
    have htH : t < H := by omega
    set j : Fin H := ⟨t, htH⟩
    set It : (Fin H → Fin d) → ℝ :=
      fun w => if ∀ i ≤ t, P.nomPathRec q0 w i = p i then 1 else 0 with hIt
    have hev : ∀ w : Fin H → Fin d,
        (if ∀ i ≤ t + 1, P.nomPathRec q0 w i = p i then (1 : ℝ) else 0)
          = It w * (if P.nomMove (p t) (w j) = p (t + 1) then 1 else 0) := by
      intro w
      refine Seeds.ind_of_iff2 ⟨fun h => ⟨fun i hi => h i (by omega), ?_⟩, fun h => ?_⟩
      · rw [← h t (by omega), ← nomPathRec_succ P q0 w htH]; exact h (t + 1) le_rfl
      · intro i hi
        rcases Nat.lt_or_ge i (t + 1) with hlt | hge
        · exact h.1 i (by omega)
        · rw [show i = t + 1 by omega, nomPathRec_succ P q0 w htH, h.1 t le_rfl]; exact h.2
    simp_rw [hev]
    -- integrate out the letter `t`
    set f : (Fin H → Fin d) → ℝ := fun w => ((d : ℝ)⁻¹) ^ H
      * (It w * (if P.nomMove (p t) (w j) = p (t + 1) then 1 else 0)) with hf
    have hupd : ∀ w (k : Fin d), f (Function.update w j k)
        = ((d : ℝ)⁻¹) ^ H * It w * (if P.nomMove (p t) k = p (t + 1) then 1 else 0) := by
      intro w k
      have hI : It (Function.update w j k) = It w := by
        simp only [hIt]
        congr 1
        apply propext
        constructor
        · intro h i hi; rw [← nomPathRec_update P q0 w htH k hi]; exact h i hi
        · intro h i hi; rw [nomPathRec_update P q0 w htH k hi]; exact h i hi
      simp only [hf, hI, Function.update_self]
      ring
    have hss := sum_sum_update f j
    simp_rw [hupd] at hss
    have hk : ∀ w, ∑ k : Fin d, ((d : ℝ)⁻¹) ^ H * It w
        * (if P.nomMove (p t) k = p (t + 1) then (1 : ℝ) else 0)
        = ((d : ℝ)⁻¹) ^ H * It w * (d * P.nomStep (p t) (p (t + 1))) := by
      intro w
      rw [← Finset.mul_sum, Finset.sum_boole]
      unfold nomStep
      field_simp
    simp_rw [hk] at hss
    rw [← Finset.sum_mul] at hss
    have hIt' : ∑ w, ((d : ℝ)⁻¹) ^ H * It w = P.nomLaw q0 t p := ih (by omega)
    rw [hIt'] at hss
    have : ∑ w, f w = P.nomLaw q0 t p * P.nomStep (p t) (p (t + 1)) := by
      have h2 := hss.symm
      field_simp at h2
      linarith
    rw [show (∑ w, ((d : ℝ)⁻¹) ^ H
        * (It w * (if P.nomMove (p t) (w j) = p (t + 1) then (1 : ℝ) else 0))) = ∑ w, f w from rfl,
      this, nomLaw, nomLaw, Seeds.pathW_succ]
    simp only [nomQ, zero_add]
    ring

/-! ### Histories and nominal paths -/

/-- While a directed history is alive its darts are the nominal states. -/
theorem runF_nomRun (s : HState V d) : ∀ (t : ℕ) (v : Fin t → Fin d) {s' : HState V d},
    P.runF s t v = some s' → P.nomRun (some (s.x, s.inc)) t v = some (s'.x, s'.inc) := by
  intro t
  induction t with
  | zero => intro v s' h; cases h; rfl
  | succ t ih =>
    intro v s' h
    simp only [runF] at h
    rcases h1 : P.runF s t (Fin.init v) with _ | s''
    · rw [h1] at h; cases h
    · rw [h1] at h
      simp only [Option.bind_some] at h
      have hn := ih (Fin.init v) h1
      simp only [nomRun, hn, nomMove]
      unfold child at h
      have hsl : P.slotNbr s'' (v (Fin.last t))
          = P.nbr s''.x (s''.inc.succAbove (v (Fin.last t))) := rfl
      rcases hu : P.slotNbr s'' (v (Fin.last t)) with _ | u
      · rw [hu] at h; cases h
      · rw [hu] at h
        simp only [Option.bind_some] at h
        split_ifs at h with hmem
        cases h
        rw [← hsl, hu]
        rfl

lemma recState_succ' (s : HState V d) {H : ℕ} (w : Fin H → Fin d) {t : ℕ} (ht : t < H) :
    P.recState s H (⟨t + 1, by omega⟩, w)
      = (P.recState s H (⟨t, by omega⟩, w)).bind fun s' => P.child s' (w ⟨t, ht⟩) := rfl

lemma nomPathRec_of_recState (s : HState V d) {H : ℕ} (w : Fin H → Fin d) {t : ℕ} (ht : t ≤ H)
    {st : HState V d} (h : P.recState s H (⟨t, by omega⟩, w) = some st) :
    P.nomPathRec (some (s.x, s.inc)) w t = some (st.x, st.inc) := by
  unfold nomPathRec
  rw [dif_pos ht]
  exact P.runF_nomRun s t _ h

/-- Injective port numbering: distinct ports of a vertex carry distinct neighbours. -/
def PortInj : Prop := ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j

/-- The (first) nonreverse slot of `st` carrying `u`. -/
def slotOf (st : HState V d) (u : V) : Option (Fin d) :=
  if h : (univ.filter fun k => P.slotNbr st k = some u).Nonempty then
    some ((univ.filter fun k => P.slotNbr st k = some u).min' h) else none

/-- One replay step of a directed history along a nominal path. -/
def histStep (st : HState V d) : NState V d → Option (HState V d)
  | none => none
  | some q => (P.slotOf st q.1).bind fun k => P.child st k

/-- The directed history determined by replaying the nominal path `p` from `s`. -/
def histOf (s : HState V d) (p : ℕ → NState V d) : ℕ → Option (HState V d)
  | 0 => some s
  | i + 1 => (histOf s p i).bind fun st => P.histStep st (p (i + 1))

lemma slotOf_eq (hinj : P.PortInj) {st : HState V d} {k : Fin d} {u : V}
    (h : P.slotNbr st k = some u) : P.slotOf st u = some k := by
  have hne : (univ.filter fun k' => P.slotNbr st k' = some u).Nonempty := ⟨k, by simp [h]⟩
  unfold slotOf
  rw [dif_pos hne, Option.some_inj]
  apply le_antisymm (min'_le _ _ (by simp [h]))
  apply le_min'
  intro k' hk'
  have hk'' : P.slotNbr st k' = some u := (mem_filter.mp hk').2
  have := hinj st.x _ _ u hk'' h
  exact (Fin.succAbove_right_injective this).ge

/-- **Replaying the nominal path recovers the history** (injective port numbering). -/
theorem histOf_nomPathRec (hinj : P.PortInj) (s : HState V d) {H : ℕ} (w : Fin H → Fin d) :
    ∀ t (ht : t ≤ H), P.histOf s (P.nomPathRec (some (s.x, s.inc)) w) t
      = P.recState s H (⟨t, by omega⟩, w) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htH : t < H := by omega
    rw [histOf, ih (by omega), recState_succ' P s w htH]
    rcases hst : P.recState s H (⟨t, by omega⟩, w) with _ | st
    · rfl
    · simp only [Option.bind_some]
      rw [nomPathRec_succ P _ w htH, nomPathRec_of_recState P s w htH.le hst]
      simp only [nomMove]
      have hsl : P.slotNbr st (w ⟨t, htH⟩) = P.nbr st.x (st.inc.succAbove (w ⟨t, htH⟩)) := rfl
      rw [← hsl]
      rcases hu : P.slotNbr st (w ⟨t, htH⟩) with _ | u
      · simp [histStep, child, hu]
      · simp only [Option.map_some, histStep, P.slotOf_eq hinj hu, Option.bind_some]

/-! ### Seeds for the nominal path -/

/-- The padded kernel at time `t`: nominal steps before `t`, deterministic stays afterwards. -/
def padQ (t i : ℕ) : NState V d → NState V d → ℝ :=
  if i < t then P.nomStep else fun q q' => if q = q' then 1 else 0

/-- The padding exponent: the least `m` with `t ≤ 2^m`. -/
def padExp (t : ℕ) : ℕ := Nat.clog 2 t

lemma le_two_pow_padExp (t : ℕ) : t ≤ 2 ^ padExp t := Nat.le_pow_clog one_lt_two t

lemma padQ_nonneg (t i : ℕ) (q q' : NState V d) : 0 ≤ P.padQ t i q q' := by
  unfold padQ
  split_ifs
  · exact P.nomStep_nonneg q q'
  · dsimp only; split_ifs <;> norm_num

lemma sum_padQ (hd : 1 ≤ d) (t i : ℕ) (q : NState V d) : ∑ q', P.padQ t i q q' = 1 := by
  unfold padQ
  split_ifs
  · exact P.sum_nomStep hd q
  · simp

/-- The seed vectors at time `t` for the root dart `q0`. -/
abbrev NomSeeds (q0 : NState V d) (t : ℕ) : Type := Seeds.SeedVec (P.padQ t) q0 (padExp t)

/-- The product seed law at time `t`. -/
def nomSeedLaw (q0 : NState V d) (t : ℕ) :
    ∀ j : Fin (2 ^ padExp t), Seeds.SAlph (P.padQ t) q0 (padExp t) j → ℝ :=
  Seeds.seedLaw (P.padQ t) q0 (padExp t)

/-- The nominal path decoded from the seeds at time `t`. -/
def nomDecode (q0 : NState V d) (t : ℕ) (σ : P.NomSeeds q0 t) : ℕ → NState V d :=
  Seeds.decodePath (P.padQ t) q0 (padExp t) σ

/-- The endpoint law of the padded chain is the `t`-th transition power of the nominal kernel. -/
lemma kprod_padQ_eq_nomKer (t : ℕ) : ∀ n, t ≤ n → ∀ x y,
    Seeds.kprod (P.padQ t) 0 n x y = P.nomKer t x y := by
  have hlow : ∀ n, n ≤ t → ∀ x y, Seeds.kprod (P.padQ t) 0 n x y = P.nomKer n x y := by
    intro n
    induction n with
    | zero => intro _ x y; rfl
    | succ n ih =>
      intro hn x y
      simp only [nomKer, Seeds.kprod_succ] at ih ⊢
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ih (by omega)]
      simp [padQ, nomQ, show n < t by omega]
  intro n hn
  induction n with
  | zero =>
    intro x y
    have ht0 : t = 0 := by omega
    subst ht0
    exact hlow 0 le_rfl x y
  | succ n ih =>
    intro x y
    rcases Nat.lt_or_ge n t with hlt | hge
    · have : t = n + 1 := by omega
      subst this; exact hlow (n + 1) le_rfl x y
    · rw [Seeds.kprod_succ, ← ih hge x y]
      simp [padQ, show ¬ (n < t) by omega]

/-- **Seeds generate the nominal path** (deliverable (b)): the pushforward of the product seed
law under decoding is the nominal path law on `[0, t]`. -/
theorem seed_nomPath_law (hd : 1 ≤ d) (q0 : NState V d) (t : ℕ) (p : ℕ → NState V d) :
    Seeds.pexp (P.nomSeedLaw q0 t)
        (fun σ => if ∀ i ≤ t, P.nomDecode q0 t σ i = p i then (1 : ℝ) else 0)
      = P.nomLaw q0 t p := by
  have h := Seeds.seed_prefix_law (P.padQ_nonneg t) (P.sum_padQ hd t) q0 (padExp t)
    (le_two_pow_padExp t) (fun i hi x y => by
      unfold padQ; rw [if_neg (by omega)]) p
  unfold nomSeedLaw nomDecode
  rw [h, nomLaw]
  congr 1
  unfold Seeds.pathW
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [padQ, nomQ, show i < t from mem_range.mp hi]

/-- Seeds and uniform padded slot words give the same law of the nominal path on `[0, t]`. -/
theorem seed_eq_word (hd : 1 ≤ d) (q0 : NState V d) {t H : ℕ} (ht : t ≤ H)
    (p : ℕ → NState V d) :
    Seeds.pexp (P.nomSeedLaw q0 t)
        (fun σ => if ∀ i ≤ t, P.nomDecode q0 t σ i = p i then (1 : ℝ) else 0)
      = ∑ w : Fin H → Fin d,
          ((d : ℝ)⁻¹) ^ H * (if ∀ i ≤ t, P.nomPathRec q0 w i = p i then 1 else 0) := by
  rw [seed_nomPath_law P hd, word_nomPath_law P hd q0 H p t ht]

/-- Extension of a path on `[0, t]` to `ℕ` (constant after `t`). -/
def extPath {t : ℕ} (q : Fin (t + 1) → NState V d) (i : ℕ) : NState V d :=
  q ⟨min i t, by omega⟩

lemma ind_restrict_eq {t : ℕ} (X : ℕ → NState V d) (q : Fin (t + 1) → NState V d) :
    (if (fun i : Fin (t + 1) => X i) = q then (1 : ℝ) else 0)
      = if ∀ i ≤ t, X i = extPath q i then 1 else 0 := by
  congr 1
  apply propext
  constructor
  · intro h i hi
    rw [← h]
    simp [extPath, min_eq_left hi]
  · intro h
    funext i
    have := h i (by omega)
    rw [this]
    simp [extPath, min_eq_left (show (i : ℕ) ≤ t by omega)]

/-- **Equality of laws for every function of the nominal path on `[0, t]`.** -/
theorem pexp_nomDecode_eq_words (hd : 1 ≤ d) (q0 : NState V d) {t H : ℕ} (ht : t ≤ H)
    (F : (Fin (t + 1) → NState V d) → ℝ) :
    Seeds.pexp (P.nomSeedLaw q0 t) (fun σ => F (fun i => P.nomDecode q0 t σ i))
      = ∑ w : Fin H → Fin d, ((d : ℝ)⁻¹) ^ H * F (fun i => P.nomPathRec q0 w i) := by
  have hdecomp : ∀ X : ℕ → NState V d, F (fun i : Fin (t + 1) => X i)
      = ∑ q, F q * (if ∀ i ≤ t, X i = extPath q i then (1 : ℝ) else 0) := by
    intro X
    simp_rw [← ind_restrict_eq X]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hdecomp]
  rw [Seeds.pexp_sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [seed_eq_word P hd q0 ht (extPath q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => by ring

end PortNumbering

end CriticalCounting
