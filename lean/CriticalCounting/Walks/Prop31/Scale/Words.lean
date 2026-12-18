import CriticalCounting.Walks.Prop31.Scale.Part

/-!
# Walks/Prop31/Scale/Words: legality of a concatenation and the virtual readout (B1 S7(a–c))

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
"Restoring legality" (`paper/critical-counting-walks.tex`):

> Then legal histories are those in which every chronological pair of groups is compatible, and
> each conflict involves the groups containing an earlier erasure and a later pivot. [...] On the
> product of passing words compute a virtual readout on their union of erasures, adding all fixed
> predecessors.

Blueprint `B1-sec4.md` §1.6 and S7, totalized as in review `R-B1-review.md` MINOR 1.

## Objects (for a partition `q`, boundary darts `b`, block `a`, start dart `β = b_a`)

* `predO β`: the predecessor of an optional dart (`none` for the dummy or a missing port).
* `IntW P S₀ β v` (internal legality): `β = some y`, `y.1 ∈ S₀`, `pred y = some q'`, and `v` is
  live from `⟨S₀ \ {q'}, y⟩` (own erasures, the fixed deletions `V \ S₀` and its own initial
  predecessor).  False at the dummy or without predecessor.
* `passW P S₀ S_* P₀ β v`: `IntW ∧ b_{S_*}(nbhdListO β v) ≤ P₀`.
* `ChW P β β' v v'` (chronological legality of an earlier word `v` from `β` and a later word `v'`
  from `β'`): no arrival of `v'` lies in the erasures of `v`.
* `Dfix P q u₀ b = {u₀} ∪ {pred b_a : a}`; `DD P q u₀ b u = Dfix ∪ ⋃_a wErase(b_a, u_a)` (the full
  draw `𝔇(u)`); `gvirt` = `readSet` of `DD` at the terminal dart `b_m` (the virtual readout).
* `psi`: the conjunction of the unary tests `passW` and the binary tests `ChW` (`a < a'`), in the
  exact shape of L2's `tail_conjSet_le`; `accI`: `Π_a 1[b(A_a) ≤ P₀]`; `g1 = rd · accI`.

## Results (with `b = bdry u`, `σ₀` the query dart)

* **S7(a)** `glob_iff`: the concatenation is live iff every word is internally legal and every
  chronological pair is compatible.
* **S7(b)** `rd_eq_gvirt`: on live concatenations the readout is the virtual readout
  (`DD_eq`: `DD = {u₀} ∪ (all erasures)` for every `u`).
* **S7(c)** `g1_eq`: `rd · accI = psi · gvirt` for every `u`.

## Deviations
None beyond the totalization (R-B1 MINOR 1) and `0`-based block indices.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Word-level tests -/

/-- The predecessor of an optional dart. -/
def predO (β : Option (Dart V d)) : Option V := β.bind fun y => P.nbr y.1 y.2

/-- Internal legality of a word from the start `β` with fixed alive set `S₀`. -/
def IntW (S₀ : Finset V) (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : Prop :=
  ∃ y : Dart V d, ∃ q' : V, β = some y ∧ y.1 ∈ S₀ ∧ P.nbr y.1 y.2 = some q' ∧
    Live P (S₀.erase q') β v

/-- Passing: internally legal with list accessibility at most `P₀`. -/
def passW (S₀ Sstar : Finset V) (P₀ : ℝ) (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : Prop :=
  IntW P S₀ β v ∧ AccLe G d Sstar (nbhdListO P β v) P₀

/-- Chronological compatibility of an earlier word `v` (from `β`) and a later word `v'` (from
`β'`): no arrival of `v'` lies in the erasures of `v`. -/
def ChW (β β' : Option (Dart V d)) {ℓ ℓ' : ℕ} (v : Word d ℓ) (v' : Word d ℓ') : Prop :=
  ∀ i, i < ℓ' → ∀ y : Dart V d, drt P β' v' (i + 1) = some y → y.1 ∉ wErase P β v

/-- An arrival has the previous vertex as predecessor, and that vertex is erased by the step. -/
lemma arrival_pred (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) {j : ℕ} (hj : j < ℓ)
    {y : Dart V d} (hy : drt P β v (j + 1) = some y) :
    ∃ y₀ : Dart V d, drt P β v j = some y₀ ∧ P.nbr y.1 y.2 = some y₀.1 ∧
      y₀.1 ∈ stepEr P β v j := by
  rw [drt_succ P β v hj] at hy
  rcases h0 : drt P β v j with _ | y₀
  · rw [h0] at hy; cases hy
  · rw [h0] at hy
    simp only [nstep, Sample.nom, Option.map_eq_some_iff] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    refine ⟨y₀, rfl, ?_, ?_⟩
    · have hadj : G.Adj y₀.1 c := (P.adj_iff _ _).2 ⟨_, hc⟩
      exact P.nbr_backPort ((P.adj_iff c y₀.1).1 hadj.symm)
    · rw [stepEr_of_lt P β v hj, h0]; exact mem_er_self P y₀ _

/-! ### Partition-level objects -/

section Part

variable {t : ℕ} (q : Part t)

/-- The fixed predecessors `{u₀} ∪ {pred b_a}`. -/
def Dfix (u₀ : V) (b : Fin (q.m + 1) → Option (Dart V d)) : Finset V :=
  insert u₀ (univ.biUnion fun a : Fin q.m => (predO P (b a.castSucc)).toFinset)

/-- The full draw `𝔇(u) = D_fix(b) ∪ ⋃_a D_a(u_a)`. -/
def DD (u₀ : V) (b : Fin (q.m + 1) → Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    Finset V :=
  Dfix P q u₀ b ∪ univ.biUnion fun a => wErase P (b a.castSucc) (u a)

/-- The virtual readout at the terminal boundary dart. -/
def gvirt (Sstar : Finset V) (f : (Fin d → ℂ) → ℂ) (u₀ : V)
    (b : Fin (q.m + 1) → Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) : ℂ :=
  readSet P Sstar f (b (Fin.last q.m)) (DD P q u₀ b u)

open scoped Classical in
/-- The conjunction of the unary passing tests and the binary chronological tests. -/
def psi (S₀ Sstar : Finset V) (P₀ : ℝ) (b : Fin (q.m + 1) → Option (Dart V d))
    (u : ∀ a : Fin q.m, Word d (q.len a)) : ℂ :=
  (∏ a, if u a ∈ {v : Word d (q.len a) | passW P S₀ Sstar P₀ (b a.castSucc) v} then 1 else 0) *
    ∏ aa : Fin q.m × Fin q.m, if aa.1 < aa.2 then
      (if (u aa.1, u aa.2) ∈ {vv : Word d (q.len aa.1) × Word d (q.len aa.2) |
          ChW P (b aa.1.castSucc) (b aa.2.castSucc) vv.1 vv.2} then 1 else 0) else 1

open scoped Classical in
/-- `Π_a 1[b(A_a) ≤ P₀]`. -/
def accI (Sstar : Finset V) (P₀ : ℝ) (b : Fin (q.m + 1) → Option (Dart V d))
    (u : ∀ a : Fin q.m, Word d (q.len a)) : ℂ :=
  ∏ a, if AccLe G d Sstar (nbhdListO P (b a.castSucc) (u a)) P₀ then 1 else 0

lemma norm_accI_le (Sstar : Finset V) (P₀ : ℝ) (b : Fin (q.m + 1) → Option (Dart V d))
    (u : ∀ a : Fin q.m, Word d (q.len a)) : ‖accI P q Sstar P₀ b u‖ ≤ 1 := by
  unfold accI
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun a _ => by split_ifs <;> simp

/-! ### Blockwise darts and erasures of a concatenation -/

variable (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a))

lemma drt_blk (a : Fin q.m) {i : ℕ} (hi : i ≤ q.len a) :
    drt P (q.bdry P σ₀ u a.castSucc) (u a) i = drt P σ₀ (q.concat u) (q.p a + i) := by
  rw [q.bdry_castSucc, q.drt_concat P σ₀ u a hi]

lemma stepEr_blk (a : Fin q.m) {i : ℕ} (hi : i < q.len a) :
    stepEr P (q.bdry P σ₀ u a.castSucc) (u a) i = stepEr P σ₀ (q.concat u) (q.p a + i) := by
  rw [stepEr_of_lt P _ _ hi, stepEr_of_lt P _ _ (q.pos_lt a hi), drt_blk P q σ₀ u a hi.le,
    q.concat_apply u a hi]

lemma mem_erUp_blk (a : Fin q.m) {j : ℕ} (hj : j ≤ q.len a) {y : V} :
    y ∈ erUp P (q.bdry P σ₀ u a.castSucc) (u a) j ↔
      ∃ i, q.p a ≤ i ∧ i < q.p a + j ∧ y ∈ stepEr P σ₀ (q.concat u) i := by
  rw [mem_erUp]
  constructor
  · rintro ⟨i, hi, hy⟩
    exact ⟨q.p a + i, by omega, by omega, (stepEr_blk P q σ₀ u a (i := i) (by omega)) ▸ hy⟩
  · rintro ⟨i, h1, h2, hy⟩
    refine ⟨i - q.p a, by omega, ?_⟩
    rw [stepEr_blk P q σ₀ u a (by omega), show q.p a + (i - q.p a) = i by omega]
    exact hy

lemma mem_wErase_blk (a : Fin q.m) {y : V} :
    y ∈ wErase P (q.bdry P σ₀ u a.castSucc) (u a) ↔
      ∃ i, q.p a ≤ i ∧ i < q.p ((a : ℕ) + 1) ∧ y ∈ stepEr P σ₀ (q.concat u) i := by
  rw [wErase, mem_erUp_blk P q σ₀ u a le_rfl, q.p_add_len a]

/-- **S7(b), set part**: the full draw is `{u₀} ∪ (all erasures)` when `σ₀` has predecessor `u₀`. -/
theorem DD_eq {u₀ : V} {x : V} {ι : Fin (d + 1)} (hu : P.nbr x ι = some u₀) :
    DD P q u₀ (q.bdry P (some (x, ι)) u) u =
      insert u₀ (wErase P (some (x, ι)) (q.concat u)) := by
  ext y
  simp only [DD, Dfix, mem_union, mem_insert, mem_biUnion, mem_univ, true_and,
    Option.mem_toFinset, Option.mem_def]
  constructor
  · rintro ((rfl | ⟨a, ha⟩) | ⟨a, ha⟩)
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos (q.p a) with h0 | hpos
      · rw [q.bdry_castSucc, h0, drt_zero] at ha
        simp only [predO, Option.bind_some] at ha
        rw [hu] at ha
        exact Or.inl (Option.some.inj ha).symm
      · right
        simp only [predO, q.bdry_castSucc] at ha
        rcases hX : drt P (some (x, ι)) (q.concat u) (q.p a) with _ | y'
        · rw [hX] at ha; cases ha
        · rw [hX, Option.bind_some] at ha
          have hlt : q.p a - 1 < t := by have := q.p_le a.isLt.le; omega
          obtain ⟨y₀, -, hpred, hy₀⟩ := arrival_pred P (some (x, ι)) (q.concat u) hlt
            (show drt P (some (x, ι)) (q.concat u) (q.p a - 1 + 1) = some y' by
              rw [show q.p a - 1 + 1 = q.p a by omega]; exact hX)
          rw [hpred] at ha
          cases ha
          exact (mem_erUp P).2 ⟨q.p a - 1, hlt, hy₀⟩
    · right
      obtain ⟨i, -, h2, hy⟩ := (mem_wErase_blk P q (some (x, ι)) u a).1 ha
      exact (mem_erUp P).2 ⟨i, lt_of_lt_of_le h2 (q.p_le a.isLt), hy⟩
  · rintro (rfl | hy)
    · exact Or.inl (Or.inl rfl)
    · obtain ⟨i, hi, hy⟩ := (mem_erUp P).1 hy
      obtain ⟨a, h1, h2⟩ := q.exists_blk hi
      exact Or.inr ⟨a, (mem_wErase_blk P q (some (x, ι)) u a).2 ⟨i, h1, h2, hy⟩⟩

/-! ### S7(a): global legality = internal ∧ chronological -/

/-- **S7(a)**. -/
theorem glob_iff (st : HState V d) {u₀ : V} (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀) :
    (P.runF st t (q.concat u)).isSome ↔
      (∀ a : Fin q.m, IntW P st.S (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a)) ∧
      (∀ a a' : Fin q.m, a < a' → ChW P (q.bdry P (some (st.x, st.inc)) u a.castSucc)
        (q.bdry P (some (st.x, st.inc)) u a'.castSucc) (u a) (u a')) := by
  have hu0 : u₀ ∉ st.S := hs.2 u₀ hu
  rw [show P.runF st t (q.concat u) = P.runF ⟨st.S, st.x, st.inc⟩ t (q.concat u) from rfl,
    runF_isSome_iff]
  constructor
  · intro hL
    -- the start dart of each block, its predecessor, and where the predecessor was erased
    have hstart : ∀ a : Fin q.m, ∃ y : Dart V d, ∃ q' : V,
        drt P (some (st.x, st.inc)) (q.concat u) (q.p a) = some y ∧ y.1 ∈ st.S ∧ P.nbr y.1 y.2 = some q' ∧
        (q' = u₀ ∨ ∃ i, i < q.p a ∧ q' ∈ stepEr P (some (st.x, st.inc)) (q.concat u) i) := by
      intro a
      rcases Nat.eq_zero_or_pos (q.p a) with h0 | hpos
      · rw [h0]
        exact ⟨(st.x, st.inc), u₀, rfl, hs.1, hu, Or.inl rfl⟩
      · have hlt : q.p a - 1 < t := by have := q.p_le a.isLt.le; omega
        obtain ⟨y, hy, hyS, -⟩ := hL (q.p a - 1) hlt
        rw [show q.p a - 1 + 1 = q.p a by omega] at hy
        obtain ⟨y₀, -, hpred, hy₀⟩ := arrival_pred P (some (st.x, st.inc)) (q.concat u) hlt
          (show drt P (some (st.x, st.inc)) (q.concat u) (q.p a - 1 + 1) = some y by rw [show q.p a - 1 + 1 = q.p a by omega]; exact hy)
        exact ⟨y, y₀.1, hy, hyS, hpred, Or.inr ⟨q.p a - 1, by omega, hy₀⟩⟩
    refine ⟨fun a => ?_, fun a a' haa' => ?_⟩
    · obtain ⟨y, q', hy, hyS, hpred, hq'⟩ := hstart a
      refine ⟨y, q', by rw [q.bdry_castSucc]; exact hy, hyS, hpred, fun i hi => ?_⟩
      have hlt : q.p a + i < t := q.pos_lt a hi
      obtain ⟨y', hy', hy'S, hy'E⟩ := hL (q.p a + i) hlt
      refine ⟨y', by rw [drt_blk P q (some (st.x, st.inc)) u a (by omega)]; exact hy', ?_, ?_⟩
      · refine mem_erase.2 ⟨fun he => ?_, hy'S⟩
        rcases hq' with rfl | ⟨i', hi', hq'E⟩
        · exact hu0 (he ▸ hy'S)
        · exact hy'E ((mem_erUp P).2 ⟨i', by omega, he ▸ hq'E⟩)
      · intro hmem
        obtain ⟨i', h1, h2, hE⟩ := (mem_erUp_blk P q (some (st.x, st.inc)) u a (by omega)).1 hmem
        exact hy'E ((mem_erUp P).2 ⟨i', by omega, hE⟩)
    · intro i hi y hy hmem
      rw [drt_blk P q (some (st.x, st.inc)) u a' (by omega), ← add_assoc] at hy
      have hlt : q.p a' + i < t := q.pos_lt a' hi
      obtain ⟨y', hy', -, hy'E⟩ := hL (q.p a' + i) hlt
      rw [hy'] at hy
      cases hy
      obtain ⟨i', -, h2, hE⟩ := (mem_wErase_blk P q (some (st.x, st.inc)) u a).1 hmem
      have hle : q.p ((a : ℕ) + 1) ≤ q.p a' := q.p_le_p (by have := Fin.lt_def.1 haa'; omega)
        a'.isLt.le
      exact hy'E ((mem_erUp P).2 ⟨i', by omega, hE⟩)
  · rintro ⟨hInt, hCh⟩ i hi
    obtain ⟨a', h1, h2⟩ := q.exists_blk hi
    obtain ⟨y, q', -, -, -, hLa⟩ := hInt a'
    have hj : i - q.p a' < q.len a' := by have := q.p_add_len a'; omega
    obtain ⟨y', hy', hy'S, hy'E⟩ := hLa (i - q.p a') hj
    rw [drt_blk P q (some (st.x, st.inc)) u a' (by omega), show q.p a' + (i - q.p a' + 1) = i + 1 by omega] at hy'
    refine ⟨y', hy', (mem_erase.1 hy'S).2, fun hmem => ?_⟩
    obtain ⟨i'', hi'', hE⟩ := (mem_erUp P).1 hmem
    rcases Nat.lt_or_ge i'' (q.p a') with hlt | hge
    · obtain ⟨a, g1, g2⟩ := q.exists_blk (show i'' < t by omega)
      have haa' : a < a' := by
        rw [Fin.lt_def]
        by_contra hc
        have := q.p_le_p (a := (a' : ℕ)) (b := a) (by omega) a.isLt.le
        omega
      refine hCh a a' haa' (i - q.p a') hj y' ?_ ((mem_wErase_blk P q (some (st.x, st.inc)) u a).2 ⟨i'', g1, g2, hE⟩)
      rw [drt_blk P q (some (st.x, st.inc)) u a' (by omega), show q.p a' + (i - q.p a' + 1) = i + 1 by omega]
      exact hy'
    · exact hy'E ((mem_erUp_blk P q (some (st.x, st.inc)) u a' (by omega)).2 ⟨i'', hge, by omega, hE⟩)

/-- **S7(b)**: on live concatenations the readout is the virtual readout. -/
theorem rd_eq_gvirt (st : HState V d) {u₀ : V} (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (f : (Fin d → ℂ) → ℂ) (hg : (P.runF st t (q.concat u)).isSome) :
    rd P st t f (q.concat u) =
      gvirt P q (insert u₀ st.S) f u₀ (q.bdry P (some (st.x, st.inc)) u) u := by
  rw [rd_eq_readSet P st hs hu f hg, gvirt, DD_eq P q u hu]
  congr 1
  simp only [Part.bdry, Fin.val_last, q.last]

/-- **S7(c)**: `rd · Π_a 1[b(A_a) ≤ P₀] = ψ · g^virt` at `b = bdry u`, for every `u`. -/
theorem g1_eq (st : HState V d) {u₀ : V} (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (f : (Fin d → ℂ) → ℂ) (P₀ : ℝ) :
    rd P st t f (q.concat u) * accI P q (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u) u =
      psi P q st.S (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u) u *
        gvirt P q (insert u₀ st.S) f u₀ (q.bdry P (some (st.x, st.inc)) u) u := by
  classical
  by_cases hg : (P.runF st t (q.concat u)).isSome
  · obtain ⟨hInt, hCh⟩ := (glob_iff P q u st hs hu).1 hg
    rw [rd_eq_gvirt P q u st hs hu f hg, mul_comm]
    congr 1
    unfold psi accI
    have h2 : (∏ aa : Fin q.m × Fin q.m, if aa.1 < aa.2 then
        (if (u aa.1, u aa.2) ∈ {vv : Word d (q.len aa.1) × Word d (q.len aa.2) |
          ChW P (q.bdry P (some (st.x, st.inc)) u aa.1.castSucc)
            (q.bdry P (some (st.x, st.inc)) u aa.2.castSucc) vv.1 vv.2} then (1 : ℂ) else 0)
        else 1) = 1 := by
      refine prod_eq_one fun aa _ => ?_
      split_ifs with h1 h3
      · rfl
      · exact absurd (hCh aa.1 aa.2 h1) (by simpa using h3)
      · rfl
    rw [h2, mul_one]
    refine prod_congr rfl fun a _ => ?_
    simp only [Set.mem_ofPred_eq, passW, hInt a, true_and]
  · have hrd : rd P st t f (q.concat u) = 0 := by simp [rd, hg]
    rw [hrd, zero_mul]
    have : psi P q st.S (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u) u = 0 := by
      rw [glob_iff P q u st hs hu] at hg
      unfold psi
      by_cases hI : ∀ a, IntW P st.S (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a)
      · have : ∃ a a' : Fin q.m, a < a' ∧ ¬ ChW P (q.bdry P (some (st.x, st.inc)) u a.castSucc)
            (q.bdry P (some (st.x, st.inc)) u a'.castSucc) (u a) (u a') := by
          by_contra hc; push Not at hc; exact hg ⟨hI, hc⟩
        obtain ⟨a, a', haa', hc⟩ := this
        rw [prod_eq_zero (s := univ) (i := (a, a')) (mem_univ _) (by simp [haa', hc]), mul_zero]
      · push Not at hI
        obtain ⟨a, ha⟩ := hI
        rw [prod_eq_zero (s := univ) (i := a) (mem_univ _) (by simp [passW, ha]), zero_mul]
    rw [this, zero_mul]

end Part

end CriticalCounting.Walks.Prop31.Scale
