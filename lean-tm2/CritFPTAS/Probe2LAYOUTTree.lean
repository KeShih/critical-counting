import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probe 2, track LAYOUT, part 1: the slot-tree model of balance and layout (`Probe2LAYOUTTree`)

Probe round 2, track LAYOUT.  Report: `reports/simplify/probe2/LAYOUT-lean.md`.  Outside the root
(not imported by `CritFPTAS.lean`); imports Mathlib only.  Everything here is **proved** (no
`sorry`); the results are statements about an explicit finite-tree model, not hypotheses.

## The model (one clause per source sentence)

* `PTree n`: a slot tree with arity `d = n+1`.  A vertex is a `leaf` (a pin, of any kind) or an
  interior `node` with exactly `d` child slots (`projection.md:12`: "At each interior site all
  neighbors except the parent are accounted for once by child slots"; `cuts.md:3`: "Add a formal
  vacant leaf at every missing slot").  Every frontier object (formal vacant leaf, boundary leaf,
  cycle / (N2) / balance mark, cap leaf, `S ∪ X` or `P` stop, occurrence of `u`) is a `leaf`, so
  every pin type is counted (A §2.7, B §2.1 p1–p8).
* `mn t` / `mx t`: shortest / longest distance from the root to a leaf (`cuts.md:3`
  "shortest / longest remaining leaf distance").
* `Balanced K t`: `mx ≤ K·mn` at every interior vertex (`cuts.md:3`).
* `bal a t`: the balancing step of `cuts.md:47` with ancestor cap `a` ("at each old interior vertex
  `v` mark all its descendants `4ρ(v)` steps below it, where `ρ(v)` is its shortest old remaining
  leaf distance, then stop at the first applicable mark"; "earlier ancestors impose a common cap
  `a` on the remaining depth").  `balance t := bal (4·mn t) t` is the procedure at a root.
* `cap D t`: a common-depth cap (`cuts.md:47` "Capping an already balanced tree at any common
  depth"; the actual caps `ρ_i = min(R_i,H_i,F_i)` of (N4), `levels.md:51`; the numerical caps `r`,
  `levels.md:69`).  `sub t p`: the subtree at a path (the subtree at `y`, `levels.md:69`).
* `IsRegular L b t := L+b+2 ≤ mn t` (`projection.md:19` "use a regular block if the minimum pin
  depth is at least `L+b+2`, and a last piece otherwise"), evaluated on the **pre-promotion,
  pre-shortening** tree (repair LA-2 / LR2).
* `Prom t t'`: one-step promotions (`projection.md:104`): a cut at a vertex that has a leaf child
  in the original tree replaces its subtree by a leaf; a higher cut supersedes lower ones.
* `Short b k t t'`: shortening (`shortening.md:13`): some subtrees at relative depth `≥ k`, each
  with minimum pin depth `≥ b+1`, are replaced by their truncation at depth `b+1` ("replace the
  remaining subtree by the full piece with pins `b+1` steps below the root").
* `NoPinBelow h t`: no pin at relative depth `< h` — the convention "`h` complete levels", i.e.
  `t_s ∈ I_h` (repair LA-3 / LR3; the `IsCritOccTree d h` convention).
* `LayoutOK L b B t`: the recursive layout, every last piece of depth `≤ B`.

## Results

* **Lemma BAL** (`cuts.md:47`): `mn_bal` (the new minimum is `min(a, ρ)`), `mx_bal_le_min` (the
  new maximum is at most `min(a, 4ρ)`), `bal_balanced` / `balance_balanced` (ratio `4`).
* **Lemma BAL-OPS**: `cap_balanced` (common caps), `Balanced.sub` (subtrees), `restrict_ratio`
  (dropping root slots, the forward branch).
* **Lemma LAYOUT**: `regular_noPinBelow` (regular roots complete through depth `L+b+1`),
  `regular_shell` (all `d^L` shell sites interior, `b+2` margin), `last_piece_le` (last piece depth
  `≤ 4(L+b+1)`), `layoutOK_of_balanced` (the whole layout, `B_last = 4(L+b+1)`),
  `prom_cut_mx_le` (a promotion deletes depth `≤ 4`), `prom_node_of_two_le` (no cut at a vertex
  with `mn ≥ 2`: never a regular root or a shell site), `regular_after_prom` (pins `≥ L+b+1`
  after promotions), `regular_after_short_prom` (pins `≥ L+b` after shortening and promotions:
  shell values in `I_b`), `stopped_piece` (a shortened piece is the full piece of depth `b+1`).
* **Witnesses** (non-vacuity and the two literal failures): `last_piece_tight` (a balanced tree,
  output of the procedure, whose root is a last piece of depth exactly `4(L+b+1)`; so the literal
  `B = b+L+2` fails), `off_by_one` (a regular root, shortening at a shell site and one promotion,
  with a pin at depth exactly `L+b`; so the literal K5-R4 predicate "`< L+b+1`" fails).
-/

namespace CritFPTAS.Probe2Layout

/-- **Slot trees with `d = n+1` child slots per interior vertex** (`projection.md:12`, `cuts.md:3`). -/
inductive PTree (n : ℕ) : Type where
  | leaf : PTree n
  | node : (Fin (n + 1) → PTree n) → PTree n

namespace PTree

variable {n : ℕ}

/-- Shortest root-to-leaf distance (`ρ` of `cuts.md:47`). -/
def mn : PTree n → ℕ
  | leaf => 0
  | node c => 1 + Finset.univ.inf' Finset.univ_nonempty (fun i => mn (c i))

/-- Longest root-to-leaf distance (the depth of the piece). -/
def mx : PTree n → ℕ
  | leaf => 0
  | node c => 1 + Finset.univ.sup (fun i => mx (c i))

@[simp] lemma mn_leaf : mn (leaf : PTree n) = 0 := rfl
@[simp] lemma mx_leaf : mx (leaf : PTree n) = 0 := rfl
lemma mn_node (c : Fin (n + 1) → PTree n) :
    mn (node c) = 1 + Finset.univ.inf' Finset.univ_nonempty (fun i => mn (c i)) := rfl
lemma mx_node (c : Fin (n + 1) → PTree n) :
    mx (node c) = 1 + Finset.univ.sup (fun i => mx (c i)) := rfl

lemma mn_node_le (c : Fin (n + 1) → PTree n) (i : Fin (n + 1)) : mn (node c) ≤ 1 + mn (c i) := by
  rw [mn_node]
  have := Finset.inf'_le (fun j => mn (c j)) (Finset.mem_univ i)
  omega

lemma le_mn_node {c : Fin (n + 1) → PTree n} {k : ℕ} (h : ∀ i, k ≤ mn (c i)) :
    1 + k ≤ mn (node c) := by
  rw [mn_node]
  have := (Finset.le_inf'_iff Finset.univ_nonempty (fun j => mn (c j))).2 (fun i _ => h i)
  omega

lemma exists_mn_node (c : Fin (n + 1) → PTree n) : ∃ i, mn (node c) = 1 + mn (c i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => mn (c j))
  exact ⟨i, by rw [mn_node, hi]⟩

lemma mx_node_ge (c : Fin (n + 1) → PTree n) (i : Fin (n + 1)) : 1 + mx (c i) ≤ mx (node c) := by
  rw [mx_node]
  have := Finset.le_sup (f := fun j => mx (c j)) (Finset.mem_univ i)
  omega

lemma mx_node_le {c : Fin (n + 1) → PTree n} {k : ℕ} (h : ∀ i, mx (c i) ≤ k) :
    mx (node c) ≤ 1 + k := by
  rw [mx_node]
  have : (Finset.univ.sup fun j => mx (c j)) ≤ k := Finset.sup_le (fun i _ => h i)
  omega

lemma one_le_mn_node (c : Fin (n + 1) → PTree n) : 1 ≤ mn (node c) := by
  rw [mn_node]; omega

lemma mn_le_mx : ∀ t : PTree n, mn t ≤ mx t
  | leaf => le_rfl
  | node c => by
      have h1 := mn_node_le c 0
      have h2 := mx_node_ge c 0
      have h3 := mn_le_mx (c 0)
      omega

lemma mn_pos_iff {t : PTree n} : 1 ≤ mn t ↔ ∃ c, t = node c := by
  cases t with
  | leaf => simp
  | node c => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => one_le_mn_node c⟩

lemma mx_node_mono {c c' : Fin (n + 1) → PTree n} (h : ∀ i, mx (c' i) ≤ mx (c i)) :
    mx (node c') ≤ mx (node c) := by
  rw [mx_node, mx_node]
  have := Finset.sup_mono_fun (s := Finset.univ) (f := fun i => mx (c' i)) (g := fun i => mx (c i))
    (fun i _ => h i)
  omega

lemma mx_node_eq_child (c : Fin (n + 1) → PTree n) : ∃ i, mx (node c) = 1 + mx (c i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => mx (c j))
    Finset.univ_nonempty
  exact ⟨i, le_antisymm (mx_node_le (fun j => hi j (Finset.mem_univ j))) (mx_node_ge c i)⟩

/-! ## Balance -/

/-- **`K`-balanced** (`cuts.md:3`: "A tree is balanced if at every interior vertex the longest
remaining leaf distance is at most a fixed constant times the shortest"). -/
def Balanced (K : ℕ) : PTree n → Prop
  | leaf => True
  | node c => mx (node c) ≤ K * mn (node c) ∧ ∀ i, Balanced K (c i)

lemma Balanced.root {K : ℕ} {c : Fin (n + 1) → PTree n} (h : Balanced K (node c)) :
    mx (node c) ≤ K * mn (node c) := h.1

lemma Balanced.child {K : ℕ} {c : Fin (n + 1) → PTree n} (h : Balanced K (node c))
    (i : Fin (n + 1)) : Balanced K (c i) := h.2 i

/-- At any vertex of a `K`-balanced tree, `mx ≤ K·mn` (trivially at a leaf). -/
lemma Balanced.mx_le {K : ℕ} : ∀ {t : PTree n}, Balanced K t → mx t ≤ K * mn t
  | leaf, _ => by simp
  | node _, h => h.1

/-! ## Lemma BAL: the balancing step of `cuts.md:47` -/

/-- **The balancing procedure of `cuts.md:47`** at a vertex of the *old* tree `t`, where the
earlier ancestors' marks impose the common remaining cap `a` ("earlier ancestors impose a common
cap `a` on the remaining depth").  At cap `0` the vertex is marked and becomes a leaf ("stop at the
first applicable mark").  Otherwise the vertex marks its descendants `4ρ` below it, `ρ = mn t`
computed on the old tree, so its children see the cap `min(a, 4ρ) − 1`. -/
def bal : ℕ → PTree n → PTree n
  | 0, _ => leaf
  | _ + 1, leaf => leaf
  | a + 1, node c => node (fun i => bal (min (a + 1) (4 * mn (node c)) - 1) (c i))

/-- **The procedure at a root** (no ancestor, `a = ∞`; any `a ≥ 4ρ` gives the same tree). -/
def balance (t : PTree n) : PTree n := bal (4 * mn t) t

@[simp] lemma bal_zero (t : PTree n) : bal 0 t = leaf := by cases t <;> rfl
@[simp] lemma bal_leaf (a : ℕ) : bal a (leaf : PTree n) = leaf := by cases a <;> rfl
lemma bal_node (a : ℕ) (c : Fin (n + 1) → PTree n) :
    bal (a + 1) (node c) = node (fun i => bal (min (a + 1) (4 * mn (node c)) - 1) (c i)) := rfl

/-- The cap bounds the new depth: `mx (bal a t) ≤ a`. -/
lemma mx_bal_le : ∀ (t : PTree n) (a : ℕ), mx (bal a t) ≤ a
  | leaf, a => by simp
  | node c, 0 => by simp
  | node c, a + 1 => by
      rw [bal_node]
      have hm := one_le_mn_node c
      refine le_trans (mx_node_le (k := min (a + 1) (4 * mn (node c)) - 1)
        (fun i => mx_bal_le (c i) _)) ?_
      omega

/-- **The maximum after balancing** (`cuts.md:47`: "the maximum at most `min(a, 4ρ(v))`"). -/
lemma mx_bal_le_min (t : PTree n) (a : ℕ) : mx (bal a t) ≤ min a (4 * mn t) := by
  cases t with
  | leaf => simp
  | node c =>
    cases a with
    | zero => simp
    | succ a =>
      rw [bal_node]
      have hm := one_le_mn_node c
      refine le_trans (mx_node_le (k := min (a + 1) (4 * mn (node c)) - 1)
        (fun i => mx_bal_le (c i) _)) ?_
      omega

/-- **The minimum after balancing** (`cuts.md:47`: "the new minimum is `min(a, ρ(v))`";
"Descendants cannot impose stops closer than `ρ(v)`" is the induction hypothesis here). -/
lemma mn_bal : ∀ (t : PTree n) (a : ℕ), mn (bal a t) = min a (mn t)
  | leaf, a => by simp
  | node c, 0 => by simp
  | node c, a + 1 => by
      rw [bal_node]
      set m := min (a + 1) (4 * mn (node c)) with hm
      have hpos := one_le_mn_node c
      have ih : ∀ i, mn (bal (m - 1) (c i)) = min (m - 1) (mn (c i)) := fun i => mn_bal (c i) _
      apply le_antisymm
      · -- upper bound: through a child realizing the old minimum, and through the cap
        obtain ⟨i, hi⟩ := exists_mn_node c
        have h1 := mn_node_le (fun j => bal (m - 1) (c j)) i
        rw [ih i] at h1
        omega
      · -- lower bound
        have h2 : ∀ i, min (m - 1) (mn (node c) - 1) ≤ mn (bal (m - 1) (c i)) := by
          intro i
          rw [ih i]
          have := mn_node_le c i
          omega
        have := le_mn_node h2
        omega

/-- **Lemma BAL** (`cuts.md:47`): the balancing procedure produces a `4`-balanced tree, at every
interior vertex, whatever the ancestor cap. -/
theorem bal_balanced : ∀ (t : PTree n) (a : ℕ), Balanced 4 (bal a t)
  | leaf, a => by simp [Balanced]
  | node c, 0 => by simp [Balanced]
  | node c, a + 1 => by
      have hroot : mx (bal (a + 1) (node c)) ≤ 4 * mn (bal (a + 1) (node c)) := by
        have h1 := mx_bal_le_min (node c) (a + 1)
        rw [mn_bal]
        omega
      rw [bal_node] at hroot ⊢
      exact ⟨hroot, fun i => bal_balanced (c i) _⟩

/-- **Lemma BAL at a root** (`a = ∞`). -/
theorem balance_balanced (t : PTree n) : Balanced 4 (balance t) := bal_balanced t _

lemma mn_balance (t : PTree n) : mn (balance t) = mn t := by
  rw [balance, mn_bal]; omega

lemma mx_balance_le (t : PTree n) : mx (balance t) ≤ 4 * mn t := by
  have := mx_bal_le_min t (4 * mn t); rw [balance]; omega

/-! ## Lemma BAL-OPS: common caps, subtrees, root restriction -/

/-- **A common-depth cap** (`cuts.md:47` last sentence; (N4) `ρ_i`; `levels.md:69` caps `r`). -/
def cap : ℕ → PTree n → PTree n
  | 0, _ => leaf
  | _ + 1, leaf => leaf
  | D + 1, node c => node (fun i => cap D (c i))

@[simp] lemma cap_zero (t : PTree n) : cap 0 t = leaf := by cases t <;> rfl
@[simp] lemma cap_leaf (D : ℕ) : cap D (leaf : PTree n) = leaf := by cases D <;> rfl
lemma cap_node (D : ℕ) (c : Fin (n + 1) → PTree n) :
    cap (D + 1) (node c) = node (fun i => cap D (c i)) := rfl

lemma mx_cap_le : ∀ (t : PTree n) (D : ℕ), mx (cap D t) ≤ D
  | leaf, D => by simp
  | node c, 0 => by simp
  | node c, D + 1 => by
      rw [cap_node]
      have := mx_node_le (k := D) (fun i => mx_cap_le (c i) D)
      omega

lemma mn_cap : ∀ (t : PTree n) (D : ℕ), mn (cap D t) = min D (mn t)
  | leaf, D => by simp
  | node c, 0 => by simp
  | node c, D + 1 => by
      rw [cap_node]
      apply le_antisymm
      · obtain ⟨i, hi⟩ := exists_mn_node c
        have h1 := mn_node_le (fun j => cap D (c j)) i
        rw [mn_cap (c i) D] at h1
        have h2 := mn_le_mx (node fun j => cap D (c j))
        have h3 : mx (node fun j => cap D (c j)) ≤ 1 + D := mx_node_le (fun j => mx_cap_le (c j) D)
        omega
      · have h2 : ∀ i, min D (mn (node c) - 1) ≤ mn (cap D (c i)) := by
          intro i
          rw [mn_cap (c i) D]
          have := mn_node_le c i
          omega
        have := le_mn_node h2
        omega

lemma mx_cap : ∀ (t : PTree n) (D : ℕ), mx (cap D t) = min D (mx t)
  | leaf, D => by simp
  | node c, 0 => by simp
  | node c, D + 1 => by
      rw [cap_node]
      apply le_antisymm
      · have h1 : mx (node fun j => cap D (c j)) ≤ 1 + D := mx_node_le (fun j => mx_cap_le (c j) D)
        have h2 : mx (node fun j => cap D (c j)) ≤ mx (node c) :=
          mx_node_mono (fun j => by rw [mx_cap (c j) D]; exact min_le_right _ _)
        omega
      · obtain ⟨i, hsup⟩ := mx_node_eq_child c
        have h1 := mx_node_ge (fun j => cap D (c j)) i
        rw [mx_cap (c i) D] at h1
        omega

/-- **Capping preserves balance** (`cuts.md:47`: "Capping an already balanced tree at any common
depth also preserves balance"; A Lemma BAL-OPS (a), B Lemma B2). -/
theorem cap_balanced {K : ℕ} (hK : 1 ≤ K) : ∀ (t : PTree n) (D : ℕ), Balanced K t →
    Balanced K (cap D t)
  | leaf, D, _ => by simp [Balanced]
  | node c, 0, _ => by simp [Balanced]
  | node c, D + 1, h => by
      have hroot : mx (cap (D + 1) (node c)) ≤ K * mn (cap (D + 1) (node c)) := by
        rw [mx_cap, mn_cap]
        have hb := h.root
        rcases le_total (D + 1) (mn (node c)) with hD | hD
        · rw [min_eq_left hD]
          calc min (D + 1) (mx (node c)) ≤ D + 1 := min_le_left _ _
            _ ≤ K * (D + 1) := Nat.le_mul_of_pos_left _ hK
        · rw [min_eq_right hD]
          exact le_trans (min_le_right _ _) hb
      rw [cap_node] at hroot ⊢
      exact ⟨hroot, fun i => cap_balanced hK (c i) D (h.child i)⟩

/-- **Dropping root slots keeps the ratio** (the forward branch, `levels.md:26–27`; A BAL-OPS (b),
B Lemma B3): if the new extremes satisfy `mx' ≤ mx` and `mn ≤ mn'`, then `mx ≤ K·mn` gives
`mx' ≤ K·mn'`. -/
theorem restrict_ratio {K mx mn mx' mn' : ℕ} (hb : mx ≤ K * mn) (h1 : mx' ≤ mx) (h2 : mn ≤ mn') :
    mx' ≤ K * mn' :=
  le_trans h1 (le_trans hb (Nat.mul_le_mul_left K h2))

/-! ## Subtrees at a path -/

/-- The subtree at a path (`none` if the path leaves the tree). -/
def sub : PTree n → List (Fin (n + 1)) → Option (PTree n)
  | t, [] => some t
  | leaf, _ :: _ => none
  | node c, i :: p => sub (c i) p

@[simp] lemma sub_nil (t : PTree n) : sub t [] = some t := by cases t <;> rfl
lemma sub_cons (c : Fin (n + 1) → PTree n) (i : Fin (n + 1)) (p : List (Fin (n + 1))) :
    sub (node c) (i :: p) = sub (c i) p := rfl

/-- **Subtrees of a balanced tree are balanced** (A BAL-OPS (c), B Lemma B3: "the subtree below
`y`", `levels.md:69`). -/
theorem Balanced.sub {K : ℕ} : ∀ {t : PTree n} (p : List (Fin (n + 1))) {s : PTree n},
    Balanced K t → PTree.sub t p = some s → Balanced K s
  | t, [], s, h, hs => by
      rw [sub_nil] at hs; cases hs; exact h
  | leaf, _ :: _, s, _, hs => by simp [PTree.sub] at hs
  | node c, i :: p, s, h, hs => by
      rw [sub_cons] at hs
      exact Balanced.sub p (h.child i) hs

/-- Depth along a path: `mn t ≤ |p| + mn s` for the subtree `s` at `p`. -/
lemma mn_sub_le : ∀ {t : PTree n} (p : List (Fin (n + 1))) {s : PTree n},
    sub t p = some s → mn t ≤ p.length + mn s
  | t, [], s, hs => by rw [sub_nil] at hs; cases hs; simp
  | leaf, _ :: _, s, hs => by simp [PTree.sub] at hs
  | node c, i :: p, s, hs => by
      rw [sub_cons] at hs
      have := mn_sub_le p hs
      have h2 := mn_node_le c i
      simp only [List.length_cons]
      omega

/-- A vertex at path `p` lies within `mx` of the root: `|p| + mx s ≤ mx t`. -/
lemma length_add_mx_sub_le : ∀ {t : PTree n} (p : List (Fin (n + 1))) {s : PTree n},
    sub t p = some s → p.length + mx s ≤ mx t
  | t, [], s, hs => by rw [sub_nil] at hs; cases hs; simp
  | leaf, _ :: _, s, hs => by simp [PTree.sub] at hs
  | node c, i :: p, s, hs => by
      rw [sub_cons] at hs
      have := length_add_mx_sub_le p hs
      have h2 := mx_node_ge c i
      simp only [List.length_cons]
      omega

/-- Every path shorter than the minimum pin depth stays interior; the subtree there keeps the
margin: if `|p| ≤ mn t` then `sub t p = some s` with `mn t ≤ |p| + mn s`, and `s` is interior when
`|p| < mn t`. -/
lemma sub_of_le_mn : ∀ {t : PTree n} (p : List (Fin (n + 1))), p.length ≤ mn t →
    ∃ s, sub t p = some s ∧ mn t ≤ p.length + mn s
  | t, [], _ => ⟨t, by simp⟩
  | leaf, _ :: _, h => by simp at h
  | node c, i :: p, h => by
      rw [sub_cons]
      have h2 : mn (node c) ≤ 1 + mn (c i) := mn_node_le c i
      simp only [List.length_cons] at h ⊢
      obtain ⟨s, hs, hm⟩ := sub_of_le_mn (t := c i) p (by omega)
      exact ⟨s, hs, by omega⟩

/-! ## Complete levels (`I_h` convention, LA-3 / LR3) -/

/-- **`h` complete levels**: no pin at relative depth `< h` (so `t_s ∈ I_h`; this is the
`IsCritOccTree d h` convention, `SCAngSSM.lean:493`). -/
def NoPinBelow : ℕ → PTree n → Prop
  | 0, _ => True
  | _ + 1, leaf => False
  | h + 1, node c => ∀ i, NoPinBelow h (c i)

theorem noPinBelow_iff : ∀ (h : ℕ) (t : PTree n), NoPinBelow h t ↔ h ≤ mn t
  | 0, t => by simp [NoPinBelow]
  | h + 1, leaf => by simp [NoPinBelow]
  | h + 1, node c => by
      simp only [NoPinBelow]
      constructor
      · intro hc
        have := le_mn_node (fun i => (noPinBelow_iff h (c i)).1 (hc i))
        omega
      · intro hm i
        have := mn_node_le c i
        exact (noPinBelow_iff h (c i)).2 (by omega)

/-! ## The layout (`projection.md:19`) -/

/-- **The layout test** (`projection.md:19`: "For balanced trees the rule to use a regular block if
the minimum pin depth is at least `L+b+2`, and a last piece otherwise, suffices"), read on the
pre-promotion, pre-shortening tree whose leaves are all pin types (LA-2 / LR2). -/
def IsRegular (L b : ℕ) (t : PTree n) : Prop := L + b + 2 ≤ mn t

/-- **(i) Regular roots are complete through depth `L+b+1`** (A LAYOUT (i), B (a)): no pin at
relative depth `< L+b+2`, in particular none inside the block (depth `< L`) and none on the
shell. -/
theorem regular_noPinBelow {L b : ℕ} {t : PTree n} (h : IsRegular L b t) :
    NoPinBelow (L + b + 2) t := (noPinBelow_iff _ _).2 h

/-- **(i′) The shell**: every one of the `d^L` paths of length `L` below a regular root ends at an
interior shell site `s` with `b+2 ≤ mn s` ("a complete shell at depth `L` below its root with all
shell vertices interior and at least `b` complete further levels to the first pin"). -/
theorem regular_shell {L b : ℕ} {t : PTree n} (h : IsRegular L b t) (p : List (Fin (n + 1)))
    (hp : p.length = L) : ∃ s, sub t p = some s ∧ b + 2 ≤ mn s ∧ ∃ c, s = node c := by
  obtain ⟨s, hs, hm⟩ := sub_of_le_mn (t := t) p (by unfold IsRegular at h; omega)
  have h2 : b + 2 ≤ mn s := by unfold IsRegular at h; omega
  exact ⟨s, hs, h2, mn_pos_iff.1 (by omega)⟩

/-- **(ii) Last pieces are short** (A LAYOUT (ii), B (b); `projection.md:19` "The local ratio of
maximum to minimum remaining depth bounds the depth of the last piece"): an interior last-piece
root of a `K`-balanced tree has depth `≤ K(L+b+1)`. -/
theorem last_piece_le {K L b : ℕ} {t : PTree n} (hb : Balanced K t) (hl : ¬ IsRegular L b t) :
    mx t ≤ K * (L + b + 1) := by
  unfold IsRegular at hl
  exact le_trans hb.mx_le (Nat.mul_le_mul_left K (by omega))

/-- **The recursive layout**: a root is either a last piece of depth `≤ B`, or a regular root all
of whose shell sites (paths of length `L`) carry a valid layout. -/
inductive LayoutOK (L b B : ℕ) : PTree n → Prop
  | last (t : PTree n) : ¬ IsRegular L b t → mx t ≤ B → LayoutOK L b B t
  | reg (t : PTree n) : IsRegular L b t →
      (∀ (p : List (Fin (n + 1))) (s : PTree n), p.length = L → sub t p = some s →
        LayoutOK L b B s) → LayoutOK L b B t

/-- **The whole layout of a `4`-balanced tree exists with `B_last = 4(L+b+1)`** (repair LA-1 /
LR1): every last piece has depth `≤ 4(L+b+1)`. -/
theorem layoutOK_of_balanced {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), mx t ≤ m → Balanced 4 t → LayoutOK L b (4 * (L + b + 1)) t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm hb
    by_cases hr : IsRegular L b t
    · refine LayoutOK.reg t hr (fun p s hp hs => ?_)
      have h1 := length_add_mx_sub_le p hs
      have h2 : mx s < m := by omega
      exact ih (mx s) (by omega) s le_rfl (hb.sub p hs)
    · exact LayoutOK.last t hr (last_piece_le hb hr)

/-! ## Promotions (`projection.md:104`) -/

/-- **One-step promotions** (`projection.md:104`: "For each real terminal occurrence `(v,a)`,
promote the cut to `a` … A higher stop supersedes any stops below it"): a cut is made at a vertex
having a leaf child in the original tree, and replaces its subtree by a leaf. -/
inductive Prom : PTree n → PTree n → Prop
  | refl (t : PTree n) : Prom t t
  | cut (c : Fin (n + 1) → PTree n) (i : Fin (n + 1)) : c i = leaf → Prom (node c) leaf
  | node (c c' : Fin (n + 1) → PTree n) : (∀ i, Prom (c i) (c' i)) → Prom (node c) (node c')

/-- A cut vertex has `mn = 1` (it has a leaf child). -/
lemma mn_cut {c : Fin (n + 1) → PTree n} {i : Fin (n + 1)} (h : c i = leaf) : mn (node c) = 1 := by
  have h1 := mn_node_le c i
  rw [h, mn_leaf] at h1
  have := one_le_mn_node c
  omega

/-- **(iii-2) A promotion deletes a subtree of depth `≤ K`** in a `K`-balanced tree (`projection.md:19`
"Promotion removes at most a bounded-depth piece by the same balance condition"). -/
theorem prom_cut_mx_le {K : ℕ} {c : Fin (n + 1) → PTree n} {i : Fin (n + 1)}
    (hb : Balanced K (node c)) (h : c i = leaf) : mx (node c) ≤ K := by
  have := hb.root; rw [mn_cut h] at this; omega

/-- Promotions only delete: the depth does not grow. -/
lemma mx_prom_le : ∀ {t t' : PTree n}, Prom t t' → mx t' ≤ mx t
  | _, _, Prom.refl _ => le_rfl
  | _, _, Prom.cut _ _ _ => by simp
  | _, _, Prom.node c c' h => mx_node_mono (fun i => mx_prom_le (h i))

/-- **One promotion step moves pins up by at most one**: `mn t ≤ mn t' + 1`. -/
lemma mn_le_prom : ∀ {t t' : PTree n}, Prom t t' → mn t ≤ mn t' + 1
  | _, _, Prom.refl _ => by omega
  | _, _, Prom.cut _ _ h => by rw [mn_cut h]; simp
  | _, _, Prom.node c c' h => by
      obtain ⟨i, hi⟩ := exists_mn_node c'
      have h1 := mn_node_le c i
      have h2 := mn_le_prom (h i)
      omega

/-- **(iii-1) No cut at a vertex with `mn ≥ 2`**: such a vertex survives as an interior vertex
with promoted children.  Regular roots (`mn ≥ L+b+2`) and shell sites (`mn ≥ b+2`) are never
promoted. -/
theorem prom_node_of_two_le {t t' : PTree n} (hp : Prom t t') (h2 : 2 ≤ mn t) :
    ∃ c c', t = node c ∧ t' = node c' ∧ ∀ i, Prom (c i) (c' i) := by
  cases hp with
  | refl =>
    obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ mn t)
    exact ⟨c, c, rfl, rfl, fun i => Prom.refl _⟩
  | cut c i h => rw [mn_cut h] at h2; omega
  | node c c' h => exact ⟨c, c', rfl, rfl, h⟩

/-- **(iii-3) After promotions a regular root keeps pins at depth `≥ L+b+1`** (B (d): "In `T¹`,
every regular root `v` has its first pin at depth `≥ L+b+1`"). -/
theorem regular_after_prom {L b : ℕ} {t t' : PTree n} (h : IsRegular L b t) (hp : Prom t t') :
    L + b + 1 ≤ mn t' := by
  have := mn_le_prom hp; unfold IsRegular at h; omega

/-! ## Shortening (`shortening.md:13`) -/

/-- **Shortening at stopped roots at relative depth `≥ k`** (`shortening.md:13`: "At the first
block roots with `W_v` at least the threshold, replace the remaining subtree by the full piece with
pins `b+1` steps below the root").  A stopped subtree must have minimum pin depth `≥ b+1` (it is a
regular root, so in fact `≥ L+b+2`). -/
inductive Short (b : ℕ) : ℕ → PTree n → PTree n → Prop
  | refl (k : ℕ) (t : PTree n) : Short b k t t
  | stop (t : PTree n) : b + 1 ≤ mn t → Short b 0 t (cap (b + 1) t)
  | node0 (c c' : Fin (n + 1) → PTree n) : (∀ i, Short b 0 (c i) (c' i)) →
      Short b 0 (node c) (node c')
  | nodeS (k : ℕ) (c c' : Fin (n + 1) → PTree n) : (∀ i, Short b k (c i) (c' i)) →
      Short b (k + 1) (node c) (node c')

/-- **A stopped piece is the full piece of depth `b+1`** (`shortening.md:13`; A (iv-1), B (e)):
it lies inside the original tree and has `mn = mx = b+1`. -/
theorem stopped_piece {b : ℕ} {t : PTree n} (h : b + 1 ≤ mn t) :
    mn (cap (b + 1) t) = b + 1 ∧ mx (cap (b + 1) t) = b + 1 := by
  have := mn_le_mx t
  rw [mn_cap, mx_cap]; omega

/-- Shortening at relative depth `≥ k` keeps pins at depth `≥ min(mn, k+b+1)`. -/
lemma mn_short {b : ℕ} : ∀ {k : ℕ} {t t' : PTree n}, Short b k t t' →
    min (mn t) (k + b + 1) ≤ mn t'
  | _, _, _, Short.refl _ _ => min_le_left _ _
  | _, _, _, Short.stop t h => by rw [(stopped_piece h).1]; omega
  | _, _, _, Short.node0 c c' h => by
      obtain ⟨i, hi⟩ := exists_mn_node c'
      have h1 := mn_node_le c i
      have h2 := mn_short (h i)
      omega
  | _, _, _, Short.nodeS k c c' h => by
      obtain ⟨i, hi⟩ := exists_mn_node c'
      have h1 := mn_node_le c i
      have h2 := mn_short (h i)
      omega

/-- Shortening only deletes: the depth does not grow. -/
lemma mx_short_le {b : ℕ} : ∀ {k : ℕ} {t t' : PTree n}, Short b k t t' → mx t' ≤ mx t
  | _, _, _, Short.refl _ _ => le_rfl
  | _, _, _, Short.stop t _ => by rw [mx_cap]; exact min_le_right _ _
  | _, _, _, Short.node0 c c' h => mx_node_mono (fun i => mx_short_le (h i))
  | _, _, _, Short.nodeS k c c' h => mx_node_mono (fun i => mx_short_le (h i))

/-- **(iv) Shortening, then promotion** (repair LA-3 / LR3): if `v` is a regular root and the
stopped roots below it lie at relative depth `≥ L` (the shell sites or deeper piece roots), then
after shortening and promotions every pin below `v` is at depth `≥ L+b`; so every shell site has
`b` complete levels (`t_s ∈ I_b`). -/
theorem regular_after_short_prom {L b : ℕ} {t t₁ t₂ : PTree n} (h : IsRegular L b t)
    (hs : Short b L t t₁) (hp : Prom t₁ t₂) : L + b ≤ mn t₂ := by
  have h1 := mn_short hs
  have h2 := mn_le_prom hp
  unfold IsRegular at h
  omega

/-- The shell sites after shortening and promotion have `b` complete levels (`NoPinBelow b`). -/
theorem shell_after_short_prom {L b : ℕ} {t t₁ t₂ : PTree n} (h : IsRegular L b t)
    (hs : Short b L t t₁) (hp : Prom t₁ t₂) (p : List (Fin (n + 1))) (hpL : p.length = L) :
    ∃ s, sub t₂ p = some s ∧ NoPinBelow b s := by
  have hm := regular_after_short_prom h hs hp
  obtain ⟨s, hs', hms⟩ := sub_of_le_mn (t := t₂) p (by omega)
  exact ⟨s, hs', (noPinBelow_iff _ _).2 (by omega)⟩

/-! ## Complete trees and the two witnesses -/

/-- The complete tree of depth `h`. -/
def full : ℕ → PTree n
  | 0 => leaf
  | h + 1 => node (fun _ => full h)

lemma mn_full : ∀ h : ℕ, mn (full h : PTree n) = h
  | 0 => rfl
  | h + 1 => by
      show mn (node fun _ => full h) = h + 1
      have h1 := mn_node_le (fun _ : Fin (n + 1) => (full h : PTree n)) 0
      have h2 := le_mn_node (c := fun _ : Fin (n + 1) => (full h : PTree n)) (k := h)
        (fun _ => by rw [mn_full h])
      simp only [mn_full h] at h1
      omega

/-- **Tightness of `B_last = 4(L+b+1)`** (A §2.5 (ii), B X1): for `d ≥ 2` there is a tree,
produced by the balancing procedure of `cuts.md:47` (so `4`-balanced), whose root is a last piece
(`mn = L+b+1 < L+b+2`) of depth exactly `4(L+b+1)`.  Hence any constant `B` bounding last pieces
must be `≥ 4(L+b+1)`; the literal `B = b+L+2` of `projection.md:19` is insufficient. -/
theorem last_piece_tight (L b : ℕ) :
    ∃ t : PTree (n + 1), Balanced 4 t ∧ ¬ IsRegular L b t ∧ mn t = L + b + 1 ∧
      mx t = 4 * (L + b + 1) := by
  set m := L + b + 1 with hm
  let c0 : Fin (n + 2) → PTree (n + 1) := fun i => if i = 0 then full (m - 1) else full (4 * m)
  have hmn0 : mn (node c0) = m := by
    apply le_antisymm
    · have h0 : c0 0 = full (m - 1) := by simp [c0]
      have := mn_node_le c0 0
      rw [h0, mn_full] at this
      omega
    · have := le_mn_node (c := c0) (k := m - 1) (fun i => by
        simp only [c0]; split_ifs <;> rw [mn_full]; omega)
      omega
  refine ⟨balance (node c0), balance_balanced _, ?_, ?_, ?_⟩
  · unfold IsRegular; rw [mn_balance, hmn0]; omega
  · rw [mn_balance, hmn0]
  · apply le_antisymm
    · have := mx_balance_le (node c0); rw [hmn0] at this; exact this
    · -- the deep child `1` keeps depth `4m − 1` after balancing
      have hb : balance (node c0) = node (fun i => bal (min (4 * m) (4 * m) - 1) (c0 i)) := by
        unfold balance
        rw [hmn0]
        obtain ⟨k, hk⟩ : ∃ k, 4 * m = k + 1 := ⟨4 * m - 1, by omega⟩
        rw [hk, bal_node, ← hk, hmn0]
      rw [hb]
      have h3 : c0 1 = full (4 * m) := by
        have h10 : (1 : Fin (n + 2)) ≠ 0 := by
          rw [Ne, Fin.one_eq_zero_iff]; omega
        simp only [c0, if_neg h10]
      have h1 := mx_node_ge (fun i => bal (min (4 * m) (4 * m) - 1) (c0 i)) 1
      beta_reduce at h1
      have h2 := mn_le_mx (bal (min (4 * m) (4 * m) - 1) (c0 1))
      rw [mn_bal, h3, mn_full] at h2
      rw [h3] at h1
      omega

/-! ### The off-by-one witness (A C6 / §2.5 (iv), B X3) -/

/-- `spine k H s`: the complete tree of depth `H` with the subtree at the path `0^k` replaced by
`s` (siblings along the path are complete). -/
def spine : ℕ → ℕ → PTree n → PTree n
  | 0, _, s => s
  | k + 1, H, s => node (fun i => if i = 0 then spine k (H - 1) s else full (H - 1))

lemma spine_full : ∀ (k H : ℕ), k ≤ H → (spine k H (full (H - k)) : PTree n) = full H
  | 0, H, _ => by simp [spine]
  | k + 1, H, hk => by
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      have ih := spine_full k H' (by omega)
      have e : H' + 1 - (k + 1) = H' - k := by omega
      simp only [spine, e, Nat.add_sub_cancel, ih, ite_self]
      rfl

lemma cap_full : ∀ (D h : ℕ), (cap D (full h) : PTree n) = full (min D h)
  | 0, h => by simp [full]
  | D + 1, 0 => by simp [full]
  | D + 1, h + 1 => by
      show cap (D + 1) (node fun _ => full h) = full (min (D + 1) (h + 1))
      have e : min (D + 1) (h + 1) = min D h + 1 := by omega
      rw [cap_node, cap_full D h, e]
      rfl

lemma short_spine {b : ℕ} {s s' : PTree n} (hs : Short b 0 s s') :
    ∀ (k H : ℕ), Short b k (spine k H s) (spine k H s')
  | 0, H => hs
  | k + 1, H => by
      refine Short.nodeS k _ _ (fun i => ?_)
      split_ifs
      · exact short_spine hs k (H - 1)
      · exact Short.refl _ _

lemma prom_spine {s s' : PTree n} (hs : Prom s s') :
    ∀ (k H : ℕ), Prom (spine k H s) (spine k H s')
  | 0, H => hs
  | k + 1, H => by
      refine Prom.node _ _ (fun i => ?_)
      split_ifs
      · exact prom_spine hs k (H - 1)
      · exact Prom.refl _

lemma sub_spine (s : PTree n) : ∀ (k H : ℕ), sub (spine k H s) (List.replicate k 0) = some s
  | 0, H => by simp [spine]
  | k + 1, H => by
      rw [List.replicate_succ]
      show sub (node _) (0 :: List.replicate k 0) = some s
      rw [sub_cons, if_pos rfl]
      exact sub_spine s k (H - 1)

lemma sub_append : ∀ {t : PTree n} (p q : List (Fin (n + 1))) {s : PTree n},
    sub t p = some s → sub t (p ++ q) = sub s q
  | t, [], q, s, hs => by rw [sub_nil] at hs; cases hs; simp
  | leaf, _ :: _, q, s, hs => by simp [PTree.sub] at hs
  | node c, i :: p, q, s, hs => by
      rw [sub_cons] at hs
      rw [List.cons_append, sub_cons]
      exact sub_append p q hs

/-- **The off-by-one is real** (A C6 / §2.5 (iv-3), B X3): for every `L, b` there are a regular root
`t` (a complete tree), a shortening at one shell site (relative depth `L`) and one promotion, after
which the pin depth below the regular root is exactly `L+b`.  So the literal post-promotion
predicate "every vertex at depth `< L+b+1` below a regular root is interior" (K5-VERDICT R4,
synthesis D-5) **fails** after shortening, while the `I_b` form `L+b ≤ mn`
(`regular_after_short_prom`) holds; the stopped shell site has exactly `b` complete levels. -/
theorem off_by_one (L b : ℕ) :
    ∃ t t₁ t₂ : PTree n, IsRegular L b t ∧ Short b L t t₁ ∧ Prom t₁ t₂ ∧ mn t₂ = L + b ∧
      ¬ NoPinBelow (L + b + 1) t₂ := by
  set H := L + b + 2
  have hfull : (full H : PTree n) = spine L H (full (b + 2)) := by
    have := spine_full (n := n) L H (by omega)
    rw [show H - L = b + 2 by omega] at this
    exact this.symm
  have hstop : Short b 0 (full (b + 2) : PTree n) (full (b + 1)) := by
    have := Short.stop (b := b) (full (b + 2) : PTree n) (by rw [mn_full]; omega)
    rwa [cap_full, show min (b + 1) (b + 2) = b + 1 by omega] at this
  have hpr : Prom (full (b + 1) : PTree n) (spine b (b + 1) leaf) := by
    have e := spine_full (n := n) b (b + 1) (by omega)
    rw [show b + 1 - b = 1 by omega] at e
    rw [← e]
    exact prom_spine (Prom.cut (fun _ => leaf) 0 rfl) b (b + 1)
  refine ⟨full H, spine L H (full (b + 1)), spine L H (spine b (b + 1) leaf), ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsRegular; rw [mn_full]
  · rw [hfull]; exact short_spine hstop L H
  · exact prom_spine hpr L H
  · have hreg : IsRegular L b (full H : PTree n) := by unfold IsRegular; rw [mn_full]
    have hlow := regular_after_short_prom hreg (by rw [hfull]; exact short_spine hstop L H)
      (prom_spine hpr L H)
    have hsub : sub (spine L H (spine b (b + 1) leaf) : PTree n)
        (List.replicate L 0 ++ List.replicate b 0) = some leaf := by
      rw [sub_append _ _ (sub_spine _ L H), sub_spine]
    have hup := mn_sub_le _ hsub
    simp only [List.length_append, List.length_replicate, mn_leaf] at hup
    omega
  · rw [noPinBelow_iff]
    have hsub : sub (spine L H (spine b (b + 1) leaf) : PTree n)
        (List.replicate L 0 ++ List.replicate b 0) = some leaf := by
      rw [sub_append _ _ (sub_spine _ L H), sub_spine]
    have hup := mn_sub_le _ hsub
    simp only [List.length_append, List.length_replicate, mn_leaf] at hup
    omega

end PTree

end CritFPTAS.Probe2Layout
