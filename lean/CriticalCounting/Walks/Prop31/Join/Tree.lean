import CriticalCounting.Walks.HardCore.Hist
import CriticalCounting.Walks.HardCore.SampleRun
import CriticalCounting.HardCore.Geometry.Paths

/-!
# Join/Tree: the prefix tree of a directed start and its vertex lists (B3 §1.2)

Blueprint B3 §1.2: "Fix a directed start `y = (y, ι)`. For a slot word `w ∈ Fin(d)^t` define
recursively the own state `o_0 = (V, y, ι)`, `o_{k+1}` = Lean `child` of `o_k` through slot `w_k`
… `w` is in the tree `T_y` iff every step exists. Write `v_w` for the last vertex,
`E_w = V ∖ S(o_t)` (the emissions of the strict prefix: departing pivots and their earlier slot
neighbours). Facts (ROUTINE): (i) vertex sequences of tree words are vertex-simple (each departing
pivot is in `E_w`); (ii) the tree does not depend on any prior `D'` or on `U`; (iii) the vertex
sequence determines the slot word (`PortInj`)."

Paper §8 ("Joining two paths"): "Joining one to `p` gives a vertex-simple word, since every
earlier pivot has been erased."

## Lean

The start is an arbitrary state `s₀ : HState V d` (alive set, vertex, incoming port); the blueprint's
own state is `s₀ = ⟨univ, y, ι⟩`. A word is in the tree iff `P.runF s₀ t w` is `some` (`Live`); its
state is `stOf` (alive set `S_w`, last vertex `v_w = (stOf …).x`), so `E_w = s₀.S ∖ S_w`.

* `vlist P s₀ t w`: the vertex list `[x_t, …, x_1, x_0]`, **head first** as in `Walk/Basic.lean`
  and `Geometry/Paths.lean` (`x_0 = s₀.x`, `x_t = v_w`).
* `vlist_tail_not_mem`: every vertex of the strict prefix is erased, `x_j ∉ S_w` for `j < t`
  (fact (i)); `vlist_mem_SP`: the vertex list is a simple path of `G` (`SP G`).
* `vlist_inj`: with injective ports (`PortInj`), two live words of the same length with the same
  vertex list are equal (fact (iii)).
* `vlist_pre`: the vertex list of the length-`j` prefix is `(vlist w).drop (t − j)`;
  `stOf_pre_succ_sub`, `stOf_sub`: alive sets decrease along a live word;
  `sdiff_stOf_succ_sub`: one departure erases only the departing vertex and some of its
  neighbours (`S_j ∖ S_{j+1} ⊆ N[x_j]`, the ordered deletion emission).

Fact (ii) holds by construction (the tree only uses `s₀`).

## Deviations

* General start state `s₀` (any alive set) instead of `⟨univ, y, ι⟩`; the blueprint's case is
  `s₀.S = univ`. The vertex `x_0 = s₀.x` need not lie in `s₀.S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Finset CriticalCounting CriticalCounting.Walks.HardCore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s₀ : HState V d)

/-- The word `w` of length `t` is in the prefix tree of `s₀` (every step exists). -/
def Live (t : ℕ) (w : Word d t) : Prop := (P.runF s₀ t w).isSome = true

instance (t : ℕ) (w : Word d t) : Decidable (Live P s₀ t w) := by unfold Live; infer_instance

/-- The state reached by `w` (`s₀` as a junk value on dead words). -/
def stOf (t : ℕ) (w : Word d t) : HState V d := (P.runF s₀ t w).getD s₀

/-- The vertex list `[x_t, …, x_1, x_0]` (head first) of a word. -/
def vlist : (t : ℕ) → Word d t → List V
  | 0, _ => [s₀.x]
  | t + 1, w => (stOf P s₀ (t + 1) w).x :: vlist t (Fin.init w)

variable {P s₀}

lemma stOf_zero (w : Word d 0) : stOf P s₀ 0 w = s₀ := rfl

lemma runF_eq_some_stOf {t : ℕ} {w : Word d t} (h : Live P s₀ t w) :
    P.runF s₀ t w = some (stOf P s₀ t w) := by
  unfold Live at h; unfold stOf
  rcases h' : P.runF s₀ t w with _ | s
  · rw [h'] at h; simp at h
  · rfl

lemma live_init {t : ℕ} {w : Word d (t + 1)} (h : Live P s₀ (t + 1) w) :
    Live P s₀ t (Fin.init w) := by
  unfold Live at h ⊢
  simp only [PortNumbering.runF] at h
  rcases h0 : P.runF s₀ t (Fin.init w) with _ | st
  · rw [h0] at h; simp at h
  · rfl

/-- One step of a live word is a `child` step. -/
lemma child_stOf {t : ℕ} {w : Word d (t + 1)} (h : Live P s₀ (t + 1) w) :
    P.child (stOf P s₀ t (Fin.init w)) (w (Fin.last t)) = some (stOf P s₀ (t + 1) w) := by
  have h1 := runF_eq_some_stOf (live_init h)
  have h2 := runF_eq_some_stOf h
  simp only [PortNumbering.runF, h1, Option.bind_some] at h2
  exact h2

/-- Unfolding a `child` step. -/
lemma child_eq_some {s s' : HState V d} {k : Fin d} (h : P.child s k = some s') :
    P.slotNbr s k = some s'.x ∧ s'.x ∈ P.childSet s k ∧ s'.S = P.childSet s k := by
  unfold PortNumbering.child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.childSet s k
    · rw [if_pos hmem] at h
      cases h
      exact ⟨rfl, hmem, rfl⟩
    · rw [if_neg hmem] at h; cases h

lemma childSet_sub (s : HState V d) (k : Fin d) : P.childSet s k ⊆ s.S.erase s.x :=
  sdiff_subset

lemma adj_of_slotNbr {s : HState V d} {k : Fin d} {u : V} (h : P.slotNbr s k = some u) :
    G.Adj s.x u :=
  (P.adj_iff s.x u).mpr ⟨_, h⟩

/-- One departure: the child alive set is inside the parent's, without the departing vertex. -/
lemma stOf_succ_sub {t : ℕ} {w : Word d (t + 1)} (h : Live P s₀ (t + 1) w) :
    (stOf P s₀ (t + 1) w).S ⊆ (stOf P s₀ t (Fin.init w)).S.erase (stOf P s₀ t (Fin.init w)).x := by
  obtain ⟨-, -, hS⟩ := child_eq_some (child_stOf h)
  rw [hS]; exact childSet_sub _ _

/-- The new vertex is alive in the child state. -/
lemma stOf_succ_mem {t : ℕ} {w : Word d (t + 1)} (h : Live P s₀ (t + 1) w) :
    (stOf P s₀ (t + 1) w).x ∈ (stOf P s₀ (t + 1) w).S := by
  obtain ⟨-, hm, hS⟩ := child_eq_some (child_stOf h)
  rw [hS]; exact hm

/-- The new vertex is a neighbour of the departing one. -/
lemma stOf_succ_adj {t : ℕ} {w : Word d (t + 1)} (h : Live P s₀ (t + 1) w) :
    G.Adj (stOf P s₀ t (Fin.init w)).x (stOf P s₀ (t + 1) w).x :=
  adj_of_slotNbr (child_eq_some (child_stOf h)).1

/-- **Ordered deletion emission**: one departure erases only the departing vertex and some of its
neighbours, `S_j ∖ S_{j+1} ⊆ N[x_j]`. -/
lemma sdiff_stOf_succ_sub {t : ℕ} {w : Word d (t + 1)} (h : Live P s₀ (t + 1) w) :
    (stOf P s₀ t (Fin.init w)).S \ (stOf P s₀ (t + 1) w).S
      ⊆ insert (stOf P s₀ t (Fin.init w)).x (G.neighborFinset (stOf P s₀ t (Fin.init w)).x) := by
  obtain ⟨-, -, hS⟩ := child_eq_some (child_stOf h)
  rw [hS]
  intro a ha
  set s := stOf P s₀ t (Fin.init w)
  obtain ⟨haS, hnot⟩ := mem_sdiff.mp ha
  rw [mem_insert, SimpleGraph.mem_neighborFinset]
  by_cases hax : a = s.x
  · exact Or.inl hax
  · right
    have : a ∈ (((P.slots s).take (w (Fin.last t))).filterMap id).toFinset := by
      by_contra hc
      exact hnot (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hax, haS⟩, hc⟩)
    have h2 : a ∈ ((P.slots s).filterMap id).toFinset := by
      simp only [List.mem_toFinset, List.mem_filterMap, id] at this ⊢
      obtain ⟨o, ho, hoa⟩ := this
      exact ⟨o, List.mem_of_mem_take ho, hoa⟩
    obtain ⟨k, hk⟩ := (P.mem_slots_somes s a).mp h2
    exact adj_of_slotNbr hk

/-! ### Vertex lists -/

lemma length_vlist : ∀ (t : ℕ) (w : Word d t), (vlist P s₀ t w).length = t + 1
  | 0, _ => rfl
  | t + 1, w => by simp [vlist, length_vlist t (Fin.init w)]

lemma vlist_ne_nil (t : ℕ) (w : Word d t) : vlist P s₀ t w ≠ [] := by
  intro h; have := length_vlist (P := P) (s₀ := s₀) t w; rw [h] at this; simp at this

lemma vlist_succ (t : ℕ) (w : Word d (t + 1)) :
    vlist P s₀ (t + 1) w = (stOf P s₀ (t + 1) w).x :: vlist P s₀ t (Fin.init w) := rfl

lemma vlist_head : ∀ (t : ℕ) (w : Word d t), (vlist P s₀ t w).head? = some (stOf P s₀ t w).x
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma vlist_getLast : ∀ (t : ℕ) (w : Word d t), (vlist P s₀ t w).getLast? = some s₀.x
  | 0, _ => rfl
  | t + 1, w => by
    rw [vlist_succ, List.getLast?_cons, vlist_getLast t (Fin.init w)]
    rfl

lemma vlist_tail (t : ℕ) (w : Word d t) :
    vlist P s₀ t w = (stOf P s₀ t w).x :: (vlist P s₀ t w).tail := by
  have h := vlist_head (P := P) (s₀ := s₀) t w
  rcases hl : vlist P s₀ t w with _ | ⟨a, l⟩
  · exact absurd hl (vlist_ne_nil t w)
  · rw [hl] at h; simp at h; simp [h]

/-- Alive sets decrease along a live word: `S_w ⊆ s₀.S`. -/
lemma stOf_sub : ∀ {t : ℕ} {w : Word d t}, Live P s₀ t w → (stOf P s₀ t w).S ⊆ s₀.S
  | 0, _, _ => subset_rfl
  | _ + 1, _, h => (stOf_succ_sub h).trans ((erase_subset _ _).trans (stOf_sub (live_init h)))

/-- **Every vertex of the strict prefix is erased** (fact (i)): `x_j ∉ S_w` for `j < t`. -/
lemma vlist_tail_not_mem : ∀ {t : ℕ} {w : Word d t}, Live P s₀ t w →
    ∀ a ∈ (vlist P s₀ t w).tail, a ∉ (stOf P s₀ t w).S
  | 0, _, _ => by simp [vlist]
  | t + 1, w, h => by
    intro a ha haS
    rw [vlist_succ, List.tail_cons, vlist_tail] at ha
    have hsub := stOf_succ_sub h haS
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (notMem_erase _ _) hsub
    · exact vlist_tail_not_mem (live_init h) a ha' (mem_of_mem_erase hsub)

/-- The vertex list of a live word is vertex-simple. -/
lemma vlist_nodup : ∀ {t : ℕ} {w : Word d t}, Live P s₀ t w → (vlist P s₀ t w).Nodup
  | 0, _, _ => List.nodup_singleton _
  | t + 1, w, h => by
    rw [vlist_succ]
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, vlist_nodup (live_init h)⟩
    have : (stOf P s₀ (t + 1) w).x ∈ (vlist P s₀ (t + 1) w).tail := by
      rw [vlist_succ]; exact hmem
    exact vlist_tail_not_mem h _ this (stOf_succ_mem h)

/-- The vertex list of a live word is an adjacency chain. -/
lemma vlist_chain : ∀ {t : ℕ} {w : Word d t}, Live P s₀ t w → (vlist P s₀ t w).IsChain G.Adj
  | 0, _, _ => List.isChain_singleton _
  | t + 1, w, h => by
    rw [vlist_succ, vlist_tail t (Fin.init w)]
    refine List.isChain_cons_cons.mpr ⟨(stOf_succ_adj h).symm, ?_⟩
    rw [← vlist_tail]
    exact vlist_chain (live_init h)

/-- The vertex list of a live word is a simple path of `G`. -/
lemma vlist_mem_SP {t : ℕ} {w : Word d t} (h : Live P s₀ t w) :
    vlist P s₀ t w ∈ HardCore.Geometry.SP G :=
  HardCore.Geometry.mem_SP.mpr ⟨vlist_ne_nil t w, vlist_nodup h, vlist_chain h⟩

/-- Live words are shorter than `|V|`. -/
lemma live_lt_card {t : ℕ} {w : Word d t} (h : Live P s₀ t w) : t < Fintype.card V := by
  have := (vlist_nodup h).length_le_card
  rw [length_vlist] at this
  omega

/-- **Fact (iii)**: with injective ports, a live word is determined by its vertex list. -/
theorem vlist_inj (hinj : PortInj P) : ∀ {t : ℕ} {w w' : Word d t}, Live P s₀ t w →
    Live P s₀ t w' → vlist P s₀ t w = vlist P s₀ t w' → w = w'
  | 0, w, w', _, _, _ => Subsingleton.elim w w'
  | t + 1, w, w', h, h', he => by
    rw [vlist_succ, vlist_succ] at he
    obtain ⟨hx, htl⟩ := List.cons.inj he
    have hi : Fin.init w = Fin.init w' := vlist_inj hinj (live_init h) (live_init h') htl
    have c1 := child_eq_some (child_stOf h)
    have c2 := child_eq_some (child_stOf h')
    rw [hi] at c1
    rw [hx] at c1
    have e : (stOf P s₀ t (Fin.init w')).inc.succAbove (w (Fin.last t))
        = (stOf P s₀ t (Fin.init w')).inc.succAbove (w' (Fin.last t)) :=
      hinj _ _ _ _ c1.1 c2.1
    have hl : w (Fin.last t) = w' (Fin.last t) := Fin.succAbove_right_injective e
    rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', hi, hl]

/-! ### Prefixes -/

lemma pre_succ_init {t j : ℕ} (w : Word d (t + 1)) (hj : j ≤ t) :
    pre (Fin.init w) j hj = pre w j (by omega) := by
  funext k; simp only [pre, Fin.init]; congr 1

lemma init_pre_succ {t j : ℕ} (w : Word d t) (hj : j + 1 ≤ t) :
    Fin.init (pre w (j + 1) hj) = pre w j (by omega) := by
  funext k; simp only [pre, Fin.init]; congr 1

lemma live_pre {t : ℕ} {w : Word d t} (h : Live P s₀ t w) (j : ℕ) (hj : j ≤ t) :
    Live P s₀ j (pre w j hj) :=
  Hist.isSome_pre P s₀ w j hj h

/-- The vertex list of a prefix is a final segment of the vertex list. -/
lemma vlist_pre : ∀ {t : ℕ} (w : Word d t) (j : ℕ) (hj : j ≤ t),
    vlist P s₀ j (pre w j hj) = (vlist P s₀ t w).drop (t - j)
  | 0, w, j, hj => by
    obtain rfl : j = 0 := by omega
    rfl
  | t + 1, w, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [← pre_succ_init w (by omega), vlist_pre (Fin.init w) j (by omega), vlist_succ,
        show t + 1 - j = (t - j) + 1 by omega, List.drop_succ_cons]
    · obtain rfl : j = t + 1 := by omega
      rw [pre_self, Nat.sub_self, List.drop_zero]

/-- Alive sets decrease along prefixes. -/
lemma stOf_pre_succ_sub {t : ℕ} {w : Word d t} (h : Live P s₀ t w) (j : ℕ) (hj : j + 1 ≤ t) :
    (stOf P s₀ (j + 1) (pre w (j + 1) hj)).S ⊆ (stOf P s₀ j (pre w j (by omega))).S := by
  have h1 := stOf_succ_sub (live_pre h (j + 1) hj)
  rw [init_pre_succ] at h1
  exact h1.trans (erase_subset _ _)

end CriticalCounting.Walks.Prop31.Join
