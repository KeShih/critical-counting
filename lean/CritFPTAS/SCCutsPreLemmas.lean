import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE (obligation `sccutspre`): proved lemmas on cuts (sorry-free, PROVED)

Lemmas used by the assemblies (`SCCutsPreAsm.lean`) and offered to provers and consumers. Design
log `reports/SCCUTSPRE-design.md` §13.

* `inv_pow_rIdx_le`, `depthLe_mono` (moved verbatim from the round-0 `SCCutsPre.lean`);
* `isBal_mono` (statement review: `IsBal` is monotone in the constant);
* `isGeod_of_shortening` (the geodesic condition passes to shortenings);
* `route_nil`, `route_concat`, `length_route`, `prefix_mem_S` (routes of words);
* **`uniqGeod_of_isGeod`**: Lemma IND is a consequence of `IsCut` in `G` and `IsGeod` in any
  `Gm ≤ G`. (A last step into an interior vertex `v` comes from its parent, or from a child of `v`,
  which is at distance `|v|+1`; the latter contradicts the length.) So IND needs no separate
  construction argument, and the (P3) cuts of `cut_ext` (geodesic in `H = G − P`) satisfy IND in
  `H` (`uniqGeod_ext`);
* `route_mem_pfrom`: the route of every word of a cut is a simple path from the root (the index
  set of the (P12) coefficients that SC-BATCHES reads off a cut).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre

/-- `d^{-⌈log_d(1/v)⌉} ≤ v` for `v > 0`, `d ≥ 2`. -/
lemma inv_pow_rIdx_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v ≤ v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold SCTransport.rIdx
  set t := Real.logb d (1 / v) with ht_def
  have ht : t ≤ ((⌈t⌉₊ : ℕ) : ℝ) := Nat.le_ceil t
  have h1 : (d : ℝ) ^ t = 1 / v := Real.rpow_logb hd0 (ne_of_gt hd1) (by positivity)
  have h2 : (d : ℝ) ^ t ≤ (d : ℝ) ^ ((⌈t⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le ht
  rw [Real.rpow_natCast, h1] at h2
  rw [inv_pow]
  have hpos : 0 < (d : ℝ) ^ ⌈t⌉₊ := by positivity
  rw [inv_le_comm₀ hpos hv]
  simpa [one_div] using h2

lemma depthLe_mono {V : Type*} {d : ℕ} {pre : Option V} {T : Cut V d} {m m' : ℕ}
    (h : DepthLe d pre T m) (hm : m ≤ m') : DepthLe d pre T m' :=
  ⟨fun γ hγ => (h.1 γ hγ).trans hm, fun γ hγ hmiss => (h.2 γ hγ hmiss).trans hm⟩

/-- `IsBal` is monotone in the balance constant. -/
theorem isBal_mono {V : Type*} {d : ℕ} {pre : Option V} {T : Cut V d} {K K' : ℕ}
    (h : IsBal d pre K T) (hK : K ≤ K') : IsBal d pre K' T :=
  fun v hv a ha b hb => (h v hv a ha b hb).trans (Nat.mul_le_mul_right _ hK)

section cut

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The geodesic condition passes to shortenings. -/
theorem isGeod_of_shortening {Gm : SimpleGraph V} {x : V} {T T' : Cut V d}
    (hs : IsShortening d T' T) (hg : IsGeod d Gm x T) : IsGeod d Gm x T' := by
  intro γ hγ
  have hmem : γ ∈ T.S ∪ T.P := by
    rcases Finset.mem_union.1 hγ with h | h
    · exact Finset.mem_union_left _ (hs.1 h)
    · exact hs.2.1 h
  rw [hs.2.2 γ hγ]
  exact hg γ hmem

theorem route_nil (T : Cut V d) : route d T [] = [T.lab []] := by
  simp [route]

theorem route_concat (T : Cut V d) (γ : List (Fin (d + 1))) (i : Fin (d + 1)) :
    route d T (γ ++ [i]) = route d T γ ++ [T.lab (γ ++ [i])] := by
  simp [route, List.inits_append]

theorem route_getLast? (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).getLast? = some (T.lab γ) := by
  induction γ using List.reverseRecOn with
  | nil => simp [route_nil]
  | append_singleton γ' i _ => rw [route_concat]; simp

theorem length_route (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).length = γ.length + 1 := by
  simp [route]

/-- A path list bounds the distance. -/
theorem dist_le_of_chain {Gm : SimpleGraph V} {l : List V} {a b : V} (h1 : l.head? = some a)
    (h2 : l.getLast? = some b) (hc : l.IsChain Gm.Adj) : Gm.dist a b ≤ l.length - 1 := by
  have hne : l ≠ [] := by rintro rfl; simp at h1
  have e1 : l.head hne = a := by
    rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = b := by
    rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  let w : Gm.Walk a b := (SimpleGraph.Walk.ofSupport l hne hc).copy e1 e2
  have hw : w.length = l.length - 1 := by
    simp only [w, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  exact hw ▸ SimpleGraph.dist_le w

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every prefix of an interior word is interior. -/
theorem prefix_mem_S {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ (γ : List (Fin (d + 1))), γ ∈ T.S → ∀ δ, δ <+: γ → δ ∈ T.S := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _ δ hδ
    rw [List.prefix_nil.1 hδ]
    exact hT.root_mem
  | append_singleton γ' i ih =>
    intro hγ δ hδ
    have hγ' : γ' ∈ T.S := by
      have := hT.par_mem (γ' ++ [i]) (Finset.mem_union_left _ hγ) (by simp)
      simpa using this
    rcases List.prefix_concat_iff.1 hδ with h | h
    · rw [h]; exact hγ
    · exact ih hγ' δ h

/-- The parent of a non-root word of a cut is interior. -/
theorem dropLast_mem_S {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    {γ' : List (Fin (d + 1))} {i : Fin (d + 1)} (h : γ' ++ [i] ∈ T.S ∪ T.P) : γ' ∈ T.S := by
  have := hT.par_mem (γ' ++ [i]) h (by simp)
  simpa using this

/-- **Lemma IND from the geodesic condition.** On a cut in `G` that is geodesic in `Gm ≤ G`, every
simple path in `Gm` from the root to an interior vertex, of the depth of that vertex, is its route.
-/
theorem uniqGeod_of_isGeod {Gm : SimpleGraph V} [DecidableRel Gm.Adj] {x : V} {pre : Option V}
    {T : Cut V d} (hGm : Gm ≤ G) (hT : IsCut G d x pre T) (hg : IsGeod d Gm x T) :
    UniqGeod d Gm x T := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _ l hl _ hlen
    obtain ⟨hhead, -, -⟩ := Walks.mem_pfrom.1 hl
    rw [route_nil, hT.root_lab]
    match l, hlen with
    | [y], _ => simpa using hhead
  | append_singleton γ' i ih =>
    intro hγ l hl hlast hlen
    obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hl
    have hγ' : γ' ∈ T.S := dropLast_mem_S hT (Finset.mem_union_left _ hγ)
    have hlne : l ≠ [] := by rintro rfl; simp at hhead
    -- split `l = l' ++ [v]`
    set l' := l.dropLast with hl'
    have hsplit : l = l' ++ [l.getLast hlne] := (List.dropLast_append_getLast hlne).symm
    have hv : l.getLast hlne = T.lab (γ' ++ [i]) := by
      rw [List.getLast?_eq_some_getLast hlne] at hlast; simpa using hlast
    have hl'len : l'.length = γ'.length + 1 := by
      simp only [hl', List.length_dropLast, hlen, List.length_append, List.length_singleton]
      omega
    have hl'ne : l' ≠ [] := by
      intro h; rw [h] at hl'len; simp at hl'len
    have hhead' : l'.head? = some x := by
      rw [List.head?_eq_some_head hl'ne]
      have : l.head? = l'.head? := by
        rw [hsplit, List.head?_append]; simp [List.head?_eq_some_head hl'ne]
      rw [this, List.head?_eq_some_head hl'ne] at hhead
      simpa using hhead
    have hch' : l'.IsChain Gm.Adj := by
      have h := hch; rw [hsplit] at h
      exact (List.isChain_append.1 h).1
    have hnd' : l'.Nodup := by
      have h := hnd; rw [hsplit] at h
      exact (List.nodup_append.1 h).1
    set u := l'.getLast hl'ne with hu
    have hadj : Gm.Adj u (T.lab (γ' ++ [i])) := by
      have h := hch; rw [hsplit] at h
      have := (List.isChain_append.1 h).2.2 u (by simp [hu, List.getLast?_eq_some_getLast hl'ne])
        (l.getLast hlne) (by simp)
      rwa [hv] at this
    have hadjG : G.Adj (T.lab (γ' ++ [i])) u := (hGm hadj).symm
    rcases hT.complete (γ' ++ [i]) hγ u hadjG with ⟨-, hpar⟩ | ⟨hnil, -⟩ | ⟨k, hk, hlab⟩
    · -- the last step comes from the parent
      have hpar' : u = T.lab γ' := by simpa using hpar
      have hl'last : l'.getLast? = some (T.lab γ') := by
        rw [List.getLast?_eq_some_getLast hl'ne, ← hpar']
      have hl'mem : l' ∈ Walks.pfrom Gm x := Walks.mem_pfrom.2 ⟨hhead', hnd', hch'⟩
      have e := ih hγ' l' hl'mem hl'last hl'len
      rw [hsplit, e, hv, route_concat]
    · exact absurd hnil (by simp)
    · -- the last step from a child: distance `|γ| + 1` against a path of `|γ'|` edges
      have hgk := hg _ hk
      rw [hlab] at hgk
      have hl'last : l'.getLast? = some u := by rw [List.getLast?_eq_some_getLast hl'ne]
      have hdist := dist_le_of_chain hhead' hl'last hch'
      rw [hgk, hl'len] at hdist
      simp at hdist

/-- `H = G − S` is a subgraph of `G`. -/
theorem exG_le (G : SimpleGraph V) (S : Finset V) : Walks.exG G S ≤ G := fun _ _ h => h.1

/-- **IND for the (P3) cuts**: an admissible cut in `G` that is geodesic in `H = G − P` has unique
`H`-geodesics to its interior. -/
theorem uniqGeod_ext {P : Finset V} {K C : ℕ} {x : V} {pre : Option V} {n : ℕ} {Vi : ℝ}
    {T : Cut V d} (h : IsAdmCut G d (Walks.exG G P) K C x pre n Vi T) :
    UniqGeod d (Walks.exG G P) x T :=
  uniqGeod_of_isGeod (exG_le G P) h.cut h.geod

/-- Labels of the route of a word are labels of its prefixes. -/
theorem mem_route {T : Cut V d} {γ : List (Fin (d + 1))} {v : V} :
    v ∈ route d T γ ↔ ∃ δ, δ <+: γ ∧ T.lab δ = v := by
  simp [route, List.mem_inits]

/-- **The route of every word of a cut is a simple path from the root.** -/
theorem route_mem_pfrom {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ γ ∈ T.S ∪ T.P, route d T γ ∈ Walks.pfrom G x := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _
    rw [route_nil, hT.root_lab]
    exact Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  | append_singleton γ' i ih =>
    intro hγ
    have hγ' : γ' ∈ T.S := dropLast_mem_S hT hγ
    obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 (ih (Finset.mem_union_left _ hγ'))
    have hne : route d T γ' ≠ [] := by
      intro h; have := length_route T γ'; rw [h] at this; simp at this
    rw [route_concat]
    refine Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩
    · rw [List.head?_append, h1]; rfl
    · refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨δ, hδ, rfl⟩ := mem_route.1 ha
      have hδS : δ ∈ T.S := prefix_mem_S hT γ' hγ' δ hδ
      rcases Finset.mem_union.1 hγ with hS | hP
      · intro e
        have := hT.inj hδS hS e
        have hl1 := hδ.length_le
        rw [this] at hl1
        simp at hl1
      · exact (hT.bdry_out _ hP δ hδS).symm
    · refine List.isChain_append.2 ⟨h3, List.isChain_singleton _, ?_⟩
      intro a ha b hb
      rw [route_getLast?] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb
      simpa using hT.adj (γ' ++ [i]) hγ (by simp)

end cut

end CritFPTAS.SCCutsPre
