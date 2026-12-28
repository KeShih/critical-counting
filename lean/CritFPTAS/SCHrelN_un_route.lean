import CritFPTAS.SCHrelLib

/-!
# schrel node `un_route` (splicing two simple walks gives a simple route)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.un_route` (frozen v1,
sha256 `00f6ae21…cb8c`).  Proved here as `CritFPTAS.SC.Hrel.N.un_route` with the verbatim type;
`may_assume`: none.

Source: `cover.md:58` "At an intersection splice at the first common vertex along the first path,
taking the prefix to that vertex on the second. For disjoint paths use a connector between their
ends, retaining a subinterval between successive visits to different paths and the corresponding
initial pieces."

## Proof (one minimization covers both cases of the source)

Among all connectors `μ` (walks of at most `D` edges) from some `E_p` to some `L_q`, choose one
minimizing `|μ|·(|E|+1) + p` (lexicographic in `(|μ|, p)`); `κ` with `p = |E|−1`, `q = |L|−1` is a
candidate.  Minimality gives:
* (M1) `μ` is simple (a repeat can be shortcut, `un_route_shortcut`);
* (M2) no vertex of `μ` after its first lies on `E` (else a suffix of `μ` is shorter);
* (M3) no vertex of `μ` before its last lies on `L` (else a prefix of `μ` is shorter);
* (M4) no `E_j` with `j < p` lies on `L` (else the one-vertex connector `[E_j]` has a smaller
  measure: this is "the first common vertex along the first path" when the paths intersect).
Then `splice E μ L p q = E[0..p) ++ μ ++ L[0..q)^rev` (`splice_eq_of`) is a chain (two overlaps) and
has no repeated vertex (E and L are simple; (M2)–(M4) separate the three pieces).
-/

namespace CritFPTAS.SC.Hrel.N

open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-- The measure comparison used by (M2). -/
private theorem un_route_meas {a j M p p' : ℕ} (hj : 1 ≤ j) (hja : j ≤ a) (hp' : p' < M) :
    (a - j) * M + p' < a * M + p := by
  obtain ⟨b, rfl⟩ : ∃ b, a = j + b := ⟨a - j, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_mul]
  nlinarith

omit [DecidableEq V] in
/-- A repeat in a walk can be shortcut: for `i < j` with `μ_i = μ_j`, the list
`μ[0..i] ++ μ(j..]` is a walk with the same ends and `j − i` fewer vertices. -/
private theorem un_route_shortcut {G : SimpleGraph V} {μ : List V} (hμ : IsWalk G μ) {i j : ℕ}
    (hij : i < j) (hj : j < μ.length) (heq : μ[i]? = μ[j]?) :
    IsWalk G (μ.take (i + 1) ++ μ.drop (j + 1)) ∧
      (μ.take (i + 1) ++ μ.drop (j + 1)).head? = μ.head? ∧
      (μ.take (i + 1) ++ μ.drop (j + 1)).getLast? = μ.getLast? ∧
      (μ.take (i + 1) ++ μ.drop (j + 1)).length + (j - i) = μ.length := by
  obtain ⟨hne, hch⟩ := hμ
  have hti : (μ.take (i + 1)) ≠ [] := by
    intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> simp_all
  have hlast_take : (μ.take (i + 1)).getLast? = μ[i]? := by
    rw [List.getLast?_take, if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨⟨by simp [hti], ?_⟩, ?_, ?_, ?_⟩
  · refine List.IsChain.append (hch.take _) (hch.drop _) ?_
    intro x hx y hy
    rw [hlast_take, heq] at hx
    rw [List.head?_drop] at hy
    have hx' : μ[j] = x := by
      rw [List.getElem?_eq_getElem hj] at hx; exact Option.some.inj hx
    have hj1 : j + 1 < μ.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hy
      simp at hy
    have hy' : μ[j + 1] = y := by
      rw [List.getElem?_eq_getElem hj1] at hy; exact Option.some.inj hy
    rw [← hx', ← hy']
    exact List.isChain_iff_getElem.1 hch j hj1
  · rw [List.head?_append_of_ne_nil _ hti, List.head?_take]
    simp
  · by_cases hj1 : j + 1 < μ.length
    · have hd : μ.drop (j + 1) ≠ [] := by
        simp only [ne_eq, List.drop_eq_nil_iff]; omega
      rw [List.getLast?_append_of_ne_nil _ hd, List.getLast?_drop, if_neg (by omega)]
    · have hd : μ.drop (j + 1) = [] := by
        simp only [List.drop_eq_nil_iff]; omega
      rw [hd, List.append_nil, hlast_take, heq, List.getLast?_eq_getElem?]
      congr 1
      omega
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

omit [DecidableEq V] in
/-- The reverse of a prefix of a walk is a walk (the adjacency is symmetric). -/
private theorem un_route_rev_take {G : SimpleGraph V} {L : List V} (hL : List.IsChain G.Adj L)
    (n : ℕ) : List.IsChain G.Adj (L.take n).reverse := by
  rw [List.isChain_reverse]
  exact (hL.take n).imp fun a b hab => hab.symm

/-- **Node `un_route`** (proof of the frozen statement). -/
theorem un_route {G : SimpleGraph V} {D : ℕ} {E L κ : List V} (hE : E.Nodup) (hEw : IsWalk G E)
    (hL : L.Nodup) (hLw : IsWalk G L) (hκ : IsWalk G κ) (hκ0 : κ.head? = E.getLast?)
    (hκ1 : κ.getLast? = L.getLast?) (hκl : κ.length ≤ D + 1) :
    ∃ (p q : ℕ) (μ : List V), p < E.length ∧ q < L.length ∧ IsWalk G μ ∧ μ.head? = E[p]? ∧
      μ.getLast? = L[q]? ∧ μ.length ≤ D + 1 ∧ IsSRoute G (splice E μ L p q) := by
  classical
  have hEne : E ≠ [] := hEw.1
  have hLne : L ≠ [] := hLw.1
  have hE1 : 1 ≤ E.length := List.length_pos_iff.mpr hEne
  have hL1 : 1 ≤ L.length := List.length_pos_iff.mpr hLne
  -- the candidates and the measure
  let Cand : List V → ℕ → ℕ → Prop := fun μ p q => p < E.length ∧ q < L.length ∧ IsWalk G μ ∧
    μ.head? = E[p]? ∧ μ.getLast? = L[q]? ∧ μ.length ≤ D + 1
  have hex : ∃ n, ∃ μ p q, Cand μ p q ∧ μ.length * (E.length + 1) + p = n := by
    refine ⟨_, κ, E.length - 1, L.length - 1, ⟨by omega, by omega, hκ, ?_, ?_, hκl⟩, rfl⟩
    · rw [hκ0, List.getLast?_eq_getElem?]
    · rw [hκ1, List.getLast?_eq_getElem?]
  obtain ⟨μ, p, q, hc, hn⟩ := Nat.find_spec hex
  have hmin : ∀ μ' p' q', Cand μ' p' q' →
      μ.length * (E.length + 1) + p ≤ μ'.length * (E.length + 1) + p' := by
    intro μ' p' q' h'
    rw [hn]
    exact Nat.find_min' hex ⟨μ', p', q', h', rfl⟩
  obtain ⟨hp, hq, hμw, hμ0, hμ1, hμl⟩ := hc
  have hμne : μ ≠ [] := hμw.1
  have hμ1' : 1 ≤ μ.length := List.length_pos_iff.mpr hμne
  -- (M2) the vertices of μ after its first avoid E
  have M2 : ∀ j, 1 ≤ j → ∀ (hj : j < μ.length), μ[j] ∉ E := by
    intro j h1 hj hmem
    obtain ⟨p', hp', hp'e⟩ := List.mem_iff_getElem.1 hmem
    have hc' : Cand (μ.drop j) p' q := by
      refine ⟨hp', hq, ⟨by simp only [ne_eq, List.drop_eq_nil_iff]; omega, hμw.2.drop j⟩, ?_, ?_, ?_⟩
      · rw [List.head?_drop, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hp', hp'e]
      · rw [List.getLast?_drop, if_neg (by omega), hμ1]
      · simp only [List.length_drop]; omega
    have := hmin _ _ _ hc'
    have hlt := un_route_meas (p := p) h1 hj.le (show p' < E.length + 1 by omega)
    simp only [List.length_drop] at this
    omega
  -- (M3) the vertices of μ before its last avoid L
  have M3 : ∀ j, ∀ (hj : j + 1 < μ.length), μ[j] ∉ L := by
    intro j hj hmem
    obtain ⟨q', hq', hq'e⟩ := List.mem_iff_getElem.1 hmem
    have hc' : Cand (μ.take (j + 1)) p q' := by
      refine ⟨hp, hq', ⟨fun h => by
        rw [List.take_eq_nil_iff] at h
        rcases h with h | h
        · omega
        · exact hμne h, hμw.2.take _⟩, ?_, ?_, ?_⟩
      · rw [List.head?_take, if_neg (by omega), hμ0]
      · rw [List.getLast?_take, if_neg (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hq', hq'e]
        rfl
      · simp only [List.length_take]; omega
    have := hmin _ _ _ hc'
    simp only [List.length_take] at this
    have h2 : min (j + 1) μ.length = j + 1 := by omega
    rw [h2] at this
    nlinarith
  -- (M4) the vertices of E before E_p avoid L
  have M4 : ∀ j, ∀ (hj : j < p), E[j] ∉ L := by
    intro j hj hmem
    obtain ⟨q', hq', hq'e⟩ := List.mem_iff_getElem.1 hmem
    have hc' : Cand [E[j]] j q' := by
      refine ⟨by omega, hq', ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩, ?_, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by omega)]; rfl
      · rw [List.getElem?_eq_getElem hq', hq'e]; rfl
      · simp
    have := hmin _ _ _ hc'
    simp only [List.length_singleton, one_mul] at this
    nlinarith
  -- (M1) μ is simple
  have M1 : μ.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj heq
    obtain ⟨hw', hh', hl', hlen'⟩ := un_route_shortcut hμw hij hj heq
    have hc' : Cand (μ.take (i + 1) ++ μ.drop (j + 1)) p q :=
      ⟨hp, hq, hw', by rw [hh', hμ0], by rw [hl', hμ1], by omega⟩
    have := hmin _ _ _ hc'
    have hlt : (μ.take (i + 1) ++ μ.drop (j + 1)).length < μ.length := by omega
    nlinarith
  -- the first and last vertices of μ
  have hμhead : μ[0]'(by omega) = E[p] := by
    have h := hμ0
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hp] at h
    exact Option.some.inj h
  have hμlast : μ[μ.length - 1]'(by omega) = L[q] := by
    have h := hμ1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hq] at h
    exact Option.some.inj h
  refine ⟨p, q, μ, hp, hq, hμw, hμ0, hμ1, hμl, ?_⟩
  rw [splice_eq_of E μ L p q hp hq hμ0]
  refine ⟨by simp [hμne], ?_, ?_⟩
  · -- no repeated vertex
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hE.sublist (List.take_sublist _ _), M1, ?_⟩,
      List.nodup_reverse.2 (hL.sublist (List.take_sublist _ _)), ?_⟩
    · intro a ha b hb hab
      subst hab
      obtain ⟨i, hi, hie⟩ := List.mem_take_iff_getElem.1 ha
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hb
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [hμhead] at hje
        have hip : i < p := by omega
        have := List.nodup_iff_getElem?_ne_getElem?.1 hE i p hip hp
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hp, hie, hje] at this
        exact this rfl
      · exact M2 j hpos hj (hje ▸ (List.mem_of_mem_take ha))
    · intro a ha b hb hab
      subst hab
      have hbL : a ∈ L.take q := List.mem_reverse.1 hb
      obtain ⟨i, hi, hie⟩ := List.mem_take_iff_getElem.1 hbL
      rcases List.mem_append.1 ha with ha1 | ha2
      · obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.1 ha1
        exact M4 j (by omega) (hje ▸ List.mem_of_mem_take hbL)
      · obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 ha2
        by_cases hjl : j + 1 < μ.length
        · exact M3 j hjl (hje ▸ List.mem_of_mem_take hbL)
        · have hj' : j = μ.length - 1 := by omega
          subst hj'
          rw [hμlast] at hje
          have hiq : i < q := by omega
          have := List.nodup_iff_getElem?_ne_getElem?.1 hL i q hiq hq
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hq, hie, hje] at this
          exact this rfl
  · -- the chain: two overlaps, at `E_p` and at `L_q`
    have hμsplit : μ = E[p] :: μ.tail := by
      rw [← hμhead]
      cases μ with
      | nil => exact absurd rfl hμne
      | cons a t => rfl
    have hμsplit' : μ = μ.dropLast ++ [L[q]] := by
      rw [← hμlast]
      have := (List.dropLast_append_getLast hμne).symm
      rw [List.getLast_eq_getElem] at this
      exact this
    have h1 : List.IsChain G.Adj (E.take p ++ μ) := by
      have hA : List.IsChain G.Adj (E.take p ++ [E[p]]) := by
        rw [List.take_concat_get' E p hp]
        exact hEw.2.take _
      have hB : List.IsChain G.Adj ([E[p]] ++ μ.tail) := by
        rw [List.singleton_append, ← hμsplit]; exact hμw.2
      have := hA.append_overlap hB (List.cons_ne_nil _ _)
      rwa [List.append_assoc, List.singleton_append, ← hμsplit] at this
    have h2 : List.IsChain G.Adj (μ ++ (L.take q).reverse) := by
      have hA : List.IsChain G.Adj (μ.dropLast ++ [L[q]]) := by rw [← hμsplit']; exact hμw.2
      have hB : List.IsChain G.Adj ([L[q]] ++ (L.take q).reverse) := by
        have := un_route_rev_take hLw.2 (q + 1)
        rwa [← List.take_concat_get' L q hq, List.reverse_concat] at this
      have := hA.append_overlap hB (List.cons_ne_nil _ _)
      rwa [← hμsplit'] at this
    have hμne' : μ ≠ [] := hμne
    exact h1.append_overlap h2 hμne'

end CritFPTAS.SC.Hrel.N
