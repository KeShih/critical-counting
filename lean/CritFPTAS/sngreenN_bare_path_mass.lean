import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [REV-MASS] `bare_path_mass` (obligation `sngreen`, leaf node)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:389` (v2, sha256 `37140638…`; statement
unchanged since v1), proved here as `bare_path_mass_proof` with the verbatim type of
`bare_path_mass`.

Source (forest.md §1: "The probability mass of a prescribed live prefix of length `t` is at most
`C d^{-t}`"; here it is exactly `d^{-t}`): the nominal mass of the bare-live words of length `t`,
weighted by a functional `Φ` of their bare path, equals `Σ_l d^{-t} Φ(l)` over the live vertex
lists `l` of length `t+1` from the root of `G[S]`.

## Proof

Induction on `t`, generalizing `Φ`.

* `bare_path_mass_spec` (template `AH.trail_spec`, AHRevTable; `DirectedProblem.bdc_inv`,
  `bdc_step`, ScaleDampCycle): on a bare-live word the bare path is a live list of `G[S]` from the
  root, of length `t+1`, with head the current vertex, vertex set the visited set, and the arrival
  vertex adjacent and visited (`none` only at the root).
* `bare_path_mass_live_cons`: on a bare-live word, `u :: barePath` is live iff `u ∈ S`,
  `u` unvisited and `G.Adj cur u`.
* `bare_path_mass_row`: split off the newest letter (`om_sum_ext`, `bareRun_ext`); each fresh
  `S`-neighbour `u` of the current vertex occupies exactly one slot (`slot_cover`, `slot_inj`;
  root case `pred = none`), selected with probability `1/d` (`DirectedProblem.avgL_slot_ind`), so
  the row of `w` has mass `mass d t · d⁻¹ · Σ_{u :: l live} Φ(u :: l)`.
* `bare_path_mass_cons`: the live lists of length `t+2` are exactly the `u :: l` with `l` live of
  length `t+1` and `u :: l` live, injectively.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Invariants of the bare path on a bare-live word (pattern: `AH.trail_spec`, `bdc_inv`). -/
theorem bare_path_mass_spec : ∀ {t : ℕ} (w : Word d t) (bs : BareState V),
    P.bareRun w = some bs →
    IsLive P.GS P.root (barePath P w) ∧ (barePath P w).length = t + 1 ∧
    (barePath P w).head? = some bs.cur ∧ (∀ x, x ∈ bs.visited ↔ x ∈ barePath P w) ∧
    (bs.pred = none → bs.cur = P.root) ∧
    (∀ x, bs.pred = some x → P.G.Adj bs.cur x ∧ x ∈ bs.visited)
  | 0, w, bs, h => by
    have h' : (some ⟨{P.root}, P.root, none⟩ : Option (BareState V)) = some bs := h
    cases (Option.some.inj h')
    have hp : barePath P w = [P.root] := rfl
    rw [hp]
    refine ⟨⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩, rfl, rfl, ?_,
      fun _ => rfl, ?_⟩
    · intro x; simp
    · intro x hx; exact absurd hx (by simp)
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨hlive, hlen, hhead, hvis, -, -⟩ := bare_path_mass_spec (Fin.tail w) bs0 hb0
    obtain ⟨hcv, hvS⟩ := P.bdc_inv (Fin.tail w) bs0 hb0
    obtain ⟨u, hu, huS, hnv, rfl⟩ := P.bdc_step hstep
    have hp : barePath P w = u :: barePath P (Fin.tail w) := by
      simp only [barePath, h]
    rw [hp]
    have hadj : P.G.Adj bs0.cur u := (P.slot_adj _ _ _ _ hu).1
    obtain ⟨rest, hrest⟩ : ∃ rest, barePath P (Fin.tail w) = bs0.cur :: rest := by
      cases hl' : barePath P (Fin.tail w) with
      | nil => rw [hl'] at hhead; simp at hhead
      | cons a rest =>
        rw [hl'] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨rest, by rw [hhead]⟩
    refine ⟨⟨?_, ?_, ?_⟩, by simp [hlen], rfl, ?_, fun h => absurd h (by simp), ?_⟩
    · rw [hrest, List.getLast?_cons_cons, ← hrest]; exact hlive.1
    · exact List.nodup_cons.2 ⟨fun hm => hnv ((hvis u).2 hm), hlive.2.1⟩
    · rw [hrest, List.isChain_cons_cons, ← hrest]
      exact ⟨⟨hadj.symm, huS, hvS hcv⟩, hlive.2.2⟩
    · intro x
      simp only [Finset.mem_insert, List.mem_cons, hvis]
    · intro x hx
      have hx' : bs0.cur = x := Option.some.inj hx
      subst hx'
      exact ⟨hadj.symm, Finset.mem_insert_of_mem hcv⟩

/-- The bare path on an extended bare-live word. -/
theorem bare_path_mass_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) {bs : BareState V}
    (h : P.bareRun (ext w ℓ) = some bs) : barePath P (ext w ℓ) = bs.cur :: barePath P w := by
  have h2 : barePath P (ext w ℓ) = bs.cur :: barePath P (Fin.tail (ext w ℓ)) := by
    simp only [barePath, h]
  rw [h2, show Fin.tail (ext w ℓ) = w from Fin.tail_cons _ _]

/-- On a bare-live word, `u :: barePath` is a live list iff `u` is an unvisited `S`-neighbour of
the current vertex. -/
theorem bare_path_mass_live_cons {t : ℕ} (w : Word d t) (bs : BareState V)
    (hb : P.bareRun w = some bs) (u : V) :
    IsLive P.GS P.root (u :: barePath P w) ↔ u ∈ P.S ∧ u ∉ bs.visited ∧ P.G.Adj bs.cur u := by
  obtain ⟨hlive, -, hhead, hvis, -, -⟩ := bare_path_mass_spec P w bs hb
  obtain ⟨hcv, hvS⟩ := P.bdc_inv w bs hb
  obtain ⟨rest, hrest⟩ : ∃ rest, barePath P w = bs.cur :: rest := by
    cases hl' : barePath P w with
    | nil => rw [hl'] at hhead; simp at hhead
    | cons a rest =>
      rw [hl'] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨rest, by rw [hhead]⟩
  rw [show (u ∈ bs.visited) ↔ u ∈ barePath P w from hvis u]
  rw [hrest] at hlive ⊢
  simp only [IsLive, List.getLast?_cons_cons, List.nodup_cons, List.isChain_cons_cons]
  constructor
  · rintro ⟨-, ⟨hnu, -⟩, ⟨hadj, -⟩⟩
    exact ⟨hadj.2.1, hnu, hadj.1.symm⟩
  · rintro ⟨huS, hnu, hadj⟩
    exact ⟨hlive.1, ⟨hnu, List.nodup_cons.1 hlive.2.1⟩, ⟨⟨hadj.symm, huS, hvS hcv⟩, hlive.2.2⟩⟩

/-- A fixed slot is selected with probability `1/d`: in masses, `mass (t+1) · #{ℓ : slot j} =
mass t / d` (`DirectedProblem.avgL_slot_ind`). -/
theorem bare_path_mass_count (hd : 2 ≤ d) (t : ℕ) (j : Fin d) :
    mass d (t + 1) * ∑ ℓ : Letter d, (if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0) =
      mass d t * (d : ℝ)⁻¹ := by
  have h := DirectedProblem.avgL_slot_ind hd j
  unfold avgL at h
  simp only [mass]
  rw [pow_succ, mul_assoc, h, one_div]

/-- The row of a word `w`: the newest letter extends the bare path by each fresh `S`-neighbour `u`
of the current vertex with mass `mass d t / d`. -/
theorem bare_path_mass_row (hd : 2 ≤ d) (Φ : List V → ℝ) {t : ℕ} (w : Word d t) :
    ∑ ℓ : Letter d, (if (P.bareRun (ext w ℓ)).isSome then
        mass d (t + 1) * Φ (barePath P (ext w ℓ)) else 0) =
      if (P.bareRun w).isSome then mass d t * ((d : ℝ)⁻¹ * ∑ u : V,
        if IsLive P.GS P.root (u :: barePath P w) then Φ (u :: barePath P w) else 0) else 0 := by
  cases hb : P.bareRun w with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [P.bareRun_ext, hb]
    simp
  | some bs =>
    simp only [Option.isSome_some, if_true]
    have hl := bare_path_mass_live_cons P w bs hb
    obtain ⟨-, -, -, -, hroot, hpred⟩ := bare_path_mass_spec P w bs hb
    have key : ∀ ℓ : Letter d, (if (P.bareRun (ext w ℓ)).isSome then
        mass d (t + 1) * Φ (barePath P (ext w ℓ)) else 0) =
        ∑ u : V, if IsLive P.GS P.root (u :: barePath P w) then
          (if P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some u then
            mass d (t + 1) * Φ (u :: barePath P w) else 0) else 0 := by
      intro ℓ
      have hr : P.bareRun (ext w ℓ) = P.bareStep bs ℓ := by rw [P.bareRun_ext, hb]; rfl
      cases hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
      | none =>
        have h0 : P.bareRun (ext w ℓ) = none := by
          rw [hr]; simp only [DirectedProblem.bareStep, hs]
        rw [h0]
        simp
      | some u =>
        by_cases hc : u ∈ P.S ∧ u ∉ bs.visited
        · have h1 : P.bareRun (ext w ℓ) = some ⟨insert u bs.visited, u, some bs.cur⟩ := by
            rw [hr]; simp only [DirectedProblem.bareStep, hs]; rw [if_pos hc]
          rw [h1, bare_path_mass_ext P w ℓ h1, Option.isSome_some, if_pos rfl]
          rw [Finset.sum_eq_single u (fun u' _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ u) h)]
          rw [if_pos ((hl u).2 ⟨hc.1, hc.2, (P.slot_adj _ _ _ _ hs).1⟩), if_pos rfl]
        · have h1 : P.bareRun (ext w ℓ) = none := by
            rw [hr]; simp only [DirectedProblem.bareStep, hs]; rw [if_neg hc]
          rw [h1]
          simp only [Option.isSome_none, Bool.false_eq_true, if_false]
          symm
          refine Finset.sum_eq_zero fun u' _ => ?_
          by_cases hlu : IsLive P.GS P.root (u' :: barePath P w)
          · rw [if_pos hlu, if_neg]
            intro h2
            have h3 : u = u' := Option.some.inj h2
            subst h3
            obtain ⟨huS, hnv, -⟩ := (hl u).1 hlu
            exact hc ⟨huS, hnv⟩
          · rw [if_neg hlu]
    rw [Finset.sum_congr rfl fun ℓ _ => key ℓ, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsLive P.GS P.root (u :: barePath P w)
    · rw [if_pos hu]
      simp only [if_pos hu]
      obtain ⟨huS, hnv, hadj⟩ := (hl u).1 hu
      obtain ⟨j, hj⟩ := P.slot_cover bs.cur bs.pred u huS hadj
        (fun h => hnv (hpred u h).2) hroot (fun x h => (hpred x h).1)
      have hsl : ∀ ℓ : Letter d, (if P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some u then
          mass d (t + 1) * Φ (u :: barePath P w) else 0) =
          Φ (u :: barePath P w) * (mass d (t + 1) * (if ℓ.1 ℓ.2 = j then 1 else 0)) := by
        intro ℓ
        by_cases hℓ : ℓ.1 ℓ.2 = j
        · rw [if_pos (by rw [hℓ]; exact hj), if_pos hℓ]; ring
        · rw [if_neg (fun h => hℓ (P.slot_inj _ _ _ _ _ h hj)), if_neg hℓ]; ring
      rw [Finset.sum_congr rfl fun ℓ _ => hsl ℓ, ← Finset.mul_sum, ← Finset.mul_sum,
        bare_path_mass_count hd t j]
      ring
    · simp only [if_neg hu]
      simp

/-- The live lists of length `t+2` are exactly the `u :: l` with `l` live of length `t+1`. -/
theorem bare_path_mass_cons {G : SimpleGraph V} [DecidableRel G.Adj] (a : V) (t : ℕ)
    (f : List V → ℝ) :
    ∑ l ∈ (liveSet G a).filter (fun l => l.length = t + 1),
        ∑ u : V, (if IsLive G a (u :: l) then f (u :: l) else 0) =
      ∑ l ∈ (liveSet G a).filter (fun l => l.length = t + 1 + 1), f l := by
  rw [← Finset.sum_product' (f := fun l u => if IsLive G a (u :: l) then f (u :: l) else 0),
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => p.2 :: p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter] at hp
    rw [Finset.mem_filter, mem_liveSet, List.length_cons, hp.1.1.2]
    exact ⟨hp.2, rfl⟩
  · intro p _ q _ h
    have h' := List.cons.inj h
    exact Prod.ext h'.2 h'.1
  · intro l' hl'
    rw [Finset.mem_filter, mem_liveSet] at hl'
    obtain ⟨hlive, hlen⟩ := hl'
    rcases l' with _ | ⟨u, _ | ⟨b, r⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · refine ⟨(b :: r, u), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, mem_liveSet]
      refine ⟨⟨⟨⟨?_, (List.nodup_cons.1 hlive.2.1).2, (List.isChain_cons_cons.1 hlive.2.2).2⟩,
        ?_⟩, Finset.mem_univ _⟩, hlive⟩
      · rw [← List.getLast?_cons_cons (a := u)]; exact hlive.1
      · simp only [List.length_cons] at hlen ⊢; omega
  · intro p _; rfl

/-- **[REV-MASS] Path-mass identity** (frozen `bare_path_mass`, SCGreenNodes:389). -/
theorem bare_path_mass_proof (hd : 2 ≤ d) (Φ : List V → ℝ) (t : ℕ) :
    ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t * Φ (barePath P w) else 0) =
      ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
        ((d : ℝ)⁻¹) ^ t * Φ l := by
  induction t generalizing Φ with
  | zero =>
    have hL : (liveSet P.GS P.root).filter (fun l => l.length = 0 + 1) = {[P.root]} := by
      ext l
      rw [Finset.mem_filter, mem_liveSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hlive, hlen⟩
        rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
        · simp only [List.length_nil] at hlen; omega
        · have hx : x = P.root := by simpa [IsLive] using hlive.1
          rw [hx]
        · simp only [List.length_cons] at hlen; omega
      · rintro rfl
        exact ⟨⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩
    rw [hL, Finset.sum_singleton, Fintype.sum_unique]
    simp [mass, barePath, DirectedProblem.bareRun]
  | succ t ih =>
    rw [← om_sum_ext (fun w => if (P.bareRun w).isSome then
      mass d (t + 1) * Φ (barePath P w) else 0)]
    refine (Finset.sum_congr rfl fun w _ => bare_path_mass_row P hd Φ w).trans ?_
    refine (ih (fun l => (d : ℝ)⁻¹ * ∑ u : V,
      if IsLive P.GS P.root (u :: l) then Φ (u :: l) else 0)).trans ?_
    refine Eq.trans ?_ (bare_path_mass_cons P.root t (fun l => ((d : ℝ)⁻¹) ^ (t + 1) * Φ l))
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring

end

end SCGreen
end CritFPTAS
