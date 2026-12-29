import CritFPTAS.ScaleL2Split

/-!
# Lemma 2 (round 6): static facts of the launch ball used by the clean-route nodes

At a far launch with `Ball st n`:
* `l2_child_slot`: the slots of the end `x` of a nonempty slot path `q`, entered from the end of
  `q.dropLast`, point to the ends of `q ++ [j]` (present in `st.R`);
* `l2_Xat_inj`: ends of slot paths of length `≤ n` determine the path;
* `l2_down_full`: a walk state at the end of `q`, entered from the end of `q.dropLast`, whose
  residual set contains all ends of `q ++ p'` (`|p'| ≤ K`) is `FullR K` (the subtree below is a
  full `d`-ary tree: every move goes to a child, and erasing the current vertex and earlier siblings
  does not touch the subtree of the chosen child).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem l2_Xat_inj {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q q' : List (Fin d)}
    (hq : q.length ≤ n) (hq' : q'.length ≤ n) {x : V} (h : P.Xat st q x) (h' : P.Xat st q' x) :
    q = q' := hb.inj q q' hq hq' x h h'

/-- The slots of the end of `q`, entered from the end of `q.dropLast`, are the ends of `q ++ [j]`. -/
theorem l2_child_slot {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q : List (Fin d)}
    (hq : q ≠ []) (hqn : q.length + 1 ≤ n) {x y : V} (hx : P.Xat st q x)
    (hy : P.Xat st q.dropLast y) (j : Fin d) :
    ∃ x', P.slots x (some y) j = some x' ∧ P.Xat st (q ++ [j]) x' ∧ x' ∈ st.R := by
  obtain ⟨x', hx'R, hX'⟩ := hb.pres (q ++ [j]) (by simp; omega)
  obtain ⟨y₁, hs₁⟩ := (P.en_Xat_seenSt st _ _).1 hX'
  obtain ⟨z, pz, hz, hsl, -, -⟩ := P.loc_seenSt_last hs₁
  obtain ⟨y₂, hs₂⟩ := (P.en_Xat_seenSt st _ _).1 hx
  rw [hs₂] at hz
  simp only [Option.some.injEq, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  obtain ⟨z₀, pz₀, y₀, hz₀, -, -, hy₀, hyz⟩ := P.en_Xat_last st hq hx
  rw [hs₂] at hy₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hy₀
  obtain ⟨-, rfl⟩ := hy₀
  have hXz₀ : P.Xat st q.dropLast z₀ := (P.en_Xat_seenSt st _ _).2 ⟨pz₀, hz₀⟩
  have := P.en_Xat_unique st hXz₀ hy
  subst this
  rw [hyz] at hsl
  exact ⟨x', hsl, hX', hx'R⟩

theorem l2_Xat_ne_of_len {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q q' : List (Fin d)}
    (hq : q.length ≤ n) (hq' : q'.length ≤ n) (hne : q.length ≠ q'.length) {x x' : V}
    (h : P.Xat st q x) (h' : P.Xat st q' x') : x ≠ x' := by
  rintro rfl
  exact hne (congrArg List.length (P.l2_Xat_inj hb hq hq' h h'))

/-- **Full subtrees.** -/
theorem l2_down_full (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) :
    ∀ (K : ℕ) (q : List (Fin d)), q ≠ [] → q.length + K ≤ n → ∀ {t'' : ℕ} (w'' : Word d t'')
      (st'' : WalkState V), P.run w'' = some st'' → P.Xat st q st''.cur →
      (∃ y, st''.pred = some y ∧ P.Xat st q.dropLast y) →
      (∀ p' : List (Fin d), p'.length ≤ K → ∀ x, P.Xat st (q ++ p') x → x ∈ st''.R) →
        (P.toTree hd).FullR K w'' := by
  intro K
  induction K with
  | zero => intro _ _ _ _ _ _ _ _ _ _; trivial
  | succ K ih =>
    intro q hq hqn t'' w'' st'' hr hcur hpred hpres
    obtain ⟨y, hpy, hy⟩ := hpred
    intro ℓ
    obtain ⟨x', hsl, hX', hx'R⟩ := P.l2_child_slot hb hq (by omega) hcur hy (ℓ.1 ℓ.2)
    have hx'R'' : x' ∈ st''.R := hpres [ℓ.1 ℓ.2] (by simp) x' hX'
    have hstep : P.step st'' ℓ = some ⟨(st''.R.erase st''.cur) \ P.earlier st'' ℓ.1 ℓ.2, x',
        some st''.cur⟩ := by
      unfold step; rw [hpy, hsl]; simp [hx'R'']
    have hrun : P.run (ext w'' ℓ) = some ⟨(st''.R.erase st''.cur) \ P.earlier st'' ℓ.1 ℓ.2, x',
        some st''.cur⟩ := by rw [P.run_ext, hr]; exact hstep
    refine ⟨(P.en_live_iff _).2 ⟨_, hrun⟩, ?_⟩
    have hq' : q ++ [ℓ.1 ℓ.2] ≠ [] := by simp
    refine ih (q ++ [ℓ.1 ℓ.2]) hq' (by simp; omega) (ext w'' ℓ) _ hrun hX'
      ⟨st''.cur, rfl, by simpa using hcur⟩ ?_
    intro p' hp' x hx
    have hx₀ : x ∈ st''.R := hpres (ℓ.1 ℓ.2 :: p') (by simp; omega) x (by simpa using hx)
    refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hx₀⟩, fun hE => ?_⟩
    · exact P.l2_Xat_ne_of_len hb (by simp; omega) (by omega) (by simp) hx hcur
    · obtain ⟨m, hm, hmx⟩ := P.mem_earlier.1 hE
      rw [hpy] at hmx
      obtain ⟨x₂, hsl₂, hX₂, -⟩ := P.l2_child_slot hb hq (by omega) hcur hy (ℓ.1 m)
      rw [hsl₂] at hmx
      cases hmx
      have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hx hX₂
      simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
        List.cons.injEq] at this
      exact absurd (ℓ.1.injective this.1) (ne_of_gt hm)

end DirectedProblem

end CritFPTAS
