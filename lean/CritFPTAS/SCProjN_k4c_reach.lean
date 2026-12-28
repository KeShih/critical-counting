import CritFPTAS.SCProjDefs

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

private lemma mem_pathsLen_k4c :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen_k4c k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (mem_pathsLen_k4c k p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_dvd_length_k4c (L b : ℕ) :
    ∀ (f : ℕ) (t : PTree n) (p : Pos n) (pk : PieceKind),
      (p, pk) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ p.length
  | 0, t, p, pk, hp => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, -⟩
      exact dvd_zero L
  | f + 1, t, p, pk, hp => by
      unfold SC.Phi.Layout2.layoutAux at hp
      split_ifs at hp with hc
      · rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          exact dvd_zero L
        · rw [List.mem_flatMap] at h
          rcases h with ⟨q, hq, hmem⟩
          cases hsq : t.sub q with
          | none => rw [hsq] at hmem; simp at hmem
          | some s =>
              rw [hsq] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q', k'⟩, hq', rfl, rfl⟩
              rw [List.length_append, (mem_pathsLen_k4c L q).mp hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length_k4c L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma layoutAux_root_regular_k4c {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), L + b + 2 ≤ t.mn →
      ([], PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t
  | 0, t, ht => by simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, ht]
  | f + 1, t, ht => by simp [SC.Phi.Layout2.layoutAux, hL, ht]

private lemma layoutAux_regular_step_k4c {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f → ∀ (p : Pos n),
      (p, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
      ∀ q : Pos n, q.length = L → ∀ s : PTree n, t.sub (p ++ q) = some s →
        L + b + 2 ≤ s.mn → (p ++ q, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t
  | 0, t, hmx, p, hp, q, hq, s, hs, hsmn => by
      have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
      have hbk : SC.Phi.Layout2.blockKind L b t = .last := by
        unfold SC.Phi.Layout2.blockKind
        rw [if_neg (by omega)]
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq, hbk] at hp
      exact PieceKind.noConfusion hp.2
  | f + 1, t, hmx, p, hp, q, hq, s, hs, hsmn => by
      unfold SC.Phi.Layout2.layoutAux at hp ⊢
      split_ifs at hp with hc
      · rw [if_pos hc]
        rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          simp only [List.nil_append] at hs ⊢
          refine List.mem_cons_of_mem _ ?_
          rw [List.mem_flatMap]
          refine ⟨q, (mem_pathsLen_k4c L q).mpr hq, ?_⟩
          rw [hs, List.mem_map]
          exact ⟨([], .regular), layoutAux_root_regular_k4c hL f s hsmn, by simp⟩
        · rw [List.mem_flatMap] at h
          rcases h with ⟨r, hr, hmem⟩
          have hrlen : r.length = L := (mem_pathsLen_k4c L r).mp hr
          cases hsr : t.sub r with
          | none => rw [hsr] at hmem; simp at hmem
          | some sr =>
              rw [hsr] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q', pk'⟩, hq', rfl, rfl⟩
              have hsrmx : sr.mx ≤ f := by
                have := length_add_mx_sub_le r hsr
                omega
              have hs' : sr.sub (q' ++ q) = some s := by
                rw [← sub_append r (q' ++ q) hsr]
                simpa only [List.append_assoc] using hs
              have hrec := layoutAux_regular_step_k4c hL f sr hsrmx q' hq' q hq s hs' hsmn
              refine List.mem_cons_of_mem _ ?_
              rw [List.mem_flatMap]
              refine ⟨r, hr, ?_⟩
              rw [hsr, List.mem_map]
              exact ⟨(q' ++ q, .regular), hrec, by simp only [List.append_assoc]⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        exact PieceKind.noConfusion hp.2

private lemma chainPath_take_k4c (J : ℕ → Fin (n + 1)) {k l : ℕ} (h : k ≤ l) :
    (SC.Phi.K4.chainPath J l).take k = SC.Phi.K4.chainPath J k := by
  simp only [SC.Phi.K4.chainPath]
  rw [← List.map_take, List.take_range, min_eq_left h]

private lemma regular_chain_layout_k4c {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (J : ℕ → Fin (n + 1)) :
    ∀ k : ℕ, (∀ j ≤ k, ∃ s, T0.sub (SC.Phi.K4.chainPath J (j * L)) = some s ∧
      L + b + 2 ≤ s.mn) →
      (SC.Phi.K4.chainPath J (k * L), PieceKind.regular) ∈
        SC.Phi.Layout2.layoutT0 L b T0
  | 0, hsub => by
      obtain ⟨s, hs, hsmn⟩ := hsub 0 le_rfl
      simp only [Nat.zero_mul, SC.Phi.K4.chainPath, List.range_zero, List.map_nil, sub_nil] at hs
      cases hs
      simpa only [Nat.zero_mul, SC.Phi.K4.chainPath, List.range_zero, List.map_nil,
        SC.Phi.Layout2.layoutT0] using layoutAux_root_regular_k4c hL T0.mx T0 hsmn
  | k + 1, hsub => by
      have hprev := regular_chain_layout_k4c hL T0 J k (fun j hj => hsub j (hj.trans (Nat.le_succ k)))
      obtain ⟨s, hs, hsmn⟩ := hsub (k + 1) le_rfl
      let q := (SC.Phi.K4.chainPath J ((k + 1) * L)).drop (k * L)
      have hkL : k * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ k)
      have hq : q.length = L := by
        simp only [q, List.length_drop, SC.Phi.K4.chainPath, List.length_map, List.length_range]
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hpath : SC.Phi.K4.chainPath J (k * L) ++ q =
          SC.Phi.K4.chainPath J ((k + 1) * L) := by
        calc
          SC.Phi.K4.chainPath J (k * L) ++ q =
              (SC.Phi.K4.chainPath J ((k + 1) * L)).take (k * L) ++
                (SC.Phi.K4.chainPath J ((k + 1) * L)).drop (k * L) := by
                  rw [chainPath_take_k4c J hkL]
          _ = SC.Phi.K4.chainPath J ((k + 1) * L) := List.take_append_drop _ _
      rw [← hpath] at hs
      have hmem := layoutAux_regular_step_k4c hL T0.mx T0 le_rfl _ hprev q hq s hs hsmn
      rwa [hpath] at hmem

private lemma eq_chainPath_of_prefix_k4c {L : ℕ} (hL : 1 ≤ L) {r : Pos n}
    {J : ℕ → Fin (n + 1)} {k : ℕ} (hd : L ∣ r.length)
    (hr : r <+: SC.Phi.K4.chainPath J (k * L)) :
    ∃ j ≤ k, r = SC.Phi.K4.chainPath J (j * L) := by
  obtain ⟨j, hj⟩ := hd
  have hlen := hr.length_le
  have hlen' : j * L ≤ k * L := by
    simp only [SC.Phi.K4.chainPath, List.length_map, List.length_range] at hlen
    rw [hj, Nat.mul_comm L j] at hlen
    exact hlen
  have hjk : j ≤ k := le_of_mul_le_mul_right hlen' (by omega)
  refine ⟨j, hjk, ?_⟩
  rw [List.prefix_iff_eq_take.mp hr, hj, Nat.mul_comm L j]
  exact chainPath_take_k4c J (Nat.mul_le_mul_right L hjk)

private lemma isRegOf_chain_of_layout_k4c {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {stopped : Pos n → Bool} {J : ℕ → Fin (n + 1)} {k : ℕ}
    (hmem : (SC.Phi.K4.chainPath J (k * L), PieceKind.regular) ∈
      SC.Phi.Layout2.layoutT0 L b T0)
    (hnstop : ∀ j ≤ k, stopped (SC.Phi.K4.chainPath J (j * L)) = false) :
    isRegOf L b T0 stopped (SC.Phi.K4.chainPath J (k * L)) = true := by
  unfold isRegOf
  apply decide_eq_true
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter]
  refine ⟨(SC.Phi.K4.chainPath J (k * L), .regular), ⟨hmem, ?_⟩, ?_⟩
  · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
    intro r hr hcond
    rcases hcond with ⟨⟨hst, hpre⟩, hne⟩
    have hd := layoutAux_dvd_length_k4c L b T0.mx T0 r.1 r.2 hr
    obtain ⟨j, hj, hrj⟩ := eq_chainPath_of_prefix_k4c hL hd hpre
    rw [hrj, hnstop j hj] at hst
    exact Bool.false_ne_true hst
  · simp [hnstop k le_rfl]

/-- Proof of `K4-REACH` (`proof/projection.md:70`). -/
theorem k4c_reach_proof {L b Bbuf : ℕ} (hL : 1 ≤ L) {ω : ℝ} {g : ℕ} {T0 : PTree n}
    {J : ℕ → Fin (n + 1)} {stopped : Pos n → Bool}
    (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c) :
    Reach L (isRegOf L b T0 stopped) (k4a L Bbuf ω g J) := by
  let lA := la L (lamK ω g Bbuf)
  let m := lA / L
  have hlA0 : lA ≠ 0 := by
    have h := Phi.K4.k4case2_pos (stopped := fun p => stopped p = true) (by rw [hc]; decide)
    simpa only [lA] using h
  have hbc : ¬((∃ k ≤ lA / L, Phi.K4.notRegAt L b T0 J k) ∨
      (∃ j ≤ lA, Phi.K4.exitsAt T0 J j)) := by
    intro hb
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .b := by
      simp [Phi.K4.k4case2, lA, hlA0, hb]
    rw [hc] at heq
    contradiction
  have hdc : ¬∃ k ≤ lA / L, stopped (Phi.K4.chainPath J (k * L)) = true := by
    intro hd
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .d := by
      simp [Phi.K4.k4case2, lA, hlA0, hbc, hd]
    rw [hc] at heq
    contradiction
  have hnreg : ∀ k ≤ m, ¬Phi.K4.notRegAt L b T0 J k := by
    intro k hk hnr
    exact hbc (Or.inl ⟨k, hk, hnr⟩)
  have hnstop : ∀ k ≤ m, stopped (Phi.K4.chainPath J (k * L)) = false := by
    intro k hk
    apply Bool.eq_false_iff.mpr
    intro hst
    exact hdc ⟨k, hk, hst⟩
  have hsub : ∀ k ≤ m, ∃ s, T0.sub (Phi.K4.chainPath J (k * L)) = some s ∧
      L + b + 2 ≤ s.mn := by
    intro k hk
    have hnr := hnreg k hk
    cases hs : T0.sub (Phi.K4.chainPath J (k * L)) with
    | none => simp [Phi.K4.notRegAt, hs] at hnr
    | some s =>
        have hmn : L + b + 2 ≤ s.mn := by
          simp only [Phi.K4.notRegAt, hs, not_lt] at hnr
          exact hnr
        exact ⟨s, rfl, hmn⟩
  have hdvd : L ∣ lA := ⟨⌊(lamK ω g Bbuf - 1) / L⌋₊, rfl⟩
  have hlAm : lA = m * L := (Nat.div_mul_cancel hdvd).symm
  have hmpos : 1 ≤ m := by
    have hpos : 0 < lA := Nat.pos_of_ne_zero hlA0
    exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
  refine ⟨m, hmpos, ?_, ?_⟩
  · simpa only [k4a, Phi.K4.chainPath, List.length_map, List.length_range] using hlAm
  · intro k hk
    have hkm : k ≤ m := hk.le
    have hkL : k * L ≤ lA := by
      rw [hlAm]
      exact Nat.mul_le_mul_right L hkm
    have htake : (k4a L Bbuf ω g J).take (k * L) = Phi.K4.chainPath J (k * L) := by
      exact chainPath_take_k4c J hkL
    rw [htake]
    apply isRegOf_chain_of_layout_k4c hL
    · apply regular_chain_layout_k4c hL
      intro j hj
      exact hsub j (hj.trans hkm)
    · intro j hj
      exact hnstop j (hj.trans hkm)

end CritFPTAS.SC.Proj.N
