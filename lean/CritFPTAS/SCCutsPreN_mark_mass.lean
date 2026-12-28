import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE node [MARK-MASS] `mark_mass`: proof (`cuts.md:45`)

Proves `CritFPTAS.SCCutsPre.N.mark_mass_proof : MarkMassStmt d` (`SCCutsPreStmts.lean:114`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.mark_mass_aux

open CritFPTAS.SCCutsPre

/-! ## Elementary power and geometric-sum bounds -/

/-- `((√d)⁻¹)² = d⁻¹`. -/
lemma sqrt_inv_sq {d : ℕ} : ((Real.sqrt d)⁻¹) ^ 2 = (d : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- `(√d)⁻¹ < 1` for `d ≥ 2`. -/
lemma sqrt_inv_lt_one {d : ℕ} (hd : 2 ≤ d) : (Real.sqrt d)⁻¹ < 1 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hsq : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hd1
  exact inv_lt_one_of_one_lt₀ hsq

/-- `∑_{k < M} (√d)^{-k} ≤ (1 - (√d)⁻¹)⁻¹` for `d ≥ 2`. -/
lemma geom_sum_sqrt_inv_le {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∑ k ∈ range M, ((Real.sqrt d)⁻¹) ^ k ≤ (1 - (Real.sqrt d)⁻¹)⁻¹ := by
  set r : ℝ := (Real.sqrt d)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := sqrt_inv_lt_one hd
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [geom_sum_eq (ne_of_lt hr1)]
  have heq : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
    have hne : 1 - r ≠ 0 := ne_of_gt h1r
    have hne' : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [heq, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) h1r.le

/-- `∑_{k < m} d^{-2k} ≤ 2` for `d ≥ 2`. -/
lemma sum_inv_sq_pow_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∑ k ∈ range m, ((d : ℝ)⁻¹) ^ (2 * k) ≤ 2 := by
  have hdi : ((d : ℝ)⁻¹) ^ 2 ≤ (1 / 2 : ℝ) := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hd2
    have h0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
    nlinarith
  have h2 : ∑ k ∈ range m, ((d : ℝ)⁻¹) ^ (2 * k) ≤ ∑ k ∈ range m, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hdi k
  have h4 := Walks.geom_half_le m
  rw [← Finset.mul_sum] at h4
  linarith

/-- Exponent bound `d^{-2j} ≤ d · (√d)^{-l} · d^{-l} · d^{-g} · d^{-2(H₀ - h)}` (`cuts.md:45`). -/
lemma mark_exp_ineq {d : ℕ} (hd : 2 ≤ d) {l g h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ g / 2)
    (hb : 8 * (g / 2 - h) ≤ l) :
    ((d : ℝ)⁻¹) ^ (2 * (l + h - (l - 8 * (g / 2 - h)) / 4)) ≤
      (d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ g *
        ((d : ℝ)⁻¹) ^ (2 * (g / 2 - h)) := by
  set j := l + h - (l - 8 * (g / 2 - h)) / 4
  set r : ℝ := (Real.sqrt d)⁻¹
  have hnat : 3 * l + 2 * g + 4 * (g / 2 - h) ≤ 4 * j + 2 := by omega
  have hr2 : r ^ 2 = (d : ℝ)⁻¹ := sqrt_inv_sq
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (sqrt_inv_lt_one hd).le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlhs : ((d : ℝ)⁻¹) ^ (2 * j) = (d : ℝ) * r ^ (4 * j + 2) := by
    rw [pow_add, hr2, show 4 * j = 2 * (2 * j) by ring, pow_mul r 2 (2 * j), hr2]
    field_simp
  have hrhs : (d : ℝ) * r ^ l * ((d : ℝ)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ g *
      ((d : ℝ)⁻¹) ^ (2 * (g / 2 - h)) =
      (d : ℝ) * r ^ (3 * l + 2 * g + 4 * (g / 2 - h)) := by
    rw [← hr2]
    simp only [← pow_mul, mul_assoc, ← pow_add]
    congr 2
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hnat) hd0.le

/-! ## Nonreversing walks, cycles, and Green length -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma isNRWalk_of_append_left {a b : List V} (h : IsNRWalk G (a ++ b)) : IsNRWalk G a := by
  refine ⟨(List.isChain_append.1 h.1).1, fun k hk => ?_⟩
  have h2 := h.2 k (by simp; omega)
  rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h2

lemma isNRWalk_of_append_right {a b : List V} (h : IsNRWalk G (a ++ b)) : IsNRWalk G b := by
  refine ⟨(List.isChain_append.1 h.1).2.1, fun k hk => ?_⟩
  have h2 := h.2 (a.length + k) (by simp; omega)
  have e1 : (a ++ b)[a.length + k + 2]'(by simp; omega) = b[k + 2] := by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have e2 : (a ++ b)[a.length + k]'(by simp; omega) = b[k] := by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  rwa [e1, e2] at h2

lemma isNRWalk_singleton (v : V) : IsNRWalk G [v] :=
  ⟨List.isChain_singleton v, fun k hk => by simp at hk⟩

/-- The tail of a cycle list starting at `y` is an oriented cycle in `Walks.OC G y`. -/
lemma isCycList_tail_mem_OC {y : V} {c : List V} (hc : IsCycList G c) (hh : c.head? = some y) :
    c.tail ∈ Walks.OC G y := by
  rcases c with _ | ⟨z, t⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst z
    obtain ⟨hlen, hnd, hch, hclose⟩ := hc
    have htlen : 2 ≤ t.length := by simp at hlen; omega
    have htne : t ≠ [] := by rintro rfl; simp at htlen
    rw [List.tail_cons, Walks.mem_OC]
    refine ⟨htlen, hnd, (List.isChain_cons.1 hch).2, ?_, ?_⟩
    · intro u hu
      exact (List.isChain_cons.1 hch).1 u hu
    · intro u hu
      have hlast : (y :: t).getLast? = some u := by
        rw [List.getLast?_cons_of_ne_nil htne]
        exact hu
      exact hclose y u rfl hlast

lemma sum_OC_cw (d : ℕ) (y : V) :
    ∑ c ∈ Walks.OC G y, Walks.cw d c = 2 * cycleSum G d y := by
  have h := Walks.cycD_eq (G := G) d y
  change cycleSum G d y = (1 / 2) * ∑ s ∈ Walks.OC G y, Walks.cw d s at h
  linarith

lemma greenLen_eq_sum_pl (d l : ℕ) (x y : V) :
    Walks.greenLen G d l x y =
      ∑ p ∈ (Walks.pl G x y).filter (fun p => p.length - 1 = l), Walks.wd d p := by
  unfold Walks.greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Walks.sum_path_eq_sum_live G (fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0) x y

lemma cycleSum_le_of_green_cycle_bound {d : ℕ} {C : ℝ}
    (hC : ∀ a : V, ∑ v, Walks.greenFn G d a v * cycleSum G d v ≤ C) (y : V) :
    cycleSum G d y ≤ C := by
  have h1 : cycleSum G d y ≤ Walks.greenFn G d y y * cycleSum G d y := by
    have hnn := SCPos0.cycleSum_nonneg G d y
    have hself := Walks.one_le_greenFn_self G d y
    nlinarith
  have h2 : Walks.greenFn G d y y * cycleSum G d y ≤
      ∑ v, Walks.greenFn G d y v * cycleSum G d v :=
    Finset.single_le_sum
      (fun v _ => mul_nonneg (Walks.greenFn_nonneg G d y v) (SCPos0.cycleSum_nonneg G d v))
      (Finset.mem_univ y)
  exact h1.trans (h2.trans (hC y))

/-! ## Finite set of nonreversing walks of length `l` and its row-mass bound -/

open Classical in
/-- Nonreversing walks of length `l` (`l + 1` vertices) starting at `x`. -/
def nrWalks (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (l : ℕ) : Finset (List V) :=
  ((Finset.univ : Finset (Fin (l + 1) → V)).image List.ofFn).filter
    (fun s => s.head? = some x ∧ IsNRWalk G s)

lemma mem_nrWalks {x : V} {l : ℕ} {s : List V} :
    s ∈ nrWalks G x l ↔ s.length = l + 1 ∧ s.head? = some x ∧ IsNRWalk G s := by
  classical
  unfold nrWalks
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, h1, h2⟩
    exact ⟨List.length_ofFn, h1, h2⟩
  · rintro ⟨hlen, h1, h2⟩
    refine ⟨⟨fun i : Fin (l + 1) => s[i.1]'(by omega), ?_⟩, h1, h2⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    rw [List.getElem_ofFn]

lemma nrWalks_zero (x : V) : nrWalks G x 0 = {[x]} := by
  ext s
  rw [mem_nrWalks, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hh, -⟩
    match s, hlen, hh with
    | [y], _, hh => simp at hh; rw [hh]
  · rintro rfl
    exact ⟨rfl, rfl, isNRWalk_singleton x⟩

lemma nrWalks_one_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    (nrWalks G x 1).card ≤ d + 1 := by
  have hsub : nrWalks G x 1 ⊆ (G.neighborFinset x).image (fun w => [x, w]) := by
    intro s hs
    obtain ⟨hlen, hh, hnr⟩ := mem_nrWalks.1 hs
    match s, hlen, hh, hnr with
    | [a, w], _, hh, hnr =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      have hadj : G.Adj x w := (List.isChain_cons_cons.1 hnr.1).1
      exact Finset.mem_image.2 ⟨w, (SimpleGraph.mem_neighborFinset G x w).2 hadj, rfl⟩
  calc (nrWalks G x 1).card ≤ ((G.neighborFinset x).image (fun w => [x, w])).card :=
        Finset.card_le_card hsub
    _ ≤ (G.neighborFinset x).card := Finset.card_image_le
    _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
    _ ≤ d + 1 := hdeg x

/-- Allowed nonreversing continuations after a walk `t` of length `≥ 1`. -/
def nextNR (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (t : List V) : Finset V :=
  (G.neighborFinset (t.getLastD x)).erase (t.dropLast.getLastD x)

lemma card_nextNR_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {l : ℕ} (hl : 1 ≤ l)
    {t : List V} (ht : t ∈ nrWalks G x l) : (nextNR G x t).card ≤ d := by
  obtain ⟨hlen, -, hnr⟩ := mem_nrWalks.1 ht
  have htne : t ≠ [] := by rintro rfl; simp at hlen
  set u := t.getLast htne
  have hu : t.getLastD x = u := by
    rw [Walks.getLastD_eq_iff htne, List.getLast?_eq_some_getLast htne]
  have hdlne : t.dropLast ≠ [] := by
    intro h
    have := List.length_dropLast (xs := t)
    rw [h, hlen] at this
    simp at this
    omega
  set p := t.dropLast.getLast hdlne
  have hp : t.dropLast.getLastD x = p := by
    rw [Walks.getLastD_eq_iff hdlne, List.getLast?_eq_some_getLast hdlne]
  have hsplit : t = t.dropLast.dropLast ++ [p, u] := by
    have h1 := (List.dropLast_append_getLast htne).symm
    have h2 := (List.dropLast_append_getLast hdlne).symm
    rw [h2] at h1
    simpa [p, u, List.append_assoc] using h1
  have hadj : G.Adj u p := by
    have hch : [p, u].IsChain G.Adj := by
      have h1 := hnr.1
      rw [hsplit] at h1
      exact (List.isChain_append.1 h1).2.1
    exact (List.isChain_cons_cons.1 hch).1.symm
  unfold nextNR
  rw [hu, hp, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u p).2 hadj),
    SimpleGraph.card_neighborFinset_eq_degree]
  have := hdeg u
  omega

lemma nrWalks_succ_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) {l : ℕ} (hl : 1 ≤ l) :
    (nrWalks G x (l + 1)).card ≤ (nrWalks G x l).card * d := by
  have hsub : nrWalks G x (l + 1) ⊆
      ((nrWalks G x l).sigma (nextNR G x)).image (fun tw => tw.1 ++ [tw.2]) := by
    intro s hs
    obtain ⟨hlen, hh, hnr⟩ := mem_nrWalks.1 hs
    have hsne : s ≠ [] := by rintro rfl; simp at hlen
    set t := s.dropLast
    set w := s.getLast hsne
    have hsw : s = t ++ [w] := (List.dropLast_append_getLast hsne).symm
    have htlen : t.length = l + 1 := by simp [t, hlen]
    have htne : t ≠ [] := by intro h; rw [h] at htlen; simp at htlen
    have hthh : t.head? = some x := by
      have : s.head? = t.head? := by
        rw [hsw, List.head?_append, List.head?_eq_some_head htne]; simp
      rw [← this, hh]
    have htnr : IsNRWalk G t := isNRWalk_of_append_left (hsw ▸ hnr)
    have htmem : t ∈ nrWalks G x l := mem_nrWalks.2 ⟨htlen, hthh, htnr⟩
    have hdlne : t.dropLast ≠ [] := by
      intro h
      have := List.length_dropLast (xs := t)
      rw [h, htlen] at this
      simp at this
      omega
    set u := t.getLast htne
    set p := t.dropLast.getLast hdlne
    have hu : t.getLastD x = u := by
      rw [Walks.getLastD_eq_iff htne, List.getLast?_eq_some_getLast htne]
    have hp : t.dropLast.getLastD x = p := by
      rw [Walks.getLastD_eq_iff hdlne, List.getLast?_eq_some_getLast hdlne]
    have hsplit : s = t.dropLast.dropLast ++ [p, u, w] := by
      have h1 := (List.dropLast_append_getLast htne).symm
      have h2 := (List.dropLast_append_getLast hdlne).symm
      rw [h2] at h1
      rw [hsw, h1]
      simp [p, u, List.append_assoc]
    have hnr3 : IsNRWalk G [p, u, w] := isNRWalk_of_append_right (hsplit ▸ hnr)
    have hadj : G.Adj u w := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hnr3.1).2).1
    have hne : w ≠ p := hnr3.2 0 (by simp)
    have hwmem : w ∈ nextNR G x t := by
      unfold nextNR
      rw [hu, hp, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hne, hadj⟩
    exact Finset.mem_image.2 ⟨⟨t, w⟩, Finset.mem_sigma.2 ⟨htmem, hwmem⟩, hsw.symm⟩
  calc (nrWalks G x (l + 1)).card
      ≤ (((nrWalks G x l).sigma (nextNR G x)).image (fun tw => tw.1 ++ [tw.2])).card :=
        Finset.card_le_card hsub
    _ ≤ ((nrWalks G x l).sigma (nextNR G x)).card := Finset.card_image_le
    _ = ∑ t ∈ nrWalks G x l, (nextNR G x t).card := Finset.card_sigma _ _
    _ ≤ ∑ _t ∈ nrWalks G x l, d :=
        Finset.sum_le_sum fun t ht => card_nextNR_le hdeg hl ht
    _ = (nrWalks G x l).card * d := by simp

lemma nrWalks_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (k : ℕ) :
    (nrWalks G x (k + 1)).card ≤ (d + 1) * d ^ k := by
  induction k with
  | zero => simpa using nrWalks_one_card_le hdeg x
  | succ k ih =>
    calc (nrWalks G x (k + 2)).card
        ≤ (nrWalks G x (k + 1)).card * d := nrWalks_succ_card_le hdeg x (by omega)
      _ ≤ ((d + 1) * d ^ k) * d := Nat.mul_le_mul_right d ih
      _ = (d + 1) * d ^ (k + 1) := by ring

/-- Bounded nonreversing row mass: `|NR_l(x)| · d^{-l} ≤ 2` (`cuts.md:45`). -/
lemma nrWalks_mass_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (l : ℕ) :
    ((nrWalks G x l).card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  cases l with
  | zero =>
    rw [nrWalks_zero]
    norm_num
  | succ k =>
    have hc : ((nrWalks G x (k + 1)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k := by
      exact_mod_cast nrWalks_card_le hdeg x k
    calc ((nrWalks G x (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1)
        ≤ (((d : ℝ) + 1) * (d : ℝ) ^ k) * ((d : ℝ)⁻¹) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((d : ℝ) + 1) / (d : ℝ) := by
          rw [pow_succ, inv_pow]
          field_simp
      _ ≤ 2 := by
          rw [div_le_iff₀ hd0]
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith

/-! ## First-repeat cycle splitting for repeated stems -/

/-- Split off the first simple cycle of a repeated nonreversing walk (`cuts.md:45`). -/
lemma nrWalk_not_nodup_split {x : V} : ∀ {s : List V}, s.head? = some x → IsNRWalk G s →
    ¬ s.Nodup → ∃ (u : V) (P C Q : List V),
      P ∈ Walks.pl G x u ∧ C ∈ Walks.OC G u ∧ Q.head? = some u ∧ IsNRWalk G Q ∧
      s = P ++ C ++ Q := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro _ _ hnd; exact absurd List.nodup_nil hnd
  | append_singleton s' w ih =>
    intro hh hnr hnd
    by_cases hs' : s' = []
    · subst hs'
      exact absurd (List.nodup_singleton w) hnd
    · have hh' : s'.head? = some x := by
        have : (s' ++ [w]).head? = s'.head? := by
          rw [List.head?_append, List.head?_eq_some_head hs']; simp
        rw [← this, hh]
      have hnr' : IsNRWalk G s' := isNRWalk_of_append_left hnr
      by_cases hnd' : s'.Nodup
      · -- First repeat occurs at the final vertex `w`
        have hwmem : w ∈ s' := by
          by_contra hnot
          apply hnd
          exact List.nodup_append.2 ⟨hnd', List.nodup_singleton w, fun a ha b hb => by
            rw [List.mem_singleton.1 hb]
            rintro rfl
            exact hnot ha⟩
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hwmem
        refine ⟨w, A ++ [w], B, [w], ?_, ?_, rfl, isNRWalk_singleton w, ?_⟩
        · -- `A ++ [w] ∈ Walks.pl G x w`
          have hPpre : A ++ [w] <+: s' := ⟨B, by rw [hAB]; simp [List.append_assoc]⟩
          rw [Walks.mem_pl]
          refine ⟨?_, List.getLast?_concat, hnd'.sublist hPpre.sublist, ?_⟩
          · have hneP : A ++ [w] ≠ [] := by simp
            have := List.head?_append (l := A ++ [w]) (l' := B)
            rw [List.head?_eq_some_head hneP] at this
            simp only [Option.some_or] at this
            rw [List.head?_eq_some_head hneP, ← this,
              show A ++ [w] ++ B = s' by rw [hAB]; simp [List.append_assoc], hh']
          · have h1 := hnr'.1
            rw [show s' = (A ++ [w]) ++ B by rw [hAB]; simp [List.append_assoc]] at h1
            exact (List.isChain_append.1 h1).1
        · -- `B ∈ Walks.OC G w`
          rw [Walks.mem_OC]
          have hsuf1 : s' = A ++ (w :: B) := hAB
          have hch1 : (w :: B).IsChain G.Adj := by
            have h1 := hnr'.1; rw [hsuf1] at h1
            exact (List.isChain_append.1 h1).2.1
          have hnd1 : (w :: B).Nodup := by
            have h1 := hnd'; rw [hsuf1] at h1
            exact (List.nodup_append.1 h1).2.1
          have hsuf2 : s' ++ [w] = (A ++ [w]) ++ (B ++ [w]) := by
            rw [hAB]; simp [List.append_assoc]
          have hch2 : (B ++ [w]).IsChain G.Adj := by
            have h1 := hnr.1; rw [hsuf2] at h1
            exact (List.isChain_append.1 h1).2.1
          have hBlen : 2 ≤ B.length := by
            rcases B with _ | ⟨z, _ | ⟨z', rest⟩⟩
            · -- `B = []` gives a loop `G.Adj w w`
              have hsuf : s' ++ [w] = A ++ [w, w] := by rw [hAB]; simp
              have hch := (List.isChain_append.1 (hsuf ▸ hnr.1)).2.1
              exact absurd (List.isChain_cons_cons.1 hch).1 (G.loopless.irrefl w)
            · -- `B = [z]` gives a backtracking step `[w, z, w]`
              have hsuf : s' ++ [w] = A ++ [w, z, w] := by rw [hAB]; simp
              have hnr3 := isNRWalk_of_append_right (hsuf ▸ hnr)
              exact absurd rfl (hnr3.2 0 (by simp))
            · simp
          refine ⟨hBlen, hnd1, (List.isChain_cons.1 hch1).2, ?_, ?_⟩
          · intro u hu; exact (List.isChain_cons.1 hch1).1 u hu
          · intro u hu
            exact (List.isChain_append.1 hch2).2.2 u hu w (by simp)
        · rw [hAB]; simp [List.append_assoc]
      · -- Repeat already occurred in `s'`
        obtain ⟨u, P, C, Q', hP, hC, hQh, -, hsplit⟩ := ih hh' hnr' hnd'
        have hQne : Q' ≠ [] := Walks.ne_nil_of_head hQh
        refine ⟨u, P, C, Q' ++ [w], hP, hC, ?_, ?_, ?_⟩
        · rw [List.head?_append, hQh]; rfl
        · have heq : s' ++ [w] = (P ++ C) ++ (Q' ++ [w]) := by
            rw [hsplit]; simp [List.append_assoc]
          exact isNRWalk_of_append_right (heq ▸ hnr)
        · rw [hsplit]; simp [List.append_assoc]

/-! ## Step A: Bounding `markMass` by the weighted nonreversing walk sum -/

lemma markMass_le_nrSum {d : ℕ} (hd : 2 ≤ d) (x : V) :
    markMass G d x ≤
      4 * (d : ℝ) * ∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ nrWalks G x l, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) := by
  classical
  set L := 2 * Fintype.card V
  set T1 := (range (L + 1)).sigma (fun l => nrWalks G x l)
  set T2 := T1.sigma (fun ls => Walks.OC G (ls.2.getLastD x))
  set T3 := T2.sigma (fun lsc =>
    (Icc 1 ((lsc.2.length + 1) / 2)).filter
      (fun h => 8 * ((lsc.2.length + 1) / 2 - h) ≤ lsc.1.1))
  let R : (Σ lsc : (Σ _ls : (Σ _l : ℕ, List V), List V), ℕ) → List V := fun w =>
    let l := w.1.1.1
    let s := w.1.1.2
    let c' := w.1.2
    let h := w.2
    let c := s.getLastD x :: c'
    (s ++ (c.take (h + 1)).tail).take (l + h - (l - 8 * (c.length / 2 - h)) / 4 + 1)
  let g : (Σ lsc : (Σ _ls : (Σ _l : ℕ, List V), List V), ℕ) → ℝ := fun w =>
    let l := w.1.1.1
    let c' := w.1.2
    let h := w.2
    (d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l * Walks.cw d c' *
      ((d : ℝ)⁻¹) ^ (2 * ((c'.length + 1) / 2 - h))
  -- Step A1: bound `markMass` by summing `g` over witness tuples in `T3`
  have hsurj : markMass G d x ≤ ∑ w ∈ T3, g w := by
    unfold markMass
    refine Walks.sum_le_of_surj R (fun p => by positivity) ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpfrom, s, c, h, hsh, hcyc, hslast, hh1, hh2, hb, hnr, hp_eq⟩ := hp
      have hsne : s ≠ [] := Walks.ne_nil_of_head hsh
      set l := s.length - 1
      have hslen : s.length = l + 1 := by
        have := List.length_pos_of_ne_nil hsne; omega
      have hchead : c.head? = some (s.getLastD x) := by
        rw [← hslast, (Walks.getLastD_eq_iff hsne).1 rfl]
      have hcne : c ≠ [] := Walks.ne_nil_of_head hchead
      have hceq : s.getLastD x :: c.tail = c := by
        cases c with
        | nil => exact absurd rfl hcne
        | cons z t =>
          simp only [List.head?_cons, Option.some.injEq] at hchead
          simp [hchead]
      have hctail : c.tail ∈ Walks.OC G (s.getLastD x) := isCycList_tail_mem_OC hcyc hchead
      have hclen : c.tail.length + 1 = c.length := by
        rw [← hceq]; simp
      -- Compute `p.length` to bound `l ≤ 2 * |V|`
      set j := l + h - (l - 8 * (c.length / 2 - h)) / 4
      have hplen : p.length = j + 1 := by
        have hlen_c := hcyc.1
        have htake : (c.take (h + 1)).tail.length = h := by
          simp only [List.length_tail, List.length_take]
          omega
        rw [hp_eq, List.length_take, List.length_append, hslen, htake]
        omega
      have hpcard : p.length ≤ Fintype.card V := (Walks.mem_pfrom.1 hpfrom).2.1.length_le_card
      have hlL : l ≤ L := by omega
      have hsnr : IsNRWalk G s := isNRWalk_of_append_left hnr
      refine ⟨⟨⟨⟨l, s⟩, c.tail⟩, h⟩, ?_, ?_⟩
      · simp only [T3, T2, T1, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Finset.mem_Icc, hclen]
        refine ⟨⟨⟨by omega, mem_nrWalks.2 ⟨hslen, hsh, hsnr⟩⟩, hctail⟩, ⟨hh1, hh2⟩, hb⟩
      · simp only [R, hceq]
        exact hp_eq.symm
    · intro w hw
      rcases w with ⟨⟨⟨l, s⟩, c'⟩, h⟩
      simp only [T3, T2, T1, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hw
      obtain ⟨⟨⟨-, hs⟩, hc'⟩, ⟨hh1, hh2⟩, hb⟩ := hw
      have hslen : s.length = l + 1 := (mem_nrWalks.1 hs).1
      have hc'len : 2 ≤ c'.length := (Walks.mem_OC.1 hc').1
      set c := s.getLastD x :: c'
      have hclen : c.length = c'.length + 1 := rfl
      have htake : (c.take (h + 1)).tail.length = h := by
        simp only [List.length_tail, List.length_take, hclen]
        omega
      have hRlen : (R ⟨⟨⟨l, s⟩, c'⟩, h⟩).length - 1 =
          l + h - (l - 8 * (c.length / 2 - h)) / 4 := by
        simp only [R, c, List.length_take, List.length_append, hslen, htake]
        omega
      rw [hRlen]
      have h_ineq := mark_exp_ineq (l := l) (g := c.length) (h := h) hd hh1 (hclen ▸ hh2)
        (hclen ▸ hb)
      simpa only [g, Walks.cw, hclen] using h_ineq
  -- Step A2: evaluate the nested sigma sum
  have hsum : ∑ w ∈ T3, g w ≤
      4 * (d : ℝ) * ∑ l ∈ range (L + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ nrWalks G x l, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) := by
    simp only [T3, T2, T1, Finset.sum_sigma]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [show 4 * (d : ℝ) * (((Real.sqrt d)⁻¹) ^ l *
          ∑ s ∈ nrWalks G x l, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x)) =
        ∑ s ∈ nrWalks G x l,
          4 * (d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l *
            cycleSum G d (s.getLastD x) by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring]
    refine Finset.sum_le_sum fun s _ => ?_
    have hinner : ∀ c' ∈ Walks.OC G (s.getLastD x),
        ∑ h ∈ (Icc 1 ((c'.length + 1) / 2)).filter
            (fun h => 8 * ((c'.length + 1) / 2 - h) ≤ l),
            g ⟨⟨⟨l, s⟩, c'⟩, h⟩ ≤
          2 * ((d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l * Walks.cw d c') := by
      intro c' _
      set H₀ := (c'.length + 1) / 2
      set base : ℝ := (d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l * Walks.cw d c'
      have hbase0 : 0 ≤ base := by
        unfold base; exact mul_nonneg (by positivity) (Walks.cw_nonneg d c')
      have hpull : ∑ h ∈ (Icc 1 H₀).filter (fun h => 8 * (H₀ - h) ≤ l),
            g ⟨⟨⟨l, s⟩, c'⟩, h⟩ =
          base * ∑ h ∈ (Icc 1 H₀).filter (fun h => 8 * (H₀ - h) ≤ l),
            ((d : ℝ)⁻¹) ^ (2 * (H₀ - h)) := by
        rw [Finset.mul_sum]
      rw [hpull, mul_comm 2 base]
      refine mul_le_mul_of_nonneg_left ?_ hbase0
      calc ∑ h ∈ (Icc 1 H₀).filter (fun h => 8 * (H₀ - h) ≤ l),
              ((d : ℝ)⁻¹) ^ (2 * (H₀ - h))
          ≤ ∑ h ∈ Icc 1 H₀, ((d : ℝ)⁻¹) ^ (2 * (H₀ - h)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ range H₀, ((d : ℝ)⁻¹) ^ (2 * k) := by
            refine Walks.sum_le_of_inj (fun h => H₀ - h) (fun _ _ => by positivity) ?_ ?_ ?_
            · intro h hh
              rw [Finset.mem_Icc] at hh
              rw [Finset.mem_range]; omega
            · intro h1 hh1 h2 hh2 heq
              rw [Finset.mem_Icc] at hh1 hh2
              omega
            · intro h _; exact le_rfl
        _ ≤ 2 := sum_inv_sq_pow_le hd H₀
    calc ∑ c' ∈ Walks.OC G (s.getLastD x),
          ∑ h ∈ (Icc 1 ((c'.length + 1) / 2)).filter
              (fun h => 8 * ((c'.length + 1) / 2 - h) ≤ l),
              g ⟨⟨⟨l, s⟩, c'⟩, h⟩
        ≤ ∑ c' ∈ Walks.OC G (s.getLastD x),
            2 * ((d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l * Walks.cw d c') :=
          Finset.sum_le_sum hinner
      _ = 2 * (d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l *
            ∑ c' ∈ Walks.OC G (s.getLastD x), Walks.cw d c' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => by ring
      _ = 4 * (d : ℝ) * ((Real.sqrt d)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ l *
            cycleSum G d (s.getLastD x) := by
          rw [sum_OC_cw]; ring
  exact hsurj.trans hsum

/-! ## Step B1: Simple-stem contribution -/

lemma nrSum_nodup_le (d : ℕ) (x : V) :
    ∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ (nrWalks G x l).filter List.Nodup, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) ≤
      ∑ l ∈ range (Fintype.card V), ((Real.sqrt d)⁻¹) ^ l *
        ∑ y, Walks.greenLen G d l x y * cycleSum G d y := by
  have hsub : range (Fintype.card V) ⊆ range (2 * Fintype.card V + 1) := by
    intro l hl; rw [Finset.mem_range] at hl ⊢; omega
  have htrim : ∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
      ∑ s ∈ (nrWalks G x l).filter List.Nodup, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) =
      ∑ l ∈ range (Fintype.card V), ((Real.sqrt d)⁻¹) ^ l *
      ∑ s ∈ (nrWalks G x l).filter List.Nodup, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) := by
    symm
    refine Finset.sum_subset hsub fun l _ hl => ?_
    rw [Finset.mem_range] at hl
    have hempty : (nrWalks G x l).filter List.Nodup = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
      rw [Finset.mem_filter, mem_nrWalks] at hs
      have hcard := hs.2.length_le_card
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
  rw [htrim]
  refine Finset.sum_le_sum fun l _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinc : (nrWalks G x l).filter List.Nodup ⊆
      (Walks.pfrom G x).filter (fun s => s.length - 1 = l) := by
    intro s hs
    rw [Finset.mem_filter, mem_nrWalks] at hs
    rw [Finset.mem_filter, Walks.mem_pfrom]
    exact ⟨⟨hs.1.2.1, hs.2, hs.1.2.2.1⟩, by omega⟩
  have heq : ∑ s ∈ (nrWalks G x l).filter List.Nodup,
        ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) =
      ∑ s ∈ (nrWalks G x l).filter List.Nodup,
        Walks.wd d s * cycleSum G d (s.getLastD x) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlen := (mem_nrWalks.1 (Finset.mem_filter.1 hs).1).1
    simp [Walks.wd, hlen]
  rw [heq]
  calc ∑ s ∈ (nrWalks G x l).filter List.Nodup, Walks.wd d s * cycleSum G d (s.getLastD x)
      ≤ ∑ s ∈ (Walks.pfrom G x).filter (fun s => s.length - 1 = l),
          Walks.wd d s * cycleSum G d (s.getLastD x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hinc fun s _ _ =>
          mul_nonneg (Walks.wd_nonneg d s) (SCPos0.cycleSum_nonneg G d _)
    _ = ∑ s ∈ Walks.pfrom G x,
          if s.length - 1 = l then Walks.wd d s * cycleSum G d (s.getLastD x) else 0 := by
        rw [Finset.sum_filter]
    _ = ∑ y, ∑ s ∈ Walks.pl G x y,
          if s.length - 1 = l then Walks.wd d s * cycleSum G d (s.getLastD x) else 0 :=
        Walks.sum_pfrom x _
    _ = ∑ y, Walks.greenLen G d l x y * cycleSum G d y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [greenLen_eq_sum_pl, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hlast : s.getLastD x = y := by
          obtain ⟨h1, h2, -, -⟩ := Walks.mem_pl.1 hs
          exact (Walks.getLastD_eq_iff (Walks.ne_nil_of_head h1)).2 h2
        rw [hlast]

/-! ## Step B2: Repeated-stem contribution -/

lemma nrSum_not_nodup_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {CD : ℝ} (hCD0 : 0 ≤ CD) (hCD : ∀ y : V, cycleSum G d y ≤ CD) (x : V) :
    ∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ (nrWalks G x l).filter (fun s => ¬ s.Nodup),
          ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) ≤
      (4 * CD / (1 - (Real.sqrt d)⁻¹)) *
        ∑ l ∈ range (Fintype.card V), ((Real.sqrt d)⁻¹) ^ l *
          ∑ y, Walks.greenLen G d l x y * cycleSum G d y := by
  classical
  set L := 2 * Fintype.card V
  set r : ℝ := (Real.sqrt d)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (sqrt_inv_lt_one hd).le
  set Srep := (range (L + 1)).sigma (fun l => (nrWalks G x l).filter (fun s => ¬ s.Nodup))
  set T1 := (univ : Finset V).sigma (fun u => Walks.pl G x u)
  set T2 := T1.sigma (fun uP => Walks.OC G uP.1)
  set T3 := T2.sigma (fun _ => range (L + 1))
  set T4 := T3.sigma (fun uPCl => nrWalks G uPCl.1.1.1 uPCl.2)
  let R : (Σ uPCl : (Σ _uPC : (Σ _uP : (Σ _u : V, List V), List V), ℕ), List V) →
      (Σ _l : ℕ, List V) := fun w =>
    let P := w.1.1.1.2
    let C := w.1.1.2
    let Q := w.2
    ⟨(P ++ C ++ Q).length - 1, P ++ C ++ Q⟩
  let f : (Σ _l : ℕ, List V) → ℝ := fun ls =>
    r ^ ls.1 * (((d : ℝ)⁻¹) ^ ls.1 * cycleSum G d (ls.2.getLastD x))
  let g : (Σ uPCl : (Σ _uPC : (Σ _uP : (Σ _u : V, List V), List V), ℕ), List V) → ℝ := fun w =>
    let u := w.1.1.1.1
    let P := w.1.1.1.2
    let C := w.1.1.2
    let l₂ := w.1.2
    let Q := w.2
    (r ^ (P.length - 1) * Walks.wd d P) * Walks.cw d C *
      (r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u))
  -- Rewrite LHS as a sigma sum over `Srep`
  have hlhs : ∑ l ∈ range (L + 1), r ^ l *
      ∑ s ∈ (nrWalks G x l).filter (fun s => ¬ s.Nodup),
        ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) = ∑ ls ∈ Srep, f ls := by
    simp only [Srep, Finset.sum_sigma, f, Finset.mul_sum]
  rw [hlhs]
  -- Bound via surjection `R : T4 → Srep`
  have hsurj : ∑ ls ∈ Srep, f ls ≤ ∑ w ∈ T4, g w := by
    refine Walks.sum_le_of_surj R (fun ls => ?_) ?_ ?_
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (SCPos0.cycleSum_nonneg G d _))
    · intro ls hls
      rcases ls with ⟨l, s⟩
      simp only [Srep, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        mem_nrWalks] at hls
      obtain ⟨hl, ⟨hslen, hsh, hsnr⟩, hsnd⟩ := hls
      obtain ⟨u, P, C, Q, hP, hC, hQh, hQnr, hsplit⟩ := nrWalk_not_nodup_split hsh hsnr hsnd
      have hQne : Q ≠ [] := Walks.ne_nil_of_head hQh
      set l₂ := Q.length - 1
      have hQlen : Q.length = l₂ + 1 := by
        have := List.length_pos_of_ne_nil hQne; omega
      have hl₂L : l₂ ≤ L := by
        have hlen_s : s.length = P.length + C.length + Q.length := by
          rw [hsplit]; simp [Nat.add_assoc]
        omega
      refine ⟨⟨⟨⟨⟨u, P⟩, C⟩, l₂⟩, Q⟩, ?_, ?_⟩
      · simp only [T4, T3, T2, T1, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨⟨⟨hP, hC⟩, by omega⟩, mem_nrWalks.2 ⟨hQlen, hQh, hQnr⟩⟩
      · simp only [R, ← hsplit, hslen, Nat.add_sub_cancel]
    · intro w hw
      rcases w with ⟨⟨⟨⟨u, P⟩, C⟩, l₂⟩, Q⟩
      simp only [T4, T3, T2, T1, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_range] at hw
      obtain ⟨⟨⟨hP, hC⟩, -⟩, hQ⟩ := hw
      have hPne : P ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hP).1
      have hQlen : Q.length = l₂ + 1 := (mem_nrWalks.1 hQ).1
      have hQne : Q ≠ [] := by rintro rfl; simp at hQlen
      have hlen_eq : (P ++ C ++ Q).length - 1 = (P.length - 1) + (C.length + 1) + l₂ := by
        have := List.length_pos_of_ne_nil hPne
        simp only [List.length_append, hQlen]
        omega
      have hlast_eq : (P ++ C ++ Q).getLastD x = Q.getLastD u := by
        have hne_all : P ++ C ++ Q ≠ [] := by simp [hQne]
        rw [Walks.getLastD_eq_iff hne_all, List.getLast?_append_of_ne_nil _ hQne,
          ← Walks.getLastD_eq_iff hQne]
      have hrC : r ^ (C.length + 1) ≤ 1 := pow_le_one₀ hr0 hr1
      have hterm : f (R ⟨⟨⟨⟨u, P⟩, C⟩, l₂⟩, Q⟩) =
          r ^ (C.length + 1) * g ⟨⟨⟨⟨u, P⟩, C⟩, l₂⟩, Q⟩ := by
        simp only [f, g, R, hlen_eq, hlast_eq, Walks.wd, Walks.cw, pow_add]
        ring
      have hg0 : 0 ≤ g ⟨⟨⟨⟨u, P⟩, C⟩, l₂⟩, Q⟩ := by
        simp only [g]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Walks.wd_nonneg d P))
          (Walks.cw_nonneg d C))
          (mul_nonneg (by positivity) (SCPos0.cycleSum_nonneg G d _))
      rw [hterm]
      exact mul_le_of_le_one_left hg0 hrC
  -- Evaluate and factor `∑ w ∈ T4, g w`
  have hQbound : ∀ u : V,
      ∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
          r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u) ≤
        2 * CD / (1 - r) := by
    intro u
    calc ∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
            r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u)
        ≤ ∑ l₂ ∈ range (L + 1), ∑ _Q ∈ nrWalks G u l₂,
            r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * CD := by
          refine Finset.sum_le_sum fun l₂ _ => Finset.sum_le_sum fun Q _ => ?_
          exact mul_le_mul_of_nonneg_left (hCD _) (by positivity)
      _ = ∑ l₂ ∈ range (L + 1),
            r ^ l₂ * (((nrWalks G u l₂).card : ℝ) * ((d : ℝ)⁻¹) ^ l₂) * CD := by
          refine Finset.sum_congr rfl fun l₂ _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ l₂ ∈ range (L + 1), r ^ l₂ * 2 * CD := by
          refine Finset.sum_le_sum fun l₂ _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ hCD0
          exact mul_le_mul_of_nonneg_left (nrWalks_mass_le hd hdeg u l₂) (by positivity)
      _ = (∑ l₂ ∈ range (L + 1), r ^ l₂) * (2 * CD) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l₂ _ => by ring
      _ ≤ (1 - r)⁻¹ * (2 * CD) :=
          mul_le_mul_of_nonneg_right (geom_sum_sqrt_inv_le hd (L + 1)) (by positivity)
      _ = 2 * CD / (1 - r) := by rw [div_eq_mul_inv]; ring
  have hPsum : ∀ u : V,
      ∑ P ∈ Walks.pl G x u, r ^ (P.length - 1) * Walks.wd d P =
        ∑ l₁ ∈ range (Fintype.card V), r ^ l₁ * Walks.greenLen G d l₁ x u := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : List V => P.length - 1)
      (t := range (Fintype.card V))]
    · refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [greenLen_eq_sum_pl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    · intro P hP
      obtain ⟨h1, -, h3, -⟩ := Walks.mem_pl.1 hP
      have hpos := List.length_pos_of_ne_nil (Walks.ne_nil_of_head h1)
      have hcard := h3.length_le_card
      rw [Finset.mem_range]; omega
  have hfactor : ∑ w ∈ T4, g w ≤
      (4 * CD / (1 - r)) * ∑ l₁ ∈ range (Fintype.card V), r ^ l₁ *
        ∑ u, Walks.greenLen G d l₁ x u * cycleSum G d u := by
    simp only [T4, T3, T2, T1, Finset.sum_sigma, g]
    have h1 : ∀ u : V,
        ∑ P ∈ Walks.pl G x u, ∑ C ∈ Walks.OC G u, ∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
            r ^ (P.length - 1) * Walks.wd d P * Walks.cw d C *
              (r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u)) =
          (∑ P ∈ Walks.pl G x u, r ^ (P.length - 1) * Walks.wd d P) *
            (∑ C ∈ Walks.OC G u, Walks.cw d C) *
            (∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
              r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u)) := by
      intro u
      set SQ := ∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
        r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u)
      calc ∑ P ∈ Walks.pl G x u, ∑ C ∈ Walks.OC G u, ∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
            r ^ (P.length - 1) * Walks.wd d P * Walks.cw d C *
              (r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u))
          = ∑ P ∈ Walks.pl G x u, ∑ C ∈ Walks.OC G u,
              (r ^ (P.length - 1) * Walks.wd d P * Walks.cw d C) * SQ := by
            refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun C _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l₂ _ => (Finset.mul_sum ..).symm
        _ = (∑ P ∈ Walks.pl G x u, ∑ C ∈ Walks.OC G u,
              r ^ (P.length - 1) * Walks.wd d P * Walks.cw d C) * SQ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun P _ => (Finset.sum_mul ..).symm
        _ = (∑ P ∈ Walks.pl G x u, r ^ (P.length - 1) * Walks.wd d P) *
              (∑ C ∈ Walks.OC G u, Walks.cw d C) * SQ := by
            congr 1
            rw [Finset.sum_mul_sum]
    simp_rw [h1]
    calc ∑ u : V, (∑ P ∈ Walks.pl G x u, r ^ (P.length - 1) * Walks.wd d P) *
            (∑ C ∈ Walks.OC G u, Walks.cw d C) *
            (∑ l₂ ∈ range (L + 1), ∑ Q ∈ nrWalks G u l₂,
              r ^ l₂ * ((d : ℝ)⁻¹) ^ l₂ * cycleSum G d (Q.getLastD u))
        ≤ ∑ u : V, (∑ P ∈ Walks.pl G x u, r ^ (P.length - 1) * Walks.wd d P) *
            (2 * cycleSum G d u) * (2 * CD / (1 - r)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [sum_OC_cw]
          refine mul_le_mul_of_nonneg_left (hQbound u) ?_
          exact mul_nonneg
            (Finset.sum_nonneg fun P _ => mul_nonneg (by positivity) (Walks.wd_nonneg d P))
            (mul_nonneg (by norm_num) (SCPos0.cycleSum_nonneg G d u))
      _ = (4 * CD / (1 - r)) * ∑ u : V,
            (∑ l₁ ∈ range (Fintype.card V), r ^ l₁ * Walks.greenLen G d l₁ x u) *
              cycleSum G d u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hPsum u]; ring
      _ = (4 * CD / (1 - r)) * ∑ l₁ ∈ range (Fintype.card V), r ^ l₁ *
            ∑ u, Walks.greenLen G d l₁ x u * cycleSum G d u := by
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
  exact hsurj.trans hfactor

end graph

end CritFPTAS.SCCutsPre.N.mark_mass_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre
open CritFPTAS.SCCutsPre.N.mark_mass_aux

/-- **NODE mark_mass** = `MarkMassStmt` (`cuts.md:45`). -/
theorem mark_mass_proof {d : ℕ} (hd : 2 ≤ d) : MarkMassStmt d := by
  obtain ⟨C0, hC0⟩ := CritFPTAS.green_cycle_bound hd
  set CD : ℝ := max 0 C0
  have hCD0 : 0 ≤ CD := le_max_left 0 C0
  have h1r : 0 < 1 - (Real.sqrt d)⁻¹ := sub_pos.2 (sqrt_inv_lt_one hd)
  refine ⟨4 * (d : ℝ) * (1 + 4 * CD / (1 - (Real.sqrt d)⁻¹)), by positivity, ?_⟩
  intro V _ _ G _ hdeg x
  have hCD : ∀ y : V, cycleSum G d y ≤ CD := fun y =>
    (cycleSum_le_of_green_cycle_bound (hC0 V G hdeg) y).trans (le_max_right 0 C0)
  set T := ∑ l ∈ range (Fintype.card V), ((Real.sqrt d)⁻¹) ^ l *
    ∑ y, Walks.greenLen G d l x y * cycleSum G d y
  have hsplit : ∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ nrWalks G x l, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) =
      (∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ (nrWalks G x l).filter List.Nodup, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x)) +
      (∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
        ∑ s ∈ (nrWalks G x l).filter (fun s => ¬ s.Nodup),
          ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  have hA := markMass_le_nrSum (G := G) hd x
  have hB1 := nrSum_nodup_le (G := G) d x
  have hB2 := nrSum_not_nodup_le (G := G) hd hdeg hCD0 hCD x
  calc markMass G d x
      ≤ 4 * (d : ℝ) * ∑ l ∈ range (2 * Fintype.card V + 1), ((Real.sqrt d)⁻¹) ^ l *
          ∑ s ∈ nrWalks G x l, ((d : ℝ)⁻¹) ^ l * cycleSum G d (s.getLastD x) := hA
    _ ≤ 4 * (d : ℝ) * (T + (4 * CD / (1 - (Real.sqrt d)⁻¹)) * T) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) (by positivity)
    _ = 4 * (d : ℝ) * (1 + 4 * CD / (1 - (Real.sqrt d)⁻¹)) * T := by ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.mark_mass_proof
