import CritFPTAS.SCClkSibMajN_presc_bulk_abs
import CritFPTAS.SCArmsN_a5_agree
import CritFPTAS.SCClkRowsRd

/-!
# SIB-MAJ `presc_bulk`, part PRIM: occupancies against their truncation to a ball (sorry-free)

For a graph of maximum degree `≤ d+1`, a set `X ⊆ T`, activities `c ∈ [0, λ_c]` that are within `τ`
of `λ_c` in square root on the ball `B = B_r(x)` of `H = G[T]`, and a root `w` with
`dist_H(x, w) ≤ ρ`, `ρ + m + 1 ≤ r`:
`|p_X(w; c) − p_{X ∩ B}(w; λ_c)| ≤ 2 (τ + (d+1)(C/√(m+1) + m τ))` (`pb_prim`).
The ordered-deletion trees of `(X, w)` and `(X ∩ B, w)` coincide through depth `m` below each root
child (`pb_opState_inter`), so `pb_abs_angle` applies below the root, and one root step finishes
(SIBMAJ-design.md §4 PRESC-BULK items 1–3: boundary messages trapped, continuity in `s`).
Template: `SCArms.N.a5_agree_main` (root). Reused: `SCGen.op_isVacTree`, `SCGen.op_rec`,
`SCGen.isSlotOrder_canon`, `SCGen.sdiff_ord_eq_delN`, `SCArms.N.a5_agree_child`,
`a5_agree_child_len`, `a5_agree_root_len`, `SCAng.angF_ang`, `SCAng.root_lip`, `cs_v_eq`,
`cs_tanh_sq_lip`, `SCGen.vacf_bounds`, `SCGen.occf_self`, `SCGen.Zf_delete`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCClkSib.SM.PB

open SCClkRows

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ball `B_r(x)` of `G[T]` (vertices of `T`). -/
def pbBall (G : SimpleGraph V) (T : Finset V) (x : V) (r : ℕ) : Finset V :=
  T.filter (fun v => (restr G T).edist x v ≤ r)

theorem pb_kids_inter (B : Finset V) :
    ∀ (R : Finset V) (l : List V),
      SCGen.kids (R ∩ B) l = (SCGen.kids R l).map (fun q => (q.1 ∩ B, q.2)) := by
  intro R l
  induction l generalizing R with
  | nil => rfl
  | cons u l ih =>
    simp only [SCGen.kids, List.map_cons]
    rw [← ih (R.erase u)]
    congr 2
    ext y; simp only [mem_erase, mem_inter]; tauto

/-- `occf = 1 - vacf` at nonnegative activities. -/
theorem pb_occ_eq (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {T : Finset V} {v : V} (hv : v ∈ T) : SCGen.occf G b T v = 1 - SCGen.vacf G b T v := by
  rw [SCGen.occf_eq_hcOcc]; exact SCArms.N.a5_agree_occ_eq G hb hv

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem pb_canon_inter {T S : Finset V} {x : V} {r e : ℕ} (hST : S ⊆ T) {v : V} (hv : v ∈ S)
    (hve : (restr G T).edist x v ≤ e) (her : e + 1 ≤ r) :
    SCArms.canonOrd G (S ∩ pbBall G T x r) v = SCArms.canonOrd G S v := by
  unfold SCArms.canonOrd
  congr 1
  ext u
  simp only [mem_filter, mem_erase, mem_inter, pbBall]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2, hST h2, ?_⟩, h3⟩
    have hadj : (restr G T).Adj v u := ⟨h3, hST hv, hST h2⟩
    calc (restr G T).edist x u ≤ (restr G T).edist x v + (restr G T).edist v u :=
          SimpleGraph.edist_triangle
      _ ≤ (e : ℕ∞) + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]; gcongr
      _ ≤ r := by exact_mod_cast her

/-- The ordered-deletion trees of `(S, v)` and `(S ∩ B, v)` agree (up to `∩ B`) along words that
stay strictly inside the ball. -/
theorem pb_opState_inter {d : ℕ} {T : Finset V} {x : V} {r : ℕ} :
    ∀ (γ : List (Fin d)) (p : Finset V × V) (e : ℕ), p.1 ⊆ T → p.2 ∈ p.1 →
      (restr G T).edist x p.2 ≤ e → e + γ.length ≤ r →
      SCGen.opState (SCArms.canonOrd G) (p.1 ∩ pbBall G T x r, p.2) γ =
        (SCGen.opState (SCArms.canonOrd G) p γ).map (fun q => (q.1 ∩ pbBall G T x r, q.2)) := by
  have hord : SCGen.IsSlotOrder G (SCArms.canonOrd G) := SCGen.isSlotOrder_canon
  intro γ
  induction γ with
  | nil => intro p _ _ _ _ _; rfl
  | cons k γ ih =>
    intro p e hpT hp hpe her
    simp only [List.length_cons] at her
    have hc := pb_canon_inter G (r := r) hpT hp hpe (by omega)
    simp only [SCGen.opState]
    rw [hc]
    have hk : SCGen.kids ((p.1 ∩ pbBall G T x r).erase p.2) (SCArms.canonOrd G p.1 p.2) =
        (SCGen.kids (p.1.erase p.2) (SCArms.canonOrd G p.1 p.2)).map
          (fun q => (q.1 ∩ pbBall G T x r, q.2)) := by
      rw [← pb_kids_inter]; congr 1; ext y; simp only [mem_erase, mem_inter]; tauto
    rw [hk, List.getElem?_map]
    cases hq : (SCGen.kids (p.1.erase p.2) (SCArms.canonOrd G p.1 p.2))[(k : ℕ)]? with
    | none => rfl
    | some q =>
      simp only [Option.map_some]
      have hmem : q ∈ SCGen.kids (p.1.erase p.2) (SCArms.canonOrd G p.1 p.2) :=
        List.mem_of_getElem? hq
      obtain ⟨hq2, hqsub, hadj⟩ := SCArms.N.a5_agree_child hord hmem
      have hqT : q.1 ⊆ T := hqsub.trans ((erase_subset _ _).trans hpT)
      have hadjH : (restr G T).Adj p.2 q.2 := ⟨hadj, hpT hp, hqT hq2⟩
      refine ih q (e + 1) hqT hq2 ?_ (by omega)
      calc (restr G T).edist x q.2 ≤ (restr G T).edist x p.2 + (restr G T).edist p.2 q.2 :=
            SimpleGraph.edist_triangle
        _ ≤ (e : ℕ∞) + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadjH]; gcongr
        _ = ((e + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Vertices of the ordered-deletion tree move one step per row. -/
theorem pb_opState_dist {d : ℕ} {T : Finset V} {x : V} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V) (e : ℕ), p.1 ⊆ T → p.2 ∈ p.1 →
      (restr G T).edist x p.2 ≤ e →
      SCGen.opState (SCArms.canonOrd G) p γ = some q →
      q.1 ⊆ T ∧ q.2 ∈ q.1 ∧ (restr G T).edist x q.2 ≤ ((e + γ.length : ℕ) : ℕ∞) := by
  have hord : SCGen.IsSlotOrder G (SCArms.canonOrd G) := SCGen.isSlotOrder_canon
  intro γ
  induction γ with
  | nil =>
    intro p q e hpT hp hpe hst
    simp only [SCGen.opState, Option.some.injEq] at hst
    subst hst; exact ⟨hpT, hp, by simpa using hpe⟩
  | cons k γ ih =>
    intro p q e hpT hp hpe hst
    simp only [SCGen.opState] at hst
    cases hq : (SCGen.kids (p.1.erase p.2) (SCArms.canonOrd G p.1 p.2))[(k : ℕ)]? with
    | none => rw [hq] at hst; exact absurd hst (by simp)
    | some q' =>
      rw [hq] at hst
      have hmem := List.mem_of_getElem? hq
      obtain ⟨hq2, hqsub, hadj⟩ := SCArms.N.a5_agree_child hord hmem
      have hqT : q'.1 ⊆ T := hqsub.trans ((erase_subset _ _).trans hpT)
      have hadjH : (restr G T).Adj p.2 q'.2 := ⟨hadj, hpT hp, hqT hq2⟩
      have h1 : (restr G T).edist x q'.2 ≤ ((e + 1 : ℕ) : ℕ∞) := by
        calc (restr G T).edist x q'.2 ≤ (restr G T).edist x p.2 + (restr G T).edist p.2 q'.2 :=
              SimpleGraph.edist_triangle
          _ ≤ (e : ℕ∞) + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadjH]; gcongr
          _ = ((e + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      obtain ⟨a, b, c⟩ := ih q' q (e + 1) hqT hq2 h1 hst
      refine ⟨a, b, c.trans (le_of_eq ?_)⟩
      simp only [List.length_cons]; push_cast; ring

/-- **PRIM-D** (subtree form): for a root `(S, u)` with at most `d` slots, the angle of the vacancy
of `(S, u)` and of `(S ∩ B, u)` differ by at most `C/√(m+1) + m τ`. -/
theorem pb_prim_sub {d : ℕ} (hd : 2 ≤ d) {C : ℝ}
    (habs : ∀ (m : ℕ) (act act' y y' : List (Fin d) → ℝ) (τ : ℝ), 0 ≤ τ →
      SCAng.IsAngTree d m act y → SCAng.IsAngTree d m act' y' →
      (∀ γ : List (Fin d), γ.length < m → |Real.sqrt (act γ) - Real.sqrt (act' γ)| ≤ τ) →
      |y [] - y' []| ≤ C / Real.sqrt (m + 1) + m * τ)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {x : V} {r e m : ℕ} (hr : e + m + 1 ≤ r)
    {c : V → ℝ} (hc : ∀ v, 0 ≤ c v ∧ c v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcB : ∀ v ∈ pbBall G T x r, |Real.sqrt (c v) - Real.sqrt (lamc d)| ≤ τ)
    {S : Finset V} {u : V} (hST : S ⊆ T) (hu : u ∈ S) (hue : (restr G T).edist x u ≤ e)
    (hlen : (SCArms.canonOrd G S u).length ≤ d) :
    |am_ang (SCGen.vacf G c S u) -
        am_ang (SCGen.vacf G (fun _ => lamc d) (S ∩ pbBall G T x r) u)| ≤
      C / Real.sqrt (m + 1) + m * τ := by
  have hord : SCGen.IsSlotOrder G (SCArms.canonOrd G) := SCGen.isSlotOrder_canon
  have hl := lamc_pos hd
  set B := pbBall G T x r with hB
  have huB : u ∈ B := by
    simp only [hB, pbBall, mem_filter]
    exact ⟨hST hu, hue.trans (by exact_mod_cast (by omega : e ≤ r))⟩
  have hlen' : (SCArms.canonOrd G (S ∩ B) u).length ≤ d := by
    rw [pb_canon_inter G hST hu hue (by omega)]; exact hlen
  have t1 := (SCGen.op_isVacTree hd hdeg c (fun v => (hc v).1) (fun v => (hc v).2) hord S hu hlen
    m).toAng hd
  have t2 := (SCGen.op_isVacTree hd hdeg (fun _ => lamc d) (fun _ => hl.le) (fun _ => le_rfl) hord
    (S ∩ B) (mem_inter.2 ⟨hu, huB⟩) hlen' m).toAng hd
  have := habs m _ _ _ _ τ hτ t1 t2 (fun γ hγ => by
    unfold SCGen.opAct
    rw [pb_opState_inter G γ (S, u) e hST hu hue (by omega)]
    cases hst : SCGen.opState (SCArms.canonOrd G) (S, u) γ with
    | none => simp [hτ]
    | some q =>
      simp only [Option.map_some]
      obtain ⟨hq1, hq2, hqd⟩ := pb_opState_dist G γ (S, u) q e hST hu hue hst
      apply hcB
      simp only [hB, pbBall, mem_filter]
      exact ⟨hq1 hq2, hqd.trans (by exact_mod_cast (by omega : e + γ.length ≤ r))⟩)
  exact this

/-- **PRIM**: an occupancy against its truncation to the ball at activity `λ_c`. -/
theorem pb_prim {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (x : V) (r e m : ℕ),
      e + m + 2 ≤ r → ∀ (c : V → ℝ), (∀ v, 0 ≤ c v ∧ c v ≤ lamc d) → ∀ τ : ℝ, 0 ≤ τ →
      (∀ v ∈ pbBall G T x r, |Real.sqrt (c v) - Real.sqrt (lamc d)| ≤ τ) →
      ∀ X : Finset V, X ⊆ T → ∀ w : V, (restr G T).edist x w ≤ e →
      |SCGen.occf G c X w - SCGen.occf G (fun _ => lamc d) (X ∩ pbBall G T x r) w| ≤
        2 * (τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ)) := by
  obtain ⟨C, hC, habs⟩ := pb_abs_angle hd
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ hdeg T x r e m hr c hc τ hτ hcB X hXT w hwe
  have hl := lamc_pos hd
  have hb0 : ∀ v, 0 ≤ c v := fun v => (hc v).1
  have hb1 : ∀ v, c v ≤ lamc d := fun v => (hc v).2
  have hord : SCGen.IsSlotOrder G (SCArms.canonOrd G) := SCGen.isSlotOrder_canon
  set B := pbBall G T x r with hB
  have hbound : 0 ≤ 2 * (τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ)) := by positivity
  by_cases hwX : w ∉ X
  · rw [SCGen.occf_of_notMem c hwX, SCGen.occf_of_notMem _ (fun h => hwX (mem_inter.1 h).1)]
    simpa using hbound
  rw [not_not] at hwX
  have hwB : w ∈ B := by
    simp only [hB, pbBall, mem_filter]
    exact ⟨hXT hwX, hwe.trans (by exact_mod_cast (by omega : e ≤ r))⟩
  have hwXB : w ∈ X ∩ B := mem_inter.2 ⟨hwX, hwB⟩
  have hcan : SCArms.canonOrd G (X ∩ B) w = SCArms.canonOrd G X w :=
    pb_canon_inter G hXT hwX hwe (by omega)
  set L := SCGen.kids (X.erase w) (SCArms.canonOrd G X w) with hL
  have hLB : SCGen.kids ((X ∩ B).erase w) (SCArms.canonOrd G (X ∩ B) w) =
      L.map (fun q => (q.1 ∩ B, q.2)) := by
    rw [hcan, hL, ← pb_kids_inter]; congr 1; ext y; simp only [mem_erase, mem_inter]; tauto
  have hLlen : L.length ≤ d + 1 := by
    rw [hL, SCGen.length_kids]; exact SCArms.N.a5_agree_root_len hdeg X w
  have hmem : ∀ j : Fin L.length, L[j.1] ∈ SCGen.kids ((X, w).1.erase (X, w).2)
      (SCArms.canonOrd G (X, w).1 (X, w).2) := fun j => List.getElem_mem _
  have hchild : ∀ j : Fin L.length, (L[j.1]).2 ∈ (L[j.1]).1 ∧ (L[j.1]).1 ⊆ X.erase w ∧
      G.Adj w (L[j.1]).2 := fun j => SCArms.N.a5_agree_child hord (hmem j)
  have hchT : ∀ j : Fin L.length, (L[j.1]).1 ⊆ T := fun j =>
    (hchild j).2.1.trans ((erase_subset _ _).trans hXT)
  have hchd : ∀ j : Fin L.length, (restr G T).edist x (L[j.1]).2 ≤ ((e + 1 : ℕ) : ℕ∞) := by
    intro j
    have hadjH : (restr G T).Adj w (L[j.1]).2 := ⟨(hchild j).2.2, hXT hwX, hchT j (hchild j).1⟩
    calc (restr G T).edist x (L[j.1]).2 ≤ (restr G T).edist x w + (restr G T).edist w (L[j.1]).2 :=
          SimpleGraph.edist_triangle
      _ ≤ (e : ℕ∞) + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadjH]; gcongr
      _ = ((e + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hsub : ∀ j : Fin L.length,
      |am_ang (SCGen.vacf G c (L[j.1]).1 (L[j.1]).2) -
        am_ang (SCGen.vacf G (fun _ => lamc d) ((L[j.1]).1 ∩ B) (L[j.1]).2)| ≤
        C / Real.sqrt (m + 1) + m * τ := fun j =>
    pb_prim_sub G hd habs hdeg (e := e + 1) (by omega) hc hτ hcB (hchT j) (hchild j).1 (hchd j)
      (SCArms.N.a5_agree_child_len hdeg hord (hmem j))
  -- root recursions
  have hZ1 : ∀ S ⊆ X, SCGen.Zf G c S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  have hZ2 : ∀ S ⊆ X ∩ B, SCGen.Zf G (fun _ => lamc d) S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (fun _ => hl.le) S)).ne'
  have hrec1 := SCGen.op_rec c hwX (SCArms.canonOrd G X w)
    (SCGen.sdiff_ord_eq_delN hord X w) hZ1
  have hrec2 := SCGen.op_rec (fun _ => lamc d) hwXB (SCArms.canonOrd G (X ∩ B) w)
    (SCGen.sdiff_ord_eq_delN hord (X ∩ B) w) hZ2
  rw [hLB, List.map_map] at hrec2
  rw [← hL] at hrec1
  rw [← Fin.prod_univ_fun_getElem] at hrec1
  rw [← Fin.prod_univ_fun_getElem] at hrec2
  try simp only [List.length_map, List.getElem_map] at hrec2
  have hvb : ∀ (b : V → ℝ), (∀ v, 0 ≤ b v) → (∀ v, b v ≤ lamc d) → ∀ (S : Finset V) (y : V),
      0 < SCGen.vacf G b S y ∧ SCGen.vacf G b S y ≤ 1 := fun b h0 h1 S y => by
    have := SCGen.vacf_bounds (G := G) h0 h1 S y
    exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2⟩
  have hang1 := SCAng.angF_ang (hb0 w)
    (fun j : Fin L.length => SCGen.vacf G c (L[j.1]).1 (L[j.1]).2)
    (fun j => (hvb c hb0 hb1 _ _).1) (fun j => (hvb c hb0 hb1 _ _).2) hrec1
  have hang2 := SCAng.angF_ang hl.le
    (fun j : Fin L.length => SCGen.vacf G (fun _ => lamc d) ((L[j.1]).1 ∩ B) (L[j.1]).2)
    (fun j => (hvb _ (fun _ => hl.le) (fun _ => le_rfl) _ _).1)
    (fun j => (hvb _ (fun _ => hl.le) (fun _ => le_rfl) _ _).2) hrec2
  have hroot : |am_ang (SCGen.vacf G c X w) -
      am_ang (SCGen.vacf G (fun _ => lamc d) (X ∩ B) w)| ≤
      τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ) := by
    rw [← hang1, ← hang2]
    set Y : Fin L.length → ℝ := fun j => am_ang (SCGen.vacf G c (L[j.1]).1 (L[j.1]).2)
    set Y' : Fin L.length → ℝ :=
      fun j => am_ang (SCGen.vacf G (fun _ => lamc d) ((L[j.1]).1 ∩ B) (L[j.1]).2)
    have h1 := pb_angF_act_lip (c w) (lamc d) Y
    have h2 := SCAng.root_lip hl.le Y Y'
    have h3 : ∑ j, |Y j - Y' j| ≤ (d + 1) * (C / Real.sqrt (m + 1) + m * τ) := by
      calc ∑ j, |Y j - Y' j| ≤ ∑ _j : Fin L.length, (C / Real.sqrt (m + 1) + m * τ) :=
            sum_le_sum fun j _ => hsub j
        _ = L.length * (C / Real.sqrt (m + 1) + m * τ) := by simp [mul_add]
        _ ≤ (d + 1) * (C / Real.sqrt (m + 1) + m * τ) := by
            gcongr
            exact_mod_cast hLlen
    have h4 := hcB w hwB
    calc |CriticalCounting.angF (c w) Y - CriticalCounting.angF (lamc d) Y'|
        ≤ |CriticalCounting.angF (c w) Y - CriticalCounting.angF (lamc d) Y| +
          |CriticalCounting.angF (lamc d) Y - CriticalCounting.angF (lamc d) Y'| :=
          abs_sub_le _ _ _
      _ ≤ τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ) := add_le_add (h1.trans h4) (h2.trans h3)
  rw [pb_occ_eq G hb0 hwX, pb_occ_eq G (fun _ => hl.le) hwXB]
  have e1 := cs_v_eq (hvb c hb0 hb1 X w).1 (hvb c hb0 hb1 X w).2
  have e2 := cs_v_eq (hvb _ (fun _ => hl.le) (fun _ => le_rfl) (X ∩ B) w).1
    (hvb _ (fun _ => hl.le) (fun _ => le_rfl) (X ∩ B) w).2
  have hlip := cs_tanh_sq_lip (am_ang (SCGen.vacf G c X w))
    (am_ang (SCGen.vacf G (fun _ => lamc d) (X ∩ B) w))
  calc |1 - SCGen.vacf G c X w - (1 - SCGen.vacf G (fun _ => lamc d) (X ∩ B) w)|
      = |Real.tanh (am_ang (SCGen.vacf G c X w)) ^ 2 -
          Real.tanh (am_ang (SCGen.vacf G (fun _ => lamc d) (X ∩ B) w)) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (SCGen.vacf G c X w) - am_ang (SCGen.vacf G (fun _ => lamc d) (X ∩ B) w)| :=
        hlip
    _ ≤ 2 * (τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ)) := by linarith

end CritFPTAS.SCClkSib.SM.PB
