import CritFPTAS.CA1V2_P16K3_TermScreen
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

/-! Geometric side conditions for U2 on the original D4 menus. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Terminal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteC
open P16 P25.altAgy.RowsZ4Bounds
open scoped Classical

open private P25.altAgy.RowsZ4Bounds.legEdges_length
  P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  P25.altAgy.RowsZ4Bounds.outputs_good
  P25.altAgy.RowsZ4Bounds.terms_good
  P25.altAgy.RowsZ4Bounds.alternatives_keep
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {d : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t)

private lemma route_length (pin : Bool) (n : ℕ) (pre : List x.V) (y : x.V)
    {p : List x.V} (hp : p ∈ D4.routes x pin n pre y) :
    p.length ≤ pre.length + n + 1 := by
  induction n generalizing pre y with
  | zero =>
    rw [D4.routes, List.mem_singleton] at hp
    simp [hp]
  | succ n ih =>
    rw [D4.routes] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp hp
    split_ifs at hz
    · rw [List.mem_singleton] at hz
      simp [hz]
    · cases hz
    · have := ih _ _ hz
      simp only [List.length_append, List.length_singleton] at this
      omega

private lemma arm_length (i : ℕ) (s : Fin d) (pin : Bool) {p : List x.V}
    (hp : p ∈ D4.arms x w i s pin) :
    (p.map vEnc).length ≤ Fintype.card x.V + 2 := by
  unfold D4.arms at hp
  split at hp
  · cases hp
  · have := route_length x pin _ _ _ hp
    rw [List.length_map]
    simp only [List.length_singleton] at this
    omega

private lemma input_length (i : ℕ) (s : Fin d) (z : x.V)
    {e : x.V × x.V} {u : List (List ℕ)} (h : (e, u) ∈ D4.inputs x w i s z) :
    ∀ vs ∈ u, vs.length ≤ Fintype.card x.V + 2 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    cases ha
    exact fun _ h => by cases h
  obtain ⟨path, hpath, hfm⟩ := List.mem_filterMap.mp h
  cases hrev : path.reverse with
  | nil => simp [hrev] at hfm
  | cons v rest =>
    cases rest with
    | nil => simp [hrev] at hfm
    | cons a rest' =>
      simp only [hrev] at hfm
      split at hfm
      · cases hfm
      · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        obtain ⟨_, rfl⟩ := hfm
        intro vs hvs
        rw [List.mem_singleton.mp hvs]
        exact arm_length x w i s true hpath

private lemma output_length (i : ℕ) (s : Fin d) {r : RowD}
    (hr : r ∈ D4.outputs x w i s) :
    r.alt = none ∧ ∀ vs ∈ r.legs, vs.length ≤ Fintype.card x.V + 2 := by
  obtain ⟨path, hpath, ha⟩ := List.mem_flatMap.mp hr
  have hmain := arm_length x w i s false hpath
  rcases List.mem_cons.mp ha with rfl | ha
  · refine ⟨rfl, fun vs hvs => ?_⟩
    rw [List.mem_singleton.mp hvs]; exact hmain
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl | hu
  · refine ⟨rfl, fun vs hvs => ?_⟩
    rw [List.mem_singleton.mp hvs]; exact hmain
  obtain ⟨⟨e, test⟩, htest, he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · cases he
  simp only [Option.some.injEq] at he
  subst he
  refine ⟨rfl, fun vs hvs => ?_⟩
  rcases List.mem_cons.mp hvs with rfl | hvs
  · exact hmain
  exact input_length x w i s _ htest vs hvs

private lemma alt_length {N : ℕ} {dir : Bool} {r q : RowD} (hr : r.alt = none)
    (h : q ∈ D4.alternatives N dir r) :
    (q.alt.map Prod.fst).getD 0 ≤ N := by
  rcases List.mem_cons.mp h with rfl | h
  · simp [hr]
  split_ifs at h
  · obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp <;> omega
  cases h

private lemma sum_len (k : ℕ) (ls : List (List ℕ))
    (h : ∀ vs ∈ ls, vs.length ≤ k) : (ls.flatMap legEdges).length ≤ ls.length * k := by
  induction ls with
  | nil => simp
  | cons vs ls ih =>
    have hv := h vs List.mem_cons_self
    have ht := ih (fun v hmem => h v (List.mem_cons_of_mem _ hmem))
    rw [List.flatMap_cons, List.length_append, P25.altAgy.RowsZ4Bounds.legEdges_length, List.length_cons, Nat.succ_mul]
    omega

/-- Both U1 leg lengths and the common size cap hold before choosing the U2 level. -/
theorem atSlot_caps (wd i : ℕ) (name : Option (TieName d)) (s : Fin d)
    {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w wd i name s) :
    q.1.pos = i ∧ (∀ vs ∈ q.1.legs, vs.length ≤ size q.1 + 6) ∧
      size q.1 ≤ x.t + 2 * Fintype.card x.V + 4 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hv
  obtain ⟨hlegs, _, hpos, _, halt, htraj, _⟩ := P25.altAgy.RowsZ4Bounds.terms_good L x w s _ 0 hv'
  obtain ⟨hl2, _, hp2, _, _⟩ := P25.altAgy.RowsZ4Bounds.alternatives_keep hu'
  have hu_props : u.legs.length ≤ 2 ∧ (∀ vs ∈ u.legs, vs.length ≤ (legEdges vs).toFinset.card + 3) ∧
      u.pos = i ∧ u.alt = none ∧ ∀ vs ∈ u.legs, vs.length ≤ Fintype.card x.V + 2 := by
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [D4.vacant]
    obtain ⟨h2, hlen, _, hp, _⟩ := P25.altAgy.RowsZ4Bounds.outputs_good x w i s hu
    exact ⟨h2, hlen, hp, output_length x w i s hu⟩
  refine ⟨hpos.trans (hp2.trans hu_props.2.2.1), fun vs hvs => ?_, ?_⟩
  · change vs ∈ r.legs at hvs
    have h1 := hu_props.2.1 vs (by rwa [← hl2, ← hlegs])
    have h2 := P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount hvs
    change vs.length ≤ size r + 6
    unfold size
    omega
  · have h1 := alt_length hu_props.2.2.2.1 hu'
    have h2 : legsEdgeCount r ≤ 2 * (Fintype.card x.V + 2) := by
      unfold legsEdgeCount
      rw [hlegs, hl2]
      exact (List.toFinset_card_le _).trans ((sum_len _ _ hu_props.2.2.2.2).trans
        (Nat.mul_le_mul_right _ hu_props.1))
    change size r ≤ _
    unfold size
    rw [halt]
    omega

end CritFPTAS.CA1V2J.P16.P16K3.Terminal
end
