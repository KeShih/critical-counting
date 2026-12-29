import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjN_easy
import CritFPTAS.SCProjN_k1_mean_zero
import CritFPTAS.SCProjN_last_ident

/-!
Proof of the SC-PROJECTION concatenation node `EXP-IDENT` (`proof/projection.md:58`).
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj CritFPTAS.SCAng

variable {n : ℕ}

private lemma mem_nodes_iff_sub (T : PTree n) (z : Pos n) :
    z ∈ nodes T ↔ ∃ c, T.sub z = some (node c) := by
  induction T generalizing z with
  | leaf => cases z <;> simp [nodes, PTree.sub]
  | node c ih =>
      cases z with
      | nil => simp [nodes]
      | cons i z =>
          simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, sub_cons]
          constructor
          · rintro ⟨j, γ, hγ, rfl, rfl⟩
            exact (ih _ _).1 hγ
          · intro h
            exact ⟨i, z, (ih i z).2 h, rfl, rfl⟩

private lemma mem_nodes_cons {c : Fin (n + 1) → PTree n} (i : Fin (n + 1)) (γ : Pos n) :
    i :: γ ∈ nodes (node c) ↔ γ ∈ nodes (c i) := by
  simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨j, δ, hδ, rfl, rfl⟩
    exact hδ
  · intro h
    exact ⟨i, γ, h, rfl, rfl⟩

private lemma parent_mem_nodes {T : PTree n} {z : Pos n} (hz : z ∈ nodes T) (hz0 : z ≠ []) :
    z.dropLast ∈ nodes T := by
  induction T generalizing z with
  | leaf => simp [nodes] at hz
  | node c ih =>
      cases z with
      | nil => exact absurd rfl hz0
      | cons i γ =>
          rw [mem_nodes_cons] at hz
          cases γ with
          | nil => simpa [nodes] using (show ([] : Pos n) ∈ nodes (node c) by simp [nodes])
          | cons j δ =>
              rw [List.dropLast_cons_cons]
              exact (mem_nodes_cons i _).2 (ih i hz (by simp))

private lemma mem_nodes_of_length_lt_mn {s : PTree n} {γ : Pos n} (hγ : γ.length < s.mn) :
    γ ∈ nodes s := by
  obtain ⟨t, ht, hm⟩ := sub_of_le_mn (t := s) γ hγ.le
  obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ t.mn)
  exact (mem_nodes_iff_sub s γ).2 ⟨c, ht⟩

private lemma tfeas_sub {T s : PTree n} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hσ : TFeas T σu σ) (hr : T.sub r = some s) :
    TFeas s false (fun δ => σ (r ++ δ)) := by
  constructor
  · simp
  · intro γ hγ i hocc
    change σ (r ++ (γ ++ [i])) = false
    rw [← List.append_assoc]
    apply hσ.2 (r ++ γ) _ i hocc
    obtain ⟨c, hc⟩ := (mem_nodes_iff_sub s γ).1 hγ
    apply (mem_nodes_iff_sub T (r ++ γ)).2
    exact ⟨c, by rw [sub_append _ _ hr]; exact hc⟩

private lemma spin_false_of_occupied_parent {T : PTree n} {σu : Bool} {σ : Pos n → Bool}
    {r : Pos n} (hσ : TFeas T σu σ) (hr : r ∈ nodes T) (hp : parS σu σ r = true) :
    σ r = false := by
  by_cases hr0 : r = []
  · subst r
    exact hσ.1 hp
  · have hparent : r.dropLast ∈ nodes T := parent_mem_nodes hr hr0
    have heq : r.dropLast ++ [r.getLast hr0] = r := List.dropLast_append_getLast hr0
    have hp' : σ r.dropLast = true := by simpa [parS, hr0] using hp
    have h := hσ.2 r.dropLast hparent (r.getLast hr0) hp'
    rwa [heq] at h

private lemma parS_shift {σu : Bool} {σ : Pos n → Bool} (r γ : Pos n)
    (hp : parS σu σ r = false) :
    parS σu σ (r ++ γ) = parS false (fun δ => σ (r ++ δ)) γ := by
  cases γ with
  | nil =>
      rw [List.append_nil]
      exact hp
  | cons i γ => simp [parS, List.dropLast_append_of_ne_nil]

private lemma trD_shift {σu : Bool} {σ : Pos n → Bool} (r γ : Pos n)
    (hp : parS σu σ r = false) :
    trD σu σ (r ++ γ) = trD false (fun δ => σ (r ++ δ)) γ := by
  simp only [trD, parS_shift r γ hp, sp, List.append_assoc, List.singleton_append]

private lemma yT_shift {T : PTree n} {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool}
    (r γ : Pos n) (hp : parS σu σ r = false) :
    yT (tf T σ ov (r ++ γ)) σu σ (r ++ γ) =
      yT (tf T σ ov (r ++ γ)) false (fun δ => σ (r ++ δ)) γ := by
  simp only [yT, parS_shift r γ hp, sp]

private lemma sub_cutAt_of_incomparable {T s : PTree n} {r a : Pos n}
    (hr : T.sub r = some s) (hra : ¬ r <+: a) (har : ¬ a <+: r) :
    (cutAt T a).sub r = some s := by
  induction T generalizing r a s with
  | leaf => cases r <;> simp_all [PTree.sub, cutAt]
  | node c ih =>
      cases r with
      | nil => simp at hra
      | cons i r =>
          cases a with
          | nil => simp at har
          | cons j a =>
              rw [sub_cons] at hr
              simp only [cutAt, sub_cons]
              by_cases hij : i = j
              · subst j
                simp only [if_pos rfl]
                exact ih i hr (fun h => hra (List.cons_prefix_cons.2 ⟨rfl, h⟩))
                  (fun h => har (List.cons_prefix_cons.2 ⟨rfl, h⟩))
              · simp only [if_neg hij]
                exact hr

private lemma tf_eq_val_none {T s : PTree n} {σ : Pos n → Bool} {r : Pos n}
    (hr : T.sub r = some s) :
    tf T σ none r = Bridge.val s (fun δ => sp σ (r ++ δ)) := by
  simp [tf, tv, Bridge.occ, hr]

private lemma tf_eq_val_some {T s : PTree n} {σ : Pos n → Bool} {r a : Pos n} {pa : ℝ}
    (hr : T.sub r = some s) (hra : ¬ r <+: a) (har : ¬ a <+: r) :
    tf T σ (some (a, pa)) r = Bridge.val s (fun δ => sp σ (r ++ δ)) := by
  simp only [tf, tvO, Bridge.occ, sub_cutAt_of_incomparable hr hra har]
  congr 2
  funext δ
  exact if_neg (fun heq => hra ⟨δ, heq⟩)

private lemma sp_mem (σ : Pos n → Bool) (γ : Pos n) : 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
  cases h : σ γ <;> simp [sp, bv, h]

private lemma fwdV_lt_one' (hd : 2 ≤ n + 1) (q : Fin (n + 1) → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : fwdV (lamc (n + 1)) q < 1 := by
  have hp : 0 ≤ ∏ i, (1 - q i) := Finset.prod_nonneg fun i _ => by linarith [(hq i).2]
  have hl : 0 < lamc (n + 1) := lamc_pos hd
  unfold fwdV
  rw [div_lt_one (by positivity)]
  linarith

private lemma fwdV_pos' (hd : 2 ≤ n + 1) (q : Fin (n + 1) → ℝ)
    (hq : ∀ i, q i < 1) : 0 < fwdV (lamc (n + 1)) q := by
  have hp : 0 < ∏ i, (1 - q i) := Finset.prod_pos fun i _ => by linarith [hq i]
  have hl : 0 < lamc (n + 1) := lamc_pos hd
  unfold fwdV
  positivity

private lemma occ_lt_one' (hd : 2 ≤ n + 1) {U : PTree n} {base : Pos n → ℝ} {r : Pos n}
    {c : Fin (n + 1) → PTree n} (hr : U.sub r = some (node c))
    (hb : ∀ γ, 0 ≤ base γ ∧ base γ ≤ 1) : Bridge.occ U base r < 1 := by
  rw [Bridge.occ_node hr]
  exact fwdV_lt_one' hd _ fun i => Bridge.occ_mem hd U hb _

private lemma sub_cutAt_node {T : PTree n} {r a : Pos n} {c : Fin (n + 1) → PTree n}
    (hr : T.sub r = some (node c)) (hne : r ≠ a) (har : ¬ a <+: r) :
    ∃ c', (cutAt T a).sub r = some (node c') := by
  induction T generalizing r a c with
  | leaf => cases r <;> simp [PTree.sub] at hr
  | node d ih =>
      cases r with
      | nil =>
          cases a with
          | nil => exact absurd rfl hne
          | cons j a =>
              exact ⟨fun i => if i = j then cutAt (d i) a else d i, by simp [cutAt]⟩
      | cons i r =>
          cases a with
          | nil => simp at har
          | cons j a =>
              rw [sub_cons] at hr
              by_cases hij : i = j
              · subst j
                simpa [cutAt, sub_cons] using
                  ih i hr (fun h => hne (by rw [h]))
                    (fun h => har (List.cons_prefix_cons.2 ⟨rfl, h⟩))
              · exact ⟨c, by simpa only [cutAt, sub_cons, if_neg hij] using hr⟩

private lemma sub_cutAt_self {T s : PTree n} {a : Pos n} (ha : T.sub a = some s) :
    (cutAt T a).sub a = some leaf := by
  induction T generalizing a s with
  | leaf => cases a <;> simp_all [PTree.sub, cutAt]
  | node c ih =>
      cases a with
      | nil => rfl
      | cons i a =>
          rw [sub_cons] at ha
          simpa [cutAt, sub_cons] using ih i ha

private lemma prefix_of_prefix_of_length_le {x y z : Pos n} (hx : x <+: z) (hy : y <+: z)
    (hxy : x.length ≤ y.length) : x <+: y :=
  List.prefix_of_prefix_length_le hx hy hxy

private lemma no_ancestor_child {r a : Pos n} (i : Fin (n + 1)) (hne : r ≠ a)
    (har : ¬ a <+: r) (hqa : r ++ [i] ≠ a) : ¬ a <+: r ++ [i] := by
  intro ha
  by_cases hlen : a.length ≤ r.length
  · exact har ((List.isPrefix_append_of_length hlen).1 ha)
  · have hlt : r.length < a.length := Nat.lt_of_not_ge hlen
    have hle := ha.length_le
    have hae : a = r ++ [i] := by
      apply ha.eq_of_length
      simp only [List.length_append, List.length_singleton] at hle ⊢
      omega
    exact hqa hae.symm

private lemma tf_lt_one_of_node (hd : 2 ≤ n + 1) {T : PTree n} {σ : Pos n → Bool}
    {r a : Pos n} {pa : ℝ} {c : Fin (n + 1) → PTree n}
    (hr : T.sub r = some (node c)) (hpa : 0 < pa ∧ pa < 1) (hne : r ≠ a) (har : ¬ a <+: r) :
    tf T σ (some (a, pa)) r < 1 := by
  obtain ⟨c', hc'⟩ := sub_cutAt_node hr hne har
  rw [tf, tvO]
  exact occ_lt_one' hd (base := fun γ => if γ = a then pa else sp σ γ) hc' (fun γ => by
    by_cases h : γ = a
    · simp [h, hpa.1.le, hpa.2.le]
    · simpa [h] using sp_mem σ γ)

private lemma tf_pos_of_two_none (hd : 2 ≤ n + 1) {T s : PTree n} {σ : Pos n → Bool}
    {r : Pos n} (hr : T.sub r = some s) (hm : 2 ≤ s.mn) : 0 < tf T σ none r := by
  obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s.mn)
  rw [tf, tv, Bridge.occ_node hr]
  apply fwdV_pos' hd
  intro i
  have hmchild : 1 ≤ (c i).mn := by
    have h := mn_node_le c i
    omega
  obtain ⟨d, hci⟩ := mn_pos_iff.1 hmchild
  apply occ_lt_one' hd (U := T) (base := sp σ) (r := r ++ [i]) (c := d)
  · rw [sub_append _ _ hr, sub_cons, hci]
    exact sub_nil _
  · exact sp_mem σ

private lemma tf_pos_of_two_some (hd : 2 ≤ n + 1) {T s : PTree n} {σ : Pos n → Bool}
    {r a : Pos n} {pa : ℝ} (hr : T.sub r = some s) (hm : 2 ≤ s.mn)
    (hpa : 0 < pa ∧ pa < 1) (hne : r ≠ a) (har : ¬ a <+: r) :
    0 < tf T σ (some (a, pa)) r := by
  obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s.mn)
  obtain ⟨c', hc'⟩ := sub_cutAt_node hr hne har
  rw [tf, tvO, Bridge.occ_node hc']
  apply fwdV_pos' hd
  intro i
  have hchild : T.sub (r ++ [i]) = some (c i) := by
    rw [sub_append _ _ hr, sub_cons, sub_nil]
  have hmchild : 1 ≤ (c i).mn := by
    have h := mn_node_le c i
    omega
  obtain ⟨d, hci⟩ := mn_pos_iff.1 hmchild
  by_cases hia : r ++ [i] = a
  · rw [hia] at hchild ⊢
    simp [tf, tvO, Bridge.occ, sub_cutAt_self hchild, Bridge.val]
    exact hpa.2
  · have hno : ¬ a <+: r ++ [i] := no_ancestor_child i hne har hia
    rw [hci] at hchild
    exact tf_lt_one_of_node hd hchild hpa hia hno

private lemma tf_eq_fullV {L : ℕ} :
    ∀ {T s : PTree n} {σ : Pos n → Bool} {r : Pos n} {ov : Option (Pos n × ℝ)},
      T.sub r = some s → L ≤ s.mn →
      (∀ a pa, ov = some (a, pa) →
        r ≠ a ∧ ¬ a <+: r ∧ (r <+: a → r.length + L ≤ a.length)) →
      tf T σ ov r = fullV (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ)) := by
  induction L with
  | zero =>
      intro T s σ r ov hr hm hcond
      simp [fullV]
  | succ l ih =>
      intro T s σ r ov hr hm hcond
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s.mn)
      have hrnode : T.sub r = some (node c) := hr
      have hchild : ∀ i, T.sub (r ++ [i]) = some (c i) := fun i => by
        rw [sub_append _ _ hrnode, sub_cons, sub_nil]
      have hmchild : ∀ i, l ≤ (c i).mn := fun i => by
        have h := mn_node_le c i
        omega
      cases ov with
      | none =>
          rw [tf, tv, Bridge.occ_node hrnode]
          change fwdV (lamc (n + 1)) _ = fwdV (lamc (n + 1)) _
          congr 1
          funext i
          have H := ih (hchild i) (hmchild i) (σ := σ) (ov := none) (fun _ _ h => by simp at h)
          simpa only [tf, tv, List.append_assoc, List.singleton_append] using H
      | some v =>
          obtain ⟨a, pa⟩ := v
          have hc := hcond a pa rfl
          obtain ⟨c', hc'⟩ := sub_cutAt_node hrnode hc.1 hc.2.1
          rw [tf, tvO, Bridge.occ_node hc']
          change fwdV (lamc (n + 1)) _ = fwdV (lamc (n + 1)) _
          congr 1
          funext i
          by_cases hia : r ++ [i] = a
          · have hbound := hc.2.2 (by rw [← hia]; exact List.prefix_append _ _)
            have hlen := congrArg List.length hia
            simp only [List.length_append, List.length_singleton] at hlen
            have hl : l = 0 := by omega
            subst l
            rfl
          · have H := ih (hchild i) (hmchild i) (σ := σ) (ov := some (a, pa)) (by
              intro b pb hov
              cases hov
              exact ⟨hia, no_ancestor_child i hc.1 hc.2.1 hia, fun hia' => by
                have hra : r <+: a := (List.prefix_append r [i]).trans hia'
                have hbound := hc.2.2 hra
                simp only [List.length_append, List.length_singleton]
                omega⟩)
            simpa only [tf, tvO, List.append_assoc, List.singleton_append] using H

private def RouteOK (L : ℕ) (a : Pos n) (m : ℕ) (r : Pos n) : Prop :=
  (∃ k, k < m ∧ r = a.take (k * L)) ∨ (¬ r <+: a ∧ ¬ a <+: r)

private lemma route_cond {L : ℕ} (hL : 1 ≤ L) {a r : Pos n} {m : ℕ}
    (ha : a.length = m * L) (hr : RouteOK L a m r) :
    r ≠ a ∧ ¬ a <+: r ∧ (r <+: a → r.length + L ≤ a.length) := by
  rcases hr with ⟨k, hk, rfl⟩ | ⟨hra, har⟩
  · have hlen : (a.take (k * L)).length = k * L := by
      rw [List.length_take, ha, min_eq_left]
      exact Nat.mul_le_mul_right L hk.le
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hl := congrArg List.length heq
      rw [hlen, ha] at hl
      have hkm : k = m := Nat.mul_right_cancel (by omega) hl
      omega
    · intro hap
      have hl := hap.length_le
      rw [hlen, ha] at hl
      have := Nat.mul_lt_mul_of_pos_right hk (by omega : 0 < L)
      omega
    · intro _
      rw [hlen, ha]
      have h := Nat.mul_le_mul_right L (show k + 1 ≤ m by omega)
      nlinarith
  · refine ⟨fun heq => hra (heq ▸ List.prefix_refl _), har, fun hra' => absurd hra' hra⟩

private lemma route_step {L : ℕ} (hL : 1 ≤ L) {a r : Pos n} {m : ℕ}
    (ha : a.length = m * L) (u : Pos n) (hu : u.length = L)
    (hr : RouteOK L a m r) (hne : r ++ u ≠ a) : RouteOK L a m (r ++ u) := by
  rcases hr with ⟨k, hk, rfl⟩ | ⟨hra, har⟩
  · have hlen : (a.take (k * L)).length = k * L := by
      rw [List.length_take, ha, min_eq_left]
      exact Nat.mul_le_mul_right L hk.le
    by_cases hpre : a.take (k * L) ++ u <+: a
    · left
      refine ⟨k + 1, ?_, ?_⟩
      · have hlt : (a.take (k * L) ++ u).length < a.length := by
          exact lt_of_le_of_ne hpre.length_le (fun h => hne (hpre.eq_of_length h))
        simp only [List.length_append, hlen, hu, ha] at hlt
        have hle : k + 1 ≤ m := by omega
        by_contra hnot
        have heq : k + 1 = m := by omega
        apply hne
        apply hpre.eq_of_length
        simp only [List.length_append, hlen, hu, ha]
        rw [← heq]
        ring
      · rw [List.prefix_iff_eq_take] at hpre
        simpa only [List.length_append, hlen, hu, Nat.add_mul, one_mul] using hpre
    · right
      refine ⟨hpre, fun hap => ?_⟩
      have hle := hap.length_le
      have hmk : m ≤ k + 1 := by
        by_contra hnot
        have hkm : k + 1 < m := by omega
        have hmul := Nat.mul_lt_mul_of_pos_right hkm (by omega : 0 < L)
        simp only [List.length_append, hlen, hu, ha] at hle
        nlinarith
      have hmk' : k + 1 ≤ m := by omega
      have heq : m = k + 1 := by omega
      apply hne
      symm
      apply hap.eq_of_length
      simp only [List.length_append, hlen, hu, ha]
      rw [heq]
      ring
  · right
    constructor
    · intro hqa
      exact hra ((List.prefix_append r u).trans hqa)
    · intro haq
      by_cases hlen : a.length ≤ r.length
      · exact har ((List.isPrefix_append_of_length hlen).1 haq)
      · exact hra (prefix_of_prefix_of_length_le (List.prefix_append r u) haq
          (Nat.le_of_lt (Nat.lt_of_not_ge hlen)))

private lemma tfeas_full {s : PTree n} {σ : Pos n → Bool} {L : ℕ}
    (hσ : TFeas s false σ) (hm : L ≤ s.mn) : TFeas (full L) false σ := by
  refine ⟨hσ.1, fun γ hγ i hocc => hσ.2 γ ?_ i hocc⟩
  exact mem_nodes_of_length_lt_mn (by have := (mem_nodes_full L γ).1 hγ; omega)

private lemma tf_at_self {T s : PTree n} {σ : Pos n → Bool} {a : Pos n} {pa : ℝ}
    (ha : T.sub a = some s) : tf T σ (some (a, pa)) a = pa := by
  simp [tf, tvO, Bridge.occ, sub_cutAt_self ha, Bridge.val]

private lemma tf_lt_one_none (hd : 2 ≤ n + 1) {T : PTree n} {σ : Pos n → Bool}
    {r : Pos n} {c : Fin (n + 1) → PTree n} (hr : T.sub r = some (node c)) :
    tf T σ none r < 1 := by
  rw [tf, tv]
  exact occ_lt_one' hd hr (sp_mem σ)

private def expSum (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (r : Pos n) : ℝ :=
  ∑ z ∈ nodes T, expC L T isReg ov σu σ (z.length - r.length + 1) r z * trD σu σ z

private def expStop (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (r : Pos n) : ℝ :=
  match ov with
  | none => 0
  | some (a, pa) =>
      if r <+: a then
        expQ L T isReg ov σu σ (a.length - r.length + 1) r a * yT pa σu σ a
      else 0

private lemma self_le_mul (L f : ℕ) (hL : 1 ≤ L) : f ≤ f * L := by
  have h := Nat.mul_le_mul (le_refl f) hL
  simpa using h

private lemma expC_zero_of_not_prefix {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r z : Pos n}
    (h : ¬ r <+: z) : ∀ f : ℕ, expC L T isReg ov σu σ f r z = 0 := by
  intro f
  cases f with
  | zero => simp [expC]
  | succ f => simp only [expC, if_neg h]

private lemma expQ_zero_of_not_prefix {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r a : Pos n}
    (hne : r ≠ a) (h : ¬ r <+: a) : ∀ f : ℕ, expQ L T isReg ov σu σ f r a = 0 := by
  intro f
  cases f with
  | zero => simp [expQ]
  | succ f =>
      simp only [expQ, if_neg hne]
      rw [if_neg (fun hc => h hc.1)]

/-- The route coefficient does not depend on the fuel, as long as there is enough of it. -/
private lemma expC_fuel {L : ℕ} (hL : 1 ≤ L) {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} :
    ∀ (f : ℕ) (r z : Pos n), z.length < r.length + f * L →
      ∀ f' : ℕ, z.length < r.length + f' * L →
        expC L T isReg ov σu σ f r z = expC L T isReg ov σu σ f' r z := by
  intro f
  induction f with
  | zero =>
      intro r z hz f' hz'
      simp only [Nat.zero_mul, Nat.add_zero] at hz
      have hnp : ¬ r <+: z := fun h => by have := h.length_le; omega
      simp only [expC_zero_of_not_prefix hnp]
  | succ f ih =>
      intro r z hz f' hz'
      rw [add_mul, one_mul] at hz
      cases f' with
      | zero =>
          simp only [Nat.zero_mul, Nat.add_zero] at hz'
          have hnp : ¬ r <+: z := fun h => by have := h.length_le; omega
          simp only [expC_zero_of_not_prefix hnp]
      | succ f' =>
          rw [add_mul, one_mul] at hz'
          simp only [expC]
          by_cases h1 : r <+: z
          · rw [if_pos h1, if_pos h1]
            by_cases h2 : isReg r = true
            · rw [if_pos h2, if_pos h2]
              by_cases h3 : z.length < r.length + L
              · rw [if_pos h3, if_pos h3]
              · rw [if_neg h3, if_neg h3]
                by_cases h4 : ov.map Prod.fst = some (z.take (r.length + L))
                · rw [if_pos h4, if_pos h4]
                · rw [if_neg h4, if_neg h4]
                  have hrl : (z.take (r.length + L)).length = r.length + L := by
                    rw [List.length_take]; omega
                  have hs1 : z.length < (z.take (r.length + L)).length + f * L := by
                    have := self_le_mul L f hL
                    rw [hrl]; omega
                  have hs2 : z.length < (z.take (r.length + L)).length + f' * L := by
                    have := self_le_mul L f' hL
                    rw [hrl]; omega
                  rw [ih _ z hs1 f' hs2]
            · rw [if_neg h2, if_neg h2]
          · rw [if_neg h1, if_neg h1]

/-- The transfer product does not depend on the fuel, as long as there is enough of it. -/
private lemma expQ_fuel {L : ℕ} (hL : 1 ≤ L) {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} :
    ∀ (f : ℕ) (r a : Pos n), a.length < r.length + f * L →
      ∀ f' : ℕ, a.length < r.length + f' * L →
        expQ L T isReg ov σu σ f r a = expQ L T isReg ov σu σ f' r a := by
  intro f
  induction f with
  | zero =>
      intro r a hz f' hz'
      simp only [Nat.zero_mul, Nat.add_zero] at hz
      have hne : r ≠ a := by rintro rfl; omega
      have hnp : ¬ r <+: a := fun h => by have := h.length_le; omega
      simp only [expQ_zero_of_not_prefix hne hnp]
  | succ f ih =>
      intro r a hz f' hz'
      rw [add_mul, one_mul] at hz
      cases f' with
      | zero =>
          simp only [Nat.zero_mul, Nat.add_zero] at hz'
          have hne : r ≠ a := by rintro rfl; omega
          have hnp : ¬ r <+: a := fun h => by have := h.length_le; omega
          simp only [expQ_zero_of_not_prefix hne hnp]
      | succ f' =>
          rw [add_mul, one_mul] at hz'
          simp only [expQ]
          by_cases h1 : r = a
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : r <+: a ∧ isReg r = true ∧ r.length + L ≤ a.length
            · have h2c := h2.2.2
              rw [if_pos h2, if_pos h2]
              have hrl : (a.take (r.length + L)).length = r.length + L := by
                rw [List.length_take]; omega
              have hs1 : a.length < (a.take (r.length + L)).length + f * L := by
                have := self_le_mul L f hL
                rw [hrl]; omega
              have hs2 : a.length < (a.take (r.length + L)).length + f' * L := by
                have := self_le_mul L f' hL
                rw [hrl]; omega
              rw [ih _ a hs1 f' hs2]
            · rw [if_neg h2, if_neg h2]

/-- One step of the transfer product along the route to the override site. -/
private lemma expQ_step {L : ℕ} (hL : 1 ≤ L) {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {a r u : Pos n}
    (hrne : r ≠ a) (hrpre : r <+: a) (hreg : isReg r = true) (hLle : r.length + L ≤ a.length)
    (hu : u.length = L) (hq0 : r ++ u = a.take (r.length + L)) :
    expQ L T isReg ov σu σ (a.length - r.length + 1) r a =
      bA L T ov σu σ r u * expQ L T isReg ov σu σ (a.length - (r ++ u).length + 1) (r ++ u) a := by
  have hq0len : (r ++ u).length = r.length + L := by rw [List.length_append, hu]
  conv_lhs => rw [expQ]
  rw [if_neg hrne,
    if_pos (show r <+: a ∧ isReg r = true ∧ r.length + L ≤ a.length from ⟨hrpre, hreg, hLle⟩),
    ← hq0, List.drop_left]
  congr 1
  refine expQ_fuel hL _ _ _ ?_ _ ?_
  · have := self_le_mul L (a.length - r.length) hL
    omega
  · have := self_le_mul L (a.length - (r ++ u).length + 1) hL
    omega

private lemma filter_prefix_eq_image {T s : PTree n} {r : Pos n} (hr : T.sub r = some s) :
    (nodes T).filter (fun z => r <+: z) = (nodes s).image (fun γ => r ++ γ) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hz, γ, rfl⟩
    obtain ⟨c, hc⟩ := (mem_nodes_iff_sub T (r ++ γ)).1 hz
    rw [sub_append _ _ hr] at hc
    exact ⟨γ, (mem_nodes_iff_sub s γ).2 ⟨c, hc⟩, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨c, hc⟩ := (mem_nodes_iff_sub s γ).1 hγ
    exact ⟨(mem_nodes_iff_sub T (r ++ γ)).2 ⟨c, by rw [sub_append _ _ hr]; exact hc⟩,
      List.prefix_append _ _⟩

private lemma filter_shallow_eq_image {T s : PTree n} {r : Pos n} (L : ℕ)
    (hr : T.sub r = some s) (hm : L ≤ s.mn) :
    (nodes T).filter (fun z => r <+: z ∧ z.length < r.length + L) =
      (nodes (full L : PTree n)).image (fun γ => r ++ γ) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_image, mem_nodes_full]
  constructor
  · rintro ⟨hz, hpre, hlen⟩
    obtain ⟨γ, rfl⟩ := hpre
    have hγ : γ ∈ nodes s := by
      obtain ⟨c, hc⟩ := (mem_nodes_iff_sub T (r ++ γ)).1 hz
      rw [sub_append _ _ hr] at hc
      exact (mem_nodes_iff_sub s γ).2 ⟨c, hc⟩
    refine ⟨γ, ?_, rfl⟩
    simp only [List.length_append] at hlen
    omega
  · rintro ⟨γ, hγ, rfl⟩
    have hγs : γ ∈ nodes s := mem_nodes_of_length_lt_mn (s := s) (γ := γ) (by omega)
    obtain ⟨c, hc⟩ := (mem_nodes_iff_sub s γ).1 hγs
    refine ⟨?_, List.prefix_append _ _, ?_⟩
    · exact (mem_nodes_iff_sub T (r ++ γ)).2 ⟨c, by rw [sub_append _ _ hr]; exact hc⟩
    · simp only [List.length_append]
      omega

private lemma expSum_last {L : ℕ} {T s : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hr : T.sub r = some s) (hreg : isReg r = false) (hp : parS σu σ r = false) :
    expSum L T isReg ov σu σ r =
      ∑ γ ∈ nodes s, lastC s (fun δ => σ (r ++ δ)) γ * trD false (fun δ => σ (r ++ δ)) γ := by
  unfold expSum
  calc
    _ = ∑ z ∈ (nodes T).filter (fun z => r <+: z),
        expC L T isReg ov σu σ (z.length - r.length + 1) r z * trD σu σ z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzf
      have hpre : ¬ r <+: z := fun h => hzf (Finset.mem_filter.2 ⟨hz, h⟩)
      simp [expC, hpre]
    _ = _ := by
      rw [filter_prefix_eq_image hr, Finset.sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
      apply Finset.sum_congr rfl
      intro γ hγ
      have hfuel : (r ++ γ).length - r.length + 1 = γ.length + 1 := by simp
      rw [hfuel]
      simp only [expC, List.prefix_append, if_pos, hreg, Bool.false_eq_true, ↓reduceIte,
        List.drop_left, lC, hp, hr, trD_shift r γ hp]

private lemma expSum_shallow {L : ℕ} {T s : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hr : T.sub r = some s) (hm : L ≤ s.mn) (hreg : isReg r = true)
    (hp : parS σu σ r = false) :
    ∑ z ∈ (nodes T).filter (fun z => r <+: z ∧ z.length < r.length + L),
        expC L T isReg ov σu σ (z.length - r.length + 1) r z * trD σu σ z =
      ∑ γ ∈ nodes (full L : PTree n),
        blkC (𝕜 := ℝ) L (fun δ => tf T σ ov (r ++ δ)) (fun δ => σ (r ++ δ)) γ *
          trD false (fun δ => σ (r ++ δ)) γ := by
  rw [filter_shallow_eq_image L hr hm,
    Finset.sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
  apply Finset.sum_congr rfl
  intro γ hγ
  have hfuel : (r ++ γ).length - r.length + 1 = γ.length + 1 := by simp
  have hlen : (r ++ γ).length < r.length + L := by
    simp only [List.length_append]
    have := (mem_nodes_full L γ).1 hγ
    omega
  rw [hfuel]
  simp only [expC, List.prefix_append, if_pos, hreg, if_pos hlen, List.drop_left, bC, hp,
    Bool.false_eq_true, ↓reduceIte, trD_shift r γ hp]

private lemma expSum_shallow_full {L : ℕ} {T s : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hr : T.sub r = some s) (hm : L ≤ s.mn) (hreg : isReg r = true)
    (hp : parS σu σ r = false) :
    ∑ z ∈ (nodes T).filter (fun z => z.length < r.length + L),
        expC L T isReg ov σu σ (z.length - r.length + 1) r z * trD σu σ z =
      ∑ γ ∈ nodes (full L : PTree n),
        blkC (𝕜 := ℝ) L (fun δ => tf T σ ov (r ++ δ)) (fun δ => σ (r ++ δ)) γ *
          trD false (fun δ => σ (r ++ δ)) γ := by
  rw [← expSum_shallow hr hm hreg hp]
  symm
  apply Finset.sum_subset
  · intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hz, hpre, hlen⟩
    exact Finset.mem_filter.2 ⟨hz, hlen⟩
  · intro z hz hzf
    have hzlen := (Finset.mem_filter.1 hz).2
    have hpre : ¬ r <+: z := fun h => hzf (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, h, hzlen⟩)
    simp [expC, hpre]

private lemma expSum_deep {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hL : 1 ≤ L) (hreg : isReg r = true) :
    ∑ z ∈ (nodes T).filter (fun z => ¬ z.length < r.length + L),
        expC L T isReg ov σu σ (z.length - r.length + 1) r z * trD σu σ z =
      ∑ u ∈ leaves (full L : PTree n), bA L T ov σu σ r u *
        (if ov.map Prod.fst = some (r ++ u) then 0 else expSum L T isReg ov σu σ (r ++ u)) := by
  calc
    _ = ∑ z ∈ (nodes T).filter (fun z => ¬ z.length < r.length + L),
        ∑ u ∈ leaves (full L : PTree n),
          if ov.map Prod.fst = some (r ++ u) then 0
          else bA L T ov σu σ r u *
            (expC L T isReg ov σu σ (z.length - (r ++ u).length + 1) (r ++ u) z * trD σu σ z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rcases Finset.mem_filter.1 hz with ⟨hzT, hzlen⟩
      by_cases hrpre : r <+: z
      · let u0 : Pos n := (z.drop r.length).take L
        have hu0len : u0.length = L := by
          simp only [u0, List.length_take, List.length_drop]
          exact min_eq_left (by omega)
        have hu0 : u0 ∈ leaves (full L : PTree n) := (mem_leaves_full L u0).2 hu0len
        have hq0 : r ++ u0 = z.take (r.length + L) := by
          dsimp [u0]
          rw [List.take_add, ← List.prefix_iff_eq_take.1 hrpre]
        have hq0pre : r ++ u0 <+: z := by rw [hq0]; exact List.take_prefix _ _
        have hle : r.length + L ≤ z.length := Nat.le_of_not_gt hzlen
        have hq0len : (r ++ u0).length = r.length + L := by
          rw [List.length_append, hu0len]
        have hfuel0 : expC L T isReg ov σu σ (z.length - r.length) (r ++ u0) z =
            expC L T isReg ov σu σ (z.length - (r ++ u0).length + 1) (r ++ u0) z := by
          refine expC_fuel hL _ _ _ ?_ _ ?_
          · have := self_le_mul L (z.length - r.length) hL
            omega
          · have := self_le_mul L (z.length - (r ++ u0).length + 1) hL
            omega
        rw [expC, if_pos hrpre, if_pos hreg, if_neg hzlen, ← hq0]
        rw [Finset.sum_eq_single u0]
        · by_cases hstop : ov.map Prod.fst = some (r ++ u0)
          · simp [hstop]
          · simp only [hstop, ↓reduceIte, List.drop_left]
            rw [hfuel0]
            ring
        · intro u hu huu0
          have hqnot : ¬ r ++ u <+: z := by
            intro hqu
            have hulen := (mem_leaves_full L u).1 hu
            have heq : r ++ u = r ++ u0 := by
              calc
                r ++ u = z.take (r ++ u).length := List.prefix_iff_eq_take.1 hqu
                _ = z.take (r.length + L) := by simp [hulen]
                _ = r ++ u0 := hq0.symm
            exact huu0 (List.append_cancel_left heq)
          simp [expC, hqnot]
        · intro hnot
          exact absurd hu0 hnot
      · have hzero : expC L T isReg ov σu σ (z.length - r.length + 1) r z * trD σu σ z = 0 := by
          simp [expC, hrpre]
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro u hu
        have hqnot : ¬ r ++ u <+: z := fun h => hrpre ((List.prefix_append r u).trans h)
        simp [expC, hqnot]
    _ = ∑ z ∈ nodes T, ∑ u ∈ leaves (full L : PTree n),
          if ov.map Prod.fst = some (r ++ u) then 0
          else bA L T ov σu σ r u *
            (expC L T isReg ov σu σ (z.length - (r ++ u).length + 1) (r ++ u) z * trD σu σ z) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzf
      have hzlen : z.length < r.length + L := by
        by_contra h
        exact hzf (Finset.mem_filter.2 ⟨hz, h⟩)
      apply Finset.sum_eq_zero
      intro u hu
      have hqnot : ¬ r ++ u <+: z := by
        intro hqu
        have hle := hqu.length_le
        have hulen := (mem_leaves_full L u).1 hu
        simp only [List.length_append, hulen] at hle
        omega
      simp [expC, hqnot]
    _ = ∑ u ∈ leaves (full L : PTree n), ∑ z ∈ nodes T,
          if ov.map Prod.fst = some (r ++ u) then 0
          else bA L T ov σu σ r u *
            (expC L T isReg ov σu σ (z.length - (r ++ u).length + 1) (r ++ u) z * trD σu σ z) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hstop : ov.map Prod.fst = some (r ++ u)
      · simp [hstop]
      · simp [hstop, expSum, Finset.mul_sum]

private lemma expStop_sum {L : ℕ} (hL : 1 ≤ L) {T : PTree n} {isReg : Pos n → Bool}
    {a r : Pos n} {pa : ℝ} {σu : Bool} {σ : Pos n → Bool} {m : ℕ}
    (ha : a.length = m * L) (hreg : isReg r = true) (hr : RouteOK L a m r) :
    ∑ u ∈ leaves (full L : PTree n), bA L T (some (a, pa)) σu σ r u *
        expStop L T isReg (some (a, pa)) σu σ (r ++ u) =
      expStop L T isReg (some (a, pa)) σu σ r := by
  rcases hr with ⟨k, hk, hrk⟩ | ⟨hra, har⟩
  · have hlen : r.length = k * L := by
      rw [hrk, List.length_take, ha, min_eq_left]
      exact Nat.mul_le_mul_right L hk.le
    have hrpre : r <+: a := by rw [hrk]; exact List.take_prefix _ _
    have hrne : r ≠ a := by
      intro h
      have hl := congrArg List.length h
      rw [hlen, ha] at hl
      have hkm : k = m := Nat.eq_of_mul_eq_mul_right (by omega) hl
      omega
    have hLle : r.length + L ≤ a.length := by
      have h := Nat.mul_le_mul_right L (show k + 1 ≤ m by omega)
      rw [add_mul, one_mul] at h
      omega
    have hu0len : ((a.drop r.length).take L).length = L := by
      rw [List.length_take, List.length_drop]
      exact min_eq_left (by omega)
    have hu0 : (a.drop r.length).take L ∈ leaves (full L : PTree n) :=
      (mem_leaves_full L _).2 hu0len
    have hq0 : r ++ (a.drop r.length).take L = a.take (r.length + L) := by
      rw [List.take_add, ← List.prefix_iff_eq_take.1 hrpre]
    have hq0pre : r ++ (a.drop r.length).take L <+: a := by
      rw [hq0]; exact List.take_prefix _ _
    rw [Finset.sum_eq_single ((a.drop r.length).take L)]
    · simp only [expStop]
      rw [if_pos hq0pre, if_pos hrpre, expQ_step hL hrne hrpre hreg hLle hu0len hq0]
      ring
    · intro u hu huu0
      have hulen := (mem_leaves_full L u).1 hu
      have hqnot : ¬ r ++ u <+: a := by
        intro hqu
        have heq : r ++ u = r ++ (a.drop r.length).take L := by
          have h1 : r ++ u = a.take ((r ++ u).length) := List.prefix_iff_eq_take.1 hqu
          rw [List.length_append, hulen] at h1
          rw [h1, ← hq0]
        exact huu0 (List.append_cancel_left heq)
      simp only [expStop, if_neg hqnot, mul_zero]
    · intro hnot
      exact absurd hu0 hnot
  · have hzero : ∀ u ∈ leaves (full L : PTree n),
        bA L T (some (a, pa)) σu σ r u * expStop L T isReg (some (a, pa)) σu σ (r ++ u) = 0 := by
      intro u _
      have hnp : ¬ r ++ u <+: a := fun h => hra ((List.prefix_append r u).trans h)
      simp only [expStop, if_neg hnp, mul_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    simp only [expStop, if_neg hra]

private theorem k1_ident_aux
    (k1_mean_zero : ∀ (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ),
      (∀ s ∈ leaves (full h : PTree n), 0 < t s ∧ t s < 1) → ∀ (τ : Pos n → Bool),
      ∑ I : hcΩ (tG n) (blkFree h τ),
        hcWt (tG n) (blkFree h τ) (fun _ => lamc (n + 1)) I * blkW (𝕜 := ℝ) h t τ I.1 = 0)
    (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ s ∈ leaves (full h : PTree n), 0 < t s ∧ t s < 1)
    (σ : Pos n → Bool) (hσ : TFeas (full h) false σ) :
    fullV (𝕜 := ℝ) h t - sp σ [] =
      ∑ z ∈ nodes (full h : PTree n), blkC (𝕜 := ℝ) h t σ z * trD false σ z +
        ∑ s ∈ leaves (full h : PTree n), blkA (𝕜 := ℝ) h t σ s * yT (t s) false σ s := by
  have hlam : ∀ v ∈ blkFree h σ, 0 < (fun _ : Pos n => lamc (n + 1)) v :=
    fun _ _ => lamc_pos hd
  have hW := k1_mean_zero hd h t ht σ
  have hexp := hc_poisson_expansion (𝕜 := ℝ) (tG n) hlam
    (fun I => blkW (𝕜 := ℝ) h t σ I.1) (by simpa using hW) ⟨blkOcc h σ, blk_occ_cfg h σ hσ⟩
  have h1 : blkW (𝕜 := ℝ) h t σ (blkOcc h σ) =
      ∑ z ∈ blkFree h σ, hcD (tG n) (fun _ => lamc (n + 1)) z (blkOcc h σ) *
        blkC (𝕜 := ℝ) h t σ z := by
    simpa [blkC, poisC] using hexp
  rw [blk_trD_bridge h σ hσ, blkW_occ] at h1
  have h2 : ∑ z ∈ nodes (full h : PTree n), blkC (𝕜 := ℝ) h t σ z * trD false σ z =
      ∑ z ∈ nodes (full h : PTree n), trD false σ z * blkC (𝕜 := ℝ) h t σ z :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2]
  linarith

/-! ## The concatenation identity (EXP-IDENT) -/

/-- The override route invariant: `a` is reached through regular blocks and `r` is the override
site, a route root, or off the route. -/
private def OvRoute (L : ℕ) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (r : Pos n) : Prop :=
  ∀ a pa, ov = some (a, pa) →
    ∃ m : ℕ, 1 ≤ m ∧ a.length = m * L ∧ (∀ k < m, isReg (a.take (k * L)) = true) ∧
      (r = a ∨ RouteOK L a m r)

private lemma dropLast_mem_nodes_of_sub {T s : PTree n} {r : Pos n}
    (hr : T.sub r = some s) (hr0 : r ≠ []) : r.dropLast ∈ nodes T := by
  induction T generalizing r s with
  | leaf =>
      cases r with
      | nil => exact absurd rfl hr0
      | cons i p => simp [PTree.sub] at hr
  | node c ih =>
      cases r with
      | nil => exact absurd rfl hr0
      | cons i γ =>
          rw [sub_cons] at hr
          cases γ with
          | nil => simp [nodes]
          | cons j δ =>
              rw [List.dropLast_cons_cons]
              exact (mem_nodes_cons i _).2 (ih i hr (by simp))

private lemma yT_zero_of_occ {T s : PTree n} {σu : Bool} {σ : Pos n → Bool} {r : Pos n} {t : ℝ}
    (hσ : TFeas T σu σ) (hr : T.sub r = some s) (hp : parS σu σ r = true) :
    yT t σu σ r = 0 := by
  have hzero : σ r = false := by
    by_cases hr0 : r = []
    · subst r
      exact hσ.1 (by simpa [parS] using hp)
    · have hparent := dropLast_mem_nodes_of_sub hr hr0
      have heq : r.dropLast ++ [r.getLast hr0] = r := List.dropLast_append_getLast hr0
      have hp' : σ r.dropLast = true := by simpa [parS, hr0] using hp
      have h := hσ.2 r.dropLast hparent (r.getLast hr0) hp'
      rwa [heq] at h
  simp [yT, hp, bv, sp, hzero]

private lemma expC_zero_of_occ {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hp : parS σu σ r = true) : ∀ (f : ℕ) (z : Pos n), expC L T isReg ov σu σ f r z = 0 := by
  intro f
  induction f with
  | zero => intro z; simp [expC]
  | succ f ih =>
      intro z
      simp only [expC]
      by_cases h1 : r <+: z
      · rw [if_pos h1]
        by_cases h2 : isReg r = true
        · rw [if_pos h2]
          by_cases h3 : z.length < r.length + L
          · rw [if_pos h3]; simp [bC, hp]
          · rw [if_neg h3]
            by_cases h4 : ov.map Prod.fst = some (z.take (r.length + L))
            · rw [if_pos h4]
            · rw [if_neg h4]; simp [bA, hp]
        · rw [if_neg h2]; simp [lC, hp]
      · rw [if_neg h1]

private lemma expQ_zero_of_occ {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σ : Pos n → Bool} {r a : Pos n}
    (hp : parS σu σ r = true) (hne : r ≠ a) :
    ∀ f : ℕ, expQ L T isReg ov σu σ f r a = 0 := by
  intro f
  cases f with
  | zero => simp [expQ]
  | succ f =>
      simp only [expQ, if_neg hne]
      by_cases h : r <+: a ∧ isReg r = true ∧ r.length + L ≤ a.length
      · rw [if_pos h]; simp [bA, hp]
      · rw [if_neg h]

private lemma no_ancestor_ext {L : ℕ} {r a u : Pos n} (_hne' : r ≠ a) (har : ¬ a <+: r)
    (hlen : r <+: a → r.length + L ≤ a.length) (hu : u.length = L) (hne : r ++ u ≠ a) :
    ¬ a <+: r ++ u := by
  intro ha
  by_cases hle : a.length ≤ r.length
  · exact har ((List.isPrefix_append_of_length hle).1 ha)
  · have hra : r <+: a :=
      prefix_of_prefix_of_length_le (List.prefix_append r u) ha (le_of_not_ge hle)
    have h1 := hlen hra
    have h2 := ha.length_le
    simp only [List.length_append, hu] at h2
    exact hne (ha.eq_of_length (by simp only [List.length_append, hu]; omega)).symm

/-- The concatenated expansion along the actual tree, from any piece root. -/
private lemma exp_main (hd : 2 ≤ n + 1) {L : ℕ} (hL : 1 ≤ L) {T : PTree n} {isReg : Pos n → Bool}
    (hok : PiecesOK L T isReg) {σu : Bool} {σ : Pos n → Bool} (hσ : TFeas T σu σ)
    {ov : Option (Pos n × ℝ)} (hpa : ∀ a pa, ov = some (a, pa) → 0 < pa ∧ pa < 1) :
    ∀ (N : ℕ) (r : Pos n) (s : PTree n), T.sub r = some s → mx s ≤ N → OvRoute L isReg ov r →
      yT (tf T σ ov r) σu σ r =
        (if ov.map Prod.fst = some r then 0 else expSum L T isReg ov σu σ r) +
          expStop L T isReg ov σu σ r := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro r s hr hmx hroute
    by_cases hstopr : ov.map Prod.fst = some r
    · -- `r` is the override site: the expansion stops with the artificial shell value
      rw [if_pos hstopr, zero_add]
      obtain ⟨⟨a, pa⟩, hov, hare⟩ := Option.map_eq_some_iff.1 hstopr
      have hare' : a = r := hare
      rw [hov, hare', tf_at_self hr]
      simp only [expStop, if_pos (List.prefix_refl r), Nat.sub_self, Nat.zero_add]
      rw [show expQ L T isReg (some (r, pa)) σu σ 1 r r = 1 by simp [expQ], one_mul]
    · rw [if_neg hstopr]
      by_cases hp : parS σu σ r = true
      · -- occupied incoming parent: every coefficient vanishes
        rw [yT_zero_of_occ hσ hr hp]
        have h1 : expSum L T isReg ov σu σ r = 0 := by
          unfold expSum
          exact Finset.sum_eq_zero fun z _ => by rw [expC_zero_of_occ hp, zero_mul]
        have h2 : expStop L T isReg ov σu σ r = 0 := by
          rcases ov with _ | ⟨a, pa⟩
          · rfl
          · have hne : r ≠ a := fun h => hstopr (by simp [h])
            simp only [expStop]
            by_cases hpre : r <+: a
            · rw [if_pos hpre, expQ_zero_of_occ hp hne, zero_mul]
            · rw [if_neg hpre]
        rw [h1, h2, add_zero]
      · rw [Bool.not_eq_true] at hp
        by_cases hreg : isReg r = true
        · -- a regular block root: one (K1) identity, then the children
          obtain ⟨s', hs', hmn0⟩ := hok r hreg
          have hss : s = s' := by
            have hthis := hs'
            rw [hr] at hthis
            exact Option.some_inj.1 hthis
          have hmn : L + 2 ≤ s.mn := by rw [hss]; exact hmn0
          have hLmn : L ≤ s.mn := by omega
          have hne : ∀ a pa, ov = some (a, pa) →
              r ≠ a ∧ ¬ a <+: r ∧ (r <+: a → r.length + L ≤ a.length) := by
            intro a pa hov
            obtain ⟨m, hm1, ha, hregk, hdisj⟩ := hroute a pa hov
            rcases hdisj with heq | hrok
            · exact absurd (by simp [hov, heq]) hstopr
            · exact route_cond hL ha hrok
          have hsubu : ∀ u : Pos n, u.length = L →
              ∃ su, T.sub (r ++ u) = some su ∧ 2 ≤ su.mn ∧ u.length + mx su ≤ mx s := by
            intro u hu
            obtain ⟨su, hsu, hmsu⟩ := sub_of_le_mn (t := s) u (by omega)
            exact ⟨su, by rw [sub_append _ _ hr]; exact hsu, by omega,
              length_add_mx_sub_le u hsu⟩
          have ht : ∀ u ∈ leaves (full L : PTree n),
              0 < tf T σ ov (r ++ u) ∧ tf T σ ov (r ++ u) < 1 := by
            intro u hu
            have hulen : u.length = L := (mem_leaves_full L u).1 hu
            obtain ⟨su, hsu, hmsu, -⟩ := hsubu u hulen
            obtain ⟨cu, hcu⟩ := mn_pos_iff.1 (by omega : 1 ≤ su.mn)
            rcases ov with _ | ⟨a, pa⟩
            · exact ⟨tf_pos_of_two_none hd hsu hmsu, tf_lt_one_none hd (by rw [hsu, hcu])⟩
            · obtain ⟨hpa1, hpa2⟩ := hpa a pa rfl
              by_cases hua : r ++ u = a
              · rw [hua, tf_at_self (by rw [← hua]; exact hsu)]
                exact ⟨hpa1, hpa2⟩
              · obtain ⟨h1, h2, h3⟩ := hne a pa rfl
                have hnoanc : ¬ a <+: r ++ u := no_ancestor_ext h1 h2 h3 hulen hua
                exact ⟨tf_pos_of_two_some hd hsu hmsu ⟨hpa1, hpa2⟩ hua hnoanc,
                  tf_lt_one_of_node hd (by rw [hsu, hcu]) ⟨hpa1, hpa2⟩ hua hnoanc⟩
          have hTF : TFeas (full L : PTree n) false (fun δ => σ (r ++ δ)) :=
            tfeas_full (tfeas_sub hσ hr) hLmn
          have hfull : tf T σ ov r = fullV (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ)) :=
            tf_eq_fullV hr hLmn hne
          have hk1 := k1_ident_aux k1_mean_zero_proof hd L
            (fun γ => tf T σ ov (r ++ γ)) ht (fun δ => σ (r ++ δ)) hTF
          have hstopsum : (∑ u ∈ leaves (full L : PTree n), bA L T ov σu σ r u *
              expStop L T isReg ov σu σ (r ++ u)) = expStop L T isReg ov σu σ r := by
            rcases ov with _ | ⟨a, pa⟩
            · simp [expStop]
            · obtain ⟨m, hm1, ha, hregk, hdisj⟩ := hroute a pa rfl
              rcases hdisj with heq | hrok
              · exact absurd (by simp [heq]) hstopr
              · exact expStop_sum hL ha hreg hrok
          have hsplit : expSum L T isReg ov σu σ r =
              (∑ γ ∈ nodes (full L : PTree n),
                  blkC (𝕜 := ℝ) L (fun δ => tf T σ ov (r ++ δ)) (fun δ => σ (r ++ δ)) γ *
                    trD false (fun δ => σ (r ++ δ)) γ) +
              ∑ u ∈ leaves (full L : PTree n), bA L T ov σu σ r u *
                (if ov.map Prod.fst = some (r ++ u) then 0
                  else expSum L T isReg ov σu σ (r ++ u)) := by
            rw [← expSum_shallow_full hr hLmn hreg hp, ← expSum_deep (T := T) hL hreg]
            unfold expSum
            exact (Finset.sum_filter_add_sum_filter_not (nodes T)
              (fun z => z.length < r.length + L) _).symm
          have hmatch : (∑ u ∈ leaves (full L : PTree n), bA L T ov σu σ r u *
                (if ov.map Prod.fst = some (r ++ u) then 0
                  else expSum L T isReg ov σu σ (r ++ u))) +
              (∑ u ∈ leaves (full L : PTree n), bA L T ov σu σ r u *
                expStop L T isReg ov σu σ (r ++ u)) =
            ∑ u ∈ leaves (full L : PTree n),
              blkA (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ)) (fun γ => σ (r ++ γ)) u *
                yT (tf T σ ov (r ++ u)) false (fun δ => σ (r ++ δ)) u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u hu => ?_)
            have hbA : bA L T ov σu σ r u =
                blkA (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ)) (fun γ => σ (r ++ γ)) u := by
              simp [bA, hp]
            have hulen : u.length = L := (mem_leaves_full L u).1 hu
            obtain ⟨su, hsu, hmsu, hmxu⟩ := hsubu u hulen
            have hroute' : OvRoute L isReg ov (r ++ u) := by
              intro a pa hov
              obtain ⟨m, hm1, ha, hregk, hdisj⟩ := hroute a pa hov
              refine ⟨m, hm1, ha, hregk, ?_⟩
              by_cases hua : r ++ u = a
              · exact Or.inl hua
              · rcases hdisj with heq | hrok
                · exact absurd (by simp [hov, heq]) hstopr
                · exact Or.inr (route_step hL ha u hulen hrok hua)
            have hIH := ih (mx su) (by omega) (r ++ u) su hsu le_rfl hroute'
            rw [← hbA, ← mul_add, ← yT_shift (T := T) (ov := ov) r u hp, hIH]
          have hlhs : yT (fullV (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ))) σu σ r =
              fullV (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ)) - sp (fun δ => σ (r ++ δ)) [] := by
            simp [yT, hp, bv, sp]
          rw [hsplit, ← hstopsum, hfull, hlhs, hk1, add_assoc, hmatch]
        · -- a last piece: the interior calculation with the true pins
          rw [Bool.not_eq_true] at hreg
          have hinc : ∀ a pa, ov = some (a, pa) → ¬ r <+: a ∧ ¬ a <+: r := by
            intro a pa hov
            obtain ⟨m, hm1, ha, hregk, hdisj⟩ := hroute a pa hov
            rcases hdisj with heq | hrok
            · exact absurd (by simp [hov, heq]) hstopr
            · rcases hrok with ⟨k, hk, hrk⟩ | h
              · exact absurd (hregk k hk) (by rw [← hrk]; simp [hreg])
              · exact h
          have hstop0 : expStop L T isReg ov σu σ r = 0 := by
            rcases ov with _ | ⟨a, pa⟩
            · rfl
            · simp only [expStop, if_neg (hinc a pa rfl).1]
          have hval : tf T σ ov r = Bridge.val s (fun δ => sp σ (r ++ δ)) := by
            rcases ov with _ | ⟨a, pa⟩
            · exact tf_eq_val_none hr
            · obtain ⟨h1, h2⟩ := hinc a pa rfl
              exact tf_eq_val_some hr h1 h2
          have hli := last_ident_proof hd s (fun δ => σ (r ++ δ)) (tfeas_sub hσ hr)
          have hvv : Bridge.val s (sp fun δ => σ (r ++ δ)) =
              Bridge.val s (fun δ => sp σ (r ++ δ)) := by
            have hfe : (sp fun δ => σ (r ++ δ)) = (fun δ => sp σ (r ++ δ)) := by
              funext δ; rfl
            rw [hfe]
          have hsp0 : sp (fun δ => σ (r ++ δ)) [] = sp σ r := by simp [sp]
          rw [hstop0, add_zero, expSum_last hr hreg hp, ← hli, hvv, hsp0, hval, yT, hp]
          simp [bv]

/-- Frozen EXP-IDENT statement (`projection.md:50–52, 70–72`), proved in this module. -/
theorem exp_ident_proof (hd : 2 ≤ n + 1) {L : ℕ} (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool) (hσ : TFeas T σu σ)
    (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → Reach L isReg a ∧ 0 < pa ∧ pa < 1) :
    yT (tf T σ ov []) σu σ [] =
      ∑ z ∈ nodes T, k3C L T isReg ov σu σ z * trD σu σ z +
        (match ov with
          | none => 0
          | some (a, pa) => k3Q L T isReg ov σu σ a * yT pa σu σ a) := by
  have hifn : ¬ (ov.map Prod.fst = some ([] : Pos n)) := by
    rcases ov with _ | ⟨a, pa⟩
    · simp
    · obtain ⟨⟨m, hm1, ha, -⟩, -⟩ := hov a pa rfl
      have h1 : 1 ≤ m * L := Nat.one_le_iff_ne_zero.2 (fun hz => by
        rcases Nat.mul_eq_zero.1 hz with h | h <;> omega)
      intro hcon
      have hae : a = ([] : Pos n) := by simpa using hcon
      rw [hae] at ha
      simp only [List.length_nil] at ha
      omega
  have hroute0 : OvRoute L isReg ov [] := by
    intro a pa hovx
    obtain ⟨⟨m, hm1, ha, hregk⟩, -⟩ := hov a pa hovx
    refine ⟨m, hm1, ha, hregk, Or.inr ?_⟩
    exact Or.inl ⟨0, by omega, by simp⟩
  have hmain := exp_main hd hL hok hσ (fun a pa h => (hov a pa h).2) (mx T) [] T (sub_nil T)
    le_rfl hroute0
  rw [if_neg hifn] at hmain
  rw [hmain]
  congr 1
  · unfold expSum
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [k3C, if_pos hz, List.length_nil, Nat.sub_zero]
  · rcases ov with _ | ⟨a, pa⟩
    · rfl
    · simp only [expStop, k3Q, List.length_nil, Nat.sub_zero]
      rw [if_pos (List.nil_prefix)]

end CritFPTAS.SC.Proj.N
