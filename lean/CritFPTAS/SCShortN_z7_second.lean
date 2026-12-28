import CritFPTAS.SCShortDefs

/-!
# Proof of `z7_second` (`SCShortN_z7_second`, sorry-free)

Source: `proof/shortening.md:81–87`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## 1. `dpow`, `routeE`, `unionLen`, and `unionLenFrom` helpers -/

private lemma dpow_pos (n : ℕ) (x : ℝ) : 0 < dpow n x := by
  unfold dpow
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma dpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dpow n x :=
  (dpow_pos n x).le

private lemma dpow_add (n : ℕ) (x y : ℝ) :
    dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  rw [neg_add, Real.rpow_add (by positivity)]

private lemma dpow_anti (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    dpow n y ≤ dpow n x := by
  unfold dpow
  have hd : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg h)

private lemma card_routeE {n : ℕ} (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hEq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  have hlen := congrArg List.length hEq
  simp only [List.length_take] at hlen
  omega

private lemma routeE_nil {n : ℕ} : routeE ([] : Pos n) = ∅ := by
  simp [routeE]

private lemma routeE_append {n : ℕ} (p q : Pos n) :
    routeE (p ++ q) = routeE p ∪ (routeE q).image (p ++ ·) := by
  ext x
  simp only [routeE, Finset.mem_union, Finset.mem_image, Finset.mem_range, List.length_append]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hkp : k < p.length
    · left
      refine ⟨k, hkp, ?_⟩
      rw [List.take_append_of_le_length (by omega)]
    · right
      refine ⟨q.take (k + 1 - p.length), ⟨k - p.length, by omega, ?_⟩, ?_⟩
      · congr 1; omega
      · rw [List.take_append]
        have hp : p.take (k + 1) = p := List.take_of_length_le (by omega)
        rw [hp]
  · rintro (⟨k, hk, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, rfl⟩)
    · refine ⟨k, by omega, ?_⟩
      rw [List.take_append_of_le_length (by omega)]
    · refine ⟨p.length + j, by omega, ?_⟩
      rw [List.take_append]
      have hp : p.take (p.length + j + 1) = p := List.take_of_length_le (by omega)
      rw [hp]
      congr 2
      omega

private lemma disjoint_routeE_image_append {n : ℕ} (p : Pos n) (s : Finset (Pos n))
    (hs : ∀ y ∈ s, 1 ≤ y.length) :
    Disjoint (routeE p) (s.image (p ++ ·)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [routeE, Finset.mem_image, Finset.mem_range] at hx1
  rcases hx1 with ⟨k, hk, rfl⟩
  simp only [Finset.mem_image] at hx2
  rcases hx2 with ⟨y, hy, hEq⟩
  have h1 := hs y hy
  have hlen := congrArg List.length hEq
  simp only [List.length_append, List.length_take] at hlen
  omega

private lemma unionLen_singleton {n : ℕ} (z : Pos n) : unionLen [z] = z.length := by
  simp [unionLen, card_routeE]

private lemma unionLen_pair_nil {n : ℕ} (z : Pos n) : unionLen [z, []] = unionLen [z] := by
  simp [unionLen, routeE_nil]

private lemma unionLen_pair_le {n : ℕ} (a b : Pos n) :
    unionLen [a, b] ≤ a.length + b.length := by
  unfold unionLen
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
  calc (routeE a ∪ routeE b).card
      ≤ (routeE a).card + (routeE b).card := Finset.card_union_le _ _
    _ = a.length + b.length := by rw [card_routeE, card_routeE]

private lemma unionLen_pair_append {n : ℕ} (p a b : Pos n) :
    unionLen [p ++ a, p ++ b] = p.length + unionLen [a, b] := by
  unfold unionLen
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
  rw [routeE_append p a, routeE_append p b]
  have hU : (routeE p ∪ (routeE a).image (p ++ ·)) ∪ (routeE p ∪ (routeE b).image (p ++ ·)) =
      routeE p ∪ (routeE a ∪ routeE b).image (p ++ ·) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h | ⟨y, hy, rfl⟩) | (h | ⟨y, hy, rfl⟩))
      · exact Or.inl h
      · exact Or.inr ⟨y, Or.inl hy, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, Or.inr hy, rfl⟩
    · rintro (h | ⟨y, (hy | hy), rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  rw [hU]
  have hdisj : Disjoint (routeE p) ((routeE a ∪ routeE b).image (p ++ ·)) := by
    apply disjoint_routeE_image_append
    intro y hy
    simp only [Finset.mem_union, routeE, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> simp only [List.length_take] <;> omega
  rw [Finset.card_union_of_disjoint hdisj, card_routeE,
    Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)]

private lemma unionLenFrom_self {n : ℕ} (v q : Pos n) :
    unionLenFrom v [q, v] = unionLenFrom v [q] := by
  simp [unionLenFrom, unionLen_pair_nil]

private lemma unionLenFrom_singleton {n : ℕ} (v q : Pos n) :
    unionLenFrom v [q] = q.length - v.length := by
  simp [unionLenFrom, unionLen_singleton]

private lemma unionLenFrom_pair_le {n : ℕ} (v q y : Pos n) :
    unionLenFrom v [q, y] ≤ (q.length - v.length) + (y.length - v.length) := by
  simpa [unionLenFrom, List.length_drop] using unionLen_pair_le (q.drop v.length) (y.drop v.length)

private lemma drop_of_prefix_append {n : ℕ} {v s w : Pos n} (h : v ++ s <+: w) :
    w.drop v.length = s ++ w.drop (v.length + s.length) := by
  rcases h with ⟨t, rfl⟩
  simp [List.append_assoc]

private lemma unionLenFrom_step {n : ℕ} {v s q y : Pos n}
    (hq : v ++ s <+: q) (hy : v ++ s <+: y) :
    unionLenFrom v [q, y] = s.length + unionLenFrom (v ++ s) [q, y] := by
  unfold unionLenFrom
  simp only [List.map_cons, List.map_nil, List.length_append]
  rw [drop_of_prefix_append hq, drop_of_prefix_append hy, unionLen_pair_append]

/-! ## 2. Layout, `shortAt`, `promAt`, `cutAt`, and `tf` helpers -/

private lemma pathsLen_length {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k → p.length = k
  | 0, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_singleton] at hp
      simp [hp]
  | k + 1, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨i, -, q, hq, rfl⟩
      simp [pathsLen_length k q hq]

private lemma mem_pathsLen {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p.length = k → p ∈ SC.Phi.Layout2.pathsLen (n := n) k
  | 0, [], _ => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, i :: q, h => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, q, mem_pathsLen k q (by simpa using h), rfl⟩

/-- Key structural invariants of `layoutAux L b f t` when `1 ≤ L` and `t.mx ≤ f`. -/
private lemma layoutAux_invariants {n : ℕ} (L b : ℕ) (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f →
      (∀ v pk, (v, pk) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ v.length) ∧
      (∀ v, (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
        ∃ sv, t.sub v = some sv ∧ L + b + 2 ≤ sv.mn) ∧
      (∀ v, (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
        ∀ p, p <+: v → ∃ sp, t.sub p = some sp ∧ b + 2 ≤ sp.mn) ∧
      (∀ v, (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
        ∀ s : Pos n, s.length = L → ∀ su, t.sub (v ++ s) = some su →
          ((v ++ s, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t ↔ L + b + 2 ≤ su.mn)) ∧
      (∀ v, (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
        ∀ s : Pos n, s.length = L →
          (v ++ s, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f t →
          ∀ r, v ++ s <+: r → (r, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f t)
  | 0, t, hmx => by
      have hmn : t.mn = 0 := by have := mn_le_mx t; omega
      have hbk : SC.Phi.Layout2.blockKind L b t = .last := by
        unfold SC.Phi.Layout2.blockKind
        rw [if_neg (by omega)]
      have hlay : SC.Phi.Layout2.layoutAux L b 0 t = [([], .last)] := by
        simp [SC.Phi.Layout2.layoutAux, hbk]
      rw [hlay]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v pk hmem
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact dvd_zero L
      · intro v hmem; simp at hmem
      · intro v hmem; simp at hmem
      · intro v hmem; simp at hmem
      · intro v hmem; simp at hmem
  | f + 1, t, hmx => by
      by_cases hreg : L + b + 2 ≤ t.mn
      · have hlay : SC.Phi.Layout2.layoutAux L b (f + 1) t =
            ([], .regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
              match t.sub p with
              | some s => (SC.Phi.Layout2.layoutAux L b f s).map fun q => (p ++ q.1, q.2)
              | none => [] := by
          conv_lhs => unfold SC.Phi.Layout2.layoutAux
          rw [if_pos ⟨hL, hreg⟩]
          rfl
        have hchild : ∀ p ∈ SC.Phi.Layout2.pathsLen (n := n) L,
            ∃ sp, t.sub p = some sp ∧ b + 2 ≤ sp.mn ∧ sp.mx ≤ f := by
          intro p hp
          have hplen := pathsLen_length L p hp
          obtain ⟨sp, hsp, hmn⟩ := sub_of_le_mn (t := t) p (by omega)
          have hmx' := length_add_mx_sub_le p hsp
          exact ⟨sp, hsp, by omega, by omega⟩
        have hmem_iff : ∀ v pk, (v, pk) ∈ SC.Phi.Layout2.layoutAux L b (f + 1) t ↔
            (v = [] ∧ pk = .regular) ∨
            ∃ p ∈ SC.Phi.Layout2.pathsLen (n := n) L, ∃ sp, t.sub p = some sp ∧
              ∃ v', (v', pk) ∈ SC.Phi.Layout2.layoutAux L b f sp ∧ v = p ++ v' := by
          intro v pk
          rw [hlay]
          simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap]
          constructor
          · rintro (h | ⟨p, hp, hmem⟩)
            · exact Or.inl h
            · obtain ⟨sp, hsp, -, -⟩ := hchild p hp
              rw [hsp] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨v', pk'⟩, hv', rfl, rfl⟩
              exact Or.inr ⟨p, hp, sp, hsp, v', hv', rfl⟩
          · rintro (h | ⟨p, hp, sp, hsp, v', hv', rfl⟩)
            · exact Or.inl h
            · right
              refine ⟨p, hp, ?_⟩
              rw [hsp]
              exact List.mem_map.mpr ⟨(v', pk), hv', rfl⟩
        have hroot_reg : ∀ (s : PTree n), s.mx ≤ f →
            (([], PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f s ↔ L + b + 2 ≤ s.mn) := by
          intro s hs_mx
          cases f with
          | zero =>
              have hmn : s.mn = 0 := by have := mn_le_mx s; omega
              simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hmn]
          | succ f' =>
              unfold SC.Phi.Layout2.layoutAux
              by_cases hs : L + b + 2 ≤ s.mn
              · simp [hL, hs]
              · simp [hL, hs]
        have hroot_nonreg_empty : ∀ (s : PTree n), s.mx ≤ f → ¬ (L + b + 2 ≤ s.mn) →
            ∀ w, (w, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f s := by
          intro s hs_mx hns w hw
          cases f with
          | zero =>
              simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hns] at hw
          | succ f' =>
              simp [SC.Phi.Layout2.layoutAux, hL, hns] at hw
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro v pk hv
          rcases (hmem_iff v pk).mp hv with ⟨rfl, _⟩ | ⟨p, hp, sp, hsp, v', hv', rfl⟩
          · exact dvd_zero L
          · obtain ⟨sp', hsp', -, hmx'⟩ := hchild p hp
            rw [hsp] at hsp'; cases hsp'
            have ih := (layoutAux_invariants L b hL f sp hmx').1 v' pk hv'
            rw [List.length_append, pathsLen_length L p hp]
            exact dvd_add dvd_rfl ih
        · intro v hv
          rcases (hmem_iff v .regular).mp hv with ⟨rfl, _⟩ | ⟨p, hp, sp, hsp, v', hv', rfl⟩
          · exact ⟨t, sub_nil t, hreg⟩
          · obtain ⟨sp', hsp', -, hmx'⟩ := hchild p hp
            rw [hsp] at hsp'; cases hsp'
            obtain ⟨sv, hsv, hmnv⟩ := (layoutAux_invariants L b hL f sp hmx').2.1 v' hv'
            exact ⟨sv, by rw [sub_append _ _ hsp, hsv], hmnv⟩
        · intro v hv r hr
          rcases (hmem_iff v .regular).mp hv with ⟨rfl, _⟩ | ⟨p, hp, sp, hsp, v', hv', rfl⟩
          · have hr0 : r = [] := List.prefix_nil.mp hr
            subst hr0
            exact ⟨t, sub_nil t, by omega⟩
          · obtain ⟨sp', hsp', -, hmx'⟩ := hchild p hp
            rw [hsp] at hsp'; cases hsp'
            have hplen := pathsLen_length L p hp
            by_cases hrp : r.length ≤ L
            · obtain ⟨sr, hsr, hmnr⟩ := sub_of_le_mn (t := t) r (by omega)
              exact ⟨sr, hsr, by omega⟩
            · have hp_pre : p <+: r := by
                rcases hr with ⟨t', ht'⟩
                have htake : p = r.take L := by
                  calc p = (p ++ v').take L := by simp [hplen]
                    _ = (r ++ t').take L := by rw [ht']
                    _ = r.take L := List.take_append_of_le_length (by omega)
                rw [htake]
                exact List.take_prefix _ _
              rcases hp_pre with ⟨r', rfl⟩
              have hr'v : r' <+: v' := by
                rcases hr with ⟨t', ht'⟩
                rw [List.append_assoc] at ht'
                exact ⟨t', List.append_cancel_left ht'⟩
              obtain ⟨sr, hsr, hmnr⟩ := (layoutAux_invariants L b hL f sp hmx').2.2.1 v' hv' r' hr'v
              exact ⟨sr, by rw [sub_append _ _ hsp, hsr], hmnr⟩
        · intro v hv s hs su hsu
          rcases (hmem_iff v .regular).mp hv with ⟨rfl, _⟩ | ⟨p, hp, sp, hsp, v', hv', rfl⟩
          · simp only [List.nil_append] at hsu ⊢
            have hs_mem : s ∈ SC.Phi.Layout2.pathsLen (n := n) L := mem_pathsLen L s hs
            obtain ⟨su', hsu', -, hmx'⟩ := hchild s hs_mem
            rw [hsu] at hsu'; cases hsu'
            rw [hmem_iff s .regular]
            constructor
            · rintro (⟨hs0, _⟩ | ⟨p', hp', sp', hsp', v', hv', hEq⟩)
              · simp [hs0] at hs; omega
              · have hp'len := pathsLen_length L p' hp'
                have hlen := congrArg List.length hEq
                simp only [List.length_append, hp'len, hs] at hlen
                have hv'0 : v' = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hv'0
                simp only [List.append_nil] at hEq
                subst hEq
                rw [hsu] at hsp'; cases hsp'
                exact (hroot_reg su hmx').mp hv'
            · intro hmn_su
              right
              exact ⟨s, hs_mem, su, hsu, [], (hroot_reg su hmx').mpr hmn_su, by simp⟩
          · obtain ⟨sp', hsp', -, hmx'⟩ := hchild p hp
            rw [hsp] at hsp'; cases hsp'
            have hplen := pathsLen_length L p hp
            have hsu' : sp.sub (v' ++ s) = some su := by
              rw [List.append_assoc, sub_append _ _ hsp] at hsu
              exact hsu
            have ih := (layoutAux_invariants L b hL f sp hmx').2.2.2.1 v' hv' s hs su hsu'
            rw [List.append_assoc, hmem_iff (p ++ (v' ++ s)) .regular]
            constructor
            · rintro (⟨h0, _⟩ | ⟨p', hp', sp', hsp', w', hw', hEq⟩)
              · have := congrArg List.length h0; simp [hplen] at this; omega
              · have hp'len := pathsLen_length L p' hp'
                have hpp' : p = p' := by
                  have h1 := congrArg (List.take L) hEq
                  simpa [List.take_append_of_le_length, hplen, hp'len] using h1
                subst hpp'
                have hw_eq : v' ++ s = w' := List.append_cancel_left hEq
                subst hw_eq
                rw [hsp] at hsp'; cases hsp'
                exact ih.mp hw'
            · intro hmn_su
              right
              exact ⟨p, hp, sp, hsp, v' ++ s, ih.mpr hmn_su, rfl⟩
        · intro v hv s hs hnot r hr hrmem
          rcases (hmem_iff v .regular).mp hv with ⟨rfl, _⟩ | ⟨p, hp, sp, hsp, v', hv', rfl⟩
          · simp only [List.nil_append] at hnot hr
            have hs_mem : s ∈ SC.Phi.Layout2.pathsLen (n := n) L := mem_pathsLen L s hs
            obtain ⟨su, hsu, -, hmx'⟩ := hchild s hs_mem
            have hns : ¬ (L + b + 2 ≤ su.mn) := by
              intro hle
              apply hnot
              rw [hmem_iff s .regular]
              exact Or.inr ⟨s, hs_mem, su, hsu, [], (hroot_reg su hmx').mpr hle, by simp⟩
            rcases (hmem_iff r .regular).mp hrmem with ⟨rfl, _⟩ | ⟨p', hp', sp', hsp', w', hw', rfl⟩
            · have := List.prefix_nil.mp hr; subst this; simp at hs; omega
            · have hp'len := pathsLen_length L p' hp'
              rcases hr with ⟨t', ht'⟩
              have hsp' : s = p' := by
                have h1 := congrArg (List.take L) ht'
                simpa [List.take_append_of_le_length, hs, hp'len] using h1
              subst hsp'
              rw [hsu] at hsp'; cases hsp'
              exact hroot_nonreg_empty su hmx' hns w' hw'
          · obtain ⟨sp', hsp', -, hmx'⟩ := hchild p hp
            rw [hsp] at hsp'; cases hsp'
            have hplen := pathsLen_length L p hp
            have hnot' : (v' ++ s, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f sp := by
              intro hm
              apply hnot
              rw [List.append_assoc, hmem_iff (p ++ (v' ++ s)) .regular]
              exact Or.inr ⟨p, hp, sp, hsp, v' ++ s, hm, rfl⟩
            rcases (hmem_iff r .regular).mp hrmem with ⟨rfl, _⟩ | ⟨p', hp', sp', hsp', w', hw', rfl⟩
            · have h0 := List.prefix_nil.mp hr
              have := congrArg List.length h0; simp [hplen] at this; omega
            · have hp'len := pathsLen_length L p' hp'
              rcases hr with ⟨t', ht'⟩
              rw [List.append_assoc, List.append_assoc] at ht'
              have hpp' : p = p' := by
                have h1 := congrArg (List.take L) ht'
                simpa [List.take_append_of_le_length, hplen, hp'len] using h1
              subst hpp'
              rw [hsp] at hsp'; cases hsp'
              have hpre' : v' ++ s <+: w' := ⟨t', by
                have := List.append_cancel_left ht'
                rwa [List.append_assoc]⟩
              exact (layoutAux_invariants L b hL f sp hmx').2.2.2.2 v' hv' s hs hnot' w' hpre' hw'
      · have hlay : SC.Phi.Layout2.layoutAux L b (f + 1) t = [([], .last)] := by
          conv_lhs => unfold SC.Phi.Layout2.layoutAux
          rw [if_neg (fun h => hreg h.2)]
        rw [hlay]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro v pk hmem
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact dvd_zero L
        · intro v hmem; simp at hmem
        · intro v hmem; simp at hmem
        · intro v hmem; simp at hmem
        · intro v hmem; simp at hmem

private lemma mem_regRootsT0_iff {n : ℕ} {L b : ℕ} {T0 : PTree n} {v : Pos n} :
    v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨p, pk⟩, ⟨hp, hpk⟩, rfl⟩
    subst hpk; exact hp
  · intro hv
    exact ⟨(v, .regular), ⟨hv, rfl⟩, rfl⟩

private lemma regRootsT0_dvd_length {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) : L ∣ v.length :=
  (layoutAux_invariants L b hL T0.mx T0 le_rfl).1 v .regular (mem_regRootsT0_iff.mp hv)

private lemma regRootsT0_sub {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) : ∃ sv, T0.sub v = some sv ∧ L + b + 2 ≤ sv.mn :=
  (layoutAux_invariants L b hL T0.mx T0 le_rfl).2.1 v (mem_regRootsT0_iff.mp hv)

private lemma regRootsT0_prefix_mn {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) {p : Pos n} (hp : p <+: v) :
    ∃ sp, T0.sub p = some sp ∧ b + 2 ≤ sp.mn :=
  (layoutAux_invariants L b hL T0.mx T0 le_rfl).2.2.1 v (mem_regRootsT0_iff.mp hv) p hp

private lemma regRootsT0_child_iff {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) {s : Pos n} (hs : s.length = L) {su : PTree n}
    (hsu : T0.sub (v ++ s) = some su) :
    v ++ s ∈ regRootsT0 L b T0 ↔ L + b + 2 ≤ su.mn := by
  rw [mem_regRootsT0_iff]
  exact (layoutAux_invariants L b hL T0.mx T0 le_rfl).2.2.2.1 v (mem_regRootsT0_iff.mp hv) s hs su hsu

private lemma regRootsT0_nonreg_no_desc {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) {s : Pos n} (hs : s.length = L)
    (hnot : v ++ s ∉ regRootsT0 L b T0) {r : Pos n} (hr : v ++ s <+: r) :
    r ∉ regRootsT0 L b T0 := by
  rw [mem_regRootsT0_iff] at hnot ⊢
  exact (layoutAux_invariants L b hL T0.mx T0 le_rfl).2.2.2.2 v (mem_regRootsT0_iff.mp hv) s hs hnot r hr

private lemma isRegOf_mem_regRootsT0 {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true) : v ∈ regRootsT0 L b T0 := by
  unfold isRegOf at hreg
  have hmem := of_decide_eq_true hreg
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨⟨p, pk⟩, ⟨hp, -⟩, hEq⟩
  split_ifs at hEq
  · simp only [Prod.mk.injEq] at hEq
    cases hEq.2
  · simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact mem_regRootsT0_iff.mpr hp

private lemma isRegOf_false_of_not_mem {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {v : Pos n} (hnot : v ∉ regRootsT0 L b T0) : isRegOf L b T0 stopped v = false := by
  cases h : isRegOf L b T0 stopped v
  · rfl
  · exact False.elim (hnot (isRegOf_mem_regRootsT0 h))

private lemma isRegOf_false_of_stopped {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {v : Pos n} (hst : stopped v = true) : isRegOf L b T0 stopped v = false := by
  cases h : isRegOf L b T0 stopped v
  · rfl
  · exfalso
    unfold isRegOf at h
    have hmem := of_decide_eq_true h
    simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter] at hmem
    rcases hmem with ⟨⟨p, pk⟩, -, hEq⟩
    split_ifs at hEq with hp
    · simp only [Prod.mk.injEq] at hEq; cases hEq.2
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact hp hst

private lemma isRegOf_false_fn_of_mem {n : ℕ} {L b : ℕ} {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) : isRegOf L b T0 (fun _ => false) v = true := by
  unfold isRegOf
  apply decide_eq_true
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter]
  exact ⟨(v, .regular), ⟨mem_regRootsT0_iff.mp hv, by simp⟩, by simp⟩

private lemma prom_promAt {n : ℕ} : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      unfold promAt
      split_ifs with h
      · rcases h with ⟨i, hi, -⟩
        have hci : c i = .leaf := by cases h' : c i <;> simp_all [isLeaf]
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt (c i) _)

private lemma sub_promAt_eq_of_eq {n : ℕ} :
    ∀ (u : Pos n) (T : PTree n) (st1 st0 : Pos n → Bool),
      (∀ p, p <+: u → p ≠ u → ∀ i : Fin (n + 1), st1 (p ++ [i]) = st0 (p ++ [i])) →
      (∀ δ, st1 (u ++ δ) = st0 (u ++ δ)) →
      (promAt T st1).sub u = (promAt T st0).sub u
  | [], T, st1, st0, _, h2 => by
      have hst : st1 = st0 := funext fun δ => by simpa using h2 δ
      rw [hst]
  | j :: u', .leaf, _, _, _, _ => rfl
  | j :: u', .node c, st1, st0, h1, h2 => by
      have hroot : ∀ i : Fin (n + 1), st1 [i] = st0 [i] := fun i =>
        h1 [] (List.nil_prefix) (by simp) i
      have hcond : (∃ i, isLeaf (c i) = true ∧ st1 [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ st0 [i] = true) := by
        simp_rw [hroot]
      unfold promAt
      by_cases hc : ∃ i, isLeaf (c i) = true ∧ st1 [i] = true
      · rw [if_pos hc, if_pos (hcond.mp hc)]
      · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
        simp only [PTree.sub]
        refine sub_promAt_eq_of_eq u' (c j) (fun δ => st1 (j :: δ)) (fun δ => st0 (j :: δ)) ?_ ?_
        · intro p hp hne i
          exact h1 (j :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩) (by simpa using hne) i
        · intro δ
          exact h2 δ

private lemma sub_shortAt_of_not_stopped {n : ℕ} (b : ℕ) :
    ∀ (u : Pos n) (T : PTree n) (stopped : Pos n → Bool) {s : PTree n},
      T.sub u = some s →
      (∀ p, p <+: u → p ≠ u → stopped p = false) →
      (shortAt b T stopped).sub u = some (shortAt b s (fun δ => stopped (u ++ δ)))
  | [], T, stopped, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp
  | j :: u', .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | j :: u', .node c, stopped, s, hsub, hns => by
      have h0 : stopped [] = false := hns [] List.nil_prefix (by simp)
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, PTree.sub]
      rw [sub_cons] at hsub
      exact sub_shortAt_of_not_stopped b u' (c j) (fun δ => stopped (j :: δ)) hsub
        (fun p hp hne => hns (j :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩) (by simpa using hne))

private lemma shortAt_eq_self_of_false {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n) (stopped : Pos n → Bool),
      (∀ δ, stopped δ = false) → shortAt b T stopped = T
  | .leaf, _, _ => rfl
  | .node c, stopped, h => by
      simp only [shortAt, h [], Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact shortAt_eq_self_of_false b (c i) (fun δ => stopped (i :: δ)) (fun δ => h (i :: δ))

private lemma short_shortAt {n : ℕ} (b : ℕ) :
    ∀ (k : ℕ) (T : PTree n) (stopped : Pos n → Bool),
      (∀ r, stopped r = true → k ≤ r.length ∧ ∃ sr, T.sub r = some sr ∧ b + 1 ≤ sr.mn) →
      Short b k T (shortAt b T stopped)
  | k, .leaf, _, _ => Short.refl k .leaf
  | 0, .node c, stopped, h => by
      unfold shortAt
      by_cases h0 : stopped [] = true
      · rw [if_pos h0]
        obtain ⟨-, sr, hsr, hmn⟩ := h [] h0
        rw [sub_nil] at hsr; cases hsr
        exact Short.stop (.node c) hmn
      · rw [if_neg h0]
        refine Short.node0 c _ (fun i => short_shortAt b 0 (c i) (fun δ => stopped (i :: δ)) ?_)
        intro r hr
        obtain ⟨-, sr, hsr, hmn⟩ := h (i :: r) hr
        exact ⟨Nat.zero_le _, sr, hsr, hmn⟩
  | k + 1, .node c, stopped, h => by
      have h0 : stopped [] = false := by
        cases h' : stopped []
        · rfl
        · obtain ⟨hlen, -⟩ := h [] h'
          simp at hlen
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte]
      refine Short.nodeS k c _ (fun i => short_shortAt b k (c i) (fun δ => stopped (i :: δ)) ?_)
      intro r hr
      obtain ⟨hlen, sr, hsr, hmn⟩ := h (i :: r) hr
      exact ⟨by simpa using hlen, sr, hsr, hmn⟩

private lemma mem_leaves_drop {n : ℕ} :
    ∀ (u : Pos n) (T : PTree n) {q : Pos n} {su : PTree n},
      q ∈ leaves T → u <+: q → T.sub u = some su → q.drop u.length ∈ leaves su
  | [], T, q, su, hq, _, hsub => by
      rw [sub_nil] at hsub; cases hsub; simpa using hq
  | _ :: _, .leaf, _, _, _, _, hsub => by simp [PTree.sub] at hsub
  | j :: u', .node c, q, su, hq, hpre, hsub => by
      rcases hpre with ⟨t, rfl⟩
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.cons_append] at hq
      rcases hq with ⟨i, q', hq', hEq⟩
      simp only [List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, hEq⟩
      rw [sub_cons] at hsub
      have hsub' := mem_leaves_drop u' (c i) hq' ⟨t, hEq.symm⟩ hsub
      simpa [hEq] using hsub'

private lemma leaf_length_bounds {n : ℕ} :
    ∀ (T : PTree n) (w : Pos n), w ∈ leaves T → T.mn ≤ w.length ∧ w.length ≤ T.mx
  | .leaf, w, hw => by
      simp only [leaves, Finset.mem_singleton] at hw
      subst hw; simp
  | .node c, w, hw => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hw
      rcases hw with ⟨i, w', hw', rfl⟩
      have ih := leaf_length_bounds (c i) w' hw'
      have h1 := mn_node_le c i
      have h2 := mx_node_ge c i
      simp only [List.length_cons]
      omega

private lemma sub_cutAt_self {n : ℕ} :
    ∀ (T : PTree n) (a : Pos n) (s : PTree n),
      T.sub a = some s → (cutAt T a).sub a = some .leaf
  | _, [], _, _ => by simp [cutAt]
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node c, i :: p, s, h => by
      simp only [cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_self (c i) p s h

private lemma sub_cutAt_none {n : ℕ} :
    ∀ (u a : Pos n) (T : PTree n), T.sub u = none → (cutAt T a).sub u = none
  | [], _, T, h => by rw [sub_nil] at h; cases h
  | _ :: _, [], _, _ => by simp [cutAt, PTree.sub]
  | _ :: _, _ :: _, .leaf, _ => by simp [cutAt, PTree.sub]
  | j :: u', i :: a', .node c, h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub]
      by_cases hij : j = i
      · subst hij
        rw [if_pos rfl]
        exact sub_cutAt_none u' a' (c j) h
      · rw [if_neg hij]
        exact h

private lemma sub_cutAt_eq_of_sub_eq {n : ℕ} :
    ∀ (u a : Pos n) (T1 T2 : PTree n),
      T1.sub u = T2.sub u → (cutAt T1 a).sub u = (cutAt T2 a).sub u
  | [], a, T1, T2, h => by
      rw [sub_nil, sub_nil] at h; cases h; rfl
  | j :: u', [], T1, T2, _ => by
      simp [cutAt, PTree.sub]
  | j :: u', i :: a', .leaf, .leaf, _ => rfl
  | j :: u', i :: a', .leaf, .node c2, h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub]
      by_cases hij : j = i
      · subst hij
        rw [if_pos rfl]
        exact (sub_cutAt_none u' a' (c2 j) h.symm).symm
      · rw [if_neg hij]
        exact h
  | j :: u', i :: a', .node c1, .leaf, h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub]
      by_cases hij : j = i
      · subst hij
        rw [if_pos rfl]
        exact sub_cutAt_none u' a' (c1 j) h
      · rw [if_neg hij]
        exact h
  | j :: u', i :: a', .node c1, .node c2, h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte]
        exact sub_cutAt_eq_of_sub_eq u' a' (c1 j) (c2 j) h
      · simp only [hij, ↓reduceIte]
        exact h

private lemma tf_eq_of_sub_eq {n : ℕ} {T1 T2 : PTree n} {σs : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {u : Pos n} (h : T1.sub u = T2.sub u) :
    tf T1 σs ov u = tf T2 σs ov u := by
  cases ov with
  | none =>
      simp only [tf, tv, Bridge.occ, h]
  | some x =>
      rcases x with ⟨a, pa⟩
      simp only [tf, tvO, Bridge.occ, sub_cutAt_eq_of_sub_eq u a T1 T2 h]

private lemma tvO_self_of_sub {n : ℕ} {T : PTree n} {σs : Pos n → Bool} {a : Pos n} {pa : ℝ}
    {s : PTree n} (h : T.sub a = some s) :
    tvO T σs a pa a = pa := by
  unfold tvO Bridge.occ
  rw [sub_cutAt_self T a s h]
  simp [Bridge.val]

private lemma mn_cutAt_ge {n : ℕ} :
    ∀ (T : PTree n) (p : Pos n) (k : ℕ),
      k ≤ T.mn → k ≤ p.length → k ≤ (cutAt T p).mn
  | _, [], k, _, hp => by simp at hp; omega
  | .leaf, _ :: _, k, hmn, _ => by simp at hmn; omega
  | .node c, i :: q, 0, _, _ => Nat.zero_le _
  | .node c, i :: q, k + 1, hmn, hp => by
      simp only [cutAt]
      have hstep : ∀ j : Fin (n + 1), k ≤ (if j = i then cutAt (c j) q else c j).mn := by
        intro j
        have hcj : k ≤ (c j).mn := by
          have := mn_node_le c j
          omega
        split_ifs with hji
        · exact mn_cutAt_ge (c j) q k hcj (by simp at hp; omega)
        · exact hcj
      have := le_mn_node hstep
      omega

private lemma sub_cutAt_of_not_prefix {n : ℕ} :
    ∀ (T : PTree n) (a v : Pos n) {s : PTree n},
      ¬ (a <+: v) → T.sub v = some s →
      (cutAt T a).sub v = some s ∨
        ∃ p : Pos n, a = v ++ p ∧ (cutAt T a).sub v = some (cutAt s p)
  | T, a, [], s, _, hsub => by
      rw [sub_nil] at hsub
      cases hsub
      exact Or.inr ⟨a, rfl, sub_nil _⟩
  | .leaf, _, _ :: _, _, _, hsub => by simp [PTree.sub] at hsub
  | .node c, [], i :: v', _, hnp, _ => False.elim (hnp List.nil_prefix)
  | .node c, j :: a', i :: v', s, hnp, hsub => by
      simp only [cutAt, PTree.sub] at hsub ⊢
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hnp' : ¬ (a' <+: v') := fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rcases sub_cutAt_of_not_prefix (c i) a' v' hnp' hsub with h | ⟨p, rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, rfl, h⟩
      · rw [if_neg hij]
        exact Or.inl hsub

private lemma sp_mem01 {n : ℕ} (σs : Pos n → Bool) (γ : Pos n) :
    0 ≤ sp σs γ ∧ sp σs γ ≤ 1 := by
  unfold sp bv
  split_ifs <;> norm_num

private lemma pN_mem01 {n : ℕ} (hd : 2 ≤ n + 1) : 0 ≤ pN n ∧ pN n ≤ 1 := by
  unfold pN
  have hd' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

private lemma tf_mem01 {n : ℕ} (hd : 2 ≤ n + 1) (T : PTree n) (σs : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → pa = pN n) (u : Pos n) :
    0 ≤ tf T σs ov u ∧ tf T σs ov u ≤ 1 := by
  cases ov with
  | none =>
      exact Bridge.occ_mem hd T (sp_mem01 σs) u
  | some x =>
      rcases x with ⟨a, pa⟩
      have hpa : pa = pN n := hov a pa rfl
      subst hpa
      unfold tf tvO
      refine Bridge.occ_mem hd (cutAt T a) (fun δ => ?_) u
      split_ifs
      · exact pN_mem01 hd
      · exact sp_mem01 σs δ

private lemma fullV_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → x s = y s) → fullV (𝕜 := 𝕜) h x = fullV (𝕜 := 𝕜) h y
  | 0, x, y, hxy => hxy [] rfl
  | h + 1, x, y, hxy => by
      simp only [fullV]
      congr 1
      funext i
      exact fullV_congr h _ _ (fun δ hδ => hxy (i :: δ) (by simp [hδ]))

private lemma psiK_real {n : ℕ} (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma fullV_occ {n : ℕ} :
    ∀ (h : ℕ) (T : PTree n) (σ : Pos n → ℝ) (v : Pos n) (s : PTree n),
      T.sub v = some s → h ≤ s.mn →
      fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T σ (v ++ δ)) = Bridge.occ T σ v
  | 0, T, σ, v, _, _, _ => by simp [fullV]
  | h + 1, T, σ, v, s, hsub, hmn => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s.mn)
      rw [Bridge.occ_node hsub]
      simp only [fullV, psiK_real]
      congr 1
      funext i
      have hsubi : T.sub (v ++ [i]) = some (c i) := by
        rw [sub_append _ _ hsub, sub_cons, sub_nil]
      have hmni : h ≤ (c i).mn := by
        have := mn_node_le c i
        omega
      have ih := fullV_occ h T σ (v ++ [i]) (c i) hsubi hmni
      simpa only [List.append_assoc, List.singleton_append] using ih

private lemma fullV_tf_eq {n : ℕ} (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (hLayout : IfLayoutPiecesOK n) (T0 : PTree n) (st σs : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (v : Pos n) (hv : v ∈ regRootsT0 L b T0)
    (hnb : NotBelowOv ov v) (hva : ∀ a pa, ov = some (a, pa) → v ≠ a)
    (hovL : ∀ a pa, ov = some (a, pa) → L ∣ a.length) :
    fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))) =
      (tf (promAt T0 st) σs ov v : ℂ) := by
  have hStopF : StopOK L b T0 (fun _ => false) := by
    intro r hr; cases hr
  have hshortF : shortAt b T0 (fun _ => false) = T0 :=
    shortAt_eq_self_of_false b T0 _ (fun _ => rfl)
  have hPieces : PiecesOK L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) := by
    have := hLayout hL hb T0 (fun _ => false) hStopF st
    simpa [actT, hshortF] using this
  obtain ⟨s₀, hs₀, hmn₀⟩ := hPieces v (isRegOf_false_fn_of_mem hv)
  have hcongr :
      fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))) =
      fullV (𝕜 := ℂ) L (fun s => (tf (promAt T0 st) σs ov (v ++ s) : ℂ)) := by
    refine fullV_congr L _ _ (fun s hs => ?_)
    simp [extV, hs]
  rw [hcongr, (hK1r L _).1]
  congr 1
  cases ov with
  | none =>
      exact fullV_occ L (promAt T0 st) (sp σs) v s₀ hs₀ (by omega)
  | some x =>
      rcases x with ⟨a, pa⟩
      have hne : v ≠ a := hva a pa rfl
      have hnp : ¬ (a <+: v) := fun hp => hnb a pa rfl ⟨hp, hne.symm⟩
      have hLv : L ∣ v.length := regRootsT0_dvd_length hL hv
      have hLa : L ∣ a.length := hovL a pa rfl
      have hcutSub : ∃ s', (cutAt (promAt T0 st) a).sub v = some s' ∧ L ≤ s'.mn := by
        rcases sub_cutAt_of_not_prefix (promAt T0 st) a v hnp hs₀ with h | ⟨p, ha, h⟩
        · exact ⟨s₀, h, by omega⟩
        · have hpne : p ≠ [] := by
            intro hp0; subst hp0; simp at ha; exact hne ha.symm
          have hLp : L ∣ p.length := by
            have hlen : a.length = v.length + p.length := by rw [ha, List.length_append]
            exact (Nat.dvd_add_right hLv).mp (by rwa [← hlen])
          have hpge : L ≤ p.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hpne) hLp
          exact ⟨cutAt s₀ p, h, mn_cutAt_ge s₀ p L (by omega) hpge⟩
      obtain ⟨s', hs', hmns'⟩ := hcutSub
      exact fullV_occ L (cutAt (promAt T0 st) a) (fun δ => if δ = a then pa else sp σs δ) v s' hs' hmns'

/-- `tf (promAt T0 st) σs ov u` is the root of an `IsCritOccTree (n + 1) b` whenever `u` has
`mn ≥ b` in `promAt T0 st` and is not strictly below an override `a` (with `pa = pN n`). -/
private lemma tf_isCritOccTree {n : ℕ} (hd : 2 ≤ n + 1) {b : ℕ} {T : PTree n}
    {σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {u : Pos n} {su : PTree n}
    (hov : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (hnb : NotBelowOv ov u) (hsub : T.sub u = some su) (hmn : b ≤ su.mn) :
    ∃ q : Pos n → ℝ, SCAng.IsCritOccTree (n + 1) b q ∧ q [] = tf T σs ov u := by
  cases ov with
  | none =>
      refine ⟨fun δ => tf T σs none (u ++ δ), ?_, by simp⟩
      have hsh : (fun δ => Bridge.occ T (sp σs) (u ++ δ)) =
          Bridge.occ su (fun δ => sp σs (u ++ δ)) := Bridge.occ_shift hsub
      change SCAng.IsCritOccTree (n + 1) b (fun δ => Bridge.occ T (sp σs) (u ++ δ))
      rw [hsh]
      exact Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff b su).mpr hmn)
        (fun δ => sp_mem01 σs (u ++ δ))
  | some x =>
      rcases x with ⟨a, pa⟩
      have hpa : pa = pN n := hov a pa rfl
      subst hpa
      by_cases hua : u = a
      · subst hua
        refine ⟨fun _ => pN n, SCAng.isCritOccTree_crit hd b, ?_⟩
        exact (tvO_self_of_sub hsub).symm
      · have hnp : ¬ (a <+: u) := fun hp => hnb a (pN n) rfl ⟨hp, Ne.symm hua⟩
        let q : Pos n → ℝ := fun δ =>
          if a <+: u ++ δ then pN n else tvO T σs a (pN n) (u ++ δ)
        refine ⟨q, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · intro δ hδ
            by_cases hpa' : a <+: u ++ δ
            · have hchild : ∀ i : Fin (n + 1), a <+: u ++ (δ ++ [i]) := fun i => by
                rw [← List.append_assoc]
                exact hpa'.trans (List.prefix_append _ _)
              simp only [q, if_pos hpa', hchild, ↓reduceIte]
              have hfix := SCAng.fwd_fixed hd
              unfold pN
              rw [← SCAng.fwd_eq, hfix]
            · simp only [q, if_neg hpa']
              obtain ⟨sδ, hsδ, hmnδ⟩ := sub_of_le_mn (t := su) δ (by omega)
              have hTδ : T.sub (u ++ δ) = some sδ := by rw [sub_append _ _ hsub]; exact hsδ
              have hcut_node : ∃ c', (cutAt T a).sub (u ++ δ) = some (.node c') := by
                rcases sub_cutAt_of_not_prefix T a (u ++ δ) hpa' hTδ with h | ⟨p, ha, h⟩
                · obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ sδ.mn)
                  exact ⟨c, h⟩
                · have hpne : p ≠ [] := by
                    intro hp0; subst hp0; simp at ha; exact hpa' (by rw [ha])
                  have hmn' : 1 ≤ (cutAt sδ p).mn :=
                    mn_cutAt_ge sδ p 1 (by omega) (List.length_pos_of_ne_nil hpne)
                  obtain ⟨c', hc'⟩ := mn_pos_iff.mp hmn'
                  exact ⟨c', by rw [h, hc']⟩
              obtain ⟨c', hc'⟩ := hcut_node
              unfold tvO
              rw [Bridge.occ_node hc']
              congr 1
              funext i
              rw [List.append_assoc]
              by_cases hi : a <+: u ++ (δ ++ [i])
              · rw [if_pos hi]
                have heq : a = u ++ (δ ++ [i]) := by
                  rcases hi with ⟨t, ht⟩
                  cases t with
                  | nil => simpa using ht
                  | cons hd' tl' =>
                      exfalso
                      have hlen : a.length ≤ (u ++ δ).length := by
                        have := congrArg List.length ht
                        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
                        omega
                      apply hpa'
                      have htake : a = (u ++ δ).take a.length := by
                        calc a = (a ++ (hd' :: tl')).take a.length := by simp
                          _ = ((u ++ δ) ++ [i]).take a.length := by
                              rw [ht, ← List.append_assoc]
                          _ = (u ++ δ).take a.length := List.take_append_of_le_length hlen
                      rw [htake]
                      exact List.take_prefix _ _
                have hTci : ∃ s', T.sub a = some s' := by
                  obtain ⟨s', hs', -⟩ := sub_of_le_mn (t := su) (δ ++ [i]) (by simp; omega)
                  exact ⟨s', by rw [heq, sub_append _ _ hsub]; exact hs'⟩
                obtain ⟨s', hs'⟩ := hTci
                rw [← heq]
                exact tvO_self_of_sub hs'
              · rw [if_neg hi]
          · intro δ _
            dsimp only [q]
            split_ifs
            · exact (pN_mem01 hd).1
            · exact (tf_mem01 hd T σs (some (a, pN n)) (fun _ _ h => by cases h; rfl) (u ++ δ)).1
          · intro δ _
            dsimp only [q]
            split_ifs
            · exact (pN_mem01 hd).2
            · exact (tf_mem01 hd T σs (some (a, pN n)) (fun _ _ h => by cases h; rfl) (u ++ δ)).2
        · simp [q, hnp, tf]

private lemma notBelowOv_append_shell {n : ℕ} {L : ℕ} {a v s : Pos n} {pa : ℝ}
    (hL : 1 ≤ L) (hnb : NotBelowOv (some (a, pa)) v) (hva : v ≠ a)
    (hLv : L ∣ v.length) (hLa : L ∣ a.length) (hs : s.length = L) :
    NotBelowOv (some (a, pa)) (v ++ s) := by
  intro a' pa' hEq ⟨hpref, hne⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  rcases hpref with ⟨t, ht⟩
  have htne : t ≠ [] := by
    intro ht0; subst ht0; simp at ht; exact hne ht
  have halt : a.length < v.length + L := by
    have htpos : 0 < t.length := List.length_pos_of_ne_nil htne
    have hlen : a.length + t.length = v.length + L := by
      have := congrArg List.length ht; simp [hs] at this; exact this
    omega
  rcases hLv with ⟨kv, hkv⟩
  rcases hLa with ⟨ka, hka⟩
  have hle : a.length ≤ v.length := by
    have hlt' : ka < kv + 1 := by
      have : L * ka < L * (kv + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hk : ka ≤ kv := by omega
    rw [hka, hkv]
    exact Nat.mul_le_mul_left L hk
  have hav : a <+: v := by
    have htake : a = v.take a.length := by
      calc a = (a ++ t).take a.length := by simp
        _ = (v ++ s).take a.length := by rw [ht]
        _ = v.take a.length := List.take_append_of_le_length hle
    rw [htake]
    exact List.take_prefix _ _
  exact hnb a pa rfl ⟨hav, hva.symm⟩

private lemma notBelowOv_append_shell_opt {n : ℕ} {L : ℕ} {ov : Option (Pos n × ℝ)} {v s : Pos n}
    (hL : 1 ≤ L) (hnb : NotBelowOv ov v) (hva : ∀ a pa, ov = some (a, pa) → v ≠ a)
    (hLv : L ∣ v.length) (hovL : ∀ a pa, ov = some (a, pa) → L ∣ a.length) (hs : s.length = L) :
    NotBelowOv ov (v ++ s) := by
  cases ov with
  | none => intro _ _ h; cases h
  | some x =>
      rcases x with ⟨a, pa⟩
      exact notBelowOv_append_shell hL hnb (hva a pa rfl) hLv (hovL a pa rfl) hs

/-! ## 3. `isReached`, `stopSet`, `isRegOf`, and `(Z3)` subtree-sum helpers -/

private lemma mem_stopSet_iff {n : ℕ} {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} :
    v ∈ stopSet L b T0 W θ ↔
      v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ θ v ≤ W v := by
  classical
  simp [stopSet]

private lemma stopSet_subset_regRootsT0 {n : ℕ} (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ) :
    stopSet L b T0 W θ ⊆ regRootsT0 L b T0 := fun _ hy => (mem_stopSet_iff.mp hy).1

private lemma isRegOf_of_reached_unstopped {n : ℕ} {L b : ℕ} {T0 : PTree n}
    {W θ : Pos n → ℝ} {v : Pos n}
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) v = true := by
  unfold isRegOf
  apply decide_eq_true
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter]
  refine ⟨(v, .regular), ⟨mem_regRootsT0_iff.mp hreach.1, ?_⟩, ?_⟩
  · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
    intro r _ hcond
    rcases hcond with ⟨⟨hst, hpre⟩, hne⟩
    have hrS : r.1 ∈ stopSet L b T0 W θ := of_decide_eq_true hst
    simp only [stopSet, Finset.mem_filter] at hrS
    have hlt' := hreach.2 r.1 hrS.1 hpre hne
    linarith [hrS.2.2]
  · have hnv : stoppedFn L b T0 W θ v = false := by
      unfold stoppedFn
      apply decide_eq_false
      simp only [stopSet, Finset.mem_filter]
      intro h
      linarith [h.2.2]
    simp [hnv]

private lemma isReached_child {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {W θ : Pos n → ℝ} {v s : Pos n}
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v)
    (hs : s.length = L) (hu : v ++ s ∈ regRootsT0 L b T0) :
    isReached L b T0 W θ (v ++ s) := by
  refine ⟨hu, fun r hr hpre hne => ?_⟩
  have hLr : L ∣ r.length := regRootsT0_dvd_length hL hr
  have hLv : L ∣ v.length := regRootsT0_dvd_length hL hreach.1
  rcases hpre with ⟨t, ht⟩
  have htne : t ≠ [] := by
    intro ht0; subst ht0; simp at ht; exact hne ht
  have hrlt : r.length < v.length + L := by
    have htpos := List.length_pos_of_ne_nil htne
    have hlen := congrArg List.length ht
    simp only [List.length_append, hs] at hlen
    omega
  rcases hLr with ⟨kr, hkr⟩
  rcases hLv with ⟨kv, hkv⟩
  have hrle : r.length ≤ v.length := by
    have : L * kr < L * (kv + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hkrle : kr ≤ kv := by have := Nat.lt_of_mul_lt_mul_left this; omega
    rw [hkr, hkv]
    exact Nat.mul_le_mul_left L hkrle
  have hrv : r <+: v := by
    have htake : r = v.take r.length := by
      calc r = (r ++ t).take r.length := by simp
        _ = (v ++ s).take r.length := by rw [ht]
        _ = v.take r.length := List.take_append_of_le_length hrle
    rw [htake]
    exact List.take_prefix _ _
  by_cases heq : r = v
  · subst heq; exact hlt
  · exact hreach.2 r hr hrv heq

private lemma stoppedFn_prefix_false {n : ℕ} {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ}
    {v : Pos n} (hreach : isReached L b T0 W θ v) (hlt : W v < θ v)
    {p : Pos n} (hp : p <+: v) : stoppedFn L b T0 W θ p = false := by
  unfold stoppedFn
  apply decide_eq_false
  simp only [stopSet, Finset.mem_filter]
  rintro ⟨hreg, -, hge⟩
  by_cases hpv : p = v
  · subst hpv; linarith
  · linarith [hreach.2 p hreg hp hpv]

private lemma stopSet_antichain {n : ℕ} {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ}
    {y₁ y₂ : Pos n} (h₁ : y₁ ∈ stopSet L b T0 W θ) (h₂ : y₂ ∈ stopSet L b T0 W θ)
    (hne : y₁ ≠ y₂) : ¬ (y₁ <+: y₂) := by
  simp only [stopSet, Finset.mem_filter] at h₁ h₂
  intro hpre
  linarith [h₂.2.1.2 y₁ h₁.1 hpre hne, h₁.2.2]

private lemma prefix_comparable {α : Type*} {a b w : List α}
    (ha : a <+: w) (hb : b <+: w) : a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with hle | hle
  · left
    rcases ha with ⟨t₁, rfl⟩
    rcases hb with ⟨t₂, ht₂⟩
    have htake : a = b.take a.length := by
      calc a = (a ++ t₁).take a.length := by simp
        _ = (b ++ t₂).take a.length := by rw [ht₂]
        _ = b.take a.length := List.take_append_of_le_length hle
    rw [htake]
    exact List.take_prefix _ _
  · right
    rcases hb with ⟨t₁, rfl⟩
    rcases ha with ⟨t₂, ht₂⟩
    have htake : b = a.take b.length := by
      calc b = (b ++ t₁).take b.length := by simp
        _ = (a ++ t₂).take b.length := by rw [ht₂]
        _ = a.take b.length := List.take_append_of_le_length hle
    rw [htake]
    exact List.take_prefix _ _

/-- Subtree sum domination from `(Z3)` (`shortening.md:24`). -/
private lemma z3_subtree_sum_le {n : ℕ} (hd : 2 ≤ n + 1) {Blast L b : ℕ} {lam : ℝ}
    (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop)
    (θ : Pos n → ℝ) (hTh : ThOK θ) (v : Pos n) :
    let W := z1W (n + 1) Blast lam T0 Ostar mult isWit
    let S := stopSet L b T0 W θ
    ∑ y ∈ S.filter (fun y => v <+: y),
      dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2 * W v := by
  classical
  intro W S
  let Dstar : ℝ := ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3)
  have hD0 : 0 ≤ Dstar := by positivity
  let term : Pos n → Pos n → ℝ := fun u w =>
    ∑ o ∈ Ostar, if isWit w o then
      (mult o : ℝ) * dpow n ((1 - lam) * ((w.length - u.length : ℕ) : ℝ))
    else 0
  have hterm_nonneg : ∀ u w, 0 ≤ term u w := fun u w =>
    Finset.sum_nonneg fun o _ => by
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (dpow_nonneg n _)
      · exact le_rfl
  have hW_eq : ∀ u, W u = Dstar * ∑ w ∈ subPos T0 u, term u w := by
    intro u
    simp only [W, z1W, Dstar, term]
    congr 1
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => ?_
    split_ifs with h
    · simp only [dpow, neg_mul]
    · rfl
  have hstep1 :
      ∑ y ∈ S.filter (fun y => v <+: y),
        dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤
      2 * ∑ y ∈ S.filter (fun y => v <+: y),
        dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) * W y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hθ : (1 / 2 : ℝ) ≤ W y := le_trans (hTh y).1 (mem_stopSet_iff.mp hyS).2.2
    have hdp := dpow_nonneg n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))
    nlinarith
  have hshift : ∀ y ∈ S.filter (fun y => v <+: y),
      dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) * W y =
      Dstar * ∑ w ∈ subPos T0 y, term v w := by
    intro y hy
    have hvy : v <+: y := (Finset.mem_filter.mp hy).2
    have hvyl : v.length ≤ y.length := hvy.length_le
    rw [hW_eq y]
    calc dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) *
            (Dstar * ∑ w ∈ subPos T0 y, term y w)
        = Dstar * ∑ w ∈ subPos T0 y,
            dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) * term y w := by
          rw [mul_left_comm, Finset.mul_sum]
      _ = Dstar * ∑ w ∈ subPos T0 y, term v w := by
          congr 1
          refine Finset.sum_congr rfl fun w hw => ?_
          have hyw : y <+: w := (Finset.mem_filter.mp hw).2
          have hywl : y.length ≤ w.length := hyw.length_le
          simp only [term, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          split_ifs
          · rw [← mul_assoc, mul_comm (dpow n _), mul_assoc, ← dpow_add]
            congr 2
            have hnat : (w.length - y.length) + (y.length - v.length) = w.length - v.length := by
              omega
            have hcast : ((w.length - y.length : ℕ) : ℝ) + ((y.length - v.length : ℕ) : ℝ) =
                ((w.length - v.length : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [← hcast]; ring
          · simp
  have hdisj : Set.PairwiseDisjoint (↑(S.filter (fun y => v <+: y)) : Set (Pos n))
      (subPos T0) := by
    intro y₁ hy₁ y₂ hy₂ hne
    show Disjoint (subPos T0 y₁) (subPos T0 y₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hy₁S : y₁ ∈ S := (Finset.mem_filter.mp hy₁).1
    have hy₂S : y₂ ∈ S := (Finset.mem_filter.mp hy₂).1
    have hp₁ : y₁ <+: w := (Finset.mem_filter.mp hw₁).2
    have hp₂ : y₂ <+: w := (Finset.mem_filter.mp hw₂).2
    rcases prefix_comparable hp₁ hp₂ with h | h
    · exact stopSet_antichain hy₁S hy₂S hne h
    · exact stopSet_antichain hy₂S hy₁S hne.symm h
  have hsub : (S.filter (fun y => v <+: y)).biUnion (subPos T0) ⊆ subPos T0 v := by
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_filter, subPos] at hw ⊢
    rcases hw with ⟨y, ⟨_, hvy⟩, hw_all, hyw⟩
    exact ⟨hw_all, hvy.trans hyw⟩
  calc ∑ y ∈ S.filter (fun y => v <+: y),
          dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))
      ≤ 2 * ∑ y ∈ S.filter (fun y => v <+: y),
          dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) * W y := hstep1
    _ = 2 * ∑ y ∈ S.filter (fun y => v <+: y), Dstar * ∑ w ∈ subPos T0 y, term v w := by
        congr 1; exact Finset.sum_congr rfl hshift
    _ = 2 * (Dstar * ∑ y ∈ S.filter (fun y => v <+: y), ∑ w ∈ subPos T0 y, term v w) := by
        rw [← Finset.mul_sum]
    _ = 2 * (Dstar * ∑ w ∈ (S.filter (fun y => v <+: y)).biUnion (subPos T0), term v w) := by
        rw [Finset.sum_biUnion hdisj]
    _ ≤ 2 * (Dstar * ∑ w ∈ subPos T0 v, term v w) := by
        gcongr
        exact fun w _ _ => hterm_nonneg v w
    _ = 2 * W v := by rw [hW_eq v]

private lemma z3_child_sum_le {n : ℕ} (hd : 2 ≤ n + 1) {Blast L b : ℕ} {lam σ' : ℝ}
    (hlam0 : 0 < lam) (hσ'lam : σ' ≤ 4 * lam)
    (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop)
    (θ : Pos n → ℝ) (hTh : ThOK θ) {v s : Pos n} (hs : s.length = L)
    (hlt : z1W (n + 1) Blast lam T0 Ostar mult isWit v < θ v) :
    let W := z1W (n + 1) Blast lam T0 Ostar mult isWit
    let S := stopSet L b T0 W θ
    ∑ y ∈ S.filter (fun y => v ++ s <+: y),
      dpow n ((1 - σ' / 4) * ((y.length - (v ++ s).length : ℕ) : ℝ)) ≤
      2 * ((n + 1 : ℕ) : ℝ) ^ L := by
  intro W S
  have h1 : ∀ y ∈ S.filter (fun y => v ++ s <+: y),
      dpow n ((1 - σ' / 4) * ((y.length - (v ++ s).length : ℕ) : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) ^ L *
        dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
    intro y hy
    have hpre : v ++ s <+: y := (Finset.mem_filter.mp hy).2
    have hlen : v.length + L ≤ y.length := by
      have := hpre.length_le; simpa [hs] using this
    have hsub_eq : (y.length - (v ++ s).length : ℕ) + L = y.length - v.length := by
      simp only [List.length_append, hs]; omega
    have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hd_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hexp1 : dpow n ((1 - σ' / 4) * ((y.length - (v ++ s).length : ℕ) : ℝ)) ≤
        dpow n ((1 - lam) * ((y.length - (v ++ s).length : ℕ) : ℝ)) := by
      apply dpow_anti
      have : (0 : ℝ) ≤ ((y.length - (v ++ s).length : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ ((1 - lam) * (L : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ L := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
    have heq : dpow n ((1 - lam) * ((y.length - (v ++ s).length : ℕ) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ ((1 - lam) * (L : ℝ)) *
          dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
      unfold dpow
      rw [← Real.rpow_add hd_pos]
      congr 1
      have hcast : ((y.length - (v ++ s).length : ℕ) : ℝ) + (L : ℝ) =
          ((y.length - v.length : ℕ) : ℝ) := by exact_mod_cast hsub_eq
      rw [← hcast]; ring
    calc dpow n ((1 - σ' / 4) * ((y.length - (v ++ s).length : ℕ) : ℝ))
        ≤ dpow n ((1 - lam) * ((y.length - (v ++ s).length : ℕ) : ℝ)) := hexp1
      _ = ((n + 1 : ℕ) : ℝ) ^ ((1 - lam) * (L : ℝ)) *
            dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := heq
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ L *
            dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
          gcongr; exact dpow_nonneg n _
  have hsub : S.filter (fun y => v ++ s <+: y) ⊆ S.filter (fun y => v <+: y) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, (List.prefix_append v s).trans hy.2⟩
  have hWle : W v ≤ 1 := le_trans hlt.le (hTh v).2
  calc ∑ y ∈ S.filter (fun y => v ++ s <+: y),
          dpow n ((1 - σ' / 4) * ((y.length - (v ++ s).length : ℕ) : ℝ))
      ≤ ∑ y ∈ S.filter (fun y => v ++ s <+: y),
          ((n + 1 : ℕ) : ℝ) ^ L * dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) :=
        Finset.sum_le_sum h1
    _ = ((n + 1 : ℕ) : ℝ) ^ L *
          ∑ y ∈ S.filter (fun y => v ++ s <+: y),
            dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ L *
          ∑ y ∈ S.filter (fun y => v <+: y),
            dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
        gcongr
        exact fun _ _ _ => dpow_nonneg n _
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ L * (2 * W v) := by
        gcongr
        exact z3_subtree_sum_le hd T0 Ostar mult isWit θ hTh v
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ L * 2 := by
        gcongr; linarith
    _ = 2 * ((n + 1 : ℕ) : ℝ) ^ L := by ring

/-! ## 4. `z4f` fuel independence, unfolding, and invariance helpers -/

private lemma z4fAux_eq_of_fuel {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ) :
    ∀ (k : ℕ) (v : Pos n) (f₁ f₂ : ℕ),
      T0.mx + 1 - v.length ≤ k →
      1 ≤ f₁ → T0.mx + 1 ≤ v.length + f₁ →
      1 ≤ f₂ → T0.mx + 1 ≤ v.length + f₂ →
      z4fAux L b T0 stopped st ov σs w f₁ v = z4fAux L b T0 stopped st ov σs w f₂ v := by
  intro k
  induction k with
  | zero =>
      intro v f₁ f₂ hk hf₁ _ hf₂ _
      have hvlen : T0.mx + 1 ≤ v.length := by omega
      have hreg : isRegOf L b T0 stopped v = false := by
        apply isRegOf_false_of_not_mem
        intro hmem
        obtain ⟨sv, hsv, hmn⟩ := regRootsT0_sub hL hmem
        have hmx := length_add_mx_sub_le v hsv
        have := mn_le_mx sv
        omega
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
      cases ov with
      | none => simp [z4fAux, hreg]
      | some x =>
          rcases x with ⟨a, pa⟩
          simp [z4fAux, hreg]
  | succ k ih =>
      intro v f₁ f₂ hk hf₁ hle₁ hf₂ hle₂
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
      by_cases hreg : isRegOf L b T0 stopped v = true
      · have hv_mem := isRegOf_mem_regRootsT0 hreg
        obtain ⟨sv, hsv, hmn⟩ := regRootsT0_sub hL hv_mem
        have hmx := length_add_mx_sub_le v hsv
        have hmnmx := mn_le_mx sv
        have hvlt : v.length + L ≤ T0.mx := by omega
        have hstep :
            fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w f₁' (v ++ s)) =
            fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w f₂' (v ++ s)) := by
          refine fullV_congr L _ _ (fun s hs => ?_)
          have hf1' : 1 ≤ f₁' := by omega
          have hf2' : 1 ≤ f₂' := by omega
          refine ih (v ++ s) f₁' f₂' ?_ hf1' ?_ hf2' ?_
          · simp only [List.length_append, hs]; omega
          · simp only [List.length_append, hs]; omega
          · simp only [List.length_append, hs]; omega
        cases ov with
        | none =>
            simp only [z4fAux, hreg, ↓reduceIte, hstep]
        | some x =>
            rcases x with ⟨a, pa⟩
            simp only [z4fAux, hreg, ↓reduceIte]
            split_ifs
            · rfl
            · rw [hstep]
      · cases ov with
        | none => simp [z4fAux, hreg]
        | some x =>
            rcases x with ⟨a, pa⟩
            simp [z4fAux, hreg]

private lemma z4f_reg_unfold {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {stopped st : Pos n → Bool} {ov : Option (Pos n × ℝ)} {σs : Pos n → Bool} {w : ℂ}
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true)
    (hva : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σs w v =
      (tf (promAt T0 st) σs ov v : ℂ) +
        w * (fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L =>
          z4f L b T0 stopped st ov σs w (v ++ s.1))) - (tf (promAt T0 st) σs ov v : ℂ)) := by
  have hv_mem := isRegOf_mem_regRootsT0 hreg
  obtain ⟨sv, hsv, hmn⟩ := regRootsT0_sub hL hv_mem
  have hmx := length_add_mx_sub_le v hsv
  have hmnmx := mn_le_mx sv
  have hTmx_pos : 1 ≤ T0.mx := by omega
  have hstep :
      fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w T0.mx (v ++ s)) =
      fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L =>
        z4f L b T0 stopped st ov σs w (v ++ s.1))) := by
    refine fullV_congr L _ _ (fun s hs => ?_)
    simp only [extV, hs, ↓reduceDIte, z4f]
    exact z4fAux_eq_of_fuel hL T0 stopped st ov σs w (T0.mx + 1 - (v ++ s).length) (v ++ s)
      T0.mx (T0.mx + 1) le_rfl hTmx_pos (by simp [hs]; omega) (by omega) (by omega)
  conv_lhs => unfold z4f
  cases ov with
  | none =>
      simp only [z4fAux, hreg, ↓reduceIte, hstep]
  | some x =>
      rcases x with ⟨a, pa⟩
      simp only [z4fAux, hva a pa rfl, ↓reduceIte, hreg, hstep]

private lemma z4f_self_ov {n : ℕ} {L b : ℕ} (T0 : PTree n) (stopped st : Pos n → Bool)
    (a : Pos n) (pa : ℝ) (σs : Pos n → Bool) (w : ℂ) :
    z4f L b T0 stopped st (some (a, pa)) σs w a = (pa : ℂ) := by
  simp [z4f, z4fAux]

private lemma z4f_eq_f0_of_nonreg_child {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {w : ℂ} {v s : Pos n}
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v) (hs : s.length = L)
    (hnot : v ++ s ∉ regRootsT0 L b T0)
    (hva : ∀ a pa, ov = some (a, pa) → v ++ s ≠ a) :
    z4f L b T0 (stoppedFn L b T0 W θ) st ov σs w (v ++ s) =
      (tf (promAt T0 st) σs ov (v ++ s) : ℂ) := by
  let stopped := stoppedFn L b T0 W θ
  show z4f L b T0 stopped st ov σs w (v ++ s) = (tf (promAt T0 st) σs ov (v ++ s) : ℂ)
  have hu_reg : isRegOf L b T0 stopped (v ++ s) = false := isRegOf_false_of_not_mem hnot
  have hz4 : z4f L b T0 stopped st ov σs w (v ++ s) =
      (tf (actT b T0 stopped st) σs ov (v ++ s) : ℂ) := by
    unfold z4f
    cases ov with
    | none => simp [z4fAux, hu_reg]
    | some x =>
        rcases x with ⟨a, pa⟩
        simp [z4fAux, hva a pa rfl, hu_reg]
  rw [hz4]
  congr 1
  obtain ⟨sv, hsv, hmnv⟩ := regRootsT0_sub hL hreach.1
  obtain ⟨su, hsu_sv, hmnsu⟩ := sub_of_le_mn (t := sv) s (by omega)
  have hT0u : T0.sub (v ++ s) = some su := by rw [sub_append _ _ hsv]; exact hsu_sv
  have hns_pre : ∀ p, p <+: v ++ s → p ≠ v ++ s → stopped p = false := by
    intro p hp hne
    by_cases hmem : p ∈ regRootsT0 L b T0
    · have hLp := regRootsT0_dvd_length hL hmem
      have hLv := regRootsT0_dvd_length hL hreach.1
      rcases hp with ⟨t, ht⟩
      have htne : t ≠ [] := by intro h0; subst h0; simp at ht; exact hne ht
      have hplt : p.length < v.length + L := by
        have hlen := congrArg List.length ht
        have htpos := List.length_pos_of_ne_nil htne
        simp only [List.length_append, hs] at hlen; omega
      rcases hLp with ⟨kp, hkp⟩
      rcases hLv with ⟨kv, hkv⟩
      have hple : p.length ≤ v.length := by
        have : L * kp < L * (kv + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have := Nat.lt_of_mul_lt_mul_left this
        rw [hkp, hkv]; exact Nat.mul_le_mul_left L (by omega)
      have hpv : p <+: v := by
        have htake : p = v.take p.length := by
          calc p = (p ++ t).take p.length := by simp
            _ = (v ++ s).take p.length := by rw [ht]
            _ = v.take p.length := List.take_append_of_le_length hple
        rw [htake]; exact List.take_prefix _ _
      exact stoppedFn_prefix_false hreach hlt hpv
    · unfold stopped stoppedFn
      apply decide_eq_false
      intro hS
      exact hmem (stopSet_subset_regRootsT0 L b T0 W θ hS)
  have hns_desc : ∀ δ, stopped ((v ++ s) ++ δ) = false := by
    intro δ
    unfold stopped stoppedFn
    apply decide_eq_false
    intro hS
    have hreg := stopSet_subset_regRootsT0 L b T0 W θ hS
    exact regRootsT0_nonreg_no_desc hL hreach.1 hs hnot (List.prefix_append (v ++ s) δ) hreg
  have hshort_u : (shortAt b T0 stopped).sub (v ++ s) = some su := by
    rw [sub_shortAt_of_not_stopped b (v ++ s) T0 stopped hT0u hns_pre]
    rw [shortAt_eq_self_of_false b su _ hns_desc]
  have hmn_pre_T0 : ∀ k ≤ (v ++ s).length, ∀ s', T0.sub ((v ++ s).take k) = some s' → 2 ≤ s'.mn := by
    intro k hk s' hs'
    by_cases hkv : k ≤ v.length
    · have hpre : (v ++ s).take k <+: v := by
        rw [List.take_append_of_le_length hkv]; exact List.take_prefix _ _
      obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL hreach.1 hpre
      rw [hsp] at hs'; cases hs'; omega
    · have htake : (v ++ s).take k = v ++ s.take (k - v.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htake, sub_append _ _ hsv] at hs'
      have hmn := mn_sub_le (s.take (k - v.length)) hs'
      have hlen : (s.take (k - v.length)).length ≤ L := by simp [hs]
      omega
  have hmn_pre_sh : ∀ k ≤ (v ++ s).length, ∀ s',
      (shortAt b T0 stopped).sub ((v ++ s).take k) = some s' → 2 ≤ s'.mn := by
    intro k hk s' hs'
    by_cases hku : k = (v ++ s).length
    · rw [hku, List.take_length, hshort_u] at hs'; cases hs'; omega
    · set p := (v ++ s).take k
      have hp_pre : p <+: v ++ s := List.take_prefix _ _
      have hp_ne : p ≠ v ++ s := by
        intro hEq
        have := congrArg List.length hEq
        simp only [p, List.length_take] at this; omega
      have hT0p : ∃ sp, T0.sub p = some sp ∧ b + 2 ≤ sp.mn := by
        by_cases hkv : k ≤ v.length
        · have hpre : p <+: v := by
            simp only [p, List.take_append_of_le_length hkv]; exact List.take_prefix _ _
          exact regRootsT0_prefix_mn hL hreach.1 hpre
        · have htake : p = v ++ s.take (k - v.length) := by
            simp only [p, List.take_append, List.take_of_length_le (by omega : v.length ≤ k)]
          obtain ⟨sp, hsp, hmn⟩ := sub_of_le_mn (t := sv) (s.take (k - v.length))
            (by simp only [List.length_take, hs]; omega)
          exact ⟨sp, by rw [htake, sub_append _ _ hsv]; exact hsp, by
            simp only [List.length_take, hs] at hmn; omega⟩
      obtain ⟨sp, hsp, hmnsp⟩ := hT0p
      have hsh_p : (shortAt b T0 stopped).sub p =
          some (shortAt b sp (fun δ => stopped (p ++ δ))) :=
        sub_shortAt_of_not_stopped b p T0 stopped hsp (fun r hr _ =>
          hns_pre r (hr.trans hp_pre) (fun hEq => hp_ne (by
            have hlen_p : p.length = (v ++ s).length :=
              le_antisymm hp_pre.length_le (hEq ▸ hr).length_le
            rcases hp_pre with ⟨t, ht⟩
            have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
              have hlen_ht := congrArg List.length ht
              rw [List.length_append] at hlen_ht
              omega)
            simpa [ht0] using ht)))
      rw [hsh_p] at hs'; cases hs'
      have hSh : Short b 0 sp (shortAt b sp (fun δ => stopped (p ++ δ))) := by
        refine short_shortAt b 0 sp _ (fun r hr => ⟨Nat.zero_le _, ?_⟩)
        have hreg := stopSet_subset_regRootsT0 L b T0 W θ (of_decide_eq_true hr)
        obtain ⟨sr, hsr, hmnsr⟩ := regRootsT0_sub hL hreg
        rw [sub_append _ _ hsp] at hsr
        exact ⟨sr, hsr, by omega⟩
      have := mn_short hSh
      omega
  have hsub_prom_eq : ∀ (p : Pos n) (T : PTree n) (st' : Pos n → Bool) (s₀ : PTree n),
      T.sub p = some s₀ →
      (∀ k ≤ p.length, ∀ s', T.sub (p.take k) = some s' → 2 ≤ s'.mn) →
      (promAt T st').sub p = some (promAt s₀ (fun δ => st' (p ++ δ))) := by
    intro p
    induction p with
    | nil =>
        intro T st' s₀ hs₀ _
        rw [sub_nil] at hs₀; cases hs₀; simp
    | cons i p' ih =>
        intro T st' s₀ hs₀ hmn_p
        have h0 : 2 ≤ T.mn := hmn_p 0 (Nat.zero_le _) T (by simp)
        obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ T.mn)
        have hnocut : ¬ (∃ j, isLeaf (c j) = true ∧ st' [j] = true) := by
          rintro ⟨j, hj, -⟩
          have hcj : c j = .leaf := by cases h' : c j <;> simp_all [isLeaf]
          have := mn_cut hcj
          omega
        simp only [promAt, hnocut, ↓reduceIte, PTree.sub]
        rw [sub_cons] at hs₀
        refine ih (c i) (fun δ => st' (i :: δ)) s₀ hs₀ (fun k hk s' hs' => ?_)
        exact hmn_p (k + 1) (by simp; omega) s' (by rw [List.take_succ_cons, sub_cons]; exact hs')
  have hsub_eq : (actT b T0 stopped st).sub (v ++ s) = (promAt T0 st).sub (v ++ s) := by
    unfold actT
    rw [hsub_prom_eq (v ++ s) (shortAt b T0 stopped) st su hshort_u hmn_pre_sh]
    rw [hsub_prom_eq (v ++ s) T0 st su hT0u hmn_pre_T0]
  exact tf_eq_of_sub_eq hsub_eq

private lemma sub_promAt_eq_of_off_path {n : ℕ} (T : PTree n)
    (st1 st0 : Pos n → Bool) (q u₀ u : Pos n)
    (hq_update : ∀ p, p ≠ q → st1 p = st0 p)
    (hu₀_len : u₀.length < q.length) (hu₀_np : ¬ (u₀ <+: q)) (hu₀u : u₀ <+: u) :
    (promAt T st1).sub u = (promAt T st0).sub u := by
  refine sub_promAt_eq_of_eq u T st1 st0 ?_ ?_
  · intro p hp _ i
    apply hq_update
    intro hEq
    by_cases hpu : p.length < u₀.length
    · have := congrArg List.length hEq
      simp at this; omega
    · have hu₀p : u₀ <+: p := by
        rcases hu₀u with ⟨t₁, ht₁⟩
        rcases hp with ⟨t₂, ht₂⟩
        have htake : u₀ = p.take u₀.length := by
          calc u₀ = (u₀ ++ t₁).take u₀.length := by simp
            _ = (p ++ t₂).take u₀.length := by rw [ht₁, ht₂]
            _ = p.take u₀.length := List.take_append_of_le_length (by omega)
        rw [htake]; exact List.take_prefix _ _
      exact hu₀_np (hu₀p.trans (hEq ▸ List.prefix_append p [i]))
  · intro δ
    apply hq_update
    intro hEq
    exact hu₀_np (hu₀u.trans (hEq ▸ List.prefix_append u δ))

private lemma z4fAux_eq_of_off_path {n : ℕ} {L b : ℕ} (T0 : PTree n)
    (stopped st1 st0 : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ)
    (q u₀ : Pos n) (hq_update : ∀ p, p ≠ q → st1 p = st0 p)
    (hu₀_len : u₀.length < q.length) (hu₀_np : ¬ (u₀ <+: q)) :
    ∀ (fuel : ℕ) (u : Pos n), u₀ <+: u →
      z4fAux L b T0 stopped st1 ov σs w fuel u = z4fAux L b T0 stopped st0 ov σs w fuel u := by
  intro fuel
  induction fuel with
  | zero =>
      intro u hu
      simp only [z4fAux]
      congr 1
      exact tf_eq_of_sub_eq
        (sub_promAt_eq_of_off_path (shortAt b T0 stopped) st1 st0 q u₀ u hq_update hu₀_len hu₀_np hu)
  | succ fuel ih =>
      intro u hu
      have hact_eq : tf (actT b T0 stopped st1) σs ov u = tf (actT b T0 stopped st0) σs ov u :=
        tf_eq_of_sub_eq
          (sub_promAt_eq_of_off_path (shortAt b T0 stopped) st1 st0 q u₀ u hq_update hu₀_len hu₀_np hu)
      have hprom_eq : tf (promAt T0 st1) σs ov u = tf (promAt T0 st0) σs ov u :=
        tf_eq_of_sub_eq
          (sub_promAt_eq_of_off_path T0 st1 st0 q u₀ u hq_update hu₀_len hu₀_np hu)
      have hrec_eq :
          fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st1 ov σs w fuel (u ++ s)) =
          fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st0 ov σs w fuel (u ++ s)) := by
        refine fullV_congr L _ _ (fun s _ => ih (u ++ s) (hu.trans (List.prefix_append u s)))
      cases ov with
      | none =>
          simp only [z4fAux]
          split_ifs
          · rw [hprom_eq, hrec_eq]
          · rw [hact_eq]
      | some x =>
          rcases x with ⟨a, pa⟩
          simp only [z4fAux]
          split_ifs
          · rfl
          · rw [hprom_eq, hrec_eq]
          · rw [hact_eq]

private lemma shortAt_sub_of_reached_unstopped {n : ℕ} {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n}
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v) :
    let stopped := stoppedFn L b T0 W θ
    ∃ sv', (shortAt b T0 stopped).sub v = some sv' ∧ L + b + 1 ≤ sv'.mn := by
  intro stopped
  obtain ⟨sv, hsv, hmnv⟩ := regRootsT0_sub hL hreach.1
  have hsh : (shortAt b T0 stopped).sub v = some (shortAt b sv (fun δ => stopped (v ++ δ))) :=
    sub_shortAt_of_not_stopped b v T0 stopped hsv
      (fun p hp _ => stoppedFn_prefix_false hreach hlt hp)
  have hSh : Short b L sv (shortAt b sv (fun δ => stopped (v ++ δ))) := by
    refine short_shortAt b L sv _ (fun r hr => ?_)
    have hrS : v ++ r ∈ stopSet L b T0 W θ := of_decide_eq_true hr
    have hr_reg := stopSet_subset_regRootsT0 L b T0 W θ hrS
    have hLvr := regRootsT0_dvd_length hL hr_reg
    have hLv := regRootsT0_dvd_length hL hreach.1
    rw [List.length_append] at hLvr
    have hLr : L ∣ r.length := (Nat.dvd_add_right hLv).mp hLvr
    have hrne : r ≠ [] := by
      intro hr0; subst hr0
      simp only [List.append_nil] at hrS
      have := (mem_stopSet_iff.mp hrS).2.2
      linarith
    have hLle : L ≤ r.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hrne) hLr
    obtain ⟨sr, hsr, hmnsr⟩ := regRootsT0_sub hL hr_reg
    rw [sub_append _ _ hsv] at hsr
    exact ⟨hLle, sr, hsr, by omega⟩
  have hmn := mn_short hSh
  exact ⟨shortAt b sv (fun δ => stopped (v ++ δ)), hsh, by omega⟩

private lemma last_child_q_dist_le_Blast {n : ℕ} {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} (hBal : Balanced 4 T0) {W θ : Pos n → ℝ} {v s q : Pos n}
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v) (hs : s.length = L)
    (hnot : v ++ s ∉ regRootsT0 L b T0)
    (hq : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ))) (hpre : v ++ s <+: q) :
    q.length - (v ++ s).length ≤ Blast L b := by
  let stopped := stoppedFn L b T0 W θ
  obtain ⟨sv, hsv, hmnv⟩ := regRootsT0_sub hL hreach.1
  obtain ⟨su, hsu_sv, _⟩ := sub_of_le_mn (t := sv) s (by omega)
  have hT0u : T0.sub (v ++ s) = some su := by rw [sub_append _ _ hsv]; exact hsu_sv
  have hns_su : ¬ (L + b + 2 ≤ su.mn) := by
    intro hle
    exact hnot ((regRootsT0_child_iff hL hreach.1 hs hT0u).mpr hle)
  have hmx_su : su.mx ≤ Blast L b := by
    have hBsu : Balanced 4 su := hBal.sub (v ++ s) hT0u
    unfold Blast
    have := hBsu.mx_le
    omega
  have hns_pre : ∀ p, p <+: v ++ s → p ≠ v ++ s → stopped p = false := by
    intro p hp hne
    by_cases hmem : p ∈ regRootsT0 L b T0
    · have hLp := regRootsT0_dvd_length hL hmem
      have hLv := regRootsT0_dvd_length hL hreach.1
      rcases hp with ⟨t, ht⟩
      have htne : t ≠ [] := by intro h0; subst h0; simp at ht; exact hne ht
      have hplt : p.length < v.length + L := by
        have hlen := congrArg List.length ht
        have htpos := List.length_pos_of_ne_nil htne
        simp only [List.length_append, hs] at hlen; omega
      rcases hLp with ⟨kp, hkp⟩
      rcases hLv with ⟨kv, hkv⟩
      have hple : p.length ≤ v.length := by
        have : L * kp < L * (kv + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have := Nat.lt_of_mul_lt_mul_left this
        rw [hkp, hkv]; exact Nat.mul_le_mul_left L (by omega)
      have hpv : p <+: v := by
        have htake : p = v.take p.length := by
          calc p = (p ++ t).take p.length := by simp
            _ = (v ++ s).take p.length := by rw [ht]
            _ = v.take p.length := List.take_append_of_le_length hple
        rw [htake]; exact List.take_prefix _ _
      exact stoppedFn_prefix_false hreach hlt hpv
    · unfold stopped stoppedFn
      apply decide_eq_false
      intro hS
      exact hmem (stopSet_subset_regRootsT0 L b T0 W θ hS)
  have hns_desc : ∀ δ, stopped ((v ++ s) ++ δ) = false := by
    intro δ
    unfold stopped stoppedFn
    apply decide_eq_false
    intro hS
    exact regRootsT0_nonreg_no_desc hL hreach.1 hs hnot (List.prefix_append (v ++ s) δ)
      (stopSet_subset_regRootsT0 L b T0 W θ hS)
  have hsh_u : (shortAt b T0 stopped).sub (v ++ s) = some su := by
    rw [sub_shortAt_of_not_stopped b (v ++ s) T0 stopped hT0u hns_pre]
    rw [shortAt_eq_self_of_false b su _ hns_desc]
  have hdrop := mem_leaves_drop (v ++ s) (shortAt b T0 stopped) hq hpre hsh_u
  have hbd := (leaf_length_bounds su _ hdrop).2
  simp only [List.length_drop] at hbd
  omega

/-! ## 5. Complex `C²` straight-segment interpolation bound -/

private def shellCLE (n L : ℕ) : (ShellIx n L → ℂ) ≃L[ℂ] (Fin ((n + 1) ^ L) → ℂ) :=
  { toFun := fun x i => x ((shellEquiv n L).symm i)
    invFun := fun y s => y (shellEquiv n L s)
    left_inv := fun x => by funext s; simp
    right_inv := fun y => by funext i; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := continuous_pi fun i => continuous_apply _
    continuous_invFun := continuous_pi fun s => continuous_apply _ }

private lemma psi_differentiableAt_fderiv {n L : ℕ} {r : ℝ}
    (hdiff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (Metric.ball (neut n L) r))
    {z : ShellIx n L → ℂ} (hz : z ∈ Metric.ball (neut n L) r) :
    DifferentiableAt ℂ (fderiv ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))) z := by
  let Ψ : (ShellIx n L → ℂ) → ℂ := fun x => fullV (𝕜 := ℂ) L (extV x)
  let e := shellCLE n L
  let U : Set (Fin ((n + 1) ^ L) → ℂ) := e.symm ⁻¹' Metric.ball (neut n L) r
  have hU : IsOpen U := Metric.isOpen_ball.preimage e.symm.continuous
  have hcomp_diff : DifferentiableOn ℂ (psiBlock n L) U := by
    have hfun : psiBlock n L = Ψ ∘ e.symm := rfl
    rw [hfun]
    exact hdiff.comp e.symm.differentiable.differentiableOn (fun y hy => hy)
  have hAn : AnalyticOnNhd ℂ (psiBlock n L) U :=
    SCAn.MVHol.mvhol_analyticOnNhd hU hcomp_diff
  have hez : e z ∈ U := by
    show e.symm (e z) ∈ Metric.ball (neut n L) r
    simpa using hz
  have hC2_block : ContDiffAt ℂ (2 : ℕ) (psiBlock n L) (e z) := (hAn (e z) hez).contDiffAt
  have hC2_psi : ContDiffAt ℂ (2 : ℕ) Ψ z := by
    have hfun : Ψ = psiBlock n L ∘ e := by
      funext x
      show fullV (𝕜 := ℂ) L (extV x) =
        fullV (𝕜 := ℂ) L (extV (fun s => x ((shellEquiv n L).symm (shellEquiv n L s))))
      simp
    rw [hfun]
    exact hC2_block.comp z e.contDiff.contDiffAt
  exact (hC2_psi.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)

private lemma norm_fderiv_psi_le {n L : ℕ} {r K : ℝ}
    (hdiff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (Metric.ball (neut n L) r))
    (hlip : ∀ x ∈ Metric.ball (neut n L) r, ∀ y ∈ Metric.ball (neut n L) r,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        K * ∑ s : ShellIx n L, ‖x s - y s‖)
    {z : ShellIx n L → ℂ} (hz : z ∈ Metric.ball (neut n L) r) (u : ShellIx n L → ℂ) :
    ‖fderiv ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) z u‖ ≤
      K * ∑ s : ShellIx n L, ‖u s‖ := by
  let Ψ : (ShellIx n L → ℂ) → ℂ := fun x => fullV (𝕜 := ℂ) L (extV x)
  have hΨz : HasFDerivAt Ψ (fderiv ℂ Ψ z) z :=
    (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt
  let line : ℝ → ShellIx n L → ℂ := fun t => z + t • u
  have hΨz' : HasFDerivAt Ψ (fderiv ℂ Ψ z) (line 0) := by simpa [line] using hΨz
  have hline : HasDerivAt line u 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
    rw [one_smul] at h1
    exact h1
  have hφ : HasDerivAt (fun t : ℝ => Ψ (line t)) (fderiv ℂ Ψ z u) 0 :=
    (hΨz'.restrictScalars ℝ).comp_hasDerivAt 0 hline
  have htend := hφ.tendsto_slope_zero_right.norm
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖t⁻¹ • (Ψ (z + (0 + t) • u) - Ψ (z + (0 : ℝ) • u))‖ ≤ K * ∑ s : ShellIx n L, ‖u s‖ := by
    have hcont : ContinuousAt (fun t : ℝ => z + t • u) 0 := by fun_prop
    have hmem_nhds : ∀ᶠ t : ℝ in nhds (0 : ℝ), z + t • u ∈ Metric.ball (neut n L) r :=
      hcont.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hz))
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin] with t ht hpos
    simp only [Set.mem_Ioi] at hpos
    simp only [zero_add, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    have hbd := hlip (z + t • u) ht z hz
    have hsum : ∑ s : ShellIx n L, ‖(z + t • u) s - z s‖ = t * ∑ s : ShellIx n L, ‖u s‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Real.norm_eq_abs, abs_of_pos hpos]
    rw [hsum] at hbd
    calc t⁻¹ * ‖Ψ (z + t • u) - Ψ z‖
        ≤ t⁻¹ * (K * (t * ∑ s : ShellIx n L, ‖u s‖)) := by gcongr
      _ = K * ∑ s : ShellIx n L, ‖u s‖ := by field_simp
  exact le_of_tendsto htend hev

private lemma norm_fderiv_psi_sub_le {n L : ℕ} {r M : ℝ} (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (Metric.ball (neut n L) r))
    (hD2 : ∀ z ∈ Metric.ball (neut n L) r,
      ‖iteratedFDeriv ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) z‖ ≤ M)
    {x y : ShellIx n L → ℂ} (hx : x ∈ Metric.ball (neut n L) r)
    (hy : y ∈ Metric.ball (neut n L) r) :
    ‖fderiv ℂ (fun z : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV z)) x -
      fderiv ℂ (fun z : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV z)) y‖ ≤ M * ‖x - y‖ := by
  let Ψ : (ShellIx n L → ℂ) → ℂ := fun z => fullV (𝕜 := ℂ) L (extV z)
  have hbound : ∀ z ∈ Metric.ball (neut n L) r, ‖fderiv ℂ (fderiv ℂ Ψ) z‖ ≤ M := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg u)) fun v => ?_
    have happ : fderiv ℂ (fderiv ℂ Ψ) z u v = iteratedFDeriv ℂ 2 Ψ z ![u, v] :=
      (iteratedFDeriv_two_apply Ψ z ![u, v]).symm
    rw [happ]
    calc ‖iteratedFDeriv ℂ 2 Ψ z ![u, v]‖
        ≤ ‖iteratedFDeriv ℂ 2 Ψ z‖ * ∏ i : Fin 2, ‖(![u, v] : Fin 2 → _) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℂ 2 Ψ z‖ * (‖u‖ * ‖v‖) := by
          simp [Fin.prod_univ_two]
      _ ≤ M * (‖u‖ * ‖v‖) := by gcongr; exact hD2 z hz
      _ = M * ‖u‖ * ‖v‖ := by ring
  simpa [dist_eq_norm] using
    (convex_ball (neut n L) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => psi_differentiableAt_fderiv hdiff hz) hbound hy hx

private lemma psi_mixed_diff_bound {n L : ℕ} {r K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (Metric.ball (neut n L) r))
    (hlip : ∀ x ∈ Metric.ball (neut n L) r, ∀ y ∈ Metric.ball (neut n L) r,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        K * ∑ s : ShellIx n L, ‖x s - y s‖)
    (hD2 : ∀ z ∈ Metric.ball (neut n L) r,
      ‖iteratedFDeriv ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) z‖ ≤ M)
    {a0 a1 b0 b1 : ShellIx n L → ℂ}
    (ha0 : a0 ∈ Metric.ball (neut n L) r) (ha1 : a1 ∈ Metric.ball (neut n L) r)
    (hb0 : b0 ∈ Metric.ball (neut n L) r) (hb1 : b1 ∈ Metric.ball (neut n L) r) :
    let Ψ : (ShellIx n L → ℂ) → ℂ := fun x => fullV (𝕜 := ℂ) L (extV x)
    ‖(Ψ b1 - Ψ a1) - (Ψ b0 - Ψ a0)‖ ≤
      K * ∑ s : ShellIx n L, ‖((b1 - a1) - (b0 - a0)) s‖ +
        M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖ := by
  intro Ψ
  let a : ℝ → ShellIx n L → ℂ := fun t => a0 + t • (a1 - a0)
  let b : ℝ → ShellIx n L → ℂ := fun t => b0 + t • (b1 - b0)
  let g : ℝ → ℂ := fun t => Ψ (b t) - Ψ (a t)
  let g' : ℝ → ℂ := fun t =>
    fderiv ℂ Ψ (b t) (b1 - b0) - fderiv ℂ Ψ (a t) (a1 - a0)
  have hconv := convex_ball (neut n L) r
  have ha_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ∈ Metric.ball (neut n L) r := by
    intro t ht
    have hcomb : a t = (1 - t) • a0 + t • a1 := by
      simp only [a, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hconv ha0 ha1 (by linarith [ht.2]) ht.1 (by ring)
  have hb_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, b t ∈ Metric.ball (neut n L) r := by
    intro t ht
    have hcomb : b t = (1 - t) • b0 + t • b1 := by
      simp only [b, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hconv hb0 hb1 (by linarith [ht.2]) ht.1 (by ring)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    have hda : HasDerivAt a (a1 - a0) t := by
      have h1 := ((hasDerivAt_id' t).smul_const (a1 - a0)).const_add a0
      rw [one_smul] at h1
      exact h1
    have hdb : HasDerivAt b (b1 - b0) t := by
      have h1 := ((hasDerivAt_id' t).smul_const (b1 - b0)).const_add b0
      rw [one_smul] at h1
      exact h1
    have hΨa : HasFDerivAt Ψ (fderiv ℂ Ψ (a t)) (a t) :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (ha_mem t ht))).hasFDerivAt
    have hΨb : HasFDerivAt Ψ (fderiv ℂ Ψ (b t)) (b t) :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hb_mem t ht))).hasFDerivAt
    have h1 : HasDerivAt (fun t => Ψ (b t)) (fderiv ℂ Ψ (b t) (b1 - b0)) t :=
      (hΨb.restrictScalars ℝ).comp_hasDerivAt t hdb
    have h2 : HasDerivAt (fun t => Ψ (a t)) (fderiv ℂ Ψ (a t) (a1 - a0)) t :=
      (hΨa.restrictScalars ℝ).comp_hasDerivAt t hda
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖g' t‖ ≤ K * ∑ s : ShellIx n L, ‖((b1 - a1) - (b0 - a0)) s‖ +
        M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖ := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hsplit : g' t =
        fderiv ℂ Ψ (b t) ((b1 - a1) - (b0 - a0)) +
          (fderiv ℂ Ψ (b t) - fderiv ℂ Ψ (a t)) (a1 - a0) := by
      simp only [g', FunLike.coe_sub, Pi.sub_apply, map_sub]
      ring
    rw [hsplit]
    have hterm1 : ‖fderiv ℂ Ψ (b t) ((b1 - a1) - (b0 - a0))‖ ≤
        K * ∑ s : ShellIx n L, ‖((b1 - a1) - (b0 - a0)) s‖ :=
      norm_fderiv_psi_le hdiff hlip (hb_mem t ht') _
    have hdiff_ba : b t - a t = (1 - t) • (b0 - a0) + t • (b1 - a1) := by
      simp only [a, b, sub_smul, one_smul, smul_sub]; abel
    have hnorm_ba : ‖b t - a t‖ ≤ ∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖) := by
      have hle_sum : ∀ v : ShellIx n L → ℂ, ‖v‖ ≤ ∑ s : ShellIx n L, ‖v s‖ := fun v => by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        intro s
        exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
      have hba_le : ‖b t - a t‖ ≤ ‖b0 - a0‖ + ‖b1 - a1‖ := by
        rw [hdiff_ba]
        calc ‖(1 - t) • (b0 - a0) + t • (b1 - a1)‖
            ≤ ‖(1 - t) • (b0 - a0)‖ + ‖t • (b1 - a1)‖ := norm_add_le _ _
          _ = (1 - t) * ‖b0 - a0‖ + t * ‖b1 - a1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [ht'.2]), abs_of_nonneg ht'.1]
          _ ≤ 1 * ‖b0 - a0‖ + 1 * ‖b1 - a1‖ := by
              have h1 := mul_le_mul_of_nonneg_right (by linarith [ht'.1] : 1 - t ≤ 1) (norm_nonneg (b0 - a0))
              have h2 := mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg (b1 - a1))
              linarith
          _ = ‖b0 - a0‖ + ‖b1 - a1‖ := by ring
      calc ‖b t - a t‖ ≤ ‖b0 - a0‖ + ‖b1 - a1‖ := hba_le
        _ ≤ (∑ s, ‖(b0 - a0) s‖) + (∑ s, ‖(b1 - a1) s‖) := add_le_add (hle_sum _) (hle_sum _)
        _ = ∑ s, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖) := (Finset.sum_add_distrib).symm
    have hterm2 : ‖(fderiv ℂ Ψ (b t) - fderiv ℂ Ψ (a t)) (a1 - a0)‖ ≤
        M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖ := by
      calc ‖(fderiv ℂ Ψ (b t) - fderiv ℂ Ψ (a t)) (a1 - a0)‖
          ≤ ‖fderiv ℂ Ψ (b t) - fderiv ℂ Ψ (a t)‖ * ‖a1 - a0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖b t - a t‖) * ‖a1 - a0‖ := by
            gcongr
            exact norm_fderiv_psi_sub_le hM hdiff hD2 (hb_mem t ht') (ha_mem t ht')
        _ ≤ (M * ∑ s, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖ := by
            gcongr
    exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hbound
  have hg1 : g 1 = Ψ b1 - Ψ a1 := by simp [g, a, b]
  have hg0 : g 0 = Ψ b0 - Ψ a0 := by simp [g, a, b]
  rwa [hg1, hg0] at hmvt

/-! ## 6. Main downward induction and `z7_second_proof` -/

private lemma shell_vecs_mem_ball {n L b : ℕ} (hd : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b)
    {lam σ r₁ : ℝ} (hr₁ : 0 < r₁) (hlam0 : 0 < lam) (hσlam : σ ≤ 4 * lam)
    {T0 : PTree n} {Ostar : Finset ℕ} {mult : ℕ → ℕ} {isWit : Pos n → ℕ → Prop}
    {θ : Pos n → ℝ} (hTh : ThOK θ)
    {st' σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {w : ℂ} {v : Pos n}
    (hov : OvOK L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) ov)
    (hreach : isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v)
    (hlt : z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit v < θ v)
    (hnb : NotBelowOv ov v) (hva : ∀ a pa, ov = some (a, pa) → v ≠ a)
    (hSand : ∀ q : Pos n → ℝ, SCAng.IsCritOccTree (n + 1) b q →
      |q [] - 1 / ((n + 1 : ℕ) : ℝ)| < r₁ / 4)
    (hKb : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
      (2 * ((n + 1 : ℕ) : ℝ) ^ L) < r₁ / 4)
    (hZ5_at : ∀ u ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u →
      NotBelowOv ov u →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          st' ov σs w u - (tf (promAt T0 st') σs ov u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
            (fun y => u <+: y),
            dpow n ((1 - (σ / 2) / 4) * ((y.length - u.length : ℕ) : ℝ))) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    (fun s : ShellIx n L => (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)) ∈
      Metric.ball (neut n L) r₁ ∧
    (fun s : ShellIx n L => z4f L b T0 stopped st' ov σs w (v ++ s.1)) ∈
      Metric.ball (neut n L) r₁ := by
  intro W stopped
  have hovL : ∀ a pa, ov = some (a, pa) → L ∣ a.length := by
    intro a pa hEq
    rcases (hov a pa hEq).2 with ⟨m, -, hm, -⟩
    exact ⟨m, by rw [hm, mul_comm]⟩
  have hLv : L ∣ v.length := regRootsT0_dvd_length hL hreach.1
  obtain ⟨sv, hsv, hmnv⟩ := regRootsT0_sub hL hreach.1
  have hcoord0 : ∀ s : ShellIx n L,
      ‖(tf (promAt T0 st') σs ov (v ++ s.1) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r₁ / 4 := by
    intro s
    have hs : s.1.length = L := s.2
    obtain ⟨su, hsu_sv, hmnsu⟩ := sub_of_le_mn (t := sv) s.1 (by omega)
    have hT0u : T0.sub (v ++ s.1) = some su := by rw [sub_append _ _ hsv]; exact hsu_sv
    have hmn_pre : ∀ k ≤ (v ++ s.1).length, ∀ s',
        T0.sub ((v ++ s.1).take k) = some s' → 2 ≤ s'.mn := by
      intro k hk s' hs'
      by_cases hkv : k ≤ v.length
      · have hpre : (v ++ s.1).take k <+: v := by
          rw [List.take_append_of_le_length hkv]; exact List.take_prefix _ _
        obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL hreach.1 hpre
        rw [hsp] at hs'; cases hs'; omega
      · have htake : (v ++ s.1).take k = v ++ s.1.take (k - v.length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        rw [htake, sub_append _ _ hsv] at hs'
        have hmn := mn_sub_le (s.1.take (k - v.length)) hs'
        have hlen : (s.1.take (k - v.length)).length ≤ L := by simp [hs]
        omega
    obtain ⟨su', hsu', hp_su⟩ := Bridge.prom_sub (v ++ s.1) (prom_promAt T0 st') hT0u hmn_pre
    have hmnsu' : b ≤ su'.mn := by have := mn_le_prom hp_su; omega
    have hnb_u : NotBelowOv ov (v ++ s.1) :=
      notBelowOv_append_shell_opt hL hnb hva hLv hovL hs
    obtain ⟨q, hq_tree, hq_eq⟩ := tf_isCritOccTree hd (fun a pa h => (hov a pa h).1)
      hnb_u hsu' hmnsu'
    have hbd := hSand q hq_tree
    rw [hq_eq] at hbd
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa [pN] using hbd
  rw [Metric.mem_ball, Metric.mem_ball, dist_pi_lt_iff hr₁, dist_pi_lt_iff hr₁]
  constructor
  · intro s
    rw [dist_eq_norm]
    exact lt_trans (hcoord0 s) (by linarith)
  · intro s
    rw [dist_eq_norm]
    have hs : s.1.length = L := s.2
    by_cases hov_u : ∃ a pa, ov = some (a, pa) ∧ v ++ s.1 = a
    · rcases hov_u with ⟨a, pa, rfl, hua⟩
      have hpa : pa = pN n := (hov a pa rfl).1
      subst hpa
      rw [hua, z4f_self_ov]
      simp [neut, hr₁]
    · have hva_u : ∀ a pa, ov = some (a, pa) → v ++ s.1 ≠ a := by
        intro a pa hEq hua
        exact hov_u ⟨a, pa, hEq, hua⟩
      by_cases hreg_u : v ++ s.1 ∈ regRootsT0 L b T0
      · have hreach_u := isReached_child hL hreach hlt hs hreg_u
        have hnb_u := notBelowOv_append_shell_opt hL hnb hva hLv hovL hs
        have hz5 := hZ5_at (v ++ s.1) hreg_u hreach_u hnb_u
        have hz3 := z3_child_sum_le (b := b) hd hlam0 (by linarith only [hlam0, hσlam] : σ / 2 ≤ 4 * lam)
          T0 Ostar mult isWit θ hTh hs hlt
        have hdiff_lt :
            ‖z4f L b T0 stopped st' ov σs w (v ++ s.1) -
              (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)‖ < r₁ / 4 := by
          calc ‖z4f L b T0 stopped st' ov σs w (v ++ s.1) -
                (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)‖
              ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
                  ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => v ++ s.1 <+: y),
                    dpow n ((1 - (σ / 2) / 4) * ((y.length - (v ++ s.1).length : ℕ) : ℝ)) := hz5
            _ ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
                  (2 * ((n + 1 : ℕ) : ℝ) ^ L) := by
                gcongr
            _ < r₁ / 4 := hKb
        calc ‖z4f L b T0 stopped st' ov σs w (v ++ s.1) - neut n L s‖
            = ‖(z4f L b T0 stopped st' ov σs w (v ++ s.1) -
                  (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)) +
                ((tf (promAt T0 st') σs ov (v ++ s.1) : ℂ) - ((pN n : ℝ) : ℂ))‖ := by
              simp [neut]
          _ ≤ ‖z4f L b T0 stopped st' ov σs w (v ++ s.1) -
                  (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)‖ +
                ‖(tf (promAt T0 st') σs ov (v ++ s.1) : ℂ) - ((pN n : ℝ) : ℂ)‖ :=
              norm_add_le _ _
          _ < r₁ / 4 + r₁ / 4 := add_lt_add hdiff_lt (hcoord0 s)
          _ < r₁ := by linarith
      · rw [z4f_eq_f0_of_nonreg_child hL hb hreach hlt hs hreg_u hva_u]
        exact lt_trans (hcoord0 s) (by linarith)

/-- Downward induction core for `(Z7)` second bound (`proof/shortening.md:81–87`). -/
private lemma z7_second_ind {n L b : ℕ} (hd : 2 ≤ n + 1) (hL1 : 1 ≤ L) (hb2 : 2 ≤ b)
    (hK1r : IfK1OfReal n) (hLayout : IfLayoutPiecesOK n)
    {lam σ r₁ M τ C₁ C_last Kb K2 C : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam0 : 0 < lam) (hσlam : σ ≤ 4 * lam)
    (hr₁ : 0 < r₁) (hM0 : 0 ≤ M) (hτ : 0 < τ) (hC₁0 : 0 ≤ C₁) (hC_last0 : 0 ≤ C_last)
    (hKb0 : 0 ≤ Kb) (hK20 : 0 ≤ K2) (hC0 : 0 ≤ C)
    (hC₁_le_C : C₁ ≤ C) (hC₁_le_Clast : C₁ ≤ C_last)
    (hBlast_le_Clast : ((n + 1 : ℕ) : ℝ) ^ Blast L b ≤ C_last)
    (hK2_def : K2 = (1 + τ) * M * (2 * Kb) * C_last * ((n + 1 : ℕ) : ℝ) ^ (2 * L))
    (h2K2_le_C : 2 * K2 ≤ C)
    (hKb_def : Kb = |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0|)
    (hhalf_bd : dpow n ((3 * σ / 4) * (L : ℝ)) ≤ 1 / 2)
    (hstep_mult : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hKb_lt : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
      (2 * ((n + 1 : ℕ) : ℝ) ^ L) < r₁ / 4)
    (hSand : ∀ q' : Pos n → ℝ, SCAng.IsCritOccTree (n + 1) b q' →
      |q' [] - 1 / ((n + 1 : ℕ) : ℝ)| < r₁ / 4)
    (hfullV_diff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (Metric.ball (neut n L) r₁))
    (hfullV_lip : ∀ x ∈ Metric.ball (neut n L) r₁, ∀ y ∈ Metric.ball (neut n L) r₁,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖)
    (hD2 : ∀ z ∈ Metric.ball (neut n L) r₁,
      ‖iteratedFDeriv ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) z‖ ≤ M)
    {T0 : PTree n} (hBal : Balanced 4 T0)
    {Ostar : Finset ℕ} {mult : ℕ → ℕ} {isWit : Pos n → ℕ → Prop} {θ : Pos n → ℝ}
    (hTh : ThOK θ) {st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    (hov : OvOK L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) ov)
    {q : Pos n}
    (hq : q ∈ leaves (shortAt b T0
      (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)))
    {w : ℂ} (hw : ‖w‖ ≤ 1 + τ)
    (hZ5_st : ∀ (st' : Pos n → Bool), ∀ u ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u →
      NotBelowOv ov u →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          st' ov σs w u - (tf (promAt T0 st') σs ov u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
            (fun y => u <+: y),
            dpow n ((1 - (σ / 2) / 4) * ((y.length - u.length : ℕ) : ℝ)))
    (hZ7_st : ∀ u ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u →
      NotBelowOv ov u → u <+: q →
      ‖nablaQ (fun st' => z4f L b T0
          (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          st' ov σs w u) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov u : ℂ)) st q‖ ≤
          C₁ * dpow n ((1 - σ / 2) * (unionLenFrom u [q] : ℝ))) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → NotBelowOv ov v → v <+: q →
      ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
          (tf (promAt T0 st') σs ov v : ℂ)) st q‖ ≤
        C * ∑ y ∈ S.filter (fun y => v <+: y),
          dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
  intro W stopped S
  have hovL : ∀ a pa, ov = some (a, pa) → L ∣ a.length := by
    intro a pa hEq
    rcases (hov a pa hEq).2 with ⟨m, -, hm, -⟩
    exact ⟨m, by rw [hm, mul_comm]⟩
  have hzero_ov_child : ∀ (v : Pos n) (sv : PTree n) (s : ShellIx n L) (a : Pos n) (pa : ℝ),
      v ∈ regRootsT0 L b T0 → T0.sub v = some sv → L + b + 2 ≤ sv.mn →
      v ++ s.1 = a →
      ∀ st' : Pos n → Bool,
        z4f L b T0 stopped st' (some (a, pa)) σs w (v ++ s.1) -
          (tf (promAt T0 st') σs (some (a, pa)) (v ++ s.1) : ℂ) = 0 := by
    intro v sv s a pa hv_reg hsv hmnv hua st'
    obtain ⟨su, hsu_sv, _⟩ := sub_of_le_mn (t := sv) s.1 (by simp [s.2]; omega)
    have hT0u : T0.sub (v ++ s.1) = some su := by rw [sub_append _ _ hsv]; exact hsu_sv
    have hmn_pre : ∀ k ≤ (v ++ s.1).length, ∀ s',
        T0.sub ((v ++ s.1).take k) = some s' → 2 ≤ s'.mn := by
      intro k hk s' hs'
      by_cases hkv : k ≤ v.length
      · have hpre : (v ++ s.1).take k <+: v := by
          rw [List.take_append_of_le_length hkv]; exact List.take_prefix _ _
        obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL1 hv_reg hpre
        rw [hsp] at hs'; cases hs'; omega
      · have htake : (v ++ s.1).take k = v ++ s.1.take (k - v.length) := by
          rw [List.take_append, List.take_of_length_le (by omega : v.length ≤ k)]
        rw [htake, sub_append _ _ hsv] at hs'
        have hmn := mn_sub_le (s.1.take (k - v.length)) hs'
        have hlen' : (s.1.take (k - v.length)).length ≤ L := by simp [s.2]
        omega
    obtain ⟨su', hsu', -⟩ := Bridge.prom_sub (v ++ s.1) (prom_promAt T0 st') hT0u hmn_pre
    rw [hua] at hsu' ⊢
    rw [z4f_self_ov, tf, tvO_self_of_sub hsu', sub_self]
  intro v hv_reg hv_reach hv_nb hv_q
  induction hlen : T0.mx - v.length using Nat.strong_induction_on generalizing v with
  | _ d_ind ih =>
    -- Case 1: `v ∈ S` (stopped) — directly from `Z7FirstStmt`
    by_cases hvS : v ∈ S
    · have hz7 := hZ7_st v hv_reg hv_reach hv_nb hv_q
      have htri :
          ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
              (tf (promAt T0 st') σs ov v : ℂ)) st q‖ ≤
            ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v) st q‖ +
              ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov v : ℂ)) st q‖ := by
        have hEq :
            nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
                (tf (promAt T0 st') σs ov v : ℂ)) st q =
            nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v) st q -
              nablaQ (fun st' => (tf (promAt T0 st') σs ov v : ℂ)) st q := by
          unfold nablaQ; ring
        rw [hEq]
        exact norm_sub_le _ _
      have hv_in : v ∈ S.filter (fun y => v <+: y) :=
        Finset.mem_filter.mpr ⟨hvS, List.prefix_refl v⟩
      have hterm_le :
          dpow n ((1 - σ / 2) * (unionLenFrom v [q] : ℝ)) ≤
            ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
        calc dpow n ((1 - σ / 2) * (unionLenFrom v [q] : ℝ))
            ≤ dpow n ((1 - σ) * (unionLenFrom v [q] : ℝ)) := by
              apply dpow_anti
              have hnn : (0 : ℝ) ≤ (unionLenFrom v [q] : ℝ) := Nat.cast_nonneg _
              nlinarith only [hσ0, hnn]
          _ = dpow n ((1 - σ) * (unionLenFrom v [q, v] : ℝ)) := by rw [unionLenFrom_self]
          _ ≤ ∑ y ∈ S.filter (fun y => v <+: y),
                dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
              Finset.single_le_sum
                (f := fun y => dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)))
                (fun _ _ => dpow_nonneg n _) hv_in
      calc ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
              (tf (promAt T0 st') σs ov v : ℂ)) st q‖
          ≤ C₁ * dpow n ((1 - σ / 2) * (unionLenFrom v [q] : ℝ)) := le_trans htri hz7
        _ ≤ C * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
            mul_le_mul hC₁_le_C hterm_le (dpow_nonneg n _) hC0
    -- Case 2: `ov = some (v, pa)` — both `z4f` and `f^0` equal `pa`, so difference is 0
    by_cases hv_ov : ∃ a pa, ov = some (a, pa) ∧ v = a
    · rcases hv_ov with ⟨a, pa, rfl, rfl⟩
      obtain ⟨sv, hsv, _⟩ := regRootsT0_sub hL1 hv_reg
      have hmn_pre : ∀ k ≤ v.length, ∀ s', T0.sub (v.take k) = some s' → 2 ≤ s'.mn := by
        intro k _ s' hs'
        obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL1 hv_reg (List.take_prefix k v)
        rw [hsp] at hs'; cases hs'; omega
      have hzero : ∀ st' : Pos n → Bool,
          z4f L b T0 stopped st' (some (v, pa)) σs w v -
            (tf (promAt T0 st') σs (some (v, pa)) v : ℂ) = 0 := by
        intro st'
        obtain ⟨sv', hsv', -⟩ := Bridge.prom_sub v (prom_promAt T0 st') hsv hmn_pre
        rw [z4f_self_ov, tf, tvO_self_of_sub hsv', sub_self]
      have hnq : nablaQ (fun st' => z4f L b T0 stopped st' (some (v, pa)) σs w v -
          (tf (promAt T0 st') σs (some (v, pa)) v : ℂ)) st q = 0 := by
        dsimp only [nablaQ]; rw [hzero, hzero, sub_self]
      rw [hnq, norm_zero]
      exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    -- Case 3: Continued regular root (`W v < θ v`, `v ≠ a`)
    have hva : ∀ a pa, ov = some (a, pa) → v ≠ a := fun a pa hEq hveq =>
      hv_ov ⟨a, pa, hEq, hveq⟩
    have hv_lt : W v < θ v := by
      by_contra hge
      push Not at hge
      exact hvS (mem_stopSet_iff.mpr ⟨hv_reg, hv_reach, hge⟩)
    have hv_isReg : isRegOf L b T0 stopped v = true :=
      isRegOf_of_reached_unstopped hv_reach hv_lt
    obtain ⟨sv, hsv, hmnv⟩ := regRootsT0_sub hL1 hv_reg
    have hLv : L ∣ v.length := regRootsT0_dvd_length hL1 hv_reg
    obtain ⟨sv', hsv', hmnsv'⟩ := shortAt_sub_of_reached_unstopped hL1 hv_reach hv_lt
    have hq_len_ge : L + b + 1 ≤ q.length - v.length := by
      have hdrop := mem_leaves_drop v (shortAt b T0 stopped) hq hv_q hsv'
      have hbd := (leaf_length_bounds sv' _ hdrop).1
      simp only [List.length_drop] at hbd
      omega
    have hq_len_gt : v.length + L < q.length := by omega
    let s₀_list : Pos n := (q.drop v.length).take L
    have hs₀_len : s₀_list.length = L := by
      simp only [s₀_list, List.length_take, List.length_drop]
      omega
    let s₀ : ShellIx n L := ⟨s₀_list, hs₀_len⟩
    have hvs₀_q : v ++ s₀.1 <+: q := by
      rcases hv_q with ⟨t, rfl⟩
      have hs₀_eq : s₀.1 = t.take L := by simp [s₀, s₀_list]
      rw [hs₀_eq]
      exact ⟨t.drop L, by rw [List.append_assoc, List.take_append_drop]⟩
    -- Define the four shell vectors for `st1` and `st0`
    let st1 := Function.update st q true
    let st0 := Function.update st q false
    let a0 : ShellIx n L → ℂ := fun s => (tf (promAt T0 st0) σs ov (v ++ s.1) : ℂ)
    let a1 : ShellIx n L → ℂ := fun s => (tf (promAt T0 st1) σs ov (v ++ s.1) : ℂ)
    let b0 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st0 ov σs w (v ++ s.1)
    let b1 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st1 ov σs w (v ++ s.1)
    let Ψ : (ShellIx n L → ℂ) → ℂ := fun x => fullV (𝕜 := ℂ) L (extV x)
    -- Express `D_v(st') = w * (Ψ(b(st')) - Ψ(a(st')))`
    have hDv : ∀ st' : Pos n → Bool,
        z4f L b T0 stopped st' ov σs w v - (tf (promAt T0 st') σs ov v : ℂ) =
          w * (Ψ (fun s : ShellIx n L => z4f L b T0 stopped st' ov σs w (v ++ s.1)) -
            Ψ (fun s : ShellIx n L => (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ))) := by
      intro st'
      rw [z4f_reg_unfold hL1 hv_isReg hva]
      have hf0 := fullV_tf_eq hK1r hL1 hb2 hLayout T0 st' σs ov v hv_reg hv_nb hva hovL
      rw [← hf0]
      dsimp only [Ψ]
      ring
    have hnabla_eq :
        nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
            (tf (promAt T0 st') σs ov v : ℂ)) st q =
          w * ((Ψ b1 - Ψ a1) - (Ψ b0 - Ψ a0)) := by
      dsimp only [nablaQ]
      rw [hDv st1, hDv st0]
      ring
    -- All four shell vectors lie in `Metric.ball (neut n L) r₁`
    have hball0 := shell_vecs_mem_ball hd hL1 hb2 hr₁ hlam0 hσlam hTh hov hv_reach hv_lt
      hv_nb hva hSand hKb_lt (hZ5_st st0)
    have hball1 := shell_vecs_mem_ball hd hL1 hb2 hr₁ hlam0 hσlam hTh hov hv_reach hv_lt
      hv_nb hva hSand hKb_lt (hZ5_st st1)
    have hmix := psi_mixed_diff_bound (dpow_nonneg n _) hM0 hfullV_diff hfullV_lip hD2
      hball0.1 hball1.1 hball0.2 hball1.2
    -- Off-path shell coordinates `s ≠ s₀` have zero `∇_q`
    have hst_agree : ∀ p, p ≠ q → st1 p = st0 p := fun p hp => by
      simp [st1, st0, Function.update_of_ne hp]
    have hoff : ∀ s : ShellIx n L, s ≠ s₀ → a1 s = a0 s ∧ b1 s = b0 s := by
      intro s hne
      have hnp : ¬ (v ++ s.1 <+: q) := by
        intro hpre
        apply hne
        apply Subtype.ext
        have h1 := drop_of_prefix_append hpre
        have h2 := drop_of_prefix_append hvs₀_q
        have htake1 : (q.drop v.length).take L = s.1 := by
          rw [h1, List.take_append_of_le_length (by rw [s.2]), List.take_of_length_le (by rw [s.2])]
        have htake2 : (q.drop v.length).take L = s₀.1 := by
          rw [h2, List.take_append_of_le_length (by rw [s₀.2]), List.take_of_length_le (by rw [s₀.2])]
        rw [← htake1, htake2]
      have hulen : (v ++ s.1).length < q.length := by simp [s.2]; exact hq_len_gt
      constructor
      · exact congrArg (fun r : ℝ => (r : ℂ))
          (tf_eq_of_sub_eq (sub_promAt_eq_of_off_path T0 st1 st0 q (v ++ s.1) (v ++ s.1)
            hst_agree hulen hnp (List.prefix_refl _)))
      · exact z4fAux_eq_of_off_path T0 stopped st1 st0 ov σs w q (v ++ s.1)
          hst_agree hulen hnp (T0.mx + 1) (v ++ s.1) (List.prefix_refl _)
    have hsum_delta :
        ∑ s : ShellIx n L, ‖((b1 - a1) - (b0 - a0)) s‖ = ‖((b1 - a1) - (b0 - a0)) s₀‖ := by
      rw [Finset.sum_eq_single s₀]
      · intro s _ hne
        obtain ⟨ha, hb⟩ := hoff s hne
        simp [Pi.sub_apply, ha, hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hnorm_a : ‖a1 - a0‖ = ‖a1 s₀ - a0 s₀‖ := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro s
        by_cases hs : s = s₀
        · subst hs; rfl
        · obtain ⟨ha, -⟩ := hoff s hs
          simp [Pi.sub_apply, ha]
      · exact norm_le_pi_norm (a1 - a0) s₀
    -- Bound Term 1 (`‖((b1 - a1) - (b0 - a0)) s₀‖`) using IH
    have hterm1_bd :
        ‖((b1 - a1) - (b0 - a0)) s₀‖ ≤
          C * ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
            dpow n ((1 - σ) * (unionLenFrom (v ++ s₀.1) [q, y] : ℝ)) := by
      by_cases hov_s0 : ∃ a pa, ov = some (a, pa) ∧ v ++ s₀.1 = a
      · rcases hov_s0 with ⟨a, pa, rfl, hua⟩
        have h0 := hzero_ov_child v sv s₀ a pa hv_reg hsv hmnv hua
        have hzero : ((b1 - a1) - (b0 - a0)) s₀ = 0 := by
          simp only [Pi.sub_apply, a0, a1, b0, b1, h0 st1, h0 st0, sub_self]
        rw [hzero, norm_zero]
        exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
      · have hva_s0 : ∀ a pa, ov = some (a, pa) → v ++ s₀.1 ≠ a :=
          fun a pa hEq hua => hov_s0 ⟨a, pa, hEq, hua⟩
        by_cases hreg_s0 : v ++ s₀.1 ∈ regRootsT0 L b T0
        · have hreach_s0 := isReached_child hL1 hv_reach hv_lt s₀.2 hreg_s0
          have hnb_s0 := notBelowOv_append_shell_opt hL1 hv_nb hva hLv hovL s₀.2
          have hmx_v := length_add_mx_sub_le v hsv
          have hmnmx := mn_le_mx sv
          have hlt_ind : T0.mx - (v ++ s₀.1).length < d_ind := by
            rw [← hlen]
            simp only [List.length_append, s₀.2]
            omega
          exact ih (T0.mx - (v ++ s₀.1).length) hlt_ind (v ++ s₀.1) hreg_s0 hreach_s0 hnb_s0
            hvs₀_q rfl
        · have hb1_eq := z4f_eq_f0_of_nonreg_child hL1 hb2 hv_reach hv_lt s₀.2 hreg_s0 hva_s0
            (st := st1) (σs := σs) (w := w)
          have hb0_eq := z4f_eq_f0_of_nonreg_child hL1 hb2 hv_reach hv_lt s₀.2 hreg_s0 hva_s0
            (st := st0) (σs := σs) (w := w)
          have hzero : ((b1 - a1) - (b0 - a0)) s₀ = 0 := by
            simp only [Pi.sub_apply, a0, a1, b0, b1]
            change z4f L b T0 (stoppedFn L b T0 W θ) st1 ov σs w (v ++ s₀.1) -
                (tf (promAt T0 st1) σs ov (v ++ s₀.1) : ℂ) -
              (z4f L b T0 (stoppedFn L b T0 W θ) st0 ov σs w (v ++ s₀.1) -
                (tf (promAt T0 st0) σs ov (v ++ s₀.1) : ℂ)) = 0
            rw [hb1_eq, hb0_eq, sub_self, sub_self, sub_self]
          rw [hzero, norm_zero]
          exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    -- Bound `‖a1 s₀ - a0 s₀‖ ≤ C_last * dpow n ((1 - σ / 2) * (q.length - (v.length + L)))`
    have ha_s0_bd :
        ‖a1 s₀ - a0 s₀‖ ≤
          C_last * dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) := by
      have hulen : (v ++ s₀.1).length = v.length + L := by simp [s₀.2]
      have huf : unionLenFrom (v ++ s₀.1) [q] = q.length - (v.length + L) := by
        rw [unionLenFrom_singleton, hulen]
      by_cases hreg_s0 : v ++ s₀.1 ∈ regRootsT0 L b T0
      · have hreach_s0 := isReached_child hL1 hv_reach hv_lt s₀.2 hreg_s0
        have hnb_s0 := notBelowOv_append_shell_opt hL1 hv_nb hva hLv hovL s₀.2
        have hz7_s0 := hZ7_st (v ++ s₀.1) hreg_s0 hreach_s0 hnb_s0 hvs₀_q
        rw [huf] at hz7_s0
        have ha_eq : a1 s₀ - a0 s₀ =
            nablaQ (fun st' => (tf (promAt T0 st') σs ov (v ++ s₀.1) : ℂ)) st q := rfl
        have hle1 : ‖a1 s₀ - a0 s₀‖ ≤
            ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w (v ++ s₀.1)) st q‖ +
              ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov (v ++ s₀.1) : ℂ)) st q‖ := by
          rw [ha_eq]
          exact le_add_of_nonneg_left (norm_nonneg _)
        calc ‖a1 s₀ - a0 s₀‖
            ≤ C₁ * dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) :=
              le_trans hle1 hz7_s0
          _ ≤ C_last * dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hC₁_le_Clast (dpow_nonneg n _)
      · have hdist : q.length - (v.length + L) ≤ Blast L b := by
          have := last_child_q_dist_le_Blast hL1 hBal hv_reach hv_lt s₀.2 hreg_s0 hq hvs₀_q
          rwa [hulen] at this
        have hmem1 := tf_mem01 hd (promAt T0 st1) σs ov (fun a pa h => (hov a pa h).1) (v ++ s₀.1)
        have hmem0 := tf_mem01 hd (promAt T0 st0) σs ov (fun a pa h => (hov a pa h).1) (v ++ s₀.1)
        have hnorm1 : ‖a1 s₀ - a0 s₀‖ ≤ 1 := by
          simp only [a1, a0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_le]
          constructor <;> linarith only [hmem1.1, hmem1.2, hmem0.1, hmem0.2]
        have hpow_ge1 : (1 : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) ^ Blast L b *
              dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) := by
          unfold dpow
          rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
          have hexp : 0 ≤ (Blast L b : ℝ) + -((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) := by
            have hcast : ((q.length - (v.length + L) : ℕ) : ℝ) ≤ (Blast L b : ℝ) := by
              exact_mod_cast hdist
            have hnn : (0 : ℝ) ≤ ((q.length - (v.length + L) : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith only [hcast, hnn, hσ0, hσ1]
          exact Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) hexp
        calc ‖a1 s₀ - a0 s₀‖ ≤ 1 := hnorm1
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ Blast L b *
                dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) := hpow_ge1
          _ ≤ C_last * dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hBlast_le_Clast (dpow_nonneg n _)
    -- Bound `∑ s, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)` via `hZ5_st` on each shell child `v ++ s.1`
    have hsum_d_bd :
        ∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖) ≤
          2 * Kb * ∑ s : ShellIx n L,
            ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
              dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hulen : (v ++ s.1).length = v.length + L := by simp [s.2]
      have hsingle : ∀ st' : Pos n → Bool,
          ‖z4f L b T0 stopped st' ov σs w (v ++ s.1) -
            (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)‖ ≤
          Kb * ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
            dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) := by
        intro st'
        by_cases hov_s : ∃ a pa, ov = some (a, pa) ∧ v ++ s.1 = a
        · rcases hov_s with ⟨a, pa, rfl, hua⟩
          rw [hzero_ov_child v sv s a pa hv_reg hsv hmnv hua st', norm_zero]
          exact mul_nonneg hKb0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
        · have hva_s : ∀ a pa, ov = some (a, pa) → v ++ s.1 ≠ a :=
            fun a pa hEq hua => hov_s ⟨a, pa, hEq, hua⟩
          by_cases hreg_s : v ++ s.1 ∈ regRootsT0 L b T0
          · have hreach_s := isReached_child hL1 hv_reach hv_lt s.2 hreg_s
            have hnb_s := notBelowOv_append_shell_opt hL1 hv_nb hva hLv hovL s.2
            have hz5 := hZ5_st st' (v ++ s.1) hreg_s hreach_s hnb_s
            have hsig : (1 - σ / 2 / 4) = (1 - σ / 8) := by ring
            simpa only [hulen, hsig, ← hKb_def] using hz5
          · have heq := z4f_eq_f0_of_nonreg_child hL1 hb2 hv_reach hv_lt s.2 hreg_s hva_s
              (st := st') (σs := σs) (w := w)
            change ‖z4f L b T0 (stoppedFn L b T0 W θ) st' ov σs w (v ++ s.1) -
              (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)‖ ≤ _
            rw [heq, sub_self, norm_zero]
            exact mul_nonneg hKb0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
      have h0 := hsingle st0
      have h1 := hsingle st1
      calc ‖(b0 - a0) s‖ + ‖(b1 - a1) s‖
          ≤ Kb * ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
              dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) +
            Kb * ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
              dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) := add_le_add h0 h1
        _ = 2 * Kb * ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
              dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) := by ring
    -- Combine Term 1
    have hT1_final :
        (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) * ‖((b1 - a1) - (b0 - a0)) s₀‖ ≤
          C * (1 / 2) * ∑ y ∈ S.filter (fun y => v <+: y),
            dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
      have hsub_S : S.filter (fun y => v ++ s₀.1 <+: y) ⊆ S.filter (fun y => v <+: y) := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, (List.prefix_append v s₀.1).trans hy.2⟩
      have hsum_step :
          dpow n ((1 - σ / 4) * (L : ℝ)) *
            ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
              dpow n ((1 - σ) * (unionLenFrom (v ++ s₀.1) [q, y] : ℝ)) ≤
          (1 / 2) * ∑ y ∈ S.filter (fun y => v <+: y),
            dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        calc ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
                dpow n ((1 - σ / 4) * (L : ℝ)) *
                  dpow n ((1 - σ) * (unionLenFrom (v ++ s₀.1) [q, y] : ℝ))
            = ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
                dpow n ((3 * σ / 4) * (L : ℝ)) *
                  dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hpre_y : v ++ s₀.1 <+: y := (Finset.mem_filter.mp hy).2
              have hustep := unionLenFrom_step hvs₀_q hpre_y
              rw [s₀.2] at hustep
              rw [← dpow_add, ← dpow_add]
              congr 1
              rw [hustep, Nat.cast_add]
              ring
          _ ≤ ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
                (1 / 2) * dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right hhalf_bd (dpow_nonneg n _)
          _ ≤ ∑ y ∈ S.filter (fun y => v <+: y),
                (1 / 2) * dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_S
                (fun _ _ _ => mul_nonneg (by norm_num) (dpow_nonneg n _))
      calc (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) * ‖((b1 - a1) - (b0 - a0)) s₀‖
          ≤ dpow n ((1 - σ / 4) * (L : ℝ)) *
              (C * ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
                dpow n ((1 - σ) * (unionLenFrom (v ++ s₀.1) [q, y] : ℝ))) :=
            mul_le_mul hstep_mult hterm1_bd (norm_nonneg _) (dpow_nonneg n _)
        _ = C * (dpow n ((1 - σ / 4) * (L : ℝ)) *
              ∑ y ∈ S.filter (fun y => v ++ s₀.1 <+: y),
                dpow n ((1 - σ) * (unionLenFrom (v ++ s₀.1) [q, y] : ℝ))) := by ring
        _ ≤ C * ((1 / 2) * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_step hC0
        _ = C * (1 / 2) * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by ring
    -- Combine Term 2
    have hT2_final :
        (1 + τ) * (M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖) ≤
          K2 * ∑ y ∈ S.filter (fun y => v <+: y),
            dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
      have hdisj_shell : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ShellIx n L)) :
          Set (ShellIx n L)) (fun s : ShellIx n L => S.filter (fun y => v ++ s.1 <+: y)) := by
        intro s₁ _ s₂ _ hne
        show Disjoint (S.filter (fun y => v ++ s₁.1 <+: y)) (S.filter (fun y => v ++ s₂.1 <+: y))
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        have h1 := drop_of_prefix_append (Finset.mem_filter.mp hy₁).2
        have h2 := drop_of_prefix_append (Finset.mem_filter.mp hy₂).2
        apply hne
        apply Subtype.ext
        have ht1 : (y.drop v.length).take L = s₁.1 := by
          rw [h1, List.take_append_of_le_length (by rw [s₁.2]), List.take_of_length_le (by rw [s₁.2])]
        have ht2 : (y.drop v.length).take L = s₂.1 := by
          rw [h2, List.take_append_of_le_length (by rw [s₂.2]), List.take_of_length_le (by rw [s₂.2])]
        rw [← ht1, ht2]
      have hsub_union :
          (Finset.univ : Finset (ShellIx n L)).biUnion (fun s => S.filter (fun y => v ++ s.1 <+: y)) ⊆
            S.filter (fun y => v <+: y) := by
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hy ⊢
        rcases hy with ⟨s, hyS, hpre⟩
        exact ⟨hyS, (List.prefix_append v s.1).trans hpre⟩
      have hprod_sum :
          (∑ s : ShellIx n L, ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
            dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ))) *
          dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) ≤
          ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
            ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
        rw [← Finset.sum_biUnion hdisj_shell, Finset.sum_mul, Finset.mul_sum]
        calc ∑ y ∈ (Finset.univ : Finset (ShellIx n L)).biUnion
                (fun s => S.filter (fun y => v ++ s.1 <+: y)),
                dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) *
                  dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ))
            ≤ ∑ y ∈ (Finset.univ : Finset (ShellIx n L)).biUnion
                (fun s => S.filter (fun y => v ++ s.1 <+: y)),
                ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                  dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
              refine Finset.sum_le_sum fun y hy => ?_
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hy
              rcases hy with ⟨s, _, hpre_y⟩
              have hy_len : v.length + L ≤ y.length := by
                have := hpre_y.length_le; simpa [s.2] using this
              have hU_le : unionLenFrom v [q, y] ≤
                  (q.length - (v.length + L)) + (y.length - (v.length + L)) + 2 * L := by
                have h1 := unionLenFrom_pair_le v q y
                omega
              have hU_cast : (unionLenFrom v [q, y] : ℝ) ≤
                  ((q.length - (v.length + L) : ℕ) : ℝ) + ((y.length - (v.length + L) : ℕ) : ℝ) +
                    ((2 * L : ℕ) : ℝ) := by exact_mod_cast hU_le
              have hstep1 :
                  dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) ≤
                  dpow n ((1 - σ / 2) * ((y.length - (v.length + L) : ℕ) : ℝ)) := by
                apply dpow_anti
                have hnn : (0 : ℝ) ≤ ((y.length - (v.length + L) : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith only [hσ0, hnn]
              calc dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) *
                    dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ))
                  ≤ dpow n ((1 - σ / 2) * ((y.length - (v.length + L) : ℕ) : ℝ)) *
                      dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right hstep1 (dpow_nonneg n _)
                _ = dpow n ((1 - σ / 2) *
                      (((q.length - (v.length + L) : ℕ) : ℝ) +
                        ((y.length - (v.length + L) : ℕ) : ℝ))) := by
                    rw [← dpow_add]; congr 1; ring
                _ ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                      dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
                    unfold dpow
                    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
                    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) ?_
                    have hU0 : (0 : ℝ) ≤ (unionLenFrom v [q, y] : ℝ) := Nat.cast_nonneg _
                    have h2L : (0 : ℝ) ≤ ((2 * L : ℕ) : ℝ) := Nat.cast_nonneg _
                    nlinarith only [hU_cast, hU0, h2L, hσ0, hσ1]
          _ ≤ ∑ y ∈ S.filter (fun y => v <+: y),
                ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                  dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_union
                (fun _ _ _ => mul_nonneg (by positivity) (dpow_nonneg n _))
      have h1τ : 0 ≤ 1 + τ := by linarith only [hτ]
      have hsum_d0 : 0 ≤ ∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsum_rhs0 : 0 ≤ 2 * Kb * ∑ s : ShellIx n L,
          ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
            dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
      rw [hnorm_a]
      calc (1 + τ) * (M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 s₀ - a0 s₀‖)
          ≤ (1 + τ) * (M * (2 * Kb * ∑ s : ShellIx n L,
              ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
                dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ))) *
              (C_last * dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hsum_d_bd hM0) ha_s0_bd
                (norm_nonneg _) (mul_nonneg hM0 hsum_rhs0))
              h1τ
        _ = (1 + τ) * M * (2 * Kb) * C_last *
              ((∑ s : ShellIx n L, ∑ y ∈ S.filter (fun y => v ++ s.1 <+: y),
                  dpow n ((1 - σ / 8) * ((y.length - (v.length + L) : ℕ) : ℝ))) *
                dpow n ((1 - σ / 2) * ((q.length - (v.length + L) : ℕ) : ℝ))) := by ring
        _ ≤ (1 + τ) * M * (2 * Kb) * C_last *
              (((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                ∑ y ∈ S.filter (fun y => v <+: y),
                  dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_sum (by positivity)
        _ = K2 * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
            rw [hK2_def]; ring
    -- Final assembly
    have hsum0 : 0 ≤ ∑ y ∈ S.filter (fun y => v <+: y),
        dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
      Finset.sum_nonneg fun _ _ => dpow_nonneg n _
    rw [hnabla_eq, norm_mul]
    calc ‖w‖ * ‖(Ψ b1 - Ψ a1) - (Ψ b0 - Ψ a0)‖
        ≤ (1 + τ) * (dpow n ((1 - σ / 8) * (L : ℝ)) *
              ∑ s : ShellIx n L, ‖((b1 - a1) - (b0 - a0)) s‖ +
            M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖) :=
          mul_le_mul hw hmix (norm_nonneg _) (by linarith only [hτ])
      _ = (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) * ‖((b1 - a1) - (b0 - a0)) s₀‖ +
            (1 + τ) * (M * (∑ s : ShellIx n L, (‖(b0 - a0) s‖ + ‖(b1 - a1) s‖)) * ‖a1 - a0‖) := by
          rw [hsum_delta]; ring
      _ ≤ C * (1 / 2) * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) +
            K2 * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
          add_le_add hT1_final hT2_final
      _ = (C * (1 / 2) + K2) * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by ring
      _ ≤ C * ∑ y ∈ S.filter (fun y => v <+: y),
              dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [h2K2_le_C]) hsum0

/-- Second mixed-difference bound of `(Z7)` for `∇_q (f_v - f^0_v)` (`proof/shortening.md:81`). -/
theorem z7_second_proof (n : ℕ) :
    Z5DiskStmt n → PsiDerivNeutStmt n → Z7FirstStmt n → Z7SecondStmt n := by
  intro hZ5 hPsi hZ7F hd hK1h hK1r hLayout lam σ hσ0 hσ1 hσlam hlam1
  have hlam0 : 0 < lam := by linarith
  have hσ'0 : 0 < σ / 2 := by linarith
  have hσ'1 : σ / 2 < 1 := by linarith
  have hσ'lam : σ / 2 ≤ 4 * lam := by linarith
  obtain ⟨L₀_K1, hL₀_K1, hK1_L⟩ := hK1h (1 / 2) (by norm_num)
  obtain ⟨L₀_psi, hL₀_psi, hPsi_L⟩ := hPsi hd hK1h σ hσ0
  obtain ⟨L₀_z5, hL₀_z5, hZ5_L⟩ :=
    hZ5 hd hK1h hK1r hLayout lam (σ / 2) hσ'0 hσ'1 hσ'lam hlam1
  obtain ⟨L₀_z7, hL₀_z7, hZ7_L⟩ :=
    hZ7F hd hK1h hK1r hLayout lam (σ / 2) hσ'0 hσ'1 hσ'lam hlam1
  obtain ⟨L₀_half, hL₀_half⟩ := exists_nat_ge (4 / (3 * σ))
  let L₀ := max 1 (max L₀_K1 (max L₀_psi (max L₀_z5 (max L₀_z7 L₀_half))))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_K1 : L₀_K1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_psi : L₀_psi ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_z5 : L₀_z5 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hL_z7 : L₀_z7 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hL_half : L₀_half ≤ L :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hhalf_bd : dpow n ((3 * σ / 4) * (L : ℝ)) ≤ 1 / 2 := by
    have hLreal : 4 / (3 * σ) ≤ (L : ℝ) := le_trans hL₀_half (by exact_mod_cast hL_half)
    have hexp : 1 ≤ (3 * σ / 4) * (L : ℝ) := by
      have h3σ : 0 < 3 * σ := by linarith
      have := (div_le_iff₀ h3σ).mp hLreal
      linarith
    have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    have hpow : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ ((3 * σ / 4) * (L : ℝ)) := by
      calc (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := hd2
        _ = ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ ((3 * σ / 4) * (L : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    unfold dpow
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    calc (((n + 1 : ℕ) : ℝ) ^ ((3 * σ / 4) * (L : ℝ)))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hpow
      _ = 1 / 2 := by norm_num
  obtain ⟨r_K1, M, hr_K1, hM0, -, -, ⟨_, hfullV_D2_K1⟩, -⟩ := hK1_L L hL_K1
  obtain ⟨r₁, hr₁, hr₁_le, hfullV_diff_r1, hfullV_lip⟩ := hPsi_L L hL_psi r_K1 hr_K1
  obtain ⟨_, _, b₀_z5, hb₀_z5, hZ5_b⟩ := hZ5_L L hL_z5
  obtain ⟨b₀_z7, hb₀_z7, hZ7_b⟩ := hZ7_L L hL_z7
  obtain ⟨h₀_sand, _, hSand_b⟩ := SCAng.critSSMGen_sandwich hd (r₁ / 4) (by positivity)
  obtain ⟨Cw, hCw0, hWidth⟩ := SCAng.sand_width hd
  obtain ⟨b₀_w, hb₀_w⟩ := exists_nat_gt
    ((Cw * (2 * ((n + 1 : ℕ) : ℝ) ^ L) / (r₁ / 4)) ^ 2)
  let b₀ := max 2 (max b₀_z5 (max b₀_z7 (max h₀_sand (b₀_w + 1))))
  refine ⟨b₀, le_max_left _ _, fun b hb => ?_⟩
  have hb2 : 2 ≤ b := le_trans (le_max_left _ _) hb
  have hb_z5 : b₀_z5 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb_z7 : b₀_z7 ≤ b :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hb_sand : h₀_sand ≤ b :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hb
  have hb_w : b₀_w + 1 ≤ b :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hb
  obtain ⟨τ_z5, hτ_z5, hZ5_all⟩ := hZ5_b b hb_z5
  obtain ⟨τ_z7, C₁, hτ_z7, hC₁0, hZ7_all⟩ := hZ7_b b hb_z7
  have hd_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hpow_step_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) :=
    Real.one_lt_rpow hd_gt1 (by positivity)
  let τ_step : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1
  have hτ_step : 0 < τ_step := by dsimp only [τ_step]; linarith
  let τ : ℝ := min τ_z5 (min τ_z7 τ_step)
  have hτ : 0 < τ := lt_min hτ_z5 (lt_min hτ_z7 hτ_step)
  have hτ_le_z5 : τ ≤ τ_z5 := min_le_left _ _
  have hτ_le_z7 : τ ≤ τ_z7 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ_le_step : τ ≤ τ_step := le_trans (min_le_right _ _) (min_le_right _ _)
  have hstep_mult :
      (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)) := by
    have h1 : 1 + τ ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) := by
      dsimp only [τ_step] at hτ_le_step; linarith
    calc (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ))
        ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) * dpow n ((1 - σ / 8) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (dpow_nonneg n _)
      _ = dpow n ((1 - σ / 4) * (L : ℝ)) := by
          unfold dpow
          rw [← Real.rpow_add (by positivity)]
          congr 1; ring
  have hKb_lt : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
      (2 * ((n + 1 : ℕ) : ℝ) ^ L) < r₁ / 4 := by
    have hb1 : 1 ≤ b := by omega
    have hw := hWidth b hb1
    have hsq_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hb1)
    have hlt_sq : (Cw * (2 * ((n + 1 : ℕ) : ℝ) ^ L) / (r₁ / 4)) ^ 2 < (b : ℝ) := by
      have hbw_r : (b₀_w : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : b₀_w < b)
      linarith
    have hlt_rt : Cw * (2 * ((n + 1 : ℕ) : ℝ) ^ L) / (r₁ / 4) < Real.sqrt (b : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Cw * (2 * ((n + 1 : ℕ) : ℝ) ^ L) / (r₁ / 4))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    have hlt_mul : Cw * (2 * ((n + 1 : ℕ) : ℝ) ^ L) < (r₁ / 4) * Real.sqrt (b : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < r₁ / 4)).mp hlt_rt
      linarith
    calc |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
            (2 * ((n + 1 : ℕ) : ℝ) ^ L)
        ≤ (Cw / Real.sqrt (b : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = (Cw * (2 * ((n + 1 : ℕ) : ℝ) ^ L)) / Real.sqrt (b : ℝ) := by ring
      _ < r₁ / 4 := by rw [div_lt_iff₀ hsq_pos]; linarith
  let C_last : ℝ := max C₁ (((n + 1 : ℕ) : ℝ) ^ Blast L b)
  have hC_last0 : 0 ≤ C_last := le_trans hC₁0 (le_max_left _ _)
  let Kb : ℝ := |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0|
  have hKb0 : 0 ≤ Kb := abs_nonneg _
  let K2 : ℝ := (1 + τ) * M * (2 * Kb) * C_last * ((n + 1 : ℕ) : ℝ) ^ (2 * L)
  have hK20 : 0 ≤ K2 := by positivity
  let C : ℝ := max C₁ (2 * K2)
  have hC0 : 0 ≤ C := le_trans hC₁0 (le_max_left _ _)
  refine ⟨τ, C, hτ, hC0, fun T0 hBal Ostar mult isWit θ hTh hMult st σs ov hov q hq w hw => ?_⟩
  exact z7_second_ind hd hL1 hb2 hK1r hLayout hσ0 hσ1 hlam0 hσlam hr₁ hM0 hτ hC₁0 hC_last0 hKb0
    hK20 hC0 (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) rfl (le_max_right _ _) rfl
    hhalf_bd hstep_mult hKb_lt (fun q' hq' => hSand_b b hb_sand q' hq') hfullV_diff_r1 hfullV_lip
    (fun z hz => hfullV_D2_K1 2 le_rfl z (Metric.ball_subset_ball hr₁_le hz)) hBal hTh hov hq hw
    (fun st' u hu hru hnu =>
      ((hZ5_all T0 hBal Ostar mult isWit θ hTh hMult st' σs ov hov).2 w (by linarith)).1
        u hu hru hnu)
    (fun u hu hru hnu huq =>
      hZ7_all T0 hBal Ostar mult isWit θ hTh hMult st σs ov hov q hq w (by linarith)
        u hu hru hnu huq)

end CritFPTAS.SCShort
