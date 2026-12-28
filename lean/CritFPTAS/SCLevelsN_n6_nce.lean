import CritFPTAS.SCLevelsStmts

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

private def pathOfList {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hc : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) : G.Path a b := by
  have hne : L ≠ [] := by
    rintro rfl
    simp at ha
  have e1 : L.head hne = a := by
    rw [List.head?_eq_some_head hne] at ha
    exact Option.some.inj ha
  have e2 : L.getLast hne = b := by
    rw [List.getLast?_eq_some_getLast hne] at hb
    exact Option.some.inj hb
  refine ⟨(SimpleGraph.Walk.ofSupport L hne hc).copy e1 e2, ?_⟩
  apply SimpleGraph.Walk.IsPath.mk'
  simpa only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport] using hnd

private lemma pathOfList_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hc : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    (pathOfList hnd hc ha hb : G.Walk a b).support = L := by
  simp [pathOfList, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]

private lemma pathOfList_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hc : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    (pathOfList hnd hc ha hb : G.Walk a b).length = L.length - 1 := by
  simp [pathOfList, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]

private lemma isPath_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Set V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hps : ∀ x ∈ p.support, x ∈ s) : (p.induce s hps).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_induce]
  exact List.Nodup.pmap (fun a _ b _ hab => congrArg Subtype.val hab) hp.support_nodup

private lemma walk_eq_of_acyclic_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Set V} (hG : (G.induce s).IsAcyclic) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hps : ∀ x ∈ p.support, x ∈ s)
    (hqs : ∀ x ∈ q.support, x ∈ s) : p = q := by
  let u' : s := ⟨u, hps u p.start_mem_support⟩
  let v' : s := ⟨v, hps v p.end_mem_support⟩
  let P : (G.induce s).Path u' v' := ⟨p.induce s hps, isPath_induce hp hps⟩
  let Q : (G.induce s).Path u' v' := ⟨q.induce s hqs, isPath_induce hq hqs⟩
  have hPQ : P = Q := (hG.subsingleton_path u' v').elim P Q
  have hval := congrArg Subtype.val hPQ
  have hmap := congrArg
    (fun w : (G.induce s).Walk u' v' => w.map (SimpleGraph.Embedding.induce s).toHom) hval
  simp only [P, Q, SimpleGraph.Walk.map_induce] at hmap
  change p = q at hmap
  exact hmap

private lemma mem_or_snd_of_acyclic_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Set V} (hG : (G.induce s).IsAcyclic) {u v z : V}
    {p : G.Walk u z} {q : G.Walk v z} {r : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hps : ∀ x ∈ p.support, x ∈ s) (hqs : ∀ x ∈ q.support, x ∈ s)
    (hrs : ∀ x ∈ r.support, x ∈ s) : u ∈ q.support ∨ p.snd = r.snd := by
  cases r with
  | nil => exact Or.inl q.start_mem_support
  | @cons u w v h r =>
      let q0 : G.Path w z := (r.append q).toPath
      have hq0s : ∀ x ∈ (q0 : G.Walk w z).support, x ∈ s := by
        intro x hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support (r.append q) hx
        rw [SimpleGraph.Walk.mem_support_append_iff] at hx'
        rcases hx' with hxr | hxq
        · exact hrs x (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hxr)
        · exact hqs x hxq
      by_cases hu : u ∈ (q0 : G.Walk w z).support
      · left
        have hu' := SimpleGraph.Walk.support_toPath_subset_support (r.append q) hu
        rw [SimpleGraph.Walk.mem_support_append_iff] at hu'
        rcases hu' with hur | huq
        · have hnd := hr.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 hur).elim
        · exact huq
      · right
        have hcons : ((q0 : G.Walk w z).cons h).IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff h (q0 : G.Walk w z)).2 ⟨q0.property, hu⟩
        have hconsS : ∀ x ∈ ((q0 : G.Walk w z).cons h).support, x ∈ s := by
          intro x hx
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hrs _ (by simp)
          · exact hq0s x hx
        have heq := walk_eq_of_acyclic_induce hG hp hcons hps hconsS
        rw [heq]
        simp

private lemma pathOfList_snd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hc : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) (hL : 1 < L.length) :
    (pathOfList hnd hc ha hb : G.Walk a b).snd = L[1] := by
  have hnil : ¬(pathOfList hnd hc ha hb : G.Walk a b).Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length, pathOfList_length]
    omega
  rw [SimpleGraph.Walk.snd_eq_support_getElem_one hnil]
  simp only [pathOfList_support]

private lemma aOf_le_of_test {p : ℕ → Prop} {r : ℕ} (hr : 1 ≤ r) (hp : p r) :
    SC.Phi.Geo3.aOf p ≤ (r : ℕ∞) := by
  classical
  unfold SC.Phi.Geo3.aOf
  split_ifs with hex
  · exact_mod_cast Nat.find_min' hex ⟨hr, hp⟩
  · exact (hex ⟨r, hr, hp⟩).elim

private lemma no_common_endpoint_of_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ → V} {N : ℕ}
    (hbb : IsBackbone G v N) {h i j : ℕ} (hh : 0 < h) (hji : j < i)
    (hi : i ≤ N) (hj : j ≤ N)
    (hMi : (((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i))
    {A B : List V} (hA : A ∈ arms G v i h) (hB : B ∈ arms G v j h) :
    A.getLast? ≠ B.getLast? := by
  rw [mem_arms] at hA hB
  obtain ⟨⟨hAh, hAnd, hAch, hAfor⟩, hAlen⟩ := hA
  obtain ⟨⟨hBh, hBnd, hBch, hBfor⟩, hBlen⟩ := hB
  intro hcommon
  have hAne : A ≠ [] := by
    rintro rfl
    simp at hAh
  have hBne : B ≠ [] := by
    rintro rfl
    simp at hBh
  let z := A.getLast hAne
  have hzA : A.getLast? = some z := List.getLast?_eq_some_getLast hAne
  have hzB : B.getLast? = some z := by
    rw [← hcommon]
    exact hzA
  let pA : G.Path (v i) z := pathOfList hAnd hAch hAh hzA
  let pB : G.Path (v j) z := pathOfList hBnd hBch hBh hzB
  have hpAlen : (pA : G.Walk (v i) z).length = h := by
    simp [pA, pathOfList_length, hAlen]
  have hpBlen : (pB : G.Walk (v j) z).length = h := by
    simp [pB, pathOfList_length, hBlen]
  let R : List V := (List.range (i - j + 1)).map (fun k => v (i - k))
  have hRlen : R.length = i - j + 1 := by simp [R]
  have hRnd : R.Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have heq := hbb.2 (i - a) (i - b) (by omega) (by omega) hab
    omega
  have hRch : R.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [hRlen] at hk
    simp only [R, List.getElem_map, List.getElem_range]
    have hadj := hbb.1 (i - (k + 1)) (by omega)
    have heq : i - (k + 1) + 1 = i - k := by omega
    rw [heq] at hadj
    exact hadj.symm
  have hRh : R.head? = some (v i) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [R, List.getElem_map, List.getElem_range]
    congr 2
  have hRl : R.getLast? = some (v j) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [R, List.getElem_map, List.getElem_range, hRlen]
    congr 2
    omega
  let pR : G.Path (v i) (v j) := pathOfList hRnd hRch hRh hRl
  have hpRlen : (pR : G.Walk (v i) (v j)).length = i - j := by
    simp [pR, pathOfList_length, hRlen]
  have hpAsupp : (pA : G.Walk (v i) z).support = A := pathOfList_support _ _ _ _
  have hpBsupp : (pB : G.Walk (v j) z).support = B := pathOfList_support _ _ _ _
  have hpRsupp : (pR : G.Walk (v i) (v j)).support = R := pathOfList_support _ _ _ _
  have hvjdist : G.edist (v i) (v j) ≤ (2 * h : ℕ∞) := by
    have hd := SimpleGraph.edist_le ((pA : G.Walk (v i) z).append (pB : G.Walk (v j) z).reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hpAlen, hpBlen] at hd
    exact hd.trans (by exact_mod_cast (by omega : h + h ≤ 2 * h))
  have hnot : ¬SC.Phi.Geo3.capTestM G v i (2 * h) := by
    intro ht
    have hle : SC.Phi.Geo3.aMinus G v i ≤ (2 * h : ℕ∞) :=
      aOf_le_of_test (p := SC.Phi.Geo3.capTestM G v i) (r := 2 * h) (by omega) ht
    have hbad := hMi.trans hle
    have hlt : (2 * h : ℕ∞) < (2 * h + 1 : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self (2 * h)
    exact (not_le_of_gt hlt) hbad
  have hAcyc : (G.induce (SC.Phi.Geo3.ballLv G (v i) (2 * h))).IsAcyclic := by
    by_contra hc
    exact hnot (Or.inl hc)
  have hlag : ¬j + 2 * h < i := by
    intro hjlag
    exact hnot (Or.inr ⟨j, hjlag, hvjdist⟩)
  have hAball : ∀ x ∈ (pA : G.Walk (v i) z).support,
      x ∈ SC.Phi.Geo3.ballLv G (v i) (2 * h) := by
    intro x hx
    change G.edist (v i) x ≤ (2 * h : ℕ∞)
    calc
      G.edist (v i) x ≤ ((pA : G.Walk (v i) z).takeUntil x hx).length :=
        SimpleGraph.edist_le _
      _ ≤ (pA : G.Walk (v i) z).length := by
        exact_mod_cast SimpleGraph.Walk.length_takeUntil_le_length _ hx
      _ = (h : ℕ∞) := by rw [hpAlen]
      _ ≤ (2 * h : ℕ∞) := by exact_mod_cast (by omega : h ≤ 2 * h)
  have hBball : ∀ x ∈ (pB : G.Walk (v j) z).support,
      x ∈ SC.Phi.Geo3.ballLv G (v i) (2 * h) := by
    intro x hx
    change G.edist (v i) x ≤ (2 * h : ℕ∞)
    have hxr : x ∈ (pB : G.Walk (v j) z).reverse.support := by
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hzx : G.edist z x ≤ (h : ℕ∞) := by
      calc
        G.edist z x ≤ ((pB : G.Walk (v j) z).reverse.takeUntil x hxr).length :=
          SimpleGraph.edist_le _
        _ ≤ (pB : G.Walk (v j) z).reverse.length := by
          exact_mod_cast SimpleGraph.Walk.length_takeUntil_le_length _ hxr
        _ = (h : ℕ∞) := by rw [SimpleGraph.Walk.length_reverse, hpBlen]
    have hiz : G.edist (v i) z ≤ (h : ℕ∞) := by
      exact (SimpleGraph.edist_le (pA : G.Walk (v i) z)).trans (by rw [hpAlen])
    calc
      G.edist (v i) x ≤ G.edist (v i) z + G.edist z x := SimpleGraph.edist_triangle
      _ ≤ (h : ℕ∞) + (h : ℕ∞) := add_le_add hiz hzx
      _ = (2 * h : ℕ∞) := by ring
  have hRball : ∀ x ∈ (pR : G.Walk (v i) (v j)).support,
      x ∈ SC.Phi.Geo3.ballLv G (v i) (2 * h) := by
    intro x hx
    change G.edist (v i) x ≤ (2 * h : ℕ∞)
    calc
      G.edist (v i) x ≤ ((pR : G.Walk (v i) (v j)).takeUntil x hx).length :=
        SimpleGraph.edist_le _
      _ ≤ (pR : G.Walk (v i) (v j)).length := by
        exact_mod_cast SimpleGraph.Walk.length_takeUntil_le_length _ hx
      _ = ((i - j : ℕ) : ℕ∞) := by exact_mod_cast hpRlen
      _ ≤ (2 * h : ℕ∞) := by exact_mod_cast (by omega : i - j ≤ 2 * h)
  rcases mem_or_snd_of_acyclic_induce hAcyc pA.property pB.property pR.property
      hAball hBball hRball with hmem | hsnd
  · obtain ⟨q0, q1, hq0, hq1, hqeq⟩ := pB.property.mem_support_iff_exists_append.mp hmem
    have hq0s : ∀ x ∈ q0.support, x ∈ SC.Phi.Geo3.ballLv G (v i) (2 * h) := by
      intro x hx
      apply hBball x
      rw [hqeq, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hx
    have hq1s : ∀ x ∈ q1.support, x ∈ SC.Phi.Geo3.ballLv G (v i) (2 * h) := by
      intro x hx
      apply hBball x
      rw [hqeq, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr hx
    have hRrevS : ∀ x ∈ (pR : G.Walk (v i) (v j)).reverse.support,
        x ∈ SC.Phi.Geo3.ballLv G (v i) (2 * h) := by
      intro x hx
      apply hRball x
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    have hq0eq : q0 = (pR : G.Walk (v i) (v j)).reverse :=
      walk_eq_of_acyclic_induce hAcyc hq0 pR.property.reverse hq0s hRrevS
    have hq1eq : q1 = (pA : G.Walk (v i) z) :=
      walk_eq_of_acyclic_induce hAcyc hq1 pA.property hq1s hAball
    have hlen := congrArg SimpleGraph.Walk.length hqeq
    rw [SimpleGraph.Walk.length_append, hq0eq, hq1eq, SimpleGraph.Walk.length_reverse,
      hpBlen, hpRlen, hpAlen] at hlen
    omega
  · have hi1 : 1 ≤ i := by omega
    have hA1 : 1 < A.length := by omega
    have hR1 : 1 < R.length := by omega
    have hsA := pathOfList_snd hAnd hAch hAh hzA hA1
    have hsR := pathOfList_snd hRnd hRch hRh hRl hR1
    change (pA : G.Walk (v i) z).snd = A[1] at hsA
    change (pR : G.Walk (v i) (v j)).snd = R[1] at hsR
    have hRsecond : R[1] = v (i - 1) := by
      simp only [R, List.getElem_map, List.getElem_range]
    have heq : A[1] = v (i - 1) := hsA.symm.trans (hsnd.trans (hsR.trans hRsecond))
    apply hAfor hi1
    rw [List.getElem?_eq_getElem hA1]
    exact congrArg some heq

/-- **[N6-NCE]** Tree-ball median argument (`SCLevelsNodes.lean:49`; `levels.md:60`). -/
theorem n6_nce_proof {d : ℕ} (hd : 2 ≤ d) : N6NceStmt d := by
  intro V _ _ G _ hdeg v N hbb h i j hi hj hij hMi hMj A hA B hB
  by_cases hh : h = 0
  · subst h
    rw [mem_arms] at hA hB
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hA.2)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hB.2)
    intro hlast
    apply hij
    apply hbb.2 i j hi hj
    have ha : a = v i := by simpa using hA.1.1
    have hb : b = v j := by simpa using hB.1.1
    exact ha.symm.trans ((Option.some.inj hlast).trans hb)
  · have hhpos : 0 < h := Nat.pos_of_ne_zero hh
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (no_common_endpoint_of_lt hbb hhpos hlt hj hi hMj hB hA).symm
    · exact no_common_endpoint_of_lt hbb hhpos hgt hi hj hMi hA hB

end CritFPTAS.SCLevels.N
