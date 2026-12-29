import CritFPTAS.CA1V2_P22_Locality

/-!
# CA-1 v2, P22. Transport of the cap queries

For a cap of reach H, restrict attention to sites outside the observed
band. These sets increase with the radius. Testing the first failure
and its predecessor suffices for all queries through H. The two-sided
test also transfers its named positive witness.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Dictionary
open AH ReadoutAsm CA2 Finset D11 SC.Phi
open ConcreteC (vEnc)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

section Threshold
variable {V : Type} [DecidableEq V] (U : ℕ → Finset V) (H : ℕ) (F : Finset V)

def boundary : List ℕ :=
  match (List.range' 1 H).find? (fun r => !decide (Disjoint (U r) F)) with
  | none => [H]
  | some r => [r-1,r]

theorem test_boundary (G : Finset V) (hU : Monotone U)
    (h : ∀ k ∈ boundary U H F, Disjoint (U k) F ↔ Disjoint (U k) G)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ H) :
    Disjoint (U r) F ↔ Disjoint (U r) G := by
  unfold boundary at h
  cases he : (List.range' 1 H).find? (fun k => !decide (Disjoint (U k) F)) with
  | none =>
    rw [he] at h
    have hm : H ∈ List.range' 1 H := List.mem_range'.mpr ⟨H-1,by omega,by simp; omega⟩
    have hf : Disjoint (U H) F := by simpa using List.find?_eq_none.mp he H hm
    exact iff_of_true (hf.mono_left (hU hr')) (((h H (by simp)).mp hf).mono_left (hU hr'))
  | some k =>
    rw [he] at h
    obtain ⟨hn,i,hi,hi',hp⟩ := List.find?_eq_some_iff_getElem.mp he
    have hn' : ¬Disjoint (U k) F := by simpa using hn
    by_cases hkr : k ≤ r
    · exact iff_of_false (fun hh => hn' (hh.mono_left (hU hkr)))
        (fun hh => hn' ((h k (by simp)).mpr (hh.mono_left (hU hkr))))
    · simp only [List.getElem_range',Nat.one_mul] at hi'
      have hc := hp (i-1) (by omega)
      have hf : Disjoint (U (k-1)) F := by
        simpa [List.getElem_range',show 1+(i-1) = k-1 by omega] using hc
      exact iff_of_true (hf.mono_left (hU (by omega)))
        (((h (k-1) (by simp)).mp hf).mono_left (hU (by omega)))

end Threshold

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w v : Word d x.t)

def far (i H r : ℕ) := x.P.gsBall r (D6.vertex x v i) \ sites x v (band x.t i H)

theorem capClaims_eq (i H : ℕ) :
    capClaims x v i H =
      (boundary (far x v i H) H (path x v)).map
        (fun r => firstClaim x v i H (far x v i H r)) ++
      (boundary (far x v i H) H (sites x v (range i))).map
        (fun r => ⟨i,⟨D6.vertex x v i,H,false,far x v i H r⟩,∅⟩) := by
  unfold capClaims boundary far
  dsimp only
  split <;> split <;> simp only [*] <;> rfl

theorem far_mono (i H : ℕ) : Monotone (far x v i H) := by
  intro a b hab z hz
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨x.P.gsBall_mono hab _ ha,hn⟩

theorem first_disjoint (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0) (i H : ℕ) (U : Finset x.V)
    (ha : firstClaim x v i H U ∈ claims L p x v r.parts r.neg) :
    Disjoint U (path x v) ↔ Disjoint U (path x w) := by
  constructor
  · intro hd
    have he : firstPresent x v U = ∅ := by
      simp [firstPresent,disjoint_iff_inter_eq_empty.mp hd]
    have hb : (firstClaim x v i H U).test.bad = U := by simp [firstClaim,he]
    have hh := (verdict_iff L p x w v r).mp hc _ ha
    change decide (Disjoint (firstClaim x v i H U).test.bad (path x v)) =
      decide (Disjoint (firstClaim x v i H U).test.bad (path x w)) at hh
    rw [hb] at hh
    exact of_decide_eq_true (hh.symm.trans (decide_eq_true hd))
  · intro hd
    by_contra hn
    let l := (U ∩ path x v).toList.mergeSort (fun u v => decide (vEnc u ≤ vEnc v))
    have hm (z : x.V) : z ∈ l ↔ z ∈ U ∩ path x v := by simp [l]
    cases he : l.head? with
    | none =>
      have he' : l = [] := by simpa using he
      exact hn (disjoint_left.mpr (fun _ hu hv => by
        have hh := (hm _).mpr (mem_inter.mpr ⟨hu,hv⟩)
        simp [he'] at hh))
    | some z =>
      have hz := mem_inter.mp ((hm z).mp (List.mem_of_mem_head? he))
      have hs : (firstClaim x v i H U).positive = {z} := by
        change l.head?.toFinset = _
        simp [he]
      have ht := positive_path L p x w v r h _ ha (by rw [hs]; exact singleton_subset_iff.mpr hz.2)
      exact disjoint_left.mp hd hz.1 (ht (by simp [hs]))

theorem far_tests (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0)
    {i j H : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (he : D6.vertex x v i = D6.vertex x w j)
    (ha : capClaims x v i H ⊆ claims L p x v r.parts r.neg)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ H) :
    (Disjoint (far x v i H k) (path x v) ↔ Disjoint (far x v i H k) (path x w)) ∧
    (Disjoint (far x v i H k) (sites x v (range i)) ↔
      Disjoint (far x v i H k) (sites x w (range j))) := by
  rw [capClaims_eq] at ha
  constructor
  · apply test_boundary _ H _ _ (far_mono x v i H) _ k hk hk'
    intro n hn
    exact first_disjoint L p x w v r h hc i H _ (ha (List.mem_append_left _
      (List.mem_map.mpr ⟨n,hn,rfl⟩)))
  · apply test_boundary _ H _ _ (far_mono x v i H) _ k hk hk'
    intro n hn
    have ht := (verdict_iff L p x w v r).mp hc _
      (ha (List.mem_append_right _ (List.mem_map.mpr ⟨n,hn,rfl⟩)))
    have hv' := atSite_vertex x v hv ⟨i,Nat.lt_succ_of_le hi⟩
    have hw' := atSite_vertex x w hw ⟨j,Nat.lt_succ_of_le hj⟩
    change atSite x v (D6.vertex x v i) = i at hv'
    change atSite x w (D6.vertex x w j) = j at hw'
    change decide (Disjoint (far x v i H n) (sites x v (range (atSite x v (D6.vertex x v i))))) =
      decide (Disjoint (far x v i H n) (sites x w (range (atSite x w (D6.vertex x v i))))) at ht
    rw [hv',he,hw'] at ht
    simpa using ht

private theorem ball_iff (u z : x.V) (k : ℕ) :
    z ∈ x.P.gsBall k u ↔ z ∈ Geo3.ballLv x.P.GS u k := by
  rw [x.P.mem_gsBall_iff]
  change _ ↔ x.P.GS.edist u z ≤ (k : ℕ∞)
  constructor
  · rintro ⟨l,hl⟩
    exact (SimpleGraph.edist_le l).trans (by exact_mod_cast hl)
  · intro h
    obtain ⟨l,hl⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (h.trans_lt (by simp)))
    exact ⟨l,by exact_mod_cast hl.le.trans h⟩

def lag (b : Bool) (i k : ℕ) :=
  ∃ a, a ≤ x.t ∧ (a+k < i ∨ b = true ∧ i+k < a) ∧
    D6.vertex x v a ∈ x.P.gsBall k (D6.vertex x v i)

def inside (b : Bool) (i H k : ℕ) :=
  ∃ a ∈ band x.t i H, (a+k < i ∨ b = true ∧ i+k < a) ∧
    D6.vertex x v a ∈ x.P.gsBall k (D6.vertex x v i)

theorem lag_iff (hv : x.P.live v) (b : Bool) (i H k : ℕ) (hi : i ≤ x.t) (hk : k ≤ H) :
    lag x v b i k ↔ inside x v b i H k ∨
      ¬Disjoint (far x v i H k) (if b then path x v else sites x v (range i)) := by
  constructor
  · rintro ⟨a,ha,hlag,hball⟩
    by_cases h : a ∈ band x.t i H
    · exact Or.inl ⟨a,h,hlag,hball⟩
    right
    refine not_disjoint_iff.mpr ⟨D6.vertex x v a,mem_sdiff.mpr ⟨hball,?_⟩,?_⟩
    · intro hh
      obtain ⟨a',ha',he⟩ := mem_image.mp hh
      have := Reports.simple x v hv a' a ((mem_Icc.mp ha').2.trans (min_le_left _ _)) ha he
      exact h (this ▸ ha')
    · split
      · exact mem_image_of_mem _ (mem_range.mpr (by omega))
      · rename_i hb
        exact mem_image_of_mem _ (mem_range.mpr (by
          rcases hlag with h'|⟨h',_⟩
          · omega
          · contradiction))
  · rintro (⟨a,ha,hlag,hball⟩|h)
    · exact ⟨a,(mem_Icc.mp ha).2.trans (min_le_left _ _),hlag,hball⟩
    obtain ⟨z,hz,ha⟩ := not_disjoint_iff.mp h
    obtain ⟨hball,hn⟩ := mem_sdiff.mp hz
    split at ha
    · rename_i hb'
      obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
      have hb : a ∉ band x.t i H := fun h => hn (mem_image_of_mem _ h)
      simp only [band,mem_Icc] at hb
      have := mem_range.mp ha'
      refine ⟨a,by omega,?_,hball⟩
      simp only [hb',true_and]
      omega
    · obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
      have hb : a ∉ band x.t i H := fun h => hn (mem_image_of_mem _ h)
      simp only [band,mem_Icc] at hb
      have := mem_range.mp ha'
      exact ⟨a,by omega,Or.inl (by omega),hball⟩

theorem lag_eq (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0)
    {i j H : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (he : D6.vertex x v i = D6.vertex x w j)
    (hu : sites x v (band x.t i H) ⊆ D11.required L p x v r.parts r.neg)
    (ha : capClaims x v i H ⊆ claims L p x v r.parts r.neg)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ H) (b : Bool) :
    lag x v b i k ↔ lag x w b j k := by
  rw [lag_iff x v hv b i H k hi hk',lag_iff x w hw b j H k hj hk']
  have hf : far x v i H k = far x w j H k := by
    unfold far
    rw [he,Aligned.sites_eq x w v (aligned_band x w v hw hv h hi hj hu he)]
  refine or_congr ?_ (not_congr ?_)
  · have h₁ := before_len x w v hw h hi hj hu he
    constructor
    · rintro ⟨a,ha,hlag,hball⟩
      have := mem_Icc.mp ha
      obtain ⟨hab,heq⟩ := transport_band x w v hw hv h hi hj hu he a (a+j-i) (by omega)
      refine ⟨_,hab.mp ha,hlag.imp (by omega) (fun hh => ⟨hh.1,by omega⟩),?_⟩
      have e : D6.vertex x v a = D6.vertex x w (a+j-i) := congrArg Prod.fst (heq ha)
      rwa [← he,← e]
    · rintro ⟨a,ha,hlag,hball⟩
      have := mem_Icc.mp ha
      obtain ⟨hab,heq⟩ := transport_band x w v hw hv h hi hj hu he (a+i-j) a (by omega)
      refine ⟨_,hab.mpr ha,hlag.imp (by omega) (fun hh => ⟨hh.1,by omega⟩),?_⟩
      have e : D6.vertex x v (a+i-j) = D6.vertex x w a := congrArg Prod.fst (heq (hab.mpr ha))
      rwa [he,e]
  · rw [← hf]
    have ht := far_tests L p x w v hw hv r h hc hi hj he ha k hk hk'
    cases b
    · exact ht.2
    · exact ht.1

private theorem minus_iff (i k : ℕ) (hi : i ≤ x.t) :
    Geo3.capTestM x.P.GS (D6.vertex x v) i k ↔
      ¬ (x.P.GS.induce (Geo3.ballLv x.P.GS (D6.vertex x v i) k)).IsAcyclic ∨ lag x v false i k := by
  unfold Geo3.capTestM lag
  simp only [ball_iff,Bool.false_eq_true,false_and,or_false]
  refine or_congr Iff.rfl ?_
  exact ⟨fun ⟨a,ha,hb⟩ => ⟨a,by omega,ha,hb⟩,fun ⟨a,_,ha,hb⟩ => ⟨a,ha,hb⟩⟩

private theorem plus_iff (i k : ℕ) :
    Geo3.capTestP x.P.GS (D6.vertex x v) x.t i k ↔
      ¬ (x.P.GS.induce (Geo3.ballLv x.P.GS (D6.vertex x v i) k)).IsAcyclic ∨ lag x v true i k := by
  simp [Geo3.capTestP,lag,ball_iff]

/-- The complete geometric tests up to the reach of this row, including
the cycle test, are independent of the realizing word. -/
theorem cap_tests (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0)
    {i j H : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (he : D6.vertex x v i = D6.vertex x w j)
    (hu : sites x v (band x.t i H) ⊆ D11.required L p x v r.parts r.neg)
    (ha : capClaims x v i H ⊆ claims L p x v r.parts r.neg)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ H) :
    (Geo3.capTestM x.P.GS (D6.vertex x v) i k ↔ Geo3.capTestM x.P.GS (D6.vertex x w) j k) ∧
    (Geo3.capTestP x.P.GS (D6.vertex x v) x.t i k ↔
      Geo3.capTestP x.P.GS (D6.vertex x w) x.t j k) := by
  have heq := lag_eq L p x w v hw hv r h hc hi hj he hu ha k hk hk'
  rw [minus_iff x v i k hi,minus_iff x w j k hj,plus_iff,plus_iff,he,heq,heq]
  exact ⟨Iff.rfl,Iff.rfl⟩

section Effects

private theorem first_eq {P Q : ℕ → Prop} {H : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ H → (P k ↔ Q k)) (hp : Geo3.aOf P ≤ (H : ℕ∞)) :
    Geo3.aOf P = Geo3.aOf Q := by
  classical
  unfold Geo3.aOf at hp ⊢
  split at hp
  · rename_i he
    have h₀ := Nat.find_spec he
    have he' : Nat.find he ≤ H := by exact_mod_cast hp
    have h₁ := (h _ h₀.1 he').mp h₀.2
    have hq : ∃ r, 1 ≤ r ∧ Q r := ⟨_,h₀.1,h₁⟩
    have h₂ : Nat.find hq ≤ Nat.find he := Nat.find_min' hq ⟨h₀.1,h₁⟩
    have h₃ := Nat.find_spec hq
    have h₄ : Nat.find he ≤ Nat.find hq :=
      Nat.find_min' he ⟨h₃.1,(h _ h₃.1 (h₂.trans he')).mpr h₃.2⟩
    rw [dif_pos he,dif_pos hq,le_antisymm h₂ h₄]
  · simp at hp

private theorem capped_iff {P Q : ℕ → Prop} {H : ℕ} (C : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ H → (P k ↔ Q k)) (n : ℕ) (hn : n ≤ H) :
    Probe3LEVELS.capH C (Geo3.aOf P) ≤ (n : ℕ∞) ↔
      Probe3LEVELS.capH C (Geo3.aOf Q) ≤ (n : ℕ∞) := by
  by_cases hC : C = 0
  · simp [hC,Probe3LEVELS.capH]
  have aux (a : ℕ∞) (ha : Probe3LEVELS.capH C a ≤ (n : ℕ∞)) : a ≤ (H : ℕ∞) :=
    (Probe3LEVELS.cap_le_imp (Nat.pos_of_ne_zero hC) ha).trans
      (by exact_mod_cast (Nat.div_le_self n C).trans hn)
  constructor
  · intro hp
    rwa [← first_eq h (aux _ hp)]
  · intro hq
    rwa [← first_eq (P := Q) (Q := P) (H := H)
      (fun k hk hk' => (h k hk hk').symm) (aux _ hq)]

/-- Use the row's extra window to recover all tests of its finite
depth, on either side of the geometric cutoff. -/
theorem row_cap (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (R n : ℕ) (hn : n ≤ reach L I.recd q.1) :
    (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos ≤ (n : ℕ∞) ↔
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j ≤ (n : ℕ∞)) ∧
    (Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos ≤ n ↔
      Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j ≤ n) := by
  have hit := row_pos L p x v hr hg _ (Contour.record_data p x L v r hrc).1 I hi q hq
  let H := reach L I.recd q.1
  have hu : sites x v (band x.t q.1.pos H) ⊆ D11.required L p x v r.parts r.neg := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,hi,List.mem_flatMap.mpr
        ⟨q.1,(List.of_mem_zip hq).1,mem_toList.mpr ?_⟩⟩))))
    have := mem_Icc.mp ha
    apply mem_Icc.mpr
    dsimp only [H] at this
    omega
  have hh (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ H) :=
    cap_tests L p x w v hw hv r h hc hit hj he hu
      (by
        intro c ha
        refine List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨I,hi,List.mem_flatMap.mpr ⟨q,hq,List.mem_append_left _ ?_⟩⟩)
        rw [if_neg (show reach L I.recd q.1 ≠ 0 by change H ≠ 0; omega)]
        exact ha)
      k hk hk'
  have hm := capped_iff L.Cm (fun k h₁ h₂ => (hh k h₁ h₂).1) n hn
  have hp := capped_iff L.Cp (fun k h₁ h₂ => (hh k h₁ h₂).2) n hn
  refine ⟨hm,?_⟩
  unfold Geo3.rhoN4
  by_cases hnr : n < R
  · rw [Probe3LEVELS.rhoCap_le_iff _ _ hnr,Probe3LEVELS.rhoCap_le_iff _ _ hnr]
    exact or_congr hm hp
  · exact iff_of_true ((Probe3LEVELS.rhoCap_le _ _ _).trans (by omega))
      ((Probe3LEVELS.rhoCap_le _ _ _).trans (by omega))

end Effects

end CritFPTAS.CA1V2J.P22.Dictionary
end
