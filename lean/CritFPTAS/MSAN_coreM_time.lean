import CritFPTAS.MSAN_coreM_val

/-!
# MS-A node N8 `coreM_time` (proof)

The assembly cost is bounded by coarse powers of one base, using the list-combinator bounds in
`CriticalCounting.Walks.Cost.HCBase` and the kit's joint time/size clause (`MSADefs.lean:453`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (anyL anyL_time_le filterL_time_le allL_time_le hc_mapL_time_le opQ_le)
open CriticalCounting.Walks.Solve (tabM readV readV_val tabM_time_le sum_map_le')

section Power

variable {B : ℕ}

theorem cmt_pow_one (hB : 2 ≤ B) (i : ℕ) : 1 ≤ B ^ i := Nat.one_le_pow _ _ (by omega)

theorem cmt_pow_mono (hB : 2 ≤ B) {a i j : ℕ} (ha : a ≤ B ^ i) (hij : i ≤ j) : a ≤ B ^ j :=
  ha.trans (Nat.pow_le_pow_right (by omega) hij)

theorem cmt_pow_self (hB : 2 ≤ B) {i : ℕ} (hi : 1 ≤ i) : B ≤ B ^ i := by
  simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ B by omega) hi

theorem cmt_pow_add (hB : 2 ≤ B) {a b i : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ i) :
    a + b ≤ B ^ (i + 1) := by
  rw [pow_succ]
  calc a + b ≤ B ^ i + B ^ i := Nat.add_le_add ha hb
    _ = B ^ i * 2 := by ring
    _ ≤ B ^ i * B := Nat.mul_le_mul_left _ hB

theorem cmt_pow_mul {a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) :
    a * b ≤ B ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem cmt_pow_op (hB : 2 ≤ B) {a b k : ℕ} (ha : a ≤ B ^ k) (hb : b ≤ B ^ k) :
    (a + b + 1) ^ 2 ≤ B ^ (2 * k + 4) := by
  have h1 := cmt_pow_add hB (cmt_pow_add hB ha hb) (cmt_pow_one hB (k + 1))
  calc (a + b + 1) ^ 2 ≤ (B ^ (k + 1 + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = B ^ (2 * k + 4) := by rw [← pow_mul]; ring_nf

theorem cmt_pow_sum5 (hB : 2 ≤ B) {a b c d e i : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ i)
    (hc : c ≤ B ^ i) (hd : d ≤ B ^ i) (he : e ≤ B ^ i) :
    a + b + c + d + e ≤ B ^ (i + 3) := by
  have h5 : 5 ≤ B ^ 3 := by
    calc 5 ≤ 2 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  calc a + b + c + d + e ≤ 5 * B ^ i := by omega
    _ ≤ B ^ 3 * B ^ i := Nat.mul_le_mul_right _ h5
    _ = B ^ (i + 3) := by ring

theorem cmt_pow_sum7 (hB : 2 ≤ B) {a b c d e f g i : ℕ} (ha : a ≤ B ^ i)
    (hb : b ≤ B ^ i) (hc : c ≤ B ^ i) (hd : d ≤ B ^ i) (he : e ≤ B ^ i)
    (hf : f ≤ B ^ i) (hg : g ≤ B ^ i) :
    a + b + c + d + e + f + g ≤ B ^ (i + 3) := by
  have h7 : 7 ≤ B ^ 3 := by
    calc 7 ≤ 2 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  calc a + b + c + d + e + f + g ≤ 7 * B ^ i := by omega
    _ ≤ B ^ 3 * B ^ i := Nat.mul_le_mul_right _ h7
    _ = B ^ (i + 3) := by ring

theorem cmt_pow_list (hB : 2 ≤ B) {x y i j : ℕ} (hx : x ≤ B ^ i) (hy : y ≤ B ^ j) :
    x * (y + 1) + 1 ≤ B ^ (i + j + 2) := by
  have h1 := cmt_pow_add hB hy (cmt_pow_one hB j)
  have h2 := cmt_pow_mul hx h1
  have h3 := cmt_pow_add hB h2 (cmt_pow_one hB (i + (j + 1)))
  rwa [show i + (j + 1) + 1 = i + j + 2 by omega] at h3

end Power

section Encoding

theorem cmt_encodePosNum_size (p : PosNum) :
    Nat.size (p : ℕ) = (Computability.encodePosNum p).length := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih =>
    have hp : 0 < (p : ℕ) := by
      have hp1 : 1 ≤ (p : ℕ) := PosNum.one_le_cast p
      omega
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0]
    rw [show (p : ℕ) + (p : ℕ) = Nat.bit false (p : ℕ) by simp [Nat.bit_false, Nat.two_mul],
      Nat.size_bit (by simp [Nat.bit_false_apply, hp.ne'] : Nat.bit false (p : ℕ) ≠ 0), ih]
  | bit1 p ih =>
    have hp : 0 < (p : ℕ) := by
      have hp1 : 1 ≤ (p : ℕ) := PosNum.one_le_cast p
      omega
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1]
    rw [show (p : ℕ) + (p : ℕ) + 1 = Nat.bit true (p : ℕ) by
      simp [Nat.bit_true, Nat.two_mul], Nat.size_bit (by simp [Nat.bit_true_apply] : Nat.bit true (p : ℕ) ≠ 0), ih]

theorem cmt_sizeN_eq_encNat_length (n : ℕ) : sizeN n = (encNat n).length := by
  simp only [sizeN, encNat, Computability.encodingNatΓ', List.length_map, Computability.encodeNat]
  rcases h : (n : Num) with _ | p
  · have hn : n = 0 := by
      have hn' := Num.to_of_nat n
      rw [h] at hn'
      simpa using hn'.symm
    subst n
    simp [Computability.encodeNum]
  · simp only [Computability.encodeNum]
    have hk : (p : ℕ) = n := by
      have := Num.to_of_nat n
      rw [h, Num.cast_pos] at this
      exact this
    rw [← hk]
    exact cmt_encodePosNum_size p

theorem cmt_input_parts (x : FPTASInput) :
    x.n ≤ (inputEnc x).length ∧ x.m ≤ (inputEnc x).length ∧
      x.edges.length ≤ (inputEnc x).length := by
  have h := MilestoneA.inputEnc_length_ge_edges x
  omega

theorem cmt_edge_sizeN (x : FPTASInput) {e : ℕ × ℕ} (he : e ∈ x.edges) :
    sizeN e.1 ≤ (inputEnc x).length ∧ sizeN e.2 ≤ (inputEnc x).length := by
  let f : ℕ × ℕ → ℕ := fun a => 1 + (encNat a.1).length + 1 + (encNat a.2).length + 1
  have hmem : f e ≤ (x.edges.map f).sum := List.le_sum_of_mem (List.mem_map_of_mem he)
  have hflat : (x.edges.map f).sum =
      (x.edges.flatMap fun a => [Computability.Γ'.bra] ++ encNat a.1 ++ [Computability.Γ'.comma] ++
        encNat a.2 ++ [Computability.Γ'.ket]).length := by
    simp only [f, List.length_flatMap, List.length_append, List.length_singleton]
  have h1 : sizeN e.1 ≤ f e := by
    rw [cmt_sizeN_eq_encNat_length]
    simp only [f]
    omega
  have h2 : sizeN e.2 ≤ f e := by
    rw [cmt_sizeN_eq_encNat_length]
    simp only [f]
    omega
  simp only [inputEnc, encUnary, List.length_append, List.length_replicate, List.length_singleton]
  omega

end Encoding

section Lists

theorem cmt_memLM_time {n B : ℕ} (hB : 2 ≤ B) (hn : n ≤ B) (u : Fin n) (l : List (Fin n))
    (hl : l.length ≤ B) : (memLM u l).time ≤ B ^ 5 := by
  refine (anyL_time_le _ (c := 2 * n) (fun y => ?_) _).trans ?_
  · simp only [eqN_time, sizeN]
    have h1 := size_le_self y.val
    have h2 := size_le_self u.val
    have hy := y.isLt
    have hu := u.isLt
    omega
  · have h2B : 2 * B ≤ B ^ 2 := by
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB
        _ = B ^ 2 := by ring
    have h := cmt_pow_list hB (i := 1) (j := 2) (by simpa using hl)
      (show 2 * n ≤ B ^ 2 from (Nat.mul_le_mul_left 2 hn).trans h2B)
    simpa only [pow_one] using h

theorem cmt_eraseLM_time {n B : ℕ} (hB : 2 ≤ B) (hn : n ≤ B) (u : Fin n) (l : List (Fin n))
    (hl : l.length ≤ B) : (eraseLM u l).time ≤ B ^ 5 := by
  unfold eraseLM
  refine (filterL_time_le _ (c := 2 * n) (fun y => ?_) _).trans ?_
  · simp only [time_bind, time_pure, eqN_time, sizeN, add_zero]
    have h1 := size_le_self y.val
    have h2 := size_le_self u.val
    have hy := y.isLt
    have hu := u.isLt
    omega
  · have h2B : 2 * B ≤ B ^ 2 := by
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB
        _ = B ^ 2 := by ring
    have h := cmt_pow_list hB (i := 1) (j := 2) (by simpa using hl)
      (show 2 * n ≤ B ^ 2 from (Nat.mul_le_mul_left 2 hn).trans h2B)
    simpa only [pow_one] using h

theorem cmt_clipM_time_size {q : ℚ} {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) (hq : sizeQ q ≤ B ^ k) :
    (clipM q).time ≤ B ^ (2 * k + 5) ∧ sizeQ (clipM q).val ≤ B ^ (k + 1) := by
  have h0 : sizeQ (0 : ℚ) ≤ B ^ k := by
    rw [sizeQ_zero]
    exact (cmt_pow_one hB k)
  have h1 : sizeQ (1 : ℚ) ≤ B ^ k := by
    rw [sizeQ_one]
    exact hB.trans (cmt_pow_self hB hk)
  have ht0 : (ltQ q 0).time ≤ B ^ (2 * k + 4) := cmt_pow_op hB hq h0
  have ht1 : (ltQ 1 q).time ≤ B ^ (2 * k + 4) := cmt_pow_op hB h1 hq
  have ht : (ltQ q 0).time + (ltQ 1 q).time ≤ B ^ (2 * k + 5) := cmt_pow_add hB ht0 ht1
  by_cases hlo : q < 0
  · simp only [clipM, time_bind, val_bind, ltQ_val, hlo, decide_true, if_true, val_pure, time_pure,
      add_zero, sizeQ_zero]
    exact ⟨cmt_pow_mono hB ht0 (by omega), cmt_pow_one hB (k + 1)⟩
  · by_cases hhi : 1 < q
    · simp only [clipM, time_bind, val_bind, ltQ_val, hlo, decide_false, Bool.false_eq_true, if_false,
        hhi, decide_true, if_true, val_pure, time_pure, add_zero, sizeQ_one]
      exact ⟨ht, hB.trans (cmt_pow_self hB (by omega))⟩
    · simp only [clipM, time_bind, val_bind, ltQ_val, hlo, decide_false, Bool.false_eq_true, if_false,
        hhi, decide_false, val_pure, time_pure, add_zero]
      exact ⟨ht, cmt_pow_mono hB hq (by omega)⟩

end Lists

section Recursion

theorem cmt_seqEstM_bounds {n B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) (hn : n ≤ B)
    (zf : List (Fin n) → Fin n → TimeM ℚ)
    (hz : ∀ Tl, Tl.Nodup → Tl.length ≤ B → ∀ u, u ∈ Tl →
      (zf Tl u).time ≤ B ^ k ∧ sizeQ (zf Tl u).val ≤ B ^ k) :
    ∀ (l Tl : List (Fin n)), l.length ≤ B → Tl.Nodup → Tl.length ≤ B →
      (seqEstM zf Tl l).time ≤ (l.length + 1) * B ^ (2 * k + 53) ∧
        sizeQ (seqEstM zf Tl l).val ≤ (l.length + 1) * B ^ (k + 20) := by
  intro l
  induction l with
  | nil =>
    intro Tl _ _ _
    simp only [seqEstM, time_pure, val_pure, List.length_nil, zero_add]
    constructor
    · exact Nat.zero_le _
    · rw [sizeQ_one, one_mul]
      exact hB.trans (cmt_pow_self hB (by omega))
  | cons u l ih =>
    intro Tl hl hTlN hTl
    have hl' : l.length ≤ B := by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ _) hl
    have hTl' : (eraseLM u Tl).val.length ≤ B := by
      rw [eraseLM_val]
      exact (List.length_filter_le _ _).trans hTl
    have hTlN' : (eraseLM u Tl).val.Nodup := by
      rw [eraseLM_val]
      exact eraseLM_nodup u hTlN
    have ih' := ih (eraseLM u Tl).val hl' hTlN' hTl'
    have hlen : l.length + 1 ≤ B ^ 2 := by
      have h2 : B + 1 ≤ B ^ 2 := by nlinarith
      omega
    have hrest : sizeQ (seqEstM zf (eraseLM u Tl).val l).val ≤ B ^ (k + 22) := by
      refine ih'.2.trans ?_
      have h := cmt_pow_mul (B := B) hlen (le_refl (B ^ (k + 20)))
      simpa only [show 2 + (k + 20) = k + 22 by omega] using h
    have hrest_time : (seqEstM zf (eraseLM u Tl).val l).time ≤
        (l.length + 1) * B ^ (2 * k + 53) := ih'.1
    by_cases hu : u ∈ Tl
    · have hz' := hz Tl hTlN hTl u hu
      have hc := cmt_clipM_time_size hB hk hz'.2
      have hmul_size : sizeQ ((clipM (zf Tl u).val).val *
          (seqEstM zf (eraseLM u Tl).val l).val) ≤
          B ^ (k + 1) + (l.length + 1) * B ^ (k + 20) := by
        exact (sizeQ_mul_le _ _).trans (Nat.add_le_add hc.2 ih'.2)
      have hclip : sizeQ (clipM (zf Tl u).val).val ≤ B ^ (k + 22) :=
        cmt_pow_mono hB hc.2 (by omega)
      have hmul : (sizeQ (clipM (zf Tl u).val).val +
          sizeQ (seqEstM zf (eraseLM u Tl).val l).val + 1) ^ 2 ≤ B ^ (2 * k + 48) := by
        have h := cmt_pow_op hB hclip hrest
        convert h using 1 <;> ring
      have hmem : (memLM u Tl).time ≤ B ^ (2 * k + 48) :=
        cmt_pow_mono hB (cmt_memLM_time hB hn u Tl hTl) (by omega)
      have herase : (eraseLM u Tl).time ≤ B ^ (2 * k + 48) :=
        cmt_pow_mono hB (cmt_eraseLM_time hB hn u Tl hTl) (by omega)
      have hztime : (zf Tl u).time ≤ B ^ (2 * k + 48) := cmt_pow_mono hB hz'.1 (by omega)
      have hctime : (clipM (zf Tl u).val).time ≤ B ^ (2 * k + 48) :=
        cmt_pow_mono hB hc.1 (by omega)
      have hper : (memLM u Tl).time + (eraseLM u Tl).time + (zf Tl u).time +
          (clipM (zf Tl u).val).time + (sizeQ (clipM (zf Tl u).val).val +
            sizeQ (seqEstM zf (eraseLM u Tl).val l).val + 1) ^ 2 ≤ B ^ (2 * k + 51) :=
        cmt_pow_sum5 hB hmem herase hztime hctime hmul
      have hper' : (memLM u Tl).time + (eraseLM u Tl).time + (zf Tl u).time +
          (clipM (zf Tl u).val).time + (sizeQ (clipM (zf Tl u).val).val +
            sizeQ (seqEstM zf (eraseLM u Tl).val l).val + 1) ^ 2 ≤ B ^ (2 * k + 53) :=
        cmt_pow_mono hB hper (by omega)
      simp only [seqEstM, time_bind, val_bind, memLM_val, hu, decide_true, if_true,
        mulQ, val_charge, time_charge, List.length_cons]
      constructor
      · calc _ ≤ (l.length + 1) * B ^ (2 * k + 53) + B ^ (2 * k + 53) := by omega
          _ = (l.length + 1 + 1) * B ^ (2 * k + 53) := by ring
      · calc _ ≤ B ^ (k + 1) + (l.length + 1) * B ^ (k + 20) := hmul_size
          _ ≤ B ^ (k + 20) + (l.length + 1) * B ^ (k + 20) :=
            Nat.add_le_add_right (cmt_pow_mono hB (le_refl _) (by omega)) _
          _ = (l.length + 1 + 1) * B ^ (k + 20) := by ring
    · have hmem0 : (memLM u Tl).val = false := by simp [memLM_val, hu]
      have hmem : (memLM u Tl).time ≤ B ^ (2 * k + 52) :=
        cmt_pow_mono hB (cmt_memLM_time hB hn u Tl hTl) (by omega)
      have herase : (eraseLM u Tl).time ≤ B ^ (2 * k + 52) :=
        cmt_pow_mono hB (cmt_eraseLM_time hB hn u Tl hTl) (by omega)
      have htwo : (memLM u Tl).time + (eraseLM u Tl).time ≤ B ^ (2 * k + 53) :=
        cmt_pow_add hB hmem herase
      simp only [seqEstM, time_bind, val_bind, hmem0, Bool.false_eq_true, if_false, time_pure,
        List.length_cons]
      constructor
      · calc _ ≤ B ^ (2 * k + 53) + (l.length + 1) * B ^ (2 * k + 53) := by omega
          _ = (l.length + 1 + 1) * B ^ (2 * k + 53) := by ring
      · exact ih'.2.trans (Nat.mul_le_mul_right _ (by omega))

theorem cmt_zEstM_bounds {n B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) (hn : n ≤ B)
    (lam : ℚ) (nb : Fin n → List (Fin n)) (zf : List (Fin n) → Fin n → TimeM ℚ)
    (hz : ∀ Tl, Tl.Nodup → Tl.length ≤ B → ∀ u, u ∈ Tl →
      (zf Tl u).time ≤ B ^ k ∧ sizeQ (zf Tl u).val ≤ B ^ k)
    (hlam : sizeQ lam ≤ B ^ k) (hnb : ∀ v, (nb v).length ≤ B) :
    ∀ (l Sl : List (Fin n)), l.length ≤ B → Sl.Nodup → Sl.length ≤ B →
      (zEstM lam nb zf Sl l).time ≤ (l.length + 1) * B ^ (2 * k + 143) ∧
        sizeQ (zEstM lam nb zf Sl l).val ≤ (l.length + 1) * B ^ (k + 60) := by
  intro l
  induction l with
  | nil =>
    intro Sl _ _ _
    simp only [zEstM, time_pure, val_pure, List.length_nil, zero_add]
    constructor
    · exact Nat.zero_le _
    · rw [sizeQ_one, one_mul]
      exact hB.trans (cmt_pow_self hB (by omega))
  | cons v l ih =>
    intro Sl hl hSlN hSl
    have hl' : l.length ≤ B := by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ _) hl
    have hSl' : (eraseLM v Sl).val.length ≤ B := by
      rw [eraseLM_val]
      exact (List.length_filter_le _ _).trans hSl
    have hSlN' : (eraseLM v Sl).val.Nodup := by
      rw [eraseLM_val]
      exact eraseLM_nodup v hSlN
    have ih' := ih (eraseLM v Sl).val hl' hSlN' hSl'
    have hlen : l.length + 1 ≤ B ^ 2 := by
      have h2 : B + 1 ≤ B ^ 2 := by nlinarith
      omega
    have hrest : sizeQ (zEstM lam nb zf (eraseLM v Sl).val l).val ≤ B ^ (k + 62) := by
      refine ih'.2.trans ?_
      have h := cmt_pow_mul (B := B) hlen (le_refl (B ^ (k + 60)))
      simpa only [show 2 + (k + 60) = k + 62 by omega] using h
    have hrest_time : (zEstM lam nb zf (eraseLM v Sl).val l).time ≤
        (l.length + 1) * B ^ (2 * k + 143) := ih'.1
    by_cases hv : v ∈ Sl
    · have hseq := cmt_seqEstM_bounds hB hk hn zf hz (readV nb v).val (eraseLM v Sl).val
        (by rw [readV_val]; exact hnb v) hSlN' hSl'
      rw [readV_val] at hseq
      have hseq_time : (seqEstM zf (eraseLM v Sl).val (nb v)).time ≤ B ^ (2 * k + 55) := by
        refine hseq.1.trans ?_
        have h := cmt_pow_mul (B := B) (show (nb v).length + 1 ≤ B ^ 2 by
          have h2 : B + 1 ≤ B ^ 2 := by nlinarith
          have := hnb v
          omega) (le_refl (B ^ (2 * k + 53)))
        simpa only [show 2 + (2 * k + 53) = 2 * k + 55 by omega] using h
      have hseq_size : sizeQ (seqEstM zf (eraseLM v Sl).val (nb v)).val ≤ B ^ (k + 22) := by
        refine hseq.2.trans ?_
        have h := cmt_pow_mul (B := B) (show (nb v).length + 1 ≤ B ^ 2 by
          have h2 : B + 1 ≤ B ^ 2 := by nlinarith
          have := hnb v
          omega) (le_refl (B ^ (k + 20)))
        simpa only [show 2 + (k + 20) = k + 22 by omega] using h
      have hlq : sizeQ (lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) ≤ B ^ (k + 23) := by
        refine (sizeQ_mul_le _ _).trans ?_
        exact cmt_pow_add hB (cmt_pow_mono hB hlam (by omega)) hseq_size
      have ha : sizeQ (1 + lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) ≤ B ^ (k + 28) := by
        refine (sizeQ_add_le _ _).trans ?_
        have h1 : sizeQ (1 : ℚ) ≤ B ^ (k + 23) := by
          rw [sizeQ_one]
          exact hB.trans (cmt_pow_self hB (by omega))
        have hs := cmt_pow_add hB h1 hlq
        simp only [show k + 23 + 1 = k + 24 by omega] at hs
        have hp1 := cmt_pow_one hB (k + 24)
        have h4 : 5 ≤ B ^ 4 := by
          calc 5 ≤ 2 ^ 4 := by norm_num
            _ ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
        calc 2 * (sizeQ 1 + sizeQ (lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val)) + 1
            ≤ 5 * B ^ (k + 24) := by omega
          _ ≤ B ^ 4 * B ^ (k + 24) := Nat.mul_le_mul_right _ h4
          _ = B ^ (k + 28) := by ring
      have hmul_lam : (sizeQ lam + sizeQ (seqEstM zf (eraseLM v Sl).val (nb v)).val + 1) ^ 2 ≤
          B ^ (2 * k + 48) := by
        have h := cmt_pow_op hB (cmt_pow_mono hB hlam (by omega)) hseq_size
        convert h using 1 <;> ring
      have hadd : (sizeQ 1 + sizeQ (lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) + 1) ^ 2 ≤
          B ^ (2 * k + 50) := by
        have h1 : sizeQ (1 : ℚ) ≤ B ^ (k + 23) := by
          rw [sizeQ_one]
          exact hB.trans (cmt_pow_self hB (by omega))
        have h := cmt_pow_op hB h1 hlq
        convert h using 1 <;> ring
      have hmul : (sizeQ (1 + lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) +
          sizeQ (zEstM lam nb zf (eraseLM v Sl).val l).val + 1) ^ 2 ≤ B ^ (2 * k + 128) := by
        have h := cmt_pow_op hB (cmt_pow_mono hB ha (by omega)) hrest
        convert h using 1 <;> ring
      have hmem : (memLM v Sl).time ≤ B ^ (2 * k + 128) :=
        cmt_pow_mono hB (cmt_memLM_time hB hn v Sl hSl) (by omega)
      have herase : (eraseLM v Sl).time ≤ B ^ (2 * k + 128) :=
        cmt_pow_mono hB (cmt_eraseLM_time hB hn v Sl hSl) (by omega)
      have hread : (readV nb v).time ≤ B ^ (2 * k + 128) := by
        simp only [readV, time_charge]
        have := v.isLt
        exact (show v.val + 1 ≤ B by omega).trans (cmt_pow_self hB (by omega))
      have hseq_time' : (seqEstM zf (eraseLM v Sl).val (nb v)).time ≤ B ^ (2 * k + 128) :=
        cmt_pow_mono hB hseq_time (by omega)
      have hmul_lam' : (sizeQ lam + sizeQ (seqEstM zf (eraseLM v Sl).val (nb v)).val + 1) ^ 2 ≤
          B ^ (2 * k + 128) := cmt_pow_mono hB hmul_lam (by omega)
      have hadd' : (sizeQ 1 + sizeQ (lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) + 1) ^ 2 ≤
          B ^ (2 * k + 128) := cmt_pow_mono hB hadd (by omega)
      have hper : (memLM v Sl).time + (eraseLM v Sl).time + (readV nb v).time +
          (seqEstM zf (eraseLM v Sl).val (nb v)).time +
          (sizeQ lam + sizeQ (seqEstM zf (eraseLM v Sl).val (nb v)).val + 1) ^ 2 +
          (sizeQ 1 + sizeQ (lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) + 1) ^ 2 +
          (sizeQ (1 + lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) +
            sizeQ (zEstM lam nb zf (eraseLM v Sl).val l).val + 1) ^ 2 ≤ B ^ (2 * k + 131) :=
        cmt_pow_sum7 hB hmem herase hread hseq_time' hmul_lam' hadd' hmul
      have hper' : (memLM v Sl).time + (eraseLM v Sl).time + (readV nb v).time +
          (seqEstM zf (eraseLM v Sl).val (nb v)).time +
          (sizeQ lam + sizeQ (seqEstM zf (eraseLM v Sl).val (nb v)).val + 1) ^ 2 +
          (sizeQ 1 + sizeQ (lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) + 1) ^ 2 +
          (sizeQ (1 + lam * (seqEstM zf (eraseLM v Sl).val (nb v)).val) +
            sizeQ (zEstM lam nb zf (eraseLM v Sl).val l).val + 1) ^ 2 ≤ B ^ (2 * k + 143) :=
        cmt_pow_mono hB hper (by omega)
      simp only [zEstM, time_bind, val_bind, memLM_val, hv, decide_true, if_true,
        readV_val, mulQ, addQ, val_charge, time_charge, List.length_cons]
      constructor
      · calc _ ≤ (l.length + 1) * B ^ (2 * k + 143) + B ^ (2 * k + 143) := by omega
          _ = (l.length + 1 + 1) * B ^ (2 * k + 143) := by ring
      · refine (sizeQ_mul_le _ _).trans ?_
        calc _ ≤ B ^ (k + 28) + (l.length + 1) * B ^ (k + 60) := Nat.add_le_add ha ih'.2
          _ ≤ B ^ (k + 60) + (l.length + 1) * B ^ (k + 60) :=
            Nat.add_le_add_right (cmt_pow_mono hB (le_refl _) (by omega)) _
          _ = (l.length + 1 + 1) * B ^ (k + 60) := by ring
    · have hmem0 : (memLM v Sl).val = false := by simp [memLM_val, hv]
      have hmem : (memLM v Sl).time ≤ B ^ (2 * k + 142) :=
        cmt_pow_mono hB (cmt_memLM_time hB hn v Sl hSl) (by omega)
      have herase : (eraseLM v Sl).time ≤ B ^ (2 * k + 142) :=
        cmt_pow_mono hB (cmt_eraseLM_time hB hn v Sl hSl) (by omega)
      have htwo : (memLM v Sl).time + (eraseLM v Sl).time ≤ B ^ (2 * k + 143) :=
        cmt_pow_add hB hmem herase
      simp only [zEstM, time_bind, val_bind, hmem0, Bool.false_eq_true, if_false, time_pure,
        List.length_cons]
      constructor
      · calc _ ≤ B ^ (2 * k + 143) + (l.length + 1) * B ^ (2 * k + 143) := by omega
          _ = (l.length + 1 + 1) * B ^ (2 * k + 143) := by ring
      · exact ih'.2.trans (Nat.mul_le_mul_right _ (by omega))

end Recursion

section SizeHelpers

theorem cmt_sizeQ_add {a b : ℚ} {B i : ℕ} (hB : 2 ≤ B)
    (ha : sizeQ a ≤ B ^ i) (hb : sizeQ b ≤ B ^ i) : sizeQ (a + b) ≤ B ^ (i + 3) := by
  refine (sizeQ_add_le _ _).trans ?_
  have hp := cmt_pow_one hB i
  have h5 : 5 ≤ B ^ 3 := by
    calc 5 ≤ 2 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  calc 2 * (sizeQ a + sizeQ b) + 1 ≤ 5 * B ^ i := by omega
    _ ≤ B ^ 3 * B ^ i := Nat.mul_le_mul_right _ h5
    _ = B ^ (i + 3) := by ring

theorem cmt_sizeQ_sub {a b : ℚ} {B i : ℕ} (hB : 2 ≤ B)
    (ha : sizeQ a ≤ B ^ i) (hb : sizeQ b ≤ B ^ i) : sizeQ (a - b) ≤ B ^ (i + 3) := by
  refine (sizeQ_sub_le _ _).trans ?_
  have hp := cmt_pow_one hB i
  have h5 : 5 ≤ B ^ 3 := by
    calc 5 ≤ 2 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  calc 2 * (sizeQ a + sizeQ b) + 1 ≤ 5 * B ^ i := by omega
    _ ≤ B ^ 3 * B ^ i := Nat.mul_le_mul_right _ h5
    _ = B ^ (i + 3) := by ring

theorem cmt_sizeQ_mul {a b : ℚ} {B i : ℕ} (hB : 2 ≤ B)
    (ha : sizeQ a ≤ B ^ i) (hb : sizeQ b ≤ B ^ i) : sizeQ (a * b) ≤ B ^ (i + 1) :=
  (sizeQ_mul_le _ _).trans (cmt_pow_add hB ha hb)

theorem cmt_sizeQ_div {a b : ℚ} {B i : ℕ} (hB : 2 ≤ B)
    (ha : sizeQ a ≤ B ^ i) (hb : sizeQ b ≤ B ^ i) : sizeQ (a / b) ≤ B ^ (i + 1) :=
  (sizeQ_div_le _ _).trans (cmt_pow_add hB ha hb)

theorem cmt_sizeQ_pow {a : ℚ} {B i j n : ℕ} (hB : 2 ≤ B)
    (ha : sizeQ a ≤ B ^ i) (hn : n ≤ B ^ j) : sizeQ (a ^ n) ≤ B ^ (i + j + 2) := by
  refine (sizeQ_pow_le _ _).trans ?_
  have hm := cmt_pow_mul (B := B) hn ha
  have hm' : n * sizeQ a ≤ B ^ (j + i + 1) := cmt_pow_mono hB hm (by omega)
  have h2 : 2 ≤ B ^ (j + i + 1) := hB.trans (cmt_pow_self hB (by omega))
  have h := cmt_pow_add hB hm' h2
  simpa only [show j + i + 1 + 1 = i + j + 2 by omega] using h

theorem cmt_powQ_time {a : ℚ} {B i j n : ℕ} (hB : 2 ≤ B) (hi : 1 ≤ i)
    (ha : sizeQ a ≤ B ^ i) (hn : n ≤ B ^ j) : (powQ a n).time ≤ B ^ (2 * i + 3 * j + 6) := by
  refine (powQ_time _ _).trans ?_
  have hn1 : n + 1 ≤ B ^ (j + 1) := cmt_pow_add hB hn (cmt_pow_one hB j)
  have hp := cmt_pow_mul hn1 ha
  have h3 : 3 ≤ B ^ (j + 1 + i) := by
    have h32 : 3 ≤ B ^ 2 := by nlinarith
    exact h32.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hbase : (n + 1) * sizeQ a + 3 ≤ B ^ (i + j + 2) := by
    have h := cmt_pow_add hB hp h3
    simpa only [show j + 1 + i + 1 = i + j + 2 by omega] using h
  have hsq : ((n + 1) * sizeQ a + 3) ^ 2 ≤ B ^ (2 * (i + j + 2)) := by
    calc ((n + 1) * sizeQ a + 3) ^ 2 ≤ (B ^ (i + j + 2)) ^ 2 :=
      Nat.pow_le_pow_left hbase 2
      _ = B ^ (2 * (i + j + 2)) := by rw [← pow_mul]; congr 1; omega
  have h := cmt_pow_mul (B := B) hn hsq
  exact cmt_pow_mono hB h (by omega)

end SizeHelpers

section Callback

theorem cmt_zhatFamM_bounds {d B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k)
    (zhatM : MSAConsts d → (x : FPTASInput) → PaidGraph x →
      List (Fin x.n) → Fin x.n → ℚ → TimeM ℚ)
    (K : MSAConsts d) (x : FPTASInput) (g : PaidGraph x) (er : ℚ)
    (hn : x.n ≤ B) (hd : d ≤ B) (hnb : ∀ v, (g.val.1 v).length ≤ B)
    (Tl : List (Fin x.n)) (u : Fin x.n) (hTl : Tl.length ≤ B) (hu0 : u ∈ Tl →
      (zhatM K x g Tl u er).time ≤ B ^ k ∧ sizeQ (zhatM K x g Tl u er).val ≤ B ^ k) :
    (zhatFamM zhatM K x g er Tl u).time ≤ B ^ (k + 20) ∧
      sizeQ (zhatFamM zhatM K x g er Tl u).val ≤ B ^ (k + 20) := by
  let nb := g.val.1
  have hread : (readV nb u).time ≤ B ^ (k + 15) := by
    simp only [readV, time_charge]
    have := u.isLt
    exact (show u.val + 1 ≤ B by omega).trans (cmt_pow_self hB (by omega))
  have hmem : (memLM u Tl).time ≤ B ^ (k + 15) :=
    cmt_pow_mono hB (cmt_memLM_time hB hn u Tl hTl) (by omega)
  have hfil : (filterL (fun y => memLM y Tl) (readV nb u).val).time ≤ B ^ 8 := by
    refine (filterL_time_le _ (c := B ^ 5) (fun y => cmt_memLM_time hB hn y Tl hTl) _).trans ?_
    have h := cmt_pow_list hB (i := 1) (j := 5)
      (show (readV nb u).val.length ≤ B ^ 1 by simpa using hnb u) (le_refl (B ^ 5))
    simpa only [pow_one] using h
  have hlen : (filterL (fun y => memLM y Tl) (readV nb u).val).val.length ≤ B := by
    rw [filterL_val, readV_val]
    exact (List.length_filter_le _ _).trans (hnb u)
  have hlength : (lengthL (filterL (fun y => memLM y Tl) (readV nb u).val).val).time ≤ B ^ (k + 15) := by
    simp only [lengthL, time_charge]
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    exact (by omega : (filterL (fun y => memLM y Tl) (readV nb u).val).val.length + 1 ≤ B ^ 2).trans
      (cmt_pow_mono hB (le_refl _) (by omega))
  have hle : (leN (filterL (fun y => memLM y Tl) (readV nb u).val).val.length d).time ≤ B ^ (k + 15) := by
    simp only [leN_time, sizeN]
    have h1 := size_le_self (filterL (fun y => memLM y Tl) (readV nb u).val).val.length
    have h2 := size_le_self d
    have h3 : 2 * B + 1 ≤ B ^ 3 := by
      calc 2 * B + 1 ≤ 3 * B := by omega
        _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ B ^ 2)
        _ = B ^ 3 := by ring
    exact (by omega : Nat.size (filterL (fun y => memLM y Tl) (readV nb u).val).val.length +
      Nat.size d + 1 ≤ B ^ 3).trans (cmt_pow_mono hB (le_refl _) (by omega))
  have hpre : (memLM u Tl).time + (readV nb u).time +
      (filterL (fun y => memLM y Tl) (readV nb u).val).time +
      (lengthL (filterL (fun y => memLM y Tl) (readV nb u).val).val).time +
      (leN (filterL (fun y => memLM y Tl) (readV nb u).val).val.length d).time ≤ B ^ (k + 18) := by
    have h := cmt_pow_sum7 hB hmem hread (cmt_pow_mono hB hfil (by omega)) hlength hle
      (Nat.zero_le _) (Nat.zero_le _)
    simpa only [Nat.add_zero, Nat.add_assoc] using h
  have hpre' : (memLM u Tl).time + (readV nb u).time +
      (filterL (fun y => memLM y Tl) (readV nb u).val).time +
      (lengthL (filterL (fun y => memLM y Tl) (readV nb u).val).val).time +
      (leN (filterL (fun y => memLM y Tl) (readV nb u).val).val.length d).time ≤ B ^ (k + 20) :=
    cmt_pow_mono hB hpre (by omega)
  by_cases hu : u ∈ Tl
  · have hz' := hu0 hu
    simp only [zhatFamM, time_bind, val_bind, lengthL, val_charge, memLM_val, hu, decide_true, Bool.true_and]
    split_ifs with hok
    · constructor
      · have hz't : (zhatM K x g Tl u er).time ≤ B ^ (k + 18) :=
          cmt_pow_mono hB hz'.1 (by omega)
        have h := cmt_pow_add hB hpre hz't
        have h19 : (memLM u Tl).time + (readV nb u).time +
            (filterL (fun y => memLM y Tl) (readV nb u).val).time +
            (lengthL (filterL (fun y => memLM y Tl) (readV nb u).val).val).time +
            (leN (filterL (fun y => memLM y Tl) (readV nb u).val).val.length d).time +
            (zhatM K x g Tl u er).time ≤ B ^ (k + 19) := by
          simpa only [show k + 18 + 1 = k + 19 by omega] using h
        have h20 := cmt_pow_mono hB h19 (j := k + 20) (by omega)
        simpa only [lengthL, val_charge, time_charge, Nat.add_assoc] using h20
      · exact cmt_pow_mono hB hz'.2 (by omega)
    · constructor
      · simp only [time_pure, add_zero]
        simpa only [lengthL, val_charge, time_charge, Nat.add_assoc] using hpre'
      · simp only [val_pure, sizeQ_zero]
        exact cmt_pow_one hB (k + 20)
  · simp only [zhatFamM, time_bind, val_bind, lengthL, val_charge, memLM_val, hu, decide_false, Bool.false_and,
      Bool.false_eq_true, if_false, time_pure, add_zero, val_pure, sizeQ_zero]
    exact ⟨by simpa only [lengthL, val_charge, time_charge, Nat.add_assoc] using hpre', cmt_pow_one hB (k + 20)⟩

end Callback

section Parameters

theorem cmt_lamcQ_size {d B : ℕ} (hB : 2 ≤ B) (hd : d ≤ B) : sizeQ (lamcQ d) ≤ B ^ 10 := by
  have hq : sizeQ (d : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_natCast]
    have := size_le_self d
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have h1 : sizeQ (1 : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_one]
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have hsub : sizeQ ((d : ℚ) - 1) ≤ B ^ 5 := cmt_sizeQ_sub hB hq h1
  have ha : sizeQ ((d : ℚ) ^ d) ≤ B ^ 5 := by
    have h := cmt_sizeQ_pow hB hq (show d ≤ B ^ 1 by simpa using hd)
    simpa only [show 2 + 1 + 2 = 5 by omega] using h
  have hd1 : d + 1 ≤ B ^ 2 := by
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have hb : sizeQ (((d : ℚ) - 1) ^ (d + 1)) ≤ B ^ 9 := by
    have h := cmt_sizeQ_pow hB hsub hd1
    simpa only [show 5 + 2 + 2 = 9 by omega] using h
  unfold lamcQ
  have hb' : sizeQ (((d : ℚ) - 1) ^ (d + 1)) ≤ B ^ 9 := hb
  have ha' : sizeQ ((d : ℚ) ^ d) ≤ B ^ 9 := cmt_pow_mono hB ha (by omega)
  exact cmt_sizeQ_div hB ha' hb'

theorem cmt_lamcQM_time {d B : ℕ} (hB : 2 ≤ B) (hd : d ≤ B) : (lamcQM d).time ≤ B ^ 25 := by
  have hq : sizeQ (d : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_natCast]
    have := size_le_self d
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have h1 : sizeQ (1 : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_one]
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have hsub : sizeQ ((d : ℚ) - 1) ≤ B ^ 5 := cmt_sizeQ_sub hB hq h1
  have ha : sizeQ ((d : ℚ) ^ d) ≤ B ^ 5 := by
    have h := cmt_sizeQ_pow hB hq (show d ≤ B ^ 1 by simpa using hd)
    simpa only [show 2 + 1 + 2 = 5 by omega] using h
  have hd1 : d + 1 ≤ B ^ 2 := by
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have hb : sizeQ (((d : ℚ) - 1) ^ (d + 1)) ≤ B ^ 9 := by
    have h := cmt_sizeQ_pow hB hsub hd1
    simpa only [show 5 + 2 + 2 = 9 by omega] using h
  have hcast : (castQ d).time ≤ B ^ 22 := by
    simp only [castQ, time_charge, sizeN]
    have := size_le_self d
    exact (show Nat.size d + 1 ≤ B + 1 by omega).trans
      ((show B + 1 ≤ B ^ 2 by nlinarith).trans (cmt_pow_mono hB (le_refl _) (by omega)))
  have hsubt : (subQ (d : ℚ) 1).time ≤ B ^ 22 := by
    have h := cmt_pow_op hB hq h1
    exact cmt_pow_mono hB h (by omega)
  have hadd : (addN d 1).time ≤ B ^ 22 := by
    simp only [addN, time_charge, sizeN, size_one]
    have hsd : Nat.size d ≤ d := size_le_self d
    have hs1 : Nat.size 1 = 1 := size_one
    have h2 : B + 2 ≤ B ^ 2 := by
      calc B + 2 ≤ B + B := by omega
        _ = 2 * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right _ hB
        _ = B ^ 2 := by ring
    exact (by omega : Nat.size d + Nat.size 1 + 1 ≤ B ^ 2).trans
      (cmt_pow_mono hB (le_refl _) (by omega))
  have hpa : (powQ (d : ℚ) d).time ≤ B ^ 22 := by
    have h := cmt_powQ_time hB (by omega) hq (show d ≤ B ^ 1 by simpa using hd)
    exact cmt_pow_mono hB h (by omega)
  have hpb : (powQ ((d : ℚ) - 1) (d + 1)).time ≤ B ^ 22 :=
    cmt_powQ_time hB (by omega) hsub hd1
  have hdiv : (sizeQ ((d : ℚ) ^ d) + sizeQ (((d : ℚ) - 1) ^ (d + 1)) + 1) ^ 2 ≤ B ^ 22 := by
    have h := cmt_pow_op hB (cmt_pow_mono hB ha (by omega)) hb
    exact cmt_pow_mono hB h (by omega)
  have h := cmt_pow_sum7 hB hcast hsubt hadd hpa hpb hdiv (Nat.zero_le _)
  simp only [lamcQM, time_bind, castQ, subQ, addN, divQ, powQ_val, val_charge, time_charge] at h ⊢
  simpa only [Nat.add_zero, Nat.add_assoc] using h

theorem cmt_epsRoundM_time {m B : ℕ} (hB : 2 ≤ B) (hm : m ≤ B) : (epsRoundM m).time ≤ B ^ 20 := by
  have hq : sizeQ (m : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_natCast]
    have := size_le_self m
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have h1 : sizeQ (1 : ℚ) ≤ B ^ 2 := by
    rw [sizeQ_one]
    have h2 : B + 1 ≤ B ^ 2 := by nlinarith
    omega
  have he0 : sizeQ (1 / (m : ℚ)) ≤ B ^ 3 := cmt_sizeQ_div hB h1 hq
  have hie : sizeQ (1 / (1 / (m : ℚ))) ≤ B ^ 4 := by
    have h := cmt_sizeQ_div hB (cmt_pow_mono hB h1 (by omega)) he0
    simpa only [show 3 + 1 = 4 by omega] using h
  have hce : Nat.size ⌈1 / (1 / (m : ℚ))⌉₊ ≤ B ^ 5 := by
    have h := size_ceil_le (1 / (1 / (m : ℚ)))
    have h1 : sizeQ (1 / (1 / (m : ℚ))) + 1 ≤ B ^ 5 :=
      cmt_pow_add hB hie (cmt_pow_one hB 4)
    exact h.trans h1
  have hcq : sizeQ (⌈1 / (1 / (m : ℚ))⌉₊ : ℚ) ≤ B ^ 6 := by
    rw [sizeQ_natCast]
    exact (Nat.add_le_add_right hce 1).trans
      (cmt_pow_add hB (le_refl (B ^ 5)) (cmt_pow_one hB 5))
  have hcast : (castQ m).time ≤ B ^ 16 := by
    simp only [castQ, time_charge, sizeN]
    have := size_le_self m
    exact (show Nat.size m + 1 ≤ B + 1 by omega).trans
      ((show B + 1 ≤ B ^ 2 by nlinarith).trans (cmt_pow_mono hB (le_refl _) (by omega)))
  have hd1 : (sizeQ 1 + sizeQ (m : ℚ) + 1) ^ 2 ≤ B ^ 16 :=
    cmt_pow_mono hB (cmt_pow_op hB h1 hq) (by omega)
  have hd2 : (sizeQ 1 + sizeQ (1 / (m : ℚ)) + 1) ^ 2 ≤ B ^ 16 := by
    have h := cmt_pow_op hB (cmt_pow_mono hB h1 (by omega)) he0
    exact cmt_pow_mono hB h (by omega)
  have hceil : (sizeQ (1 / (1 / (m : ℚ))) + 1) ^ 2 ≤ B ^ 16 := by
    have h := cmt_pow_op hB hie (Nat.zero_le _)
    simpa only [Nat.add_zero] using cmt_pow_mono hB h (by omega)
  have hcastce : (castQ ⌈1 / (1 / (m : ℚ))⌉₊).time ≤ B ^ 16 := by
    simp only [castQ, time_charge, sizeN]
    exact (Nat.add_le_add_right hce 1).trans
      (cmt_pow_mono hB (cmt_pow_add hB (le_refl (B ^ 5)) (cmt_pow_one hB 5)) (by omega))
  have hd3 : (sizeQ 1 + sizeQ (⌈1 / (1 / (m : ℚ))⌉₊ : ℚ) + 1) ^ 2 ≤ B ^ 16 := by
    have h := cmt_pow_op hB (cmt_pow_mono hB h1 (by omega)) hcq
    exact cmt_pow_mono hB h (by omega)
  have h := cmt_pow_sum7 hB hcast hd1 hd2 hceil hcastce hd3 (Nat.zero_le _)
  have h' := cmt_pow_mono hB h (j := 20) (by omega)
  simp only [epsRoundM, time_bind, castQ, divQ, ceilQ, val_charge, time_charge] at h' ⊢
  simpa only [Nat.add_zero, Nat.add_assoc] using h'

theorem cmt_epsRoundM_eq_epsN (m : ℕ) : (epsRoundM m).val = epsN m := by
  rw [epsRoundM_val]
  simp [epsRound, epsN]

theorem cmt_orderM_time {n B : ℕ} (hB : 2 ≤ B) (hn : n ≤ B) : (orderM n).time ≤ B ^ 2 := by
  unfold orderM
  refine (hc_mapL_time_le _ (c := 0) (fun _ => le_refl 0) _).trans ?_
  simp only [List.length_finRange, Nat.zero_add, mul_one]
  have h2 : B + 1 ≤ B ^ 2 := by nlinarith
  omega

end Parameters

section Parsing

theorem cmt_anyL_time_le_mem {α : Type} (p : α → TimeM Bool) {c : ℕ} :
    ∀ (l : List α), (∀ a ∈ l, (p a).time ≤ c) → (anyL p l).time ≤ l.length * (c + 1) + 1
  | [], _ => by simp [anyL]
  | a :: l, h => by
    simp only [anyL, time_bind, time_charge, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := cmt_anyL_time_le_mem p l (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [Nat.succ_mul]
    omega

theorem cmt_edgeHitM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B) (a b : ℕ) {e : ℕ × ℕ}
    (he : e ∈ x.edges) (ha : sizeN a ≤ B) (hb : sizeN b ≤ B)
    (hL : (inputEnc x).length ≤ B) : (edgeHitM a b e).time ≤ B ^ 6 := by
  have he' := cmt_edge_sizeN x he
  have h3 : 2 * B + 1 ≤ B ^ 3 := by
    calc 2 * B + 1 ≤ 3 * B := by omega
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ B ^ 2)
      _ = B ^ 3 := by ring
  have h1 : (eqN e.1 a).time ≤ B ^ 3 := by
    simp only [eqN_time]
    exact (by omega : sizeN e.1 + sizeN a + 1 ≤ 2 * B + 1).trans h3
  have h2 : (eqN e.2 b).time ≤ B ^ 3 := by
    simp only [eqN_time]
    exact (by omega : sizeN e.2 + sizeN b + 1 ≤ 2 * B + 1).trans h3
  have h3' : (eqN e.1 b).time ≤ B ^ 3 := by
    simp only [eqN_time]
    exact (by omega : sizeN e.1 + sizeN b + 1 ≤ 2 * B + 1).trans h3
  have h4 : (eqN e.2 a).time ≤ B ^ 3 := by
    simp only [eqN_time]
    exact (by omega : sizeN e.2 + sizeN a + 1 ≤ 2 * B + 1).trans h3
  have h := cmt_pow_sum7 hB h1 h2 h3' h4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  simpa only [edgeHitM, time_bind, time_pure, Nat.add_zero, Nat.add_assoc] using h

theorem cmt_adjXM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hE : x.edges.length ≤ B) (hL : (inputEnc x).length ≤ B)
    (v u : Fin x.n) : (adjXM x v u).time ≤ B ^ 10 := by
  have hv : sizeN v.val ≤ B := by
    have hs : Nat.size v.val ≤ v.val := size_le_self _
    have ht := v.isLt
    exact hs.trans (by omega)
  have hu : sizeN u.val ≤ B := by
    have hs : Nat.size u.val ≤ u.val := size_le_self _
    have ht := u.isLt
    exact hs.trans (by omega)
  have hsame : (eqN v.val u.val).time ≤ B ^ 3 := by
    simp only [eqN_time]
    have h3 : 2 * B + 1 ≤ B ^ 3 := by
      calc 2 * B + 1 ≤ 3 * B := by omega
        _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ B ^ 2)
        _ = B ^ 3 := by ring
    exact (by omega : sizeN v.val + sizeN u.val + 1 ≤ 2 * B + 1).trans h3
  have hany : (anyL (edgeHitM v.val u.val) x.edges).time ≤ B ^ 9 := by
    refine (cmt_anyL_time_le_mem _ x.edges (fun e he => cmt_edgeHitM_time hB v.val u.val he hv hu hL)).trans ?_
    have h := cmt_pow_list hB (i := 1) (j := 6) (show x.edges.length ≤ B ^ 1 by simpa using hE)
      (le_refl (B ^ 6))
    simpa only [pow_one] using h
  by_cases hne : v.val = u.val
  · simp only [adjXM, time_bind, eqN_val, hne, decide_true, if_true, time_pure, add_zero]
    have ht : (eqN v.val u.val).time ≤ B ^ 10 := cmt_pow_mono hB hsame (by omega)
    simpa only [adjXM, time_bind, eqN_val, hne, decide_true, if_true, time_pure, add_zero] using ht
  · have htot := cmt_pow_add hB (cmt_pow_mono hB hsame (by omega)) hany
    simpa only [adjXM, time_bind, eqN_val, hne, decide_false, Bool.false_eq_true, if_false,
      Nat.add_assoc] using htot

theorem cmt_nblM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hE : x.edges.length ≤ B) (hL : (inputEnc x).length ≤ B)
    (v : Fin x.n) : (nblM x v).time ≤ B ^ 13 := by
  unfold nblM
  refine (filterL_time_le _ (c := B ^ 10) (fun u => cmt_adjXM_time hB hn hE hL v u) _).trans ?_
  have h := cmt_pow_list hB (i := 1) (j := 10)
    (show (List.finRange x.n).length ≤ B ^ 1 by simpa using hn) (le_refl (B ^ 10))
  simpa only [pow_one] using h

theorem cmt_nbTabM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hE : x.edges.length ≤ B) (hL : (inputEnc x).length ≤ B) :
    (nbTabM x).time ≤ B ^ 16 := by
  unfold nbTabM
  refine (tabM_time_le _ _ _ _ (fun v => cmt_nblM_time hB hn hE hL v)).trans ?_
  have h := cmt_pow_list hB (i := 1) (j := 13) (show x.n ≤ B ^ 1 by simpa using hn)
    (le_refl (B ^ 13))
  simpa only [pow_one, Nat.mul_add, Nat.mul_one] using h

theorem cmt_nblOf_length {x : FPTASInput} {B : ℕ} (hn : x.n ≤ B) (v : Fin x.n) :
    (nblOf x v).length ≤ B := by
  unfold nblOf
  exact (List.length_filter_le _ _).trans (by simpa using hn)

open CriticalCounting.Walks.Cost (foldlL)

/-- The usual tabulation bound at the input vertex count. -/
private theorem tabN {α : Type} {B n : ℕ} (hB : 2 ≤ B) (hn : n ≤ B)
    (f : Fin n → TimeM α) (a : α) (i : ℕ) (hf : ∀ v, (f v).time ≤ B ^ i) :
    (tabM n f a).time ≤ B ^ (1 + i + 2) := by
  refine (tabM_time_le _ _ _ _ hf).trans ?_
  simpa only [Nat.mul_add, Nat.mul_one] using
    cmt_pow_list hB (i := 1) (show n ≤ B ^ 1 by simpa using hn) (le_refl (B ^ i))

private theorem readN {α : Type} {B n : ℕ} (hB : 2 ≤ B) (hn : n ≤ B)
    (f : Fin n → α) (v : Fin n) {i : ℕ} (hi : 1 ≤ i) : (readV f v).time ≤ B ^ i :=
  (Nat.succ_le_of_lt v.isLt).trans (hn.trans (cmt_pow_self hB hi))

/-- The two endpoint sizes are bounded only for edges actually present in the input. -/
theorem cmt_insertEdgeM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hL : (inputEnc x).length ≤ B) (a : Fin x.n → Fin x.n → Bool)
    (e : ℕ × ℕ) (he : e ∈ x.edges) : (insertEdgeM x.n a e).time ≤ B ^ 17 := by
  have cmp {s t : ℕ} (hs : sizeN s ≤ B) (ht : sizeN t ≤ B) :
      sizeN s + sizeN t + 1 ≤ B ^ 3 :=
    cmt_pow_add hB (cmt_pow_add hB (i := 1) (by simpa using hs) (by simpa using ht))
      (cmt_pow_one hB _)
  have h1 := (cmt_edge_sizeN x he).1.trans hL
  have h2 := (cmt_edge_sizeN x he).2.trans hL
  have h3 : sizeN x.n ≤ B := (size_le_self _).trans hn
  simp only [insertEdgeM, time_bind, ltN_time, eqN_time]
  refine cmt_pow_add hB (i := 16) (cmt_pow_mono hB (cmp h1 h3) (by decide)) ?_
  refine cmt_pow_add hB (i := 15) (cmt_pow_mono hB (cmp h2 h3) (by decide)) ?_
  refine cmt_pow_add hB (i := 14) (cmt_pow_mono hB (cmp h1 h2) (by decide)) ?_
  split
  · refine tabN hB hn _ _ 11 fun v => ?_
    simp only [time_bind]
    refine cmt_pow_add hB (i := 10) (readN hB hn _ _ (by decide)) ?_
    refine tabN hB hn _ _ 7 fun w => ?_
    simp only [time_bind, time_pure, Nat.add_zero]
    refine cmt_pow_add hB (i := 6) (readN hB hn _ _ (by decide)) ?_
    exact cmt_edgeHitM_time hB _ _ he ((size_le_self _).trans (v.isLt.le.trans hn))
      ((size_le_self _).trans (w.isLt.le.trans hn)) hL
  · exact Nat.zero_le _

/-- One charged scan. The lower bound also applies to loops, padding and empty graphs. -/
theorem cmt_matrixM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hE : x.edges.length ≤ B) (hL : (inputEnc x).length ≤ B) :
    x.edges.length + 1 ≤ (matrixM x).time ∧ (matrixM x).time ≤ B ^ 21 := by
  have aux (l : List (ℕ × ℕ)) (hl : l ⊆ x.edges) (a : Fin x.n → Fin x.n → Bool) :
      l.length + 1 ≤ (foldlL (insertEdgeM x.n) a l).time ∧
      (foldlL (insertEdgeM x.n) a l).time ≤ l.length * (B ^ 17 + 1) + 1 := by
    induction l generalizing a with
    | nil => simp [foldlL]
    | cons e l ih =>
      have ha := cmt_insertEdgeM_time hB hn hL a e (hl List.mem_cons_self)
      have ht := ih (fun _ h => hl (List.mem_cons_of_mem _ h)) (insertEdgeM x.n a e).val
      simp only [foldlL, time_bind, time_charge, List.length_cons, Nat.succ_mul]
      omega
  unfold matrixM
  rw [time_bind]
  constructor
  · exact (aux x.edges (fun _ h => h) _).1.trans (Nat.le_add_left _ _)
  · refine cmt_pow_add hB (i := 20) ?_ ((aux x.edges (fun _ h => h) _).2.trans ?_)
    · refine cmt_pow_mono hB (tabN hB hn _ _ 3 fun v => ?_) (by decide)
      exact tabN hB hn _ _ 0 fun _ => Nat.zero_le _
    · exact cmt_pow_list hB (i := 1) (by simpa using hE) (le_refl (B ^ 17))

/-- The matrix and all predecessor rows are paid even on rejection. -/
theorem cmt_graphM_time {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hE : x.edges.length ≤ B) (hL : (inputEnc x).length ≤ B) :
    (graphM x).time ≤ B ^ 22 := by
  simp only [graphM, time_certify, graphRowsM, time_bind, time_pure, Nat.add_zero,
    neighboursM_val]
  refine cmt_pow_add hB (cmt_matrixM_time hB hn hE hL).2 ?_
  refine cmt_pow_add hB (i := 20) ?_ ?_
  · unfold neighboursM
    refine cmt_pow_mono hB (tabN hB hn _ _ 5 fun v => ?_) (by decide)
    simp only [time_bind]
    refine cmt_pow_add hB (i := 4) (readN hB hn _ _ (by decide)) ?_
    refine (filterL_time_le _ (c := B ^ 1) (fun w => readN hB hn _ _ (by decide)) _).trans ?_
    exact cmt_pow_list hB (i := 1) (by simpa using hn) (le_refl (B ^ 1))
  · refine cmt_pow_mono hB (tabN hB hn _ _ 11 fun v => ?_) (by decide)
    simp only [time_bind, readV_val]
    refine cmt_pow_add hB (i := 10) (readN hB hn _ _ (by decide)) ?_
    refine cmt_pow_add hB (i := 9) (readN hB hn _ _ (by decide)) ?_
    refine tabN hB hn _ _ 6 fun w => ?_
    simp only [time_bind, time_pure, Nat.add_zero]
    exact cmt_pow_add hB (i := 5) (readN hB hn _ _ (by decide))
      (cmt_eraseLM_time hB hn w _ (cmt_nblOf_length hn v))

theorem cmt_degOKM_time {d : ℕ} {x : FPTASInput} {B : ℕ} (hB : 2 ≤ B)
    (hn : x.n ≤ B) (hd : d ≤ B) (nb : Fin x.n → List (Fin x.n))
    (hnb : ∀ v, (nb v).length ≤ B) : (degOKM d x nb).time ≤ B ^ 10 := by
  have hadd : (addN d 1).time ≤ B ^ 2 := by
    simp only [addN, time_charge, sizeN, size_one]
    have hsd : Nat.size d ≤ d := size_le_self d
    have h2 : B + 2 ≤ B ^ 2 := by
      calc B + 2 ≤ B + B := by omega
        _ = 2 * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right _ hB
        _ = B ^ 2 := by ring
    omega
  have hbody : ∀ v : Fin x.n, (do
      let l ← readV nb v
      let k ← lengthL l
      leN k (d + 1) : TimeM Bool).time ≤ B ^ 6 := by
    intro v
    have hread : (readV nb v).time ≤ B ^ 3 := by
      simp only [readV, time_charge]
      have := v.isLt
      have h3 : 2 * B + 1 ≤ B ^ 3 := by
        calc 2 * B + 1 ≤ 3 * B := by omega
          _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ B ^ 2)
          _ = B ^ 3 := by ring
      exact (show v.val + 1 ≤ B by omega).trans (cmt_pow_self hB (by omega))
    have hlength : (lengthL (nb v)).time ≤ B ^ 3 := by
      simp only [lengthL, time_charge]
      have h3 : 2 * B + 1 ≤ B ^ 3 := by
        calc 2 * B + 1 ≤ 3 * B := by omega
          _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ B ^ 2)
          _ = B ^ 3 := by ring
      exact (show (nb v).length + 1 ≤ B + 1 by have := hnb v; omega).trans
        (show B + 1 ≤ B ^ 3 by nlinarith)
    have hle : (leN (nb v).length (d + 1)).time ≤ B ^ 3 := by
      simp only [leN_time, sizeN]
      have h1 : Nat.size (nb v).length ≤ (nb v).length := size_le_self _
      have h2 : Nat.size (d + 1) ≤ d + 1 := size_le_self _
      have hnv := hnb v
      have h3 : 2 * B + 2 ≤ B ^ 3 := by
        calc 2 * B + 2 ≤ 4 * B := by omega
          _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 4 ≤ B ^ 2)
          _ = B ^ 3 := by ring
      exact (by omega : Nat.size (nb v).length + Nat.size (d + 1) + 1 ≤ 2 * B + 2).trans h3
    have h := cmt_pow_sum7 hB hread hlength hle (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
    simpa only [time_bind, readV_val, lengthL, val_charge, Nat.add_zero, Nat.add_assoc] using h
  have hall : (allL (fun v => do
      let l ← readV nb v
      let k ← lengthL l
      leN k (d + 1)) (List.finRange x.n)).time ≤ B ^ 9 := by
    refine (allL_time_le _ (c := B ^ 6) hbody _).trans ?_
    have h := cmt_pow_list hB (i := 1) (j := 6)
      (show (List.finRange x.n).length ≤ B ^ 1 by simpa using hn) (le_refl (B ^ 6))
    simpa only [pow_one] using h
  have h := cmt_pow_add hB (cmt_pow_mono hB hadd (by omega)) hall
  simpa only [degOKM, time_bind, addN, val_charge, Nat.add_assoc] using h

theorem cmt_leN_one_time {m B : ℕ} (hB : 2 ≤ B) (hm : m ≤ B) : (leN 1 m).time ≤ B ^ 3 := by
  simp only [leN_time, sizeN, size_one]
  have h := size_le_self m
  have h3 : B + 2 ≤ B ^ 3 := by
    calc B + 2 ≤ 2 * B + 1 := by omega
      _ ≤ 3 * B := by omega
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ B ^ 2)
      _ = B ^ 3 := by ring
  omega

end Parsing

/-- **N8 `coreM_time`**, proved from the kit's joint time/size bound (`MSANodes.lean:115`). -/
theorem coreM_time_proof {d : ℕ} (kit : MSAKit d) (hkit : kit.OK) (K : MSAConsts d)
    (hK : BoundsK kit.tabQ K) :
    ∃ C : ℕ, ∀ x : FPTASInput, (coreMOf kit.zhatM K x).time ≤ ((inputEnc x).length + 2) ^ C := by
  obtain ⟨C0, hC⟩ := hkit.zhatM_time K hK
  let k := 2 * C0 + 20
  refine ⟨(d + 2) * (2 * k + 190), fun x => ?_⟩
  let R := (inputEnc x).length + 2
  let B := R ^ (d + 2)
  rw [pow_mul]
  change (coreMOf kit.zhatM K x).time ≤ B ^ (2 * k + 190)
  have hR : 2 ≤ R := by dsimp [R]; omega
  have hRB : R ≤ B := by
    dsimp [B]
    exact cmt_pow_self hR (by omega)
  have hB : 2 ≤ B := hR.trans hRB
  have hp := cmt_input_parts x
  have hn : x.n ≤ B := hp.1.trans (Nat.le_trans (Nat.le_add_right _ _) hRB)
  have hmB : x.m ≤ B := hp.2.1.trans (Nat.le_trans (Nat.le_add_right _ _) hRB)
  have hE : x.edges.length ≤ B := hp.2.2.trans (Nat.le_trans (Nat.le_add_right _ _) hRB)
  have hL : (inputEnc x).length ≤ B := (Nat.le_add_right _ _).trans hRB
  have hd : d ≤ B := by
    have h1 : d < 2 ^ d := Nat.lt_two_pow_self
    have h2 : 2 ^ d ≤ R ^ d := Nat.pow_le_pow_left hR d
    have h3 : R ^ d ≤ B := by
      dsimp [B]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.le_of_lt h1).trans (h2.trans h3)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hnb : ∀ v, ((graphM x).val.val.1 v).length ≤ B := by
    intro v
    simp only [graphM_val, graphSpec_nb]
    exact cmt_nblOf_length hn v
  have hparse : (graphM x).time + (degOKM d x (graphM x).val.val.1).time + (leN 1 x.m).time ≤
      B ^ 25 := by
    have h1 : (graphM x).time ≤ B ^ 22 :=
      cmt_pow_mono hB (cmt_graphM_time hB hn hE hL) (by omega)
    have h2 : (degOKM d x (graphM x).val.val.1).time ≤ B ^ 22 :=
      cmt_pow_mono hB (cmt_degOKM_time hB hn hd (graphM x).val.val.1 hnb) (by omega)
    have h3 : (leN 1 x.m).time ≤ B ^ 22 :=
      cmt_pow_mono hB (cmt_leN_one_time hB hmB) (by omega)
    have h := cmt_pow_sum7 hB h1 h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
    simpa only [Nat.add_zero] using h
  unfold coreMOf
  simp only [time_bind, val_bind]
  split_ifs with hb
  · simp only [graphM_val, graphSpec_nb] at hb ⊢
    simp only [degOKM_val, leN_val, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hD : DegOK d x := hb.1
    have hm : 1 ≤ x.m := hb.2
    simp only [graphM_val, graphSpec_nb] at hparse
    have hLm : (inputEnc x).length + x.m + 2 ≤ B ^ 2 := by
      have h2R : 2 * R ≤ R ^ 2 := by
        calc 2 * R ≤ R * R := Nat.mul_le_mul_right _ hR
          _ = R ^ 2 := by ring
      calc (inputEnc x).length + x.m + 2 ≤ 2 * R := by dsimp [R]; omega
        _ ≤ R ^ 2 := h2R
        _ ≤ B ^ 2 := Nat.pow_le_pow_left hRB 2
    have hcall : ∀ Tl : List (Fin x.n), Tl.Nodup → Tl.length ≤ B → ∀ u, u ∈ Tl →
        (kit.zhatM K x (graphSpec x) Tl u (epsRoundM x.m).val).time ≤ B ^ k ∧
          sizeQ (kit.zhatM K x (graphSpec x) Tl u (epsRoundM x.m).val).val ≤ B ^ k := by
      intro Tl hTl hlen u hu
      rw [cmt_epsRoundM_eq_epsN]
      have hc := hC x Tl u x.m hD hTl hu hm
      have hb' : ((inputEnc x).length + x.m + 2) ^ C0 ≤ B ^ k := by
        calc ((inputEnc x).length + x.m + 2) ^ C0 ≤ (B ^ 2) ^ C0 :=
          Nat.pow_le_pow_left hLm C0
          _ = B ^ (2 * C0) := by rw [← pow_mul]
          _ ≤ B ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
      exact ⟨hc.1.trans hb', hc.2.trans hb'⟩
    have hz : ∀ Tl : List (Fin x.n), Tl.Nodup → Tl.length ≤ B → ∀ u,
        (zhatFamM kit.zhatM K x (graphSpec x) (epsRoundM x.m).val Tl u).time ≤ B ^ (k + 20) ∧
          sizeQ (zhatFamM kit.zhatM K x (graphSpec x) (epsRoundM x.m).val Tl u).val ≤ B ^ (k + 20) := by
      intro Tl hTl hlen u
      apply cmt_zhatFamM_bounds hB (k := k) (by omega) kit.zhatM K x (graphSpec x)
        (epsRoundM x.m).val hn hd (fun v => cmt_nblOf_length hn v) Tl u hlen
      intro hu
      exact hcall Tl hTl hlen u hu
    have hlam : sizeQ (lamcQ d) ≤ B ^ (k + 20) :=
      cmt_pow_mono hB (cmt_lamcQ_size hB hd) (by omega)
    have hlen : (orderM x.n).val.length ≤ B := by
      rw [orderM_val, List.length_finRange]
      exact hn
    have hzEst := cmt_zEstM_bounds hB (k := k + 20) (by omega) hn (lamcQ d) (nblOf x)
      (zhatFamM kit.zhatM K x (graphSpec x) (epsRoundM x.m).val)
      (fun Tl hTlN hTl u hu => hz Tl hTlN hTl u) hlam (fun v => cmt_nblOf_length hn v)
      (orderM x.n).val (orderM x.n).val hlen (by rw [orderM_val]; exact List.nodup_finRange x.n) hlen
    rw [orderM_val] at hzEst
    have hzEst' : (zEstM (lamcQ d) (nblOf x)
        (zhatFamM kit.zhatM K x (graphSpec x) (epsRoundM x.m).val)
        (List.finRange x.n) (List.finRange x.n)).time ≤ B ^ (2 * k + 185) := by
      refine hzEst.1.trans ?_
      have hmul := cmt_pow_mul (B := B) (show x.n + 1 ≤ B ^ 2 by
        have h2 : B + 1 ≤ B ^ 2 := by nlinarith
        omega) (le_refl (B ^ (2 * (k + 20) + 143)))
      simpa only [List.length_finRange,
        show 2 + (2 * (k + 20) + 143) = 2 * k + 185 by omega] using hmul
    have heps : (epsRoundM x.m).time ≤ B ^ (2 * k + 185) :=
      cmt_pow_mono hB (cmt_epsRoundM_time hB hmB) (by omega)
    have horder : (orderM x.n).time ≤ B ^ (2 * k + 185) :=
      cmt_pow_mono hB (cmt_orderM_time hB hn) (by omega)
    have hlamt : (lamcQM d).time ≤ B ^ (2 * k + 185) :=
      cmt_pow_mono hB (cmt_lamcQM_time hB hd) (by omega)
    have hparse' : (graphM x).time + (degOKM d x (nblOf x)).time + (leN 1 x.m).time ≤
        B ^ (2 * k + 185) := cmt_pow_mono hB hparse (by omega)
    have htotal := cmt_pow_sum5 hB hparse' heps horder hlamt hzEst'
    have htotal' := cmt_pow_mono hB htotal (j := 2 * k + 190) (by omega)
    simpa only [time_bind, epsRoundM_val, orderM_val, lamcQM_val, Nat.add_assoc] using htotal'
  · simp only [time_pure, add_zero]
    have hfalse := cmt_pow_mono hB hparse (j := 2 * k + 190) (by omega)
    simpa only [Nat.add_assoc] using hfalse

end CritFPTAS.MSA.N
