import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Reduction
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign

/-!
# CA-1 v2, P7 (altAgy, R). Cycle-sign and `D4.cyclesOK` ↔ `Equiv.Perm` equivalence

Connects `D4.tour`, `D4.cyclesOK`, `D4.parity`, `D4.signed`, and `P7.cycleSign` to fixed-point-free
permutations `π : Equiv.Perm α` and their sign `Equiv.Perm.sign π`:
1. `perm_sign_eq_evenMin_card`: for fixed-point-free `π : Equiv.Perm α` and injective `id : α → ℕ`,
   `((-1 : ℂ) ^ #{a | evenMin id π a}) = ((Equiv.Perm.sign π : ℤ) : ℂ)`.
2. `tour_eq_orbit` / `parity_eq_evenMin`: `D4.tour` traces the exact cycle of `π`, so `D4.parity`
   coincides with `evenMin (parityKey qOf id) π` (output dart first, identifier second).
3. `cycleSign_prod_eq_perm_sign`: on wired frames with `F.recd.base.sgn = F.hist.src.sign`,
   `((W.map (D4.emit L x w ms)).map (P7.cycleSign x)).prod = ((Equiv.Perm.sign π : ℤ) : ℂ)`.
4. `cyclesOK_of_perm` and `perm_of_cyclesOK`: exact equivalence between `D4.cyclesOK ms` and
   fixed-point-free permutations `π : Equiv.Perm α` (when outputs are distinct).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.R.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1. Fixed-point-free permutations and even-cycle minima -/

section PermSign

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Indicator that `a` is the minimum-`id` element of an even-length cycle of `π`. -/
def evenMin (id : α → ℕ) (π : Equiv.Perm α) (a : α) : Bool :=
  decide ((π.cycleOf a).supportFinset.card % 2 = 0) &&
    decide (∀ b ∈ (π.cycleOf a).supportFinset, id a ≤ id b)

private theorem cycleOf_mem_factors {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (a : α) :
    π.cycleOf a ∈ π.cycleFactorsFinset :=
  Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_supportFinset_iff.mpr (hfix a))

private theorem cycleOf_isCycle {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (a : α) :
    (π.cycleOf a).IsCycle :=
  (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (cycleOf_mem_factors hfix a)).1

private theorem cycleOf_pow_apply {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (a : α) :
    ∀ n : ℕ, ((π.cycleOf a) ^ n) a = (π ^ n) a
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, cycleOf_pow_apply hfix a n, pow_succ', Equiv.Perm.mul_apply]
    have hmem : (π ^ n) a ∈ (π.cycleOf a).supportFinset :=
      (Equiv.Perm.mem_supportFinset_cycleOf_iff' (hfix a)).mpr ⟨n, by simp⟩
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (cycleOf_mem_factors hfix a)).2 _ hmem

theorem perm_pow_card_eq_self {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (a : α) :
    (π ^ (π.cycleOf a).supportFinset.card) a = a := by
  rw [← cycleOf_pow_apply hfix a, ← (cycleOf_isCycle hfix a).orderOf, pow_orderOf_eq_one]
  rfl

theorem perm_pow_ne_self_of_lt {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (a : α)
    {t : ℕ} (ht0 : 0 < t) (ht : t < (π.cycleOf a).supportFinset.card) :
    (π ^ t) a ≠ a := by
  intro heq
  have hpow1 : (π.cycleOf a) ^ t = 1 := by
    ext b
    rw [Equiv.Perm.one_apply]
    by_cases hb : b ∈ (π.cycleOf a).supportFinset
    · obtain ⟨j, rfl⟩ := ((Equiv.Perm.mem_supportFinset_cycleOf_iff' (hfix a)).mp hb).exists_nat_pow_eq
      have hcomm : (π.cycleOf a) ^ t * (π.cycleOf a) ^ j = (π.cycleOf a) ^ j * (π.cycleOf a) ^ t := by
        rw [← pow_add, ← pow_add, add_comm]
      rw [← cycleOf_pow_apply hfix a j]
      calc ((π.cycleOf a) ^ t) (((π.cycleOf a) ^ j) a)
          = ((π.cycleOf a) ^ t * (π.cycleOf a) ^ j) a := rfl
        _ = ((π.cycleOf a) ^ j * (π.cycleOf a) ^ t) a := by rw [hcomm]
        _ = ((π.cycleOf a) ^ j) (((π.cycleOf a) ^ t) a) := rfl
        _ = ((π.cycleOf a) ^ j) a := by rw [cycleOf_pow_apply hfix a t, heq]
    · have hfb : (π.cycleOf a) b = b := Equiv.Perm.notMem_supportFinset_iff.mp hb
      exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfb t
  have hdvd : orderOf (π.cycleOf a) ∣ t := orderOf_dvd_of_pow_eq_one hpow1
  rw [(cycleOf_isCycle hfix a).orderOf] at hdvd
  have hle := Nat.le_of_dvd ht0 hdvd
  omega

theorem mem_support_cycleOf_iff_range {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (a b : α) :
    b ∈ (π.cycleOf a).supportFinset ↔
      b ∈ (List.range (π.cycleOf a).supportFinset.card).map (fun t => (π ^ t) a) := by
  set k := (π.cycleOf a).supportFinset.card
  have hk_pos : 0 < k := by have := (cycleOf_isCycle hfix a).two_le_card_supportFinset; omega
  rw [List.mem_map]
  constructor
  · intro hb
    obtain ⟨i, rfl⟩ := ((Equiv.Perm.mem_supportFinset_cycleOf_iff' (hfix a)).mp hb).exists_nat_pow_eq
    refine ⟨i % k, List.mem_range.mpr (Nat.mod_lt i hk_pos), ?_⟩
    have hdiv : k * (i / k) + i % k = i := Nat.div_add_mod i k
    have hmul : ∀ q : ℕ, (π ^ (k * q)) a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, perm_pow_card_eq_self hfix a, ih]
    conv_rhs => rw [← hdiv]
    rw [add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  · rintro ⟨t, _, rfl⟩
    exact (Equiv.Perm.mem_supportFinset_cycleOf_iff' (hfix a)).mpr ⟨t, by simp⟩

private theorem cycleOf_eq_of_mem_factors {π : Equiv.Perm α} {c : Equiv.Perm α}
    (hc : c ∈ π.cycleFactorsFinset) {a : α} (ha : a ∈ c.supportFinset) :
    π.cycleOf a = c := by
  have hca : c a ≠ a := Equiv.Perm.mem_supportFinset_iff.mp ha
  have hπa : π a ≠ a := by
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 a ha]; exact hca
  have hmem : π.cycleOf a ∈ π.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_supportFinset_iff.mpr hπa)
  by_contra hne
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hmem hc hne
  have ha1 : a ∈ (π.cycleOf a).supportFinset :=
    (Equiv.Perm.mem_supportFinset_cycleOf_iff' hπa).mpr (Equiv.Perm.SameCycle.refl π a)
  exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) ha1 ha

/-- For a fixed-point-free permutation `π` on a finite type with injective `id : α → ℕ`,
`(-1)^(#{a | evenMin id π a}) = Equiv.Perm.sign π` in `ℂ`. -/
theorem perm_sign_eq_evenMin_card {id : α → ℕ} (hid : Function.Injective id)
    (π : Equiv.Perm α) (hfix : ∀ a, π a ≠ a) :
    ((-1 : ℂ) ^ (univ.filter fun a => evenMin id π a = true).card) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) := by
  have hcard : (univ.filter fun a => evenMin id π a = true).card =
      (π.cycleFactorsFinset.filter fun c => c.supportFinset.card % 2 = 0).card := by
    refine Finset.card_bij (fun a _ => π.cycleOf a) ?_ ?_ ?_
    · intro a ha
      have hev := (Finset.mem_filter.mp ha).2
      simp only [evenMin, Bool.and_eq_true, decide_eq_true_eq] at hev
      exact Finset.mem_filter.mpr ⟨cycleOf_mem_factors hfix a, hev.1⟩
    · intro a₁ ha₁ a₂ ha₂ hcyc
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      simp only [evenMin, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      have ha₁_in : a₁ ∈ (π.cycleOf a₁).supportFinset :=
        (Equiv.Perm.mem_supportFinset_cycleOf_iff' (hfix a₁)).mpr (Equiv.Perm.SameCycle.refl π a₁)
      have ha₂_in : a₂ ∈ (π.cycleOf a₂).supportFinset :=
        (Equiv.Perm.mem_supportFinset_cycleOf_iff' (hfix a₂)).mpr (Equiv.Perm.SameCycle.refl π a₂)
      have hle1 : id a₁ ≤ id a₂ := h1.2 a₂ (hcyc ▸ ha₂_in)
      have hle2 : id a₂ ≤ id a₁ := h2.2 a₁ (hcyc.symm ▸ ha₁_in)
      exact hid (le_antisymm hle1 hle2)
    · intro c hc
      obtain ⟨hcf, hev⟩ := Finset.mem_filter.mp hc
      have hne : c.supportFinset.Nonempty := by
        have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).1.two_le_card_supportFinset
        exact Finset.card_pos.mp (by omega)
      obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image c.supportFinset id hne
      have hca : π.cycleOf a = c := cycleOf_eq_of_mem_factors hcf ha_mem
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, hca⟩
      simp only [evenMin, Bool.and_eq_true, decide_eq_true_eq, hca]
      exact ⟨hev, ha_min⟩
  rw [hcard]
  -- Expand `Equiv.Perm.sign π` over `π.cycleFactorsFinset`
  have hcomm : (↑π.cycleFactorsFinset : Set (Equiv.Perm α)).Pairwise Commute :=
    fun c₁ hc₁ c₂ hc₂ hne => (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hne).commute
  have hprod : π = π.cycleFactorsFinset.noncommProd _root_.id hcomm :=
    (Equiv.Perm.cycleFactorsFinset_noncommProd π hcomm).symm
  have hsign_prod : Equiv.Perm.sign π = ∏ c ∈ π.cycleFactorsFinset, Equiv.Perm.sign c := by
    conv_lhs => rw [hprod]
    rw [map_noncommProd, Finset.noncommProd_eq_prod]
    rfl
  have hcoe_prod : ((∏ c ∈ π.cycleFactorsFinset, Equiv.Perm.sign c : ℤˣ) : ℤ) =
      ∏ c ∈ π.cycleFactorsFinset, ((Equiv.Perm.sign c : ℤˣ) : ℤ) :=
    map_prod (Units.coeHom ℤ) _ _
  rw [hsign_prod, hcoe_prod, Int.cast_prod]
  have hfactor : ∀ c ∈ π.cycleFactorsFinset,
      ((Equiv.Perm.sign c : ℤ) : ℂ) = if c.supportFinset.card % 2 = 0 then (-1 : ℂ) else 1 := by
    intro c hc
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    rw [hcyc.sign]
    have hneg : ((-(-1 : ℤˣ) ^ c.supportFinset.card : ℤˣ) : ℂ) = -((-1 : ℂ) ^ c.supportFinset.card) := by
      simp
    rw [hneg]
    rcases Nat.even_or_odd' c.supportFinset.card with ⟨k, hk | hk⟩
    · rw [hk]; simp [pow_mul]
    · rw [hk]; simp [pow_add, pow_mul]
  rw [Finset.prod_congr rfl hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

end PermSign

/-! ## Section 2. `D4.tour`, `D4.parity`, `D4.cyclesOK`, and `P7.cycleSign` -/

section D4Cycles

variable {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

private theorem find?_eq_some_of_nodup {ms : List (D4.Inc d)}
    (hnd : (ms.map fun q => q.2.rid).Nodup) {q : D4.Inc d} (hq : q ∈ ms) :
    (ms.find? fun u => u.2.rid == q.2.rid) = some q := by
  induction ms with
  | nil => simp at hq
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp
    · have hne : u.2.rid ≠ q.2.rid := fun heq => hnd.1 (List.mem_map.mpr ⟨q, hq', heq.symm⟩)
      simp [beq_false_of_ne hne, ih hnd.2 hq']

theorem tour_eq_orbit {ms : List (D4.Inc d)} (hnd : (ms.map fun q => q.2.rid).Nodup)
    {id : α → ℕ} (hid : Function.Injective id)
    {qOf : α → D4.Inc d} (hmem : ∀ a, qOf a ∈ ms) (hrid : ∀ a, (qOf a).2.rid = id a)
    {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (hrcv : ∀ a, (qOf a).2.rcv = some (id (π a)))
    (a : α) :
    ∀ (m t fuel : ℕ), 1 ≤ m → t + m = (π.cycleOf a).supportFinset.card → m ≤ fuel →
      D4.tour ms (id a) fuel (id ((π ^ t) a)) =
        some ((List.range m).map fun j => qOf ((π ^ (t + j)) a))
  | 0, _, _, hm, _, _ => by omega
  | 1, t, fuel, _, htm, hmf => by
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold D4.tour
    have hf : (ms.find? fun u => u.2.rid == id ((π ^ t) a)) = some (qOf ((π ^ t) a)) := by
      have h := find?_eq_some_of_nodup hnd (hmem ((π ^ t) a))
      rwa [hrid] at h
    have hnext : π ((π ^ t) a) = a := by
      have h1 : π ((π ^ t) a) = (π ^ (t + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, htm, perm_pow_card_eq_self hfix a]
    simp only [hf, Option.bind_eq_bind, Option.bind_some, hrcv, hnext, ↓reduceIte, pure,
      List.range_one, List.map_singleton, Nat.add_zero]
  | m + 2, t, fuel, _, htm, hmf => by
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold D4.tour
    have hf : (ms.find? fun u => u.2.rid == id ((π ^ t) a)) = some (qOf ((π ^ t) a)) := by
      have h := find?_eq_some_of_nodup hnd (hmem ((π ^ t) a))
      rwa [hrid] at h
    have hstep : π ((π ^ t) a) = (π ^ (t + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
    have hne : id ((π ^ (t + 1)) a) ≠ id a := fun h =>
      perm_pow_ne_self_of_lt hfix a (by omega) (by omega) (hid h)
    have ih := tour_eq_orbit hnd hid hmem hrid hfix hrcv a (m + 1) (t + 1) fuel'
      (by omega) (by omega) (by omega)
    simp only [hf, Option.bind_eq_bind, Option.bind_some, hrcv, hstep, hne, ↓reduceIte, ih, pure]
    congr 1
    rw [List.range_succ_eq_map (n := m + 1), List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [show t + 1 + j = t + (j + 1) by omega]

theorem tour_full_eq_orbit {ms : List (D4.Inc d)} (hnd : (ms.map fun q => q.2.rid).Nodup)
    (hlen : ms.length = Fintype.card α)
    {id : α → ℕ} (hid : Function.Injective id)
    {qOf : α → D4.Inc d} (hmem : ∀ a, qOf a ∈ ms) (hrid : ∀ a, (qOf a).2.rid = id a)
    {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (hrcv : ∀ a, (qOf a).2.rcv = some (id (π a)))
    (a : α) :
    D4.tour ms (qOf a).2.rid ms.length (qOf a).2.rid =
      some ((List.range (π.cycleOf a).supportFinset.card).map fun t => qOf ((π ^ t) a)) := by
  rw [hrid]
  have h2 := (cycleOf_isCycle hfix a).two_le_card_supportFinset
  have hle : (π.cycleOf a).supportFinset.card ≤ ms.length := by
    rw [hlen]; exact Finset.card_le_univ _
  simpa using tour_eq_orbit hnd hid hmem hrid hfix hrcv a (π.cycleOf a).supportFinset.card 0 ms.length
    (by omega) (by omega) hle

private theorem lex_le_iff {M x y u v : ℕ} (hu : u < M) (hv : v < M) :
    x * M + u ≤ y * M + v ↔ x < y ∨ (x = y ∧ u ≤ v) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
    · exact Or.inl hxy
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (y+1) * M ≤ x * M := Nat.mul_le_mul_right _ hxy
      have e : (y+1) * M = y * M + M := Nat.succ_mul y M
      omega
  · rintro (hxy | ⟨rfl, h⟩)
    · have : (x+1) * M ≤ y * M := Nat.mul_le_mul_right _ hxy
      have e : (x+1) * M = x * M + M := Nat.succ_mul x M
      omega
    · omega

private theorem lt_sup_succ (id : α → ℕ) (a : α) : id a < univ.sup id + 1 :=
  Nat.lt_succ_of_le (le_sup (f := id) (mem_univ a))

/-- The comparison key of `D4.parity` (`D4.leastFirst`) on a list indexed by `α`:
the output dart `D4.cycleKey` first, the identifier second. -/
def parityKey (qOf : α → D4.Inc d) (id : α → ℕ) (a : α) : ℕ :=
  D4.cycleKey (qOf a) * (univ.sup id + 1) + id a

theorem parityKey_injective {qOf : α → D4.Inc d} {id : α → ℕ} (hid : Function.Injective id) :
    Function.Injective (parityKey qOf id) := by
  intro a b h
  apply hid
  have h1 := (lex_le_iff (lt_sup_succ id a) (lt_sup_succ id b)).mp h.le
  have h2 := (lex_le_iff (lt_sup_succ id b) (lt_sup_succ id a)).mp h.ge
  rcases h1 with h1 | ⟨_, h1⟩ <;> rcases h2 with h2 | ⟨_, h2⟩ <;> omega

theorem parity_eq_evenMin {ms : List (D4.Inc d)} (hnd : (ms.map fun q => q.2.rid).Nodup)
    (hlen : ms.length = Fintype.card α)
    {id : α → ℕ} (hid : Function.Injective id)
    {qOf : α → D4.Inc d} (hmem : ∀ a, qOf a ∈ ms) (hrid : ∀ a, (qOf a).2.rid = id a)
    (hmat : ∀ a, (qOf a).1.ch = .mat)
    {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (hrcv : ∀ a, (qOf a).2.rcv = some (id (π a)))
    (a : α) :
    D4.parity ms (qOf a) = evenMin (parityKey qOf id) π a := by
  have hpos : 0 < (π.cycleOf a).supportFinset.card := by
    have := (cycleOf_isCycle hfix a).two_le_card_supportFinset
    omega
  obtain ⟨k, hk⟩ : ∃ k, (π.cycleOf a).supportFinset.card = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨rest, he⟩ : ∃ rest, qOf a :: rest =
      (List.range (π.cycleOf a).supportFinset.card).map fun t => qOf ((π ^ t) a) := by
    rw [hk, List.range_succ_eq_map, List.map_cons, pow_zero, Equiv.Perm.one_apply]
    exact ⟨_, rfl⟩
  unfold D4.parity evenMin
  rw [if_pos (hmat a), tour_full_eq_orbit hnd hlen hid hmem hrid hfix hrcv a]
  simp only []
  congr 1
  · rw [List.length_map, List.length_range]
  · rw [← he]
    simp only [D4.leastFirst]
    rw [he, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro h b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((mem_support_cycleOf_iff_range hfix a b).mp hb)
      have h1 := h _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      rw [decide_eq_true_iff, hrid, hrid] at h1
      rw [parityKey, parityKey, lex_le_iff (lt_sup_succ id a) (lt_sup_succ id _)]
      exact h1
    · intro h y hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      have h1 := h _ ((mem_support_cycleOf_iff_range hfix a _).mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))
      rw [parityKey, parityKey, lex_le_iff (lt_sup_succ id a) (lt_sup_succ id _)] at h1
      rw [decide_eq_true_iff, hrid, hrid]
      exact h1

private theorem sgnC_xor (a b : Bool) :
    PhiIn.sgnC (a ^^ b) = PhiIn.sgnC a * PhiIn.sgnC b := by
  cases a <;> cases b <;> simp [PhiIn.sgnC]

private theorem foldl_xor_sgnC (ms : List (D4.Inc d)) (l : List (D4.Inc d)) (b₀ : Bool) :
    PhiIn.sgnC (l.foldl (fun b q => b ^^ D4.parity ms q) b₀) =
      PhiIn.sgnC b₀ * (-1 : ℂ) ^ (l.filter (D4.parity ms)).length := by
  induction l generalizing b₀ with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih, sgnC_xor]
    cases hp : D4.parity ms q <;> simp [PhiIn.sgnC, pow_succ]

/-- On any wired frame list `W` with `ms = D4.matrix W` and `F.recd.base.sgn = F.hist.src.sign`,
if `ms` matches `π : Equiv.Perm α` (`∀ a, π a ≠ a`), then the product of `P7.cycleSign` is
`((Equiv.Perm.sign π : ℤ) : ℂ)`. -/
theorem cycleSign_prod_eq_perm_sign {t : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t)
    (W : List (D4.Frame d x.t))
    (hsgn : ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign)
    (hnd : ((D4.matrix W).map fun q => q.2.rid).Nodup)
    (hlen : (D4.matrix W).length = Fintype.card α)
    {id : α → ℕ} (hid : Function.Injective id)
    {qOf : α → D4.Inc d} (hmem : ∀ a, qOf a ∈ D4.matrix W)
    (hsurj : ∀ q ∈ D4.matrix W, ∃ a, qOf a = q)
    (hrid : ∀ a, (qOf a).2.rid = id a)
    (hmat : ∀ a, (qOf a).1.ch = .mat)
    {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (hrcv : ∀ a, (qOf a).2.rcv = some (id (π a))) :
    ((W.map (D4.emit L x w (D4.matrix W))).map (P7.cycleSign x)).prod =
      ((Equiv.Perm.sign π : ℤ) : ℂ) := by
  set ms := D4.matrix W
  have hprod_each : ∀ F ∈ W,
      P7.cycleSign x (D4.emit L x w ms F) =
        (-1 : ℂ) ^ ((D4.rows F.recd).filter (D4.parity ms)).length := by
    intro F hF
    unfold P7.cycleSign D4.emit D4.signed
    have hfold : ∀ (l : List (D4.Inc d)) (b₀ : Bool),
        (b₀ ^^ l.foldl (fun b q => b ^^ D4.parity ms q) b₀) =
          l.foldl (fun b q => b ^^ D4.parity ms q) false := by
      intro l b₀
      have hshift : ∀ (l : List (D4.Inc d)) (b₁ b₂ : Bool),
          (l.foldl (fun b q => b ^^ D4.parity ms q) (b₁ ^^ b₂)) =
            (b₁ ^^ (l.foldl (fun b q => b ^^ D4.parity ms q) b₂)) := by
        intro l'
        induction l' with
        | nil => intros; rfl
        | cons q l' ih =>
          intro b₁ b₂
          simp only [List.foldl_cons, Bool.xor_assoc]
          exact ih b₁ (b₂ ^^ D4.parity ms q)
      have h1 := hshift l b₀ false
      simp only [Bool.xor_false] at h1
      rw [h1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    dsimp only
    rw [hsgn F hF, hfold, foldl_xor_sgnC]
    simp [PhiIn.sgnC]
  rw [List.map_map]
  dsimp only [Function.comp_def]
  rw [List.map_congr_left fun F hF => hprod_each F hF]
  have hprod_pow : ∀ (l : List (D4.Frame d x.t)),
      (l.map fun F => (-1 : ℂ) ^ ((D4.rows F.recd).filter (D4.parity ms)).length).prod =
        (-1 : ℂ) ^ ((l.flatMap fun F => D4.rows F.recd).filter (D4.parity ms)).length := by
    intro l
    induction l with
    | nil => simp
    | cons F l ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.filter_append,
        List.length_append, pow_add]
  rw [hprod_pow]
  -- Since `parity ms q = true → q.1.ch = .mat`, filtering all rows by `parity ms` equals filtering `ms`
  have hfilt_eq : ((W.flatMap fun F => D4.rows F.recd).filter (D4.parity ms)) =
      ms.filter (D4.parity ms) := by
    unfold ms D4.matrix
    rw [List.filter_filter]
    refine List.filter_congr fun q _ => ?_
    cases hc : q.1.ch <;> simp [D4.parity, hc]
  rw [hfilt_eq]
  -- Compare `(ms.filter (D4.parity ms)).length` with
  -- `(univ.filter fun a => evenMin (parityKey qOf id) π a = true).card`
  have hms_nd : ms.Nodup := List.Nodup.of_map (fun q : D4.Inc d => q.2.rid) hnd
  have hfilt_nd : (ms.filter (D4.parity ms)).Nodup := hms_nd.filter _
  rw [← List.toFinset_card_of_nodup hfilt_nd]
  have hcard : (ms.filter (D4.parity ms)).toFinset.card =
      (univ.filter fun a => evenMin (parityKey qOf id) π a = true).card := by
    refine Finset.card_bij (fun q _ => Classical.choose (hsurj q (List.mem_filter.mp (List.mem_toFinset.mp ‹_›)).1))
      ?_ ?_ ?_
    · intro q hq
      have hq' := List.mem_filter.mp (List.mem_toFinset.mp hq)
      set a := Classical.choose (hsurj q hq'.1)
      have ha : qOf a = q := Classical.choose_spec (hsurj q hq'.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
      rw [← parity_eq_evenMin hnd hlen hid hmem hrid hmat hfix hrcv a, ha]
      exact hq'.2
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 := Classical.choose_spec (hsurj q₁ (List.mem_filter.mp (List.mem_toFinset.mp hq₁)).1)
      have h2 := Classical.choose_spec (hsurj q₂ (List.mem_filter.mp (List.mem_toFinset.mp hq₂)).1)
      rw [← h1, ← h2, heq]
    · intro a ha
      have hev := (Finset.mem_filter.mp ha).2
      have hq_mem : qOf a ∈ (ms.filter (D4.parity ms)).toFinset := by
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨hmem a, ?_⟩
        rw [parity_eq_evenMin hnd hlen hid hmem hrid hmat hfix hrcv a]
        exact hev
      refine ⟨qOf a, hq_mem, ?_⟩
      have hspec := Classical.choose_spec (hsurj (qOf a) (hmem a))
      have hrid_eq : id (Classical.choose (hsurj (qOf a) (hmem a))) = id a := by
        rw [← hrid, hspec, hrid]
      exact hid hrid_eq
  rw [hcard]
  exact perm_sign_eq_evenMin_card (parityKey_injective hid) π hfix

/-- If `ms` matches a fixed-point-free permutation `π` and has distinct output darts, then
`D4.cyclesOK ms` holds. -/
theorem cyclesOK_of_perm {ms : List (D4.Inc d)} (hnd : (ms.map fun q => q.2.rid).Nodup)
    (hlen : ms.length = Fintype.card α)
    {id : α → ℕ} (hid : Function.Injective id)
    {qOf : α → D4.Inc d} (hmem : ∀ a, qOf a ∈ ms)
    (hsurj : ∀ q ∈ ms, ∃ a, qOf a = q)
    (hrid : ∀ a, (qOf a).2.rid = id a)
    {π : Equiv.Perm α} (hfix : ∀ a, π a ≠ a) (hrcv : ∀ a, (qOf a).2.rcv = some (id (π a)))
    (hout : Function.Injective fun a => (qOf a).1.matIO.map Prod.fst) :
    D4.cyclesOK ms := by
  have hms_nd : ms.Nodup := List.Nodup.of_map (fun q : D4.Inc d => q.2.rid) hnd
  have hq_inj : Function.Injective qOf := fun a b h => hid (by rw [← hrid, h, hrid])
  refine ⟨hnd, ?_, ?_⟩
  · -- `(ms.map fun q => q.2.rcv).Nodup`
    rw [List.nodup_map_iff_inj_on hms_nd]
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨a₁, rfl⟩ := hsurj q₁ hq₁
    obtain ⟨a₂, rfl⟩ := hsurj q₂ hq₂
    rw [hrcv a₁, hrcv a₂] at heq
    have : a₁ = a₂ := π.injective (hid (Option.some.inj heq))
    rw [this]
  · intro q hq
    obtain ⟨a, rfl⟩ := hsurj q hq
    refine ⟨(List.range (π.cycleOf a).supportFinset.card).map fun t => qOf ((π ^ t) a),
      tour_full_eq_orbit hnd hlen hid hmem hrid hfix hrcv a, ?_, ?_⟩
    · rw [List.length_map, List.length_range]
      exact (cycleOf_isCycle hfix a).two_le_card_supportFinset
    · rw [List.map_map]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Function.comp_def] at heq
      have hp : (π ^ t₁) a = (π ^ t₂) a := hout heq
      have ht₁' := List.mem_range.mp ht₁
      have ht₂' := List.mem_range.mp ht₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hdiff : (π ^ (t₂ - t₁)) a = a := by
          have : (π ^ t₁) ((π ^ (t₂ - t₁)) a) = (π ^ t₁) a := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hp.symm
          exact (π ^ t₁).injective this
        exact perm_pow_ne_self_of_lt hfix a (by omega) (by omega) hdiff
      · have hdiff : (π ^ (t₁ - t₂)) a = a := by
          have : (π ^ t₂) ((π ^ (t₁ - t₂)) a) = (π ^ t₂) a := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hp
          exact (π ^ t₂).injective this
        exact perm_pow_ne_self_of_lt hfix a (by omega) (by omega) hdiff

/-- Conversely, `D4.cyclesOK ms` on a list indexed by `α` induces a unique fixed-point-free
permutation `π : Equiv.Perm α` matching `rcv`. -/
theorem perm_of_cyclesOK {ms : List (D4.Inc d)} (hOK : D4.cyclesOK ms)
    (hlen : ms.length = Fintype.card α)
    {id : α → ℕ} (hid : Function.Injective id)
    {qOf : α → D4.Inc d} (hmem : ∀ a, qOf a ∈ ms)
    (hsurj : ∀ q ∈ ms, ∃ a, qOf a = q)
    (hrid : ∀ a, (qOf a).2.rid = id a) :
    ∃! π : Equiv.Perm α, (∀ a, π a ≠ a) ∧ ∀ a, (qOf a).2.rcv = some (id (π a)) := by
  have hstep : ∀ a : α, ∃ b : α, b ≠ a ∧ (qOf a).2.rcv = some (id b) := by
    intro a
    obtain ⟨cycle, htour, hlen2, _⟩ := hOK.2.2 (qOf a) (hmem a)
    have hpos : 0 < ms.length := List.length_pos_of_mem (hmem a)
    obtain ⟨f', hf'⟩ : ∃ f', ms.length = f' + 1 := ⟨ms.length - 1, by omega⟩
    rw [hf'] at htour
    unfold D4.tour at htour
    rw [find?_eq_some_of_nodup hOK.1 (hmem a)] at htour
    simp only [Option.bind_eq_bind, Option.bind_some] at htour
    cases hrc : (qOf a).2.rcv with
    | none => simp [hrc] at htour
    | some j =>
      simp only [hrc, Option.bind_some] at htour
      split_ifs at htour with hj
      · simp only [pure, Option.some.injEq] at htour
        rw [← htour] at hlen2; simp only [List.length_singleton] at hlen2; omega
      · cases hrest : D4.tour ms (qOf a).2.rid f' j with
        | none => simp [hrest] at htour
        | some tl =>
          cases f' with
          | zero => simp [D4.tour] at hrest
          | succ f'' =>
            unfold D4.tour at hrest
            cases hfind : (ms.find? fun u => u.2.rid == j) with
            | none => simp [Option.bind_eq_bind, hfind] at hrest
            | some q' =>
              have hq'_mem : q' ∈ ms := List.mem_of_find?_eq_some hfind
              have hq'_rid : q'.2.rid = j := by simpa using List.find?_some hfind
              obtain ⟨b, rfl⟩ := hsurj q' hq'_mem
              refine ⟨b, ?_, by rw [← hq'_rid, hrid]⟩
              intro hba; subst hba
              exact hj (hq'_rid.symm)
  choose f hf_ne hf_rcv using hstep
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    have hrcv_eq : (qOf a₁).2.rcv = (qOf a₂).2.rcv := by rw [hf_rcv, hf_rcv, heq]
    have hms_nd : ms.Nodup := List.Nodup.of_map (fun q : D4.Inc d => q.2.rid) hOK.1
    have hq_eq : qOf a₁ = qOf a₂ :=
      (List.nodup_map_iff_inj_on hms_nd).mp hOK.2.1 (qOf a₁) (hmem a₁) (qOf a₂) (hmem a₂) hrcv_eq
    exact hid (by rw [← hrid, hq_eq, hrid])
  let π : Equiv.Perm α := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, ⟨hf_ne, hf_rcv⟩, fun π' ⟨_, hπ'_rcv⟩ => ?_⟩
  ext a
  have h1 : some (id (π' a)) = some (id (π a)) := (hπ'_rcv a).symm.trans (hf_rcv a)
  exact hid (Option.some.inj h1)

end D4Cycles

end CritFPTAS.CA1V2J.P7.R.altAgy
