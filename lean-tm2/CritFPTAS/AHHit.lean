import CritFPTAS.AHCounter
import CritFPTAS.AHReqTable
import CritFPTAS.AHHolder

/-!
# APPROXHYP nodes RD6 (R11) and RD7 (HIT): the number of hits and the hit counter

Design: `formalization/reports/APPROXHYP-design.md` §2.8 RD6, RD7; §6.5.1 item 2 (requirement on
string-dependent factors); V3 §3.5, §3.8.

Sources:

* `proof/packets.md:7–13` (R10): "Let `I_q` count all successful requests of length `q` over
  **all** the departures of the actual path, including their strings. For sufficiently large `B`,
  `E[1_S M_T exp(c₀ ∑_{q≥1} B^{-q} I_q)] ≤ exp(C(L+T))`. Here `c₀` can be prescribed first."
* `proof/packets.md:15`: "At each departure use one trial drawing a nonempty set of distinct
  requests of total length `q ≤ C H` with probability `B^{-q}` for each such set. … Read their tuples
  jointly and call it a hit if all success predicates hold."
* `proof/packets.md:20–25` (R11): "In (R10) passing to sets only increases `C` in the exponential
  count, by choosing a first successful request and then counting strings at its issuing site.
  Conditional independence therefore gives for the total number `N` of hits
  `E[1_S M_T e^{c₁N}] ≤ e^{C(L+T)}` at any fixed `c₁`, increasing `B` after fixing `c₁`."
* `proof/packets.md:29`: "For a representation by contractions keep a counter of hits up to
  `M = ⌈C₃L⌉`, annihilating on overflow, and divide the entire transition by two on each hit.
  Restore `2^N` at the end by the counter. A hit depends only on the public letter, answers and fixed
  hidden data, hence increments the counter on every branch, and this operation is contractive. The
  endpoint cost is at most `exp(O(L))`. By (R11), increasing `C₃` last makes the error in the
  prescribed moment arbitrarily small, say `exp(-DL)`."
* V3 §3.8: "`P(hit at j) = ∑_{successful sets} B^{-q} ≤ 2 ∑_{successful requests r} B^{-q_r}` (choose
  one request, sum the rest), conditional independence over departures,
  `E e^{c₁N} ≤ exp((e^{c₁}−1) ∑_j P_j)`. VERIFIED"; V3 §3.5: "`Q_b = Q 1{N≤M}` exactly … gauge
  `2^M √(M+1) e^{O(L)}`, error `≤ ‖Q‖_{2a} P(N>M)^{1/(2a)}`".

## RD6 (R11 from R10)

* `expMoment_indep` — conditional independence: for independent draws at finitely many departures,
  `E e^{c₁ N} = ∏_j (1 + (e^{c₁}−1) P_j) ≤ exp((e^{c₁}−1) ∑_j P_j)`.
* `reqHit_mass_le` — "choosing a first successful request": for the universal request table
  (`AHReqTable`, labels = port strings with separator `d+1`), the probability of a hit is at most
  twice the `B`-weighted count of successful requests at that departure, for any hit criterion that
  implies that the first request piece `firstPiece` is nonempty and successful.
* `hits_expMoment_le` — the assembly: (R10) as an explicit hypothesis on a finite path space gives
  (R11).  (R10) itself is node RD14 (analytic input, not stated here.)

## RD7 (the hit counter)

* `HitPred`, `stepHit`, `hitCount` — an **address-level** hit predicate on the enlarged letter and
  the number of hits along a draw sequence (live departures only).
* `inPathGauge_hitTrunc` — the truncation `Q_b = Q 1{N ≤ M}` of a contraction product whose step
  matrices have norm `≤ 2` on hits and `≤ 1` otherwise is a path function of gauge `2^{M+1}`
  (`AHCounter`: the transitions are halved on hits and the counter restores `2^N`).
* `wNorm_trunc_le` — the truncation error by Hölder and Markov: `‖Q 1{N > M}‖_p ≤ ‖Q‖_{p'}
  (e^{-c₁(M+1)} E e^{c₁N})^{1/p − 1/p'}`.

**Restriction (design §6.5.1 item 2, recorded there):** on `reqTable` (a pushforward of labelled
draws) the counter of `inPathGauge_hitTrunc` may read only the address-level report.  The source's
hit ("all success predicates hold", `packets.md:15`) depends on how the drawn string splits into
requests, which `decode` erases (`decode P u (sep :: σ) = decode P u σ` while
`firstPiece (sep :: σ) = []`).  Hence **no non-trivial address-level hit satisfies the hypothesis
`hhit` of `reqHit_mass_le`** (statement review of §6.6, item 2; `ahm0rev/check/CE2.lean`), and the
address-level `inPathGauge_hitTrunc` cannot count the hits that RD6 bounds.

**RD7 on the labelled layer (added in the statement review of §6.6, item 2).**
* `LabKernel` — a label kernel on a public table: at every departure and joint draw `T`, a
  sub-probability law on step labels (the conditional law of the labels given the drawn tuples;
  `LabKernel.ofLabeled 𝔏` is the conditional label law `condW` of a labelled table); dead departures
  draw a default label.
* `LabHitPred`, `labStepHit`, `labHitCount`, `LabMatsK`, `labStepMat`, `labJointProd`,
  `labStepW` — a **labelled** hit predicate and labelled matrices (they see the drawn label, e.g.
  the request strings), the number of hits, the labelled product and the conditional label weight.
* `inPathGauge_hitTruncL` (frozen, the RD7 statement on the RD11 path) — the conditional label
  average, given the public draws, of the truncation `Q 1{N ≤ M}` of a labelled product whose step
  matrices have norm `≤ 2` at hits and `≤ 1` elsewhere has public path gauge `2^{M+1}` (the counter
  and the halved matrices are built inside one labelled matrix family, then averaged over the
  labels given the draws, as design §6.5.1 item 2 prescribes).  With `LabKernel.ofLabeled
  (reqLabeled P B Q)` and a hit of the form `hitS (List.ofFn (x 0).2)`, the hits are exactly those
  bounded by `reqHit_mass_le`.
-/

namespace CritFPTAS.AH

open Finset
open scoped InnerProductSpace TensorProduct

/-! ## RD6 -/

/-- **RD6: conditional independence** (`proof/packets.md:20–25`; V3 §3.8): for independent draws
`D_j ~ π_j` at finitely many departures and hit events `hit_j`, the exponential moment of the number
of hits is `∏_j (1 + (e^{c₁}−1) P_j)` and at most `exp((e^{c₁}−1) ∑_j P_j)`, `P_j = π_j(hit_j)`. -/
theorem expMoment_indep {J : Type*} [Fintype J] [DecidableEq J] {Λ : J → Type*}
    [∀ j, Fintype (Λ j)] (π : ∀ j, Λ j → ℝ) (hπ0 : ∀ j x, 0 ≤ π j x) (hπ1 : ∀ j, ∑ x, π j x = 1)
    (hit : ∀ j, Λ j → Prop) [∀ j, DecidablePred (hit j)] (c₁ : ℝ) :
    ∑ D : (∀ j, Λ j), (∏ j, π j (D j)) *
        Real.exp (c₁ * ((univ.filter fun j => hit j (D j)).card : ℝ)) =
      ∏ j, (1 + (Real.exp c₁ - 1) * ∑ x ∈ univ.filter (hit j), π j x) ∧
    ∏ j, (1 + (Real.exp c₁ - 1) * ∑ x ∈ univ.filter (hit j), π j x) ≤
      Real.exp ((Real.exp c₁ - 1) * ∑ j, ∑ x ∈ univ.filter (hit j), π j x) := by
  classical
  have hexp : ∀ D : (∀ j, Λ j),
      Real.exp (c₁ * ((univ.filter fun j => hit j (D j)).card : ℝ)) =
        ∏ j, (if hit j (D j) then Real.exp c₁ else 1) := by
    intro D
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hfac : ∀ j, ∑ x, π j x * (if hit j x then Real.exp c₁ else 1) =
      1 + (Real.exp c₁ - 1) * ∑ x ∈ univ.filter (hit j), π j x := by
    intro j
    have e : ∀ x, π j x * (if hit j x then Real.exp c₁ else 1) =
        π j x + (Real.exp c₁ - 1) * (if hit j x then π j x else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, hπ1, ← Finset.mul_sum, Finset.sum_filter]
  refine ⟨?_, ?_⟩
  · simp_rw [hexp, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j x => π j x * (if hit j x then Real.exp c₁ else 1))]
    exact Finset.prod_congr rfl fun j _ => hfac j
  · rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · have hP1 : ∑ x ∈ univ.filter (hit j), π j x ≤ 1 := by
        rw [← hπ1 j]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => hπ0 j x)
      have hP0 : 0 ≤ ∑ x ∈ univ.filter (hit j), π j x :=
        Finset.sum_nonneg fun x _ => hπ0 j x
      have he := Real.exp_pos c₁
      nlinarith
    · linarith [Real.add_one_le_exp ((Real.exp c₁ - 1) * ∑ x ∈ univ.filter (hit j), π j x)]

/-- The first request piece of a port string: its longest prefix without the separator `d+1`. -/
def firstPiece {d : ℕ} (s : List (Fin (d + 2))) : List (Fin (d + 2)) :=
  s.takeWhile fun j => j != Fin.last (d + 1)

/-- **RD6: choosing a first successful request** (`proof/packets.md:20`; V3 §3.8, "choose one
request, sum the rest"): for `B ≥ 2(d+2)` and any hit criterion on port strings that implies that
the first request piece is nonempty and successful, the probability of a hit under the label law of
the universal request table is at most `2 ∑_r B^{-|r|}` over the successful separator-free requests
`r` of length `1 ≤ |r| ≤ Q` (the departure's contribution to `∑_q B^{-q} I_q` of (R10)). -/
theorem reqHit_mass_le {d B : ℕ} (hB : 2 * (d + 2) ≤ B) (Q : ℕ)
    (hit succ : List (Fin (d + 2)) → Prop) [DecidablePred hit] [DecidablePred succ]
    (hhit : ∀ s, hit s → firstPiece s ≠ [] ∧ succ (firstPiece s)) :
    ∑ x ∈ univ.filter (fun x : ReqLab Q d => hit (List.ofFn x.2)), (reqLabLaw d B Q x : ℝ) ≤
      2 * ∑ x ∈ univ.filter (fun x : ReqLab Q d =>
          1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ succ (List.ofFn x.2)),
        1 / (B : ℝ) ^ (x.1 : ℕ) := by
  classical
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
  -- labels from short lists
  let toLab : List (Fin (d + 2)) → ReqLab Q d := fun l =>
    ⟨⟨min l.length Q, by omega⟩, fun i => l.getD i 0⟩
  have htoLab : ∀ l : List (Fin (d + 2)), l.length ≤ Q → List.ofFn (toLab l).2 = l := by
    intro l hl
    apply List.ext_getElem
    · simp [toLab, hl]
    · intro n h1 h2
      simp [toLab, List.getElem?_eq_getElem h2]
  have hlen : ∀ x : ReqLab Q d, (List.ofFn x.2).length = (x.1 : ℕ) := fun x => by simp
  have hinj : ∀ x x' : ReqLab Q d, List.ofFn x.2 = List.ofFn x'.2 → x = x' := by
    rintro ⟨q, σ⟩ ⟨q', σ'⟩ h
    have h' := List.ofFn_inj'.1 h
    simp only [Sigma.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    have hq : q = q' := Fin.ext h1
    subst hq
    simp only [heq_eq_eq] at h2
    subst h2
    rfl
  have htoLab_len : ∀ l : List (Fin (d + 2)), l.length ≤ Q → ((toLab l).1 : ℕ) = l.length := by
    intro l hl
    rw [← hlen, htoLab l hl]
  -- the split of a string at its first separator
  set p : Fin (d + 2) → Bool := fun j => j != Fin.last (d + 1) with hp
  have hsplit : ∀ s : List (Fin (d + 2)), s = firstPiece s ++ s.dropWhile p := fun s =>
    (List.takeWhile_append_dropWhile).symm
  have hdw : ∀ (l : List (Fin (d + 2))) a rest, l.dropWhile p = a :: rest → p a = false := by
    intro l
    induction l with
    | nil => intro a rest h; simp at h
    | cons b l ih =>
      intro a rest h
      rw [List.dropWhile_cons] at h
      split at h
      · exact ih a rest h
      · rename_i hpb
        cases h
        simpa using hpb
  have hdrop : ∀ s : List (Fin (d + 2)), ∀ a rest, s.dropWhile p = a :: rest →
      a = Fin.last (d + 1) := by
    intro s a rest h
    have := hdw s a rest h
    simpa [hp] using this
  have hmemtw : ∀ (l : List (Fin (d + 2))) (y : Fin (d + 2)), y ∈ l.takeWhile p → p y = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro y hy
      rw [List.takeWhile_cons] at hy
      split at hy
      · rcases List.mem_cons.1 hy with rfl | h
        · assumption
        · exact ih y h
      · simp at hy
  have hfp_sep : ∀ s : List (Fin (d + 2)), Fin.last (d + 1) ∉ firstPiece s := by
    intro s hm
    have := hmemtw s _ hm
    simp [hp] at this
  -- the injection
  let φ : ReqLab Q d → ReqLab Q d × Option (ReqLab Q d) := fun x =>
    (toLab (firstPiece (List.ofFn x.2)),
      match (List.ofFn x.2).dropWhile p with
      | [] => none
      | _ :: rest => some (toLab rest))
  let g : ReqLab Q d × Option (ReqLab Q d) → ℝ := fun yz =>
    1 / (B : ℝ) ^ (yz.1.1 : ℕ) *
      (match yz.2 with
        | none => 1
        | some z => 1 / (B : ℝ) * (1 / (B : ℝ) ^ (z.1 : ℕ)))
  have hg0 : ∀ yz, 0 ≤ g yz := by
    rintro ⟨y, _ | z⟩ <;> simp only [g] <;> positivity
  set S := univ.filter (fun x : ReqLab Q d => hit (List.ofFn x.2)) with hS
  set T := univ.filter (fun x : ReqLab Q d =>
    1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ succ (List.ofFn x.2)) with hT
  -- step 1: the weights
  have hfp_le : ∀ s : List (Fin (d + 2)), (firstPiece s).length ≤ s.length := fun s =>
    (List.takeWhile_prefix _).length_le
  have hfp_len : ∀ x : ReqLab Q d, (firstPiece (List.ofFn x.2)).length ≤ Q := by
    intro x
    have := hfp_le (List.ofFn x.2)
    have h2 := x.1.isLt
    rw [hlen] at this
    omega
  have hw : ∀ x ∈ S, (reqLabLaw d B Q x : ℝ) = g (φ x) := by
    intro x hx
    have hxS := (Finset.mem_filter.1 hx).2
    obtain ⟨hne, -⟩ := hhit _ hxS
    have hs := hsplit (List.ofFn x.2)
    have hx1 : 1 ≤ (x.1 : ℕ) := by
      rw [← hlen]
      rcases hf : firstPiece (List.ofFn x.2) with _ | ⟨a, l⟩
      · exact absurd hf hne
      · rw [hs, hf]; simp
    rw [reqLabLaw_eq hB Q x hx1]
    push_cast
    simp only [φ, g]
    rw [htoLab_len _ (hfp_len x)]
    have hsl := congrArg List.length hs
    rw [List.length_append, hlen] at hsl
    rcases hd : (List.ofFn x.2).dropWhile p with _ | ⟨a, rest⟩
    · simp only [hd, List.length_nil, add_zero] at hsl
      rw [show (B : ℝ) ^ (x.1 : ℕ) = (B : ℝ) ^ (firstPiece (List.ofFn x.2)).length from
        congrArg _ hsl, mul_one]
    · simp only [hd, List.length_cons] at hsl
      have hrl : rest.length ≤ Q := by have := x.1.isLt; omega
      simp only
      rw [htoLab_len _ hrl, show (B : ℝ) ^ (x.1 : ℕ) =
        (B : ℝ) ^ ((firstPiece (List.ofFn x.2)).length + (rest.length + 1)) from
        congrArg _ hsl]
      rw [pow_add, pow_succ]
      field_simp
  -- step 2: injectivity and range
  have hinjOn : Set.InjOn φ S := by
    intro x hx x' hx' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : firstPiece (List.ofFn x.2) = firstPiece (List.ofFn x'.2) := by
      rw [← htoLab _ (hfp_len x), ← htoLab _ (hfp_len x'), h1]
    have e2 : (List.ofFn x.2).dropWhile p = (List.ofFn x'.2).dropWhile p := by
      rcases hd : (List.ofFn x.2).dropWhile p with _ | ⟨a, rest⟩ <;>
        rcases hd' : (List.ofFn x'.2).dropWhile p with _ | ⟨a', rest'⟩ <;>
        simp only [hd, hd'] at h2
      · rfl
      · exact absurd h2 (by simp)
      · exact absurd h2 (by simp)
      · have ha := hdrop _ _ _ hd
        have ha' := hdrop _ _ _ hd'
        have hsl := congrArg List.length (hsplit (List.ofFn x.2))
        have hsl' := congrArg List.length (hsplit (List.ofFn x'.2))
        rw [List.length_append, hlen, hd, List.length_cons] at hsl
        rw [List.length_append, hlen, hd', List.length_cons] at hsl'
        have hr : rest.length ≤ Q := by have := x.1.isLt; omega
        have hr' : rest'.length ≤ Q := by have := x'.1.isLt; omega
        have := Option.some.inj h2
        rw [ha, ha', ← htoLab _ hr, ← htoLab _ hr', this]
    apply hinj
    rw [hsplit (List.ofFn x.2), hsplit (List.ofFn x'.2), e1, e2]
  have hmaps : ∀ x ∈ S, φ x ∈ T ×ˢ (univ : Finset (Option (ReqLab Q d))) := by
    intro x hx
    have hxS := (Finset.mem_filter.1 hx).2
    obtain ⟨hne, hsucc⟩ := hhit _ hxS
    simp only [Finset.mem_product, Finset.mem_univ, and_true, φ, hT, Finset.mem_filter,
      true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [htoLab_len _ (hfp_len x)]
      rcases hf : firstPiece (List.ofFn x.2) with _ | ⟨a, l⟩
      · exact absurd hf hne
      · simp
    · rw [htoLab _ (hfp_len x)]; exact hfp_sep _
    · rw [htoLab _ (hfp_len x)]; exact hsucc
  -- step 3: the fibre sums
  have hgeo : ∑ z : ReqLab Q d, 1 / (B : ℝ) ^ (z.1 : ℕ) ≤ 2 := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun q => (((d + 2) ^ q : ℕ) : ℝ) * (1 / (B : ℝ) ^ q)) (Q + 1)]
    have hr : ((d : ℝ) + 2) / B ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hBpos (by norm_num)]
      have : (2 * ((d : ℝ) + 2)) ≤ B := by exact_mod_cast hB
      linarith
    have hr0 : 0 ≤ ((d : ℝ) + 2) / B := by positivity
    have hg2 : ∀ n : ℕ, ∑ q ∈ Finset.range n, ((1 : ℝ) / 2) ^ q = 2 - 2 * (1 / 2) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ q ∈ Finset.range (Q + 1), (((d + 2) ^ q : ℕ) : ℝ) * (1 / (B : ℝ) ^ q)
        = ∑ q ∈ Finset.range (Q + 1), (((d : ℝ) + 2) / B) ^ q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast; rw [div_pow]; ring
      _ ≤ ∑ q ∈ Finset.range (Q + 1), ((1 : ℝ) / 2) ^ q :=
          Finset.sum_le_sum fun q _ => pow_le_pow_left₀ hr0 hr q
      _ = 2 - 2 * (1 / 2) ^ (Q + 1) := hg2 (Q + 1)
      _ ≤ 2 := by have : (0 : ℝ) ≤ (1 / 2) ^ (Q + 1) := by positivity
                  linarith
  have hfib : ∑ yz ∈ T ×ˢ (univ : Finset (Option (ReqLab Q d))), g yz ≤
      2 * ∑ y ∈ T, 1 / (B : ℝ) ^ (y.1 : ℕ) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Fintype.sum_option]
    simp only [g, mul_one]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ 1 / (B : ℝ) ^ (y.1 : ℕ) := by positivity
    have h1 : 1 / (B : ℝ) * ∑ z : ReqLab Q d, 1 / (B : ℝ) ^ (z.1 : ℕ) ≤ 1 := by
      calc 1 / (B : ℝ) * ∑ z : ReqLab Q d, 1 / (B : ℝ) ^ (z.1 : ℕ) ≤ 1 / B * 2 :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hBpos]; exact hB2
    nlinarith
  calc ∑ x ∈ S, (reqLabLaw d B Q x : ℝ) = ∑ x ∈ S, g (φ x) := Finset.sum_congr rfl hw
    _ = ∑ yz ∈ S.image φ, g yz := (Finset.sum_image hinjOn).symm
    _ ≤ ∑ yz ∈ T ×ˢ (univ : Finset (Option (ReqLab Q d))), g yz := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun yz _ _ => hg0 yz
        intro yz hyz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyz
        exact hmaps x hx
    _ ≤ 2 * ∑ y ∈ T, 1 / (B : ℝ) ^ (y.1 : ℕ) := hfib

/-- **RD6: (R11) from (R10)** (`proof/packets.md:20–25`): on a finite space of paths `ω` (with all
hidden data) with weights `μ ≥ 0` (path masses times `1_S M_T`), independent draws at the
departures `J ω` with hit probabilities bounded by `K` times a count `R(ω)` (`reqHit_mass_le`:
`K = 2` per request table, `R = ∑_q B^{-q} I_q`), the bound (R10) at `c₀ = K (e^{c₁}−1)`,
`∑_ω μ e^{c₀ R} ≤ M₀`, gives `∑_ω μ E[e^{c₁ N}] ≤ M₀` for every `c₁ ≥ 0`. -/
theorem hits_expMoment_le {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    {J : Ω → Type*} [∀ ω, Fintype (J ω)] [∀ ω, DecidableEq (J ω)] {Λ : ∀ ω, J ω → Type*}
    [∀ ω j, Fintype (Λ ω j)] (π : ∀ ω j, Λ ω j → ℝ) (hπ0 : ∀ ω j x, 0 ≤ π ω j x)
    (hπ1 : ∀ ω j, ∑ x, π ω j x = 1) (hit : ∀ ω j, Λ ω j → Prop)
    [∀ ω j, DecidablePred (hit ω j)] (Rc : Ω → ℝ) {K c₁ M₀ : ℝ} (hc₁ : 0 ≤ c₁)
    (hK : ∀ ω, ∑ j, ∑ x ∈ univ.filter (hit ω j), π ω j x ≤ K * Rc ω)
    (hR10 : ∑ ω, μ ω * Real.exp (K * (Real.exp c₁ - 1) * Rc ω) ≤ M₀) :
    ∑ ω, μ ω * ∑ D : (∀ j, Λ ω j), (∏ j, π ω j (D j)) *
        Real.exp (c₁ * ((univ.filter fun j => hit ω j (D j)).card : ℝ)) ≤ M₀ := by
  refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)) hR10
  have h := (expMoment_indep (π ω) (hπ0 ω) (hπ1 ω) (hit ω) c₁)
  rw [h.1]
  refine h.2.trans (Real.exp_le_exp.2 ?_)
  have hc : 0 ≤ Real.exp c₁ - 1 := by linarith [Real.add_one_le_exp c₁]
  calc (Real.exp c₁ - 1) * ∑ j, ∑ x ∈ univ.filter (hit ω j), π ω j x
      ≤ (Real.exp c₁ - 1) * (K * Rc ω) := mul_le_mul_of_nonneg_left (hK ω) hc
    _ = K * (Real.exp c₁ - 1) * Rc ω := by ring

/-! ## RD7 -/

/-- An **address-level hit predicate**: a Boolean function of the enlarged letter (time, incoming
dart, raw letter and joint trial report); hidden data are fixed parameters. -/
abbrev HitPred (V : Type*) (d k : ℕ) :=
  ℕ → Option V → V → Letter d → (Fin k → TrialReport V d) → Bool

section HitCounter

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Whether the departure after `h` with letter `ℓ` and joint draw `T` is a hit (`false` on a dead
history, where no departure takes place). -/
def stepHit (P : DirectedProblem V d) (𝔗 : PublicTable V d) (hit : HitPred V d 𝔗.k) {t : ℕ}
    (h : Word d t) (ℓ : Letter d) (T : Fin 𝔗.k → List V) : Bool :=
  match P.run h with
  | some st => hit t st.pred st.cur ℓ (P.report h T)
  | none => false

/-- The number `N` of hits along a draw sequence (`proof/packets.md:20`). -/
def hitCount (P : DirectedProblem V d) (𝔗 : PublicTable V d) (hit : HitPred V d 𝔗.k) :
    PathFn V d 𝔗.k ℕ :=
  fun t w D => (univ.filter fun j => stepHit P 𝔗 hit (stepHist t w j).2 (w j) (D j) = true).card

variable {𝕜 : Type} [RCLike 𝕜]


end HitCounter

/-! ## RD7 on the labelled layer (statement review of §6.6, item 2) -/

/-- **A label kernel** on a public table with `k` trials: at every departure context
`(t, pred, cur, ℓ)` and joint draw `T`, a sub-probability law `cw … T` on the step labels `Lab`
(the conditional law of the labels, e.g. the request strings, given the drawn address lists); a dead
departure draws the default label `x₀`. -/
structure LabKernel (V : Type*) (d k : ℕ) where
  Lab : Type
  [fLab : Fintype Lab]
  [dLab : DecidableEq Lab]
  x₀ : Lab
  cw : ℕ → Option V → V → Letter d → (Fin k → List V) → Lab → ℝ
  cw_nonneg : ∀ t p c ℓ T x, 0 ≤ cw t p c ℓ T x
  cw_sum_le : ∀ t p c ℓ T, ∑ x, cw t p c ℓ T x ≤ 1

attribute [instance] LabKernel.fLab LabKernel.dLab

/-- The label kernel of a labelled table: the conditional law `condW` of the label tuple given the
address lists (`AHReqTable`; it sums to one on the pushforward support). -/
noncomputable def LabKernel.ofLabeled {V : Type*} [DecidableEq V] {d : ℕ} (𝔏 : LabeledTable V d)
    (x₀ : Fin 𝔏.k → 𝔏.Lab) : LabKernel V d 𝔏.toPublic.k where
  Lab := Fin 𝔏.k → 𝔏.Lab
  x₀ := x₀
  cw := fun t p c ℓ T x => condW 𝔏 t p c ℓ T x
  cw_nonneg := fun t p c ℓ T x => condW_nonneg 𝔏 t p c ℓ T x
  cw_sum_le := fun t p c ℓ T => sum_condW_le 𝔏 t p c ℓ T

/-- A **labelled hit predicate**: a Boolean function of the enlarged letter (time, incoming dart,
raw letter), the drawn step label and the joint trial report. -/
abbrev LabHitPred (V : Type*) (d k : ℕ) (Lab : Type) :=
  ℕ → Option V → V → Letter d → Lab → (Fin k → TrialReport V d) → Bool

/-- **Labelled matrices**: indexed by the enlarged letter, the drawn step label and the joint
report. -/
abbrev LabMatsK (𝕜 : Type*) [RCLike 𝕜] (V : Type*) (d k : ℕ) (Lab : Type) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :=
  ℕ → Option V → V → Letter d → Lab → (Fin k → TrialReport V d) → E →L[𝕜] E

/-! ### Helpers for the labelled hit counter (proved, not frozen) -/

section HitHelpers

variable {𝕜 : Type} [RCLike 𝕜]

/-- A noncommutative product of finite sums expands into a sum over sequences. -/
theorem list_prod_ofFn_sum {R : Type*} [Semiring R] {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (f : Fin n → α → R),
      (List.ofFn fun j => ∑ a, f j a).prod = ∑ x : Fin n → α, (List.ofFn fun j => f j (x j)).prod
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_sum (fun j => f j.succ),
      Finset.sum_mul_sum]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

/-- Scalars factor out of an ordered product. -/
theorem list_prod_ofFn_smul {A : Type*} [Ring A] [Algebra 𝕜 A] :
    ∀ {n : ℕ} (a : Fin n → 𝕜) (B : Fin n → A),
      (List.ofFn fun j => a j • B j).prod = (∏ j, a j) • (List.ofFn B).prod
  | 0, a, B => by simp
  | n + 1, a, B => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_smul (fun j => a j.succ)
      (fun j => B j.succ), Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, smul_mul_smul_comm]

/-- The hit counter's shift `e_s ↦ e_{s+1}`, killed above `M` (a `Counter` on a trivial
index, so that its norm bound `Counter.norm_mat_le` is reused). -/
noncomputable def hitShiftC (M : ℕ) (𝕜 : Type) [RCLike 𝕜] : Counter Unit 1 0 𝕜 where
  K := M + 1
  init := 0
  step := fun _ _ _ _ _ s => if h : (s : ℕ) + 1 < M + 1 then some ⟨s + 1, h⟩ else none
  step_inj := by
    intro t p c ℓ o s s' r h1 h2
    by_cases ha : (s : ℕ) + 1 < M + 1
    · by_cases hb : (s' : ℕ) + 1 < M + 1
      · rw [dif_pos ha] at h1
        rw [dif_pos hb] at h2
        have e := congrArg Fin.val ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        simp only at e
        exact Fin.ext (by omega)
      · rw [dif_neg hb] at h2; exact absurd h2 (by simp)
    · rw [dif_neg ha] at h1; exact absurd h1 (by simp)
  coef := fun _ _ _ _ _ _ => 1
  coef_le := fun _ _ _ _ _ _ => by simp

/-- The shift operator on `𝕜^{M+1}`. -/
noncomputable def hitShift (M : ℕ) :
    EuclideanSpace 𝕜 (Fin (M + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (M + 1)) :=
  (hitShiftC M 𝕜).mat 0 none () (1, 0) Fin.elim0

theorem norm_hitShift_le (M : ℕ) : ‖(hitShift M : EuclideanSpace 𝕜 (Fin (M + 1)) →L[𝕜] _)‖ ≤ 1 :=
  (hitShiftC M 𝕜).norm_mat_le _ _ _ _ _

/-- The counter state `e_n` (`0` above `M`). -/
noncomputable def hitEv (M n : ℕ) : EuclideanSpace 𝕜 (Fin (M + 1)) :=
  if h : n < M + 1 then EuclideanSpace.single ⟨n, h⟩ 1 else 0

theorem hitShift_ev (M n : ℕ) : hitShift M (hitEv (𝕜 := 𝕜) M n) = hitEv M (n + 1) := by
  unfold hitEv
  by_cases h : n < M + 1
  · rw [dif_pos h]
    unfold hitShift
    refine ((hitShiftC M 𝕜).mat_single 0 none () (1, 0) Fin.elim0 ⟨n, h⟩).trans ?_
    by_cases h' : n + 1 < M + 1
    · simp [Counter.tgt, hitShiftC, h']
      exact one_smul 𝕜 _
    · simp [Counter.tgt, hitShiftC, h']
      rfl
  · rw [dif_neg h, dif_neg (by omega), map_zero]

/-- The counter matrix of a step: the shift at a hit, the identity otherwise. -/
noncomputable def hitBop (M : ℕ) (b : Bool) :
    EuclideanSpace 𝕜 (Fin (M + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (M + 1)) :=
  if b then hitShift M else ContinuousLinearMap.id 𝕜 _

theorem norm_hitBop_le (M : ℕ) (b : Bool) :
    ‖(hitBop M b : EuclideanSpace 𝕜 (Fin (M + 1)) →L[𝕜] _)‖ ≤ 1 := by
  unfold hitBop
  split
  · exact norm_hitShift_le M
  · exact ContinuousLinearMap.norm_id_le

/-- The product of the counter matrices moves `e_n` to `e_{n + #hits}`. -/
theorem list_prod_hitBop_ev (M : ℕ) :
    ∀ {t : ℕ} (b : Fin t → Bool) (n : ℕ),
      (List.ofFn fun j => (hitBop M (b j) : EuclideanSpace 𝕜 (Fin (M + 1)) →L[𝕜] _)).prod
          (hitEv M n) = hitEv M (n + (univ.filter fun j => b j = true).card)
  | 0, b, n => by simp
  | t + 1, b, n => by
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp,
      list_prod_hitBop_ev M (fun j => b j.succ) n]
    have hc : (univ.filter fun j : Fin (t + 1) => b j = true).card =
        (if b 0 = true then 1 else 0) + (univ.filter fun j : Fin t => b j.succ = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    rw [hc]
    unfold hitBop
    by_cases h0 : b 0 = true
    · rw [if_pos h0, if_pos h0, hitShift_ev]
      congr 1; omega
    · rw [if_neg h0, if_neg h0]
      simp

theorem prod_half_pow {t : ℕ} (b : Fin t → Bool) :
    ∏ j, (if b j = true then (1 / 2 : 𝕜) else 1) =
      (1 / 2 : 𝕜) ^ (univ.filter fun j => b j = true).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem norm_hitEv_le (M n : ℕ) : ‖(hitEv M n : EuclideanSpace 𝕜 (Fin (M + 1)))‖ ≤ 1 := by
  unfold hitEv
  split
  · simp
  · simp

/-- The terminal weights `2^s` restore `2^N` on the surviving counter states. -/
theorem sum_two_pow_inner_hitEv (M N : ℕ) :
    ∑ s : Fin (M + 1), (2 : 𝕜) ^ (s : ℕ) * ⟪hitEv (𝕜 := 𝕜) M s, hitEv M N⟫_𝕜 =
      if N ≤ M then (2 : 𝕜) ^ N else 0 := by
  by_cases hN : N < M + 1
  · rw [if_pos (by omega)]
    have e : ∀ s : Fin (M + 1), ⟪hitEv (𝕜 := 𝕜) M s, hitEv M N⟫_𝕜 =
        if s = ⟨N, hN⟩ then 1 else 0 := by
      intro s
      unfold hitEv
      rw [dif_pos s.isLt, dif_pos hN, EuclideanSpace.inner_single_left]
      by_cases hs : s = ⟨N, hN⟩
      · subst hs; simp
      · rw [if_neg hs]
        simp [hs]
    simp_rw [e, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (⟨N, hN⟩ : Fin (M + 1))]
    simp
  · rw [if_neg (by omega)]
    unfold hitEv
    rw [dif_neg hN]
    simp

/-- An ordered product of tensor maps is the tensor map of the ordered products. -/
theorem list_prod_ofFn_mapL {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] {n : ℕ} (X : Fin n → E₁ →L[𝕜] E₁)
    (Y : Fin n → E₂ →L[𝕜] E₂) :
    (List.ofFn fun j => TensorProduct.mapL (X j) (Y j)).prod =
      TensorProduct.mapL (List.ofFn X).prod (List.ofFn Y).prod := by
  have := list_prod_mapL (𝕜 := 𝕜) (List.ofFn fun j => (X j, Y j))
  simp only [List.map_ofFn] at this
  exact this

end HitHelpers

section LabHitCounter

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The conditional weight of the step label `x` at the departure after `h` with letter `ℓ` and
joint draw `T` (the default label with probability one at a dead history). -/
noncomputable def labStepW (P : DirectedProblem V d) {k : ℕ} (K : LabKernel V d k) {t : ℕ}
    (h : Word d t) (ℓ : Letter d) (T : Fin k → List V) (x : K.Lab) : ℝ :=
  match P.run h with
  | some st => K.cw t st.pred st.cur ℓ T x
  | none => if x = K.x₀ then 1 else 0

/-- Whether the departure after `h` with letter `ℓ`, joint draw `T` and step label `x` is a hit
(`false` on a dead history). -/
def labStepHit (P : DirectedProblem V d) {k : ℕ} {Lab : Type} (hit : LabHitPred V d k Lab)
    {t : ℕ} (h : Word d t) (ℓ : Letter d) (T : Fin k → List V) (x : Lab) : Bool :=
  match P.run h with
  | some st => hit t st.pred st.cur ℓ x (P.report h T)
  | none => false

/-- The number `N` of hits along a draw sequence `D` with step labels `x`. -/
def labHitCount (P : DirectedProblem V d) {k : ℕ} {Lab : Type} (hit : LabHitPred V d k Lab)
    (t : ℕ) (w : Word d t) (D : Fin t → Fin k → List V) (x : Fin t → Lab) : ℕ :=
  (univ.filter fun j => labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j) = true).card

variable {𝕜 : Type} [RCLike 𝕜]

/-- The labelled matrix read at the departure after `h` (the identity on a dead history). -/
noncomputable def labStepMat (P : DirectedProblem V d) {k : ℕ} {Lab : Type} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (MQ : LabMatsK 𝕜 V d k Lab E) {t : ℕ}
    (h : Word d t) (ℓ : Letter d) (T : Fin k → List V) (x : Lab) : E →L[𝕜] E :=
  match P.run h with
  | some st => MQ t st.pred st.cur ℓ x (P.report h T)
  | none => ContinuousLinearMap.id 𝕜 E

/-- The labelled pathwise product `MQ(x_0, o_0) ⋯ MQ(x_{t−1}, o_{t−1})`. -/
noncomputable def labJointProd (P : DirectedProblem V d) {k : ℕ} {Lab : Type} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (MQ : LabMatsK 𝕜 V d k Lab E) (t : ℕ)
    (w : Word d t) (D : Fin t → Fin k → List V) (x : Fin t → Lab) : E →L[𝕜] E :=
  (List.ofFn fun j => labStepMat P MQ (stepHist t w j).2 (w j) (D j) (x j)).prod

/-- **RD7 on the labelled layer** (`proof/packets.md:15, 29`; design §6.5.1 item 2; statement review
of §6.6, item 2): let `K` be a label kernel on `𝔗`, `hit` a labelled hit predicate and `MQ` labelled
matrices with norm at most `2` at hits and at most `1` elsewhere.  Then the conditional label
average, given the public draws `D`, of the truncation `⟪v, MQ(x_0,o_0)⋯MQ(x_{t−1},o_{t−1}) u⟫
1{N(D, x) ≤ M}` has public path gauge `2^{M+1}` on `𝔗` ("divide the entire transition by two on
each hit", "restore `2^N` at the end by the counter"; the counter and the halved matrices are one
labelled family, averaged over the labels given the draws). -/
theorem inPathGauge_hitTruncL (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (K : LabKernel V d 𝔗.k) (hit : LabHitPred V d 𝔗.k K.Lab) (M : ℕ) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (u v : E) (MQ : LabMatsK 𝕜 V d 𝔗.k K.Lab E)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hMQ : ∀ t p c ℓ x o, ‖MQ t p c ℓ x o‖ ≤ if hit t p c ℓ x o then 2 else 1) :
    InPathGauge 𝕜 P 𝔗 (2 ^ (M + 1)) (fun t w D =>
      ∑ x : Fin t → K.Lab,
        ((∏ j, labStepW P K (stepHist t w j).2 (w j) (D j) (x j) : ℝ) : 𝕜) *
          (if labHitCount P hit t w D x ≤ M then ⟪v, labJointProd P MQ t w D x u⟫_𝕜 else 0)) := by
  classical
  let cf : Bool → 𝕜 := fun b => if b = true then (1 / 2 : 𝕜) else 1
  have hcf : ∀ t p c ℓ x o, ‖cf (hit t p c ℓ x o) • MQ t p c ℓ x o‖ ≤ 1 := by
    intro t p c ℓ x o
    have h := hMQ t p c ℓ x o
    rw [norm_smul]
    by_cases hb : hit t p c ℓ x o = true
    · rw [if_pos hb] at h
      simp only [cf, hb, if_true]
      rw [norm_div, norm_one, RCLike.norm_ofNat]
      linarith
    · rw [if_neg hb] at h
      simp only [cf, hb]
      simpa using h
  let Op : ℕ → Option V → V → Letter d → K.Lab → (Fin 𝔗.k → TrialReport V d) →
      (E ⊗[𝕜] EuclideanSpace 𝕜 (Fin (M + 1))) →L[𝕜] (E ⊗[𝕜] EuclideanSpace 𝕜 (Fin (M + 1))) :=
    fun t p c ℓ x o =>
      TensorProduct.mapL (cf (hit t p c ℓ x o) • MQ t p c ℓ x o) (hitBop M (hit t p c ℓ x o))
  have hOp : ∀ t p c ℓ x o, ‖Op t p c ℓ x o‖ ≤ 1 := by
    intro t p c ℓ x o
    refine (TensorProduct.norm_mapL_le _ _).trans ?_
    have h1 := hcf t p c ℓ x o
    have h2 := norm_hitBop_le (𝕜 := 𝕜) M (hit t p c ℓ x o)
    nlinarith [norm_nonneg (cf (hit t p c ℓ x o) • MQ t p c ℓ x o),
      norm_nonneg (hitBop (𝕜 := 𝕜) M (hit t p c ℓ x o))]
  let Mat : TableMatsK 𝕜 V d 𝔗.k (E ⊗[𝕜] EuclideanSpace 𝕜 (Fin (M + 1))) :=
    fun t p c ℓ o => ∑ x, ((K.cw t p c ℓ (fun i => (o i).map Prod.fst) x : ℝ) : 𝕜) • Op t p c ℓ x o
  have hMat : ∀ t p c ℓ o, ‖Mat t p c ℓ o‖ ≤ 1 := by
    intro t p c ℓ o
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (K.cw_sum_le t p c ℓ (fun i => (o i).map Prod.fst))
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (K.cw_nonneg _ _ _ _ _ _)]
    exact mul_le_of_le_one_right (K.cw_nonneg _ _ _ _ _ _) (hOp _ _ _ _ _ _)
  have hstep : ∀ {t' : ℕ} (h : Word d t') (ℓ : Letter d) (T : Fin 𝔗.k → List V),
      stepMatK P 𝔗 Mat h ℓ T = ∑ y, ((labStepW P K h ℓ T y : ℝ) : 𝕜) •
        TensorProduct.mapL (cf (labStepHit P hit h ℓ T y) • labStepMat P MQ h ℓ T y)
          (hitBop M (labStepHit P hit h ℓ T y)) := by
    intro t' h ℓ T
    rcases hr : P.run h with _ | st
    · simp only [stepMatK, labStepW, labStepHit, labStepMat, hr]
      have e : ∀ y : K.Lab, (((if y = K.x₀ then 1 else 0 : ℝ) : 𝕜)) •
          TensorProduct.mapL (cf false • ContinuousLinearMap.id 𝕜 E)
            (hitBop (𝕜 := 𝕜) M false) =
          if y = K.x₀ then ContinuousLinearMap.id 𝕜 _ else 0 := by
        intro y
        split_ifs
        · simp [cf, hitBop, TensorProduct.mapL_id_id]
        · simp
      simp_rw [e]
      rw [Finset.sum_ite_eq']
      simp
    · simp only [stepMatK, labStepW, labStepHit, labStepMat, hr]
      have hT : (fun i => (P.report h T i).map Prod.fst) = T :=
        funext fun i => report_map_fst P h T i
      simp only [Mat, Op, hT]
  refine ⟨Fin (M + 1), inferInstance, fun s => (2 : 𝕜) ^ (s : ℕ),
    fun s t w D => ⟪v ⊗ₜ hitEv M s, jointProdK P 𝔗 Mat t w D (u ⊗ₜ hitEv M 0)⟫_𝕜, ?_, ?_, ?_⟩
  · have e : ∑ s : Fin (M + 1), ‖(2 : 𝕜) ^ (s : ℕ)‖ =
        ∑ i ∈ Finset.range (M + 1), (2 : ℝ) ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ‖(2 : 𝕜) ^ i‖) (M + 1)]
      simp [norm_pow]
    rw [e]
    have hg := geom_sum_mul (2 : ℝ) (M + 1)
    have h2 : (0 : ℝ) ≤ 2 ^ (M + 1) := by positivity
    linarith
  · intro s
    refine ⟨E ⊗[𝕜] EuclideanSpace 𝕜 (Fin (M + 1)), inferInstance, inferInstance,
      u ⊗ₜ hitEv M 0, v ⊗ₜ hitEv M s, Mat, ?_, ?_, hMat, fun t w D => rfl⟩
    · rw [TensorProduct.norm_tmul]
      nlinarith [norm_nonneg u, norm_hitEv_le (𝕜 := 𝕜) M 0, norm_nonneg (hitEv (𝕜 := 𝕜) M 0)]
    · rw [TensorProduct.norm_tmul]
      nlinarith [norm_nonneg v, norm_hitEv_le (𝕜 := 𝕜) M s, norm_nonneg (hitEv (𝕜 := 𝕜) M s)]
  · intro t w D
    have hJ : jointProdK P 𝔗 Mat t w D = ∑ x : Fin t → K.Lab,
        (∏ j, ((labStepW P K (stepHist t w j).2 (w j) (D j) (x j) : ℝ) : 𝕜)) •
          TensorProduct.mapL
            ((∏ j, cf (labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j))) •
              labJointProd P MQ t w D x)
            (List.ofFn fun j =>
              hitBop (𝕜 := 𝕜) M (labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j))).prod := by
      unfold jointProdK
      simp only [hstep]
      rw [list_prod_ofFn_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine (list_prod_ofFn_smul (A := (E ⊗[𝕜] EuclideanSpace 𝕜 (Fin (M + 1))) →L[𝕜]
        (E ⊗[𝕜] EuclideanSpace 𝕜 (Fin (M + 1)))) (fun j => ((labStepW P K (stepHist t w j).2
        (w j) (D j) (x j) : ℝ) : 𝕜)) _).trans ?_
      congr 1
      refine (list_prod_ofFn_mapL _ _).trans ?_
      congr 1
      exact list_prod_ofFn_smul (A := E →L[𝕜] E) _ _
    have hval : ∀ s : Fin (M + 1),
        ⟪v ⊗ₜ hitEv M s, jointProdK P 𝔗 Mat t w D (u ⊗ₜ hitEv M 0)⟫_𝕜 =
          ∑ x : Fin t → K.Lab,
            (∏ j, ((labStepW P K (stepHist t w j).2 (w j) (D j) (x j) : ℝ) : 𝕜)) *
              ((∏ j, cf (labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j))) *
                ⟪v, labJointProd P MQ t w D x u⟫_𝕜 *
                ⟪hitEv (𝕜 := 𝕜) M s, hitEv M (labHitCount P hit t w D x)⟫_𝕜) := by
      intro s
      rw [hJ, _root_.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_apply, inner_smul_right, TensorProduct.mapL_tmul,
        TensorProduct.inner_tmul, smul_apply, inner_smul_right,
        list_prod_hitBop_ev, zero_add]
      rfl
    simp only [hval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    set W := (∏ j, ((labStepW P K (stepHist t w j).2 (w j) (D j) (x j) : ℝ) : 𝕜)) with hW
    set Cx := ∏ j, cf (labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j)) with hCx
    set I := ⟪v, labJointProd P MQ t w D x u⟫_𝕜 with hI
    set N := labHitCount P hit t w D x with hN
    have e1 : ∑ s : Fin (M + 1), (2 : 𝕜) ^ (s : ℕ) * (W * (Cx * I * ⟪hitEv (𝕜 := 𝕜) M s,
        hitEv M N⟫_𝕜)) = W * Cx * I * ∑ s : Fin (M + 1), (2 : 𝕜) ^ (s : ℕ) *
          ⟪hitEv (𝕜 := 𝕜) M s, hitEv M N⟫_𝕜 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [e1, sum_two_pow_inner_hitEv]
    have hCN : Cx = (1 / 2 : 𝕜) ^ N := by
      rw [hCx, hN]
      exact prod_half_pow (fun j => labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j))
    rw [hCN, hW, RCLike.ofReal_prod]
    split_ifs
    · have : (1 / 2 : 𝕜) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(∏ j, ((labStepW P K (stepHist t w j).2 (w j) (D j) (x j) : ℝ) : 𝕜)) *
        I * this
    · ring

end LabHitCounter

section HitCounterAddr

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- **RD7: the hit counter** (`proof/packets.md:29`; V3 §3.5, "`Q_b = Q 1{N≤M}` exactly (transition
halved on hits, counter killed on overflow, `2^k` restored at the end)"): if the step matrices of a
contraction product have norm at most `2` at hits and at most `1` elsewhere, the truncation
`⟪v, M(o₀)⋯M(o_{t−1}) u⟫ 1{N ≤ M}` has path gauge `2^{M+1}` (`AHCounter.Counter`, R6).

**Address-level only** (statement review of §6.6, item 2): on `reqTable` this cannot count the
source's request hits; the RD7 statement on the RD11 path is `inPathGauge_hitTruncL`. -/
theorem inPathGauge_hitTrunc (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (hit : HitPred V d 𝔗.k) (M : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (u v : E) (MQ : TableMatsK 𝕜 V d 𝔗.k E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hMQ : ∀ t p c ℓ o, ‖MQ t p c ℓ o‖ ≤ if hit t p c ℓ o then 2 else 1) :
    InPathGauge 𝕜 P 𝔗 (2 ^ (M + 1)) (fun t w D =>
      if hitCount P 𝔗 hit t w D ≤ M then ⟪v, jointProdK P 𝔗 MQ t w D u⟫_𝕜 else 0) := by
  classical
  let K : LabKernel V d 𝔗.k :=
    { Lab := Unit
      x₀ := ()
      cw := fun _ _ _ _ _ _ => 1
      cw_nonneg := fun _ _ _ _ _ _ => zero_le_one
      cw_sum_le := fun _ _ _ _ _ => by simp }
  have h := inPathGauge_hitTruncL P 𝔗 K (fun t p c ℓ _ o => hit t p c ℓ o) M u v
    (fun t p c ℓ _ o => MQ t p c ℓ o) hu hv (fun t p c ℓ _ o => hMQ t p c ℓ o)
  refine h.congr fun t w D => ?_
  rw [Fintype.sum_unique]
  have hW : ∀ (x : Fin t → Unit) (j : Fin t),
      labStepW P K (stepHist t w j).2 (w j) (D j) (x j) = 1 := by
    intro x j
    unfold labStepW
    split <;> simp [K]
  simp only [hW, Finset.prod_const_one, RCLike.ofReal_one, one_mul]
  rfl

end HitCounterAddr

/-- **RD7: the truncation error** (`proof/packets.md:29`, "By (R11), increasing `C₃` last makes the
error in the prescribed moment arbitrarily small"; V3 §3.5, "error `≤ ‖Q‖_{2a} P(N>M)^{1/(2a)}`"):
on a finite weighted space, for `0 < p < p'` and `c₁ ≥ 0`,
`‖Q 1{N > M}‖_p ≤ ‖Q‖_{p'} (e^{−c₁(M+1)} ∑_ω m_ω e^{c₁ N_ω})^{1/p − 1/p'}` (Hölder, then Markov). -/
theorem wNorm_trunc_le {Ω : Type*} [Fintype Ω] (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (Q : Ω → ℂ)
    (Nh : Ω → ℕ) (M : ℕ) {p p' c₁ : ℝ} (hp : 0 < p) (hpp' : p < p') (hc₁ : 0 ≤ c₁) :
    wNorm m p (fun ω => if M < Nh ω then Q ω else 0) ≤
      wNorm m p' Q *
        (Real.exp (-(c₁ * ((M : ℝ) + 1))) * ∑ ω, m ω * Real.exp (c₁ * Nh ω)) ^ (1 / p - 1 / p') := by
  classical
  have hp' : 0 < p' := hp.trans hpp'
  set I : Ω → ℂ := fun ω => if M < Nh ω then 1 else 0 with hI
  have e : (fun ω => if M < Nh ω then Q ω else 0) = fun ω => Q ω * I ω := by
    funext ω; simp only [hI]; split_ifs <;> simp
  rw [e]
  have hinv : p'⁻¹ < p⁻¹ := inv_strictAnti₀ hp hpp'
  set r := (p⁻¹ - p'⁻¹)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (by linarith)
  have htr : p'.HolderTriple r p := ⟨by rw [hr, inv_inv]; ring, hp', hr0⟩
  have H := wNorm_mul_le m hm htr Q I
  have hIr : wNorm m r I = (∑ ω, m ω * (if M < Nh ω then 1 else 0)) ^ (1 / p - 1 / p') := by
    unfold wNorm
    congr 1
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [hI]
      split_ifs
      · simp
      · simp [Real.zero_rpow hr0.ne']
    · rw [one_div, inv_inv, one_div, one_div]
  have hmark : ∑ ω, m ω * (if M < Nh ω then (1 : ℝ) else 0) ≤
      Real.exp (-(c₁ * ((M : ℝ) + 1))) * ∑ ω, m ω * Real.exp (c₁ * Nh ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (hm ω)
    split_ifs with h
    · rw [Real.one_le_exp_iff]
      have : ((M : ℝ) + 1) ≤ Nh ω := by exact_mod_cast h
      nlinarith
    · exact (Real.exp_pos _).le
  have hexp0 : 0 < 1 / p - 1 / p' := by rw [one_div, one_div]; linarith
  calc wNorm m p (fun ω => Q ω * I ω) ≤ wNorm m p' Q * wNorm m r I := H
    _ ≤ wNorm m p' Q * (Real.exp (-(c₁ * ((M : ℝ) + 1))) *
          ∑ ω, m ω * Real.exp (c₁ * Nh ω)) ^ (1 / p - 1 / p') := by
        refine mul_le_mul_of_nonneg_left ?_ (wNorm_nonneg m hm _ _)
        rw [hIr]
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω)
          (by split_ifs <;> norm_num)) hmark hexp0.le

end CritFPTAS.AH
