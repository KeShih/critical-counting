import CritFPTAS.CA1V2_P7K_S1_Bridge
import CritFPTAS.CA1V2_P7_alt_agy_TreeLoc
import CritFPTAS.CA1V2_P7_alt_agy_Z4

/-!
# CA-1 v2, P7K, Step 1, piece 1d: the natural cut of a successor coefficient (S-cut, trees)

cover.md:56 ("For a successor the stop is no later than the mark of the word at `j`. Both legs of
a retained trajectory avoid the subtree at the artificial boundary. If a last piece occurs first,
its fixed height is less than the reserved buffer. If the stop is at bounded distance with no
switched blocks there is no short successor arm"), projection.md:66–70.

On an abstract slot tree `T⁰` (4-balanced), a position `z` that follows the natural chain `J` to
depth `M = l_a + 4(L+b+2)` has coefficient zero at the finite stop `g`, before
(`SC.Proj.k4C`) and after shortening (`SCShort.z4K`), for every status table:
* case (a) of `K4.k4case2`: zero by definition;
* case (b): a non-regular chain root has a 4-balanced subtree of height `< 4(L+b+2)`, an exit
  leaves no node; so `z` is no node (`not_mem_nodes_b`);
* case (d): a stopped chain root is replaced by a piece of height `b+1` (`not_mem_nodes_d`);
* case (c): the artificial shell at `a = chainPath J l_a` kills every node below `a`
  (`expC_ov_zero`, `z4C_ov_zero`, with `SC.Proj.k4c_reach`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.D1
open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {n : ℕ}

/-! ## 1. Tree helpers -/

theorem sub_nodes_append : ∀ {T : PTree n} {r u : Pos n}, r ++ u ∈ nodes T →
    ∃ s, T.sub r = some s ∧ u ∈ nodes s
  | T, [], u, h => ⟨T, PTree.sub_nil T, by simpa using h⟩
  | .leaf, _ :: _, _, h => by simp [nodes] at h
  | .node c, a :: r, u, h => by
    have h' : r ++ u ∈ nodes (c a) := (CompT11.mem_nodes_cons_t11 a (r ++ u)).mp h
    obtain ⟨s, hs, hu⟩ := sub_nodes_append h'
    exact ⟨s, by rw [PTree.sub_cons]; exact hs, hu⟩

theorem length_lt_mx : ∀ {s : PTree n} {u : Pos n}, u ∈ nodes s → u.length < s.mx
  | .leaf, _, h => by simp [nodes] at h
  | .node c, [], _ => by rw [PTree.mx_node]; simp
  | .node c, a :: u, h => by
    have h' : u ∈ nodes (c a) := (CompT11.mem_nodes_cons_t11 a u).mp h
    have h1 := length_lt_mx h'
    have h2 := PTree.mx_node_ge c a
    simp only [List.length_cons]
    omega

theorem sub_node_of_mem : ∀ {T : PTree n} {p : Pos n}, p ∈ nodes T → ∃ c, T.sub p = some (.node c)
  | .leaf, _, h => by simp [nodes] at h
  | .node c, [], _ => ⟨c, rfl⟩
  | .node c, a :: p, h => by
    have h' : p ∈ nodes (c a) := (CompT11.mem_nodes_cons_t11 a p).mp h
    obtain ⟨c', hc'⟩ := sub_node_of_mem h'
    exact ⟨c', by rw [PTree.sub_cons]; exact hc'⟩

theorem nodes_cap_length {k : ℕ} {t : PTree n} {u : Pos n} (h : u ∈ nodes (PTree.cap k t)) :
    u.length < k :=
  lt_of_lt_of_le (length_lt_mx h) (PTree.mx_cap_le t k)

theorem nodes_shortAt_stop (b : ℕ) : ∀ {t : PTree n} {sp : Pos n → Bool} {r z : Pos n},
    z ∈ nodes (shortAt b t sp) → r <+: z → sp r = true → z.length < r.length + b + 1
  | .leaf, _, _, _, h, _, _ => by simp [shortAt, nodes] at h
  | .node c, sp, r, z, h, hp, hs => by
    by_cases h0 : sp [] = true
    · simp only [shortAt, h0, if_true] at h
      have := nodes_cap_length h
      omega
    · simp only [shortAt, h0] at h
      cases r with
      | nil => exact absurd hs h0
      | cons a r =>
        cases z with
        | nil => exact absurd hp.length_le (by simp)
        | cons a' z =>
          obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
          have h' : z ∈ nodes (shortAt b (c a) (fun δ => sp (a :: δ))) :=
            (CompT11.mem_nodes_cons_t11 a z).mp (by simpa using h)
          have := nodes_shortAt_stop b h' hp' hs
          simp only [List.length_cons]
          omega

theorem nodes_actT_sub (b : ℕ) (T0 : PTree n) (sp st : Pos n → Bool) :
    nodes (actT b T0 sp st) ⊆ nodes T0 :=
  (P7.altAgy.nodes_promAt_sub _ st).trans (P7.altAgy.allPos_shortAt_sub b sp T0).1

theorem nodes_actT_sub_short (b : ℕ) (T0 : PTree n) (sp st : Pos n → Bool) :
    nodes (actT b T0 sp st) ⊆ nodes (shortAt b T0 sp) :=
  P7.altAgy.nodes_promAt_sub _ st

theorem chainPath_take (J : ℕ → Fin (n + 1)) {k m : ℕ} (h : k ≤ m) :
    (SC.Phi.K4.chainPath J m).take k = SC.Phi.K4.chainPath J k := by
  unfold SC.Phi.K4.chainPath
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem chainPath_length (J : ℕ → Fin (n + 1)) (k : ℕ) : (SC.Phi.K4.chainPath J k).length = k := by
  simp [SC.Phi.K4.chainPath]

/-! ## 2. The artificial shell kills every node below it -/

theorem expC_ov_zero {L : ℕ} (hL : 1 ≤ L) {T : PTree n} {isReg : Pos n → Bool} {a z : Pos n}
    {pa : ℝ} (hreach : Reach L isReg a) (hp : a <+: z) (σu : Bool) (σ : Pos n → Bool) :
    k3C L T isReg (some (a, pa)) σu σ z = 0 := by
  obtain ⟨m, hm1, halen, hreg⟩ := hreach
  have hza : a.length ≤ z.length := hp.length_le
  have key : ∀ jj k, k + 1 + jj = m → ∀ f, m - k ≤ f →
      expC L T isReg (some (a, pa)) σu σ f (a.take (k * L)) z = 0 := by
    intro jj
    induction jj with
    | zero =>
      intro k hk f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hkL : k * L + L = m * L := by rw [← hk]; ring
      have hlen : (a.take (k * L)).length = k * L := by
        rw [List.length_take]; exact Nat.min_eq_left (by rw [halen]; nlinarith)
      have htk : z.take (k * L + L) = a := by
        obtain ⟨t, rfl⟩ := hp
        rw [hkL, ← halen, List.take_left]
      have hnl : ¬ z.length < k * L + L := by omega
      simp only [expC]
      rw [if_pos ((List.take_prefix _ _).trans hp), if_pos (hreg k (by omega)), hlen,
        if_neg hnl, htk]
      simp
    | succ jj ih =>
      intro k hk f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hlen : (a.take (k * L)).length = k * L := by
        rw [List.length_take]; exact Nat.min_eq_left (by rw [halen]; nlinarith)
      have hle : (k + 1) * L ≤ a.length := by rw [halen]; nlinarith
      have hlt : (k + 1) * L < a.length := by rw [halen]; nlinarith
      have htk : z.take (k * L + L) = a.take ((k + 1) * L) := by
        obtain ⟨t, rfl⟩ := hp
        rw [show k * L + L = (k + 1) * L by ring, List.take_append_of_le_length hle]
      have hne : ¬ (some a = some (a.take ((k + 1) * L))) := by
        intro he
        have := congrArg List.length (Option.some.inj he)
        rw [List.length_take, Nat.min_eq_left hle] at this
        omega
      have hnl : ¬ z.length < k * L + L := by
        have : (k + 1) * L = k * L + L := by ring
        omega
      simp only [expC]
      rw [if_pos ((List.take_prefix _ _).trans hp), if_pos (hreg k (by omega)), hlen,
        if_neg hnl, htk]
      simp only [Option.map_some]
      rw [if_neg hne, ih (k + 1) (by omega) f' (by omega), mul_zero]
  unfold k3C
  split_ifs
  · have hmL : m ≤ m * L := Nat.le_mul_of_pos_right m hL
    simpa using key (m - 1) 0 (by omega) (z.length + 1) (by omega)
  · rfl

theorem z4C_ov_zero {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {stopped st : Pos n → Bool}
    {a z : Pos n} {pa : ℝ} (hreach : Reach L (isRegOf L b T0 stopped) a) (hp : a <+: z)
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) :
    SCShort.z4C L b T0 stopped st (some (a, pa)) σu σ w z = 0 := by
  obtain ⟨m, hm1, halen, hreg⟩ := hreach
  have hza : a.length ≤ z.length := hp.length_le
  have key : ∀ jj k, k + 1 + jj = m → ∀ f, m - k ≤ f →
      SCShort.z4expC L b T0 stopped st (some (a, pa)) σu σ w f (a.take (k * L)) z = 0 := by
    intro jj
    induction jj with
    | zero =>
      intro k hk f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hkL : k * L + L = m * L := by rw [← hk]; ring
      have hlen : (a.take (k * L)).length = k * L := by
        rw [List.length_take]; exact Nat.min_eq_left (by rw [halen]; nlinarith)
      have htk : z.take (k * L + L) = a := by
        obtain ⟨t, rfl⟩ := hp
        rw [hkL, ← halen, List.take_left]
      have hnl : ¬ z.length < k * L + L := by omega
      simp only [SCShort.z4expC]
      rw [if_pos ((List.take_prefix _ _).trans hp), if_pos (hreg k (by omega)), hlen,
        if_neg hnl, htk]
      simp
    | succ jj ih =>
      intro k hk f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hlen : (a.take (k * L)).length = k * L := by
        rw [List.length_take]; exact Nat.min_eq_left (by rw [halen]; nlinarith)
      have hle : (k + 1) * L ≤ a.length := by rw [halen]; nlinarith
      have hlt : (k + 1) * L < a.length := by rw [halen]; nlinarith
      have htk : z.take (k * L + L) = a.take ((k + 1) * L) := by
        obtain ⟨t, rfl⟩ := hp
        rw [show k * L + L = (k + 1) * L by ring, List.take_append_of_le_length hle]
      have hne : ¬ (some a = some (a.take ((k + 1) * L))) := by
        intro he
        have := congrArg List.length (Option.some.inj he)
        rw [List.length_take, Nat.min_eq_left hle] at this
        omega
      have hnl : ¬ z.length < k * L + L := by
        have : (k + 1) * L = k * L + L := by ring
        omega
      simp only [SCShort.z4expC]
      rw [if_pos ((List.take_prefix _ _).trans hp), if_pos (hreg k (by omega)), hlen,
        if_neg hnl, htk]
      simp only [Option.map_some]
      rw [if_neg hne, ih (k + 1) (by omega) f' (by omega), mul_zero]
  unfold SCShort.z4C
  split_ifs
  · have hmL : m ≤ m * L := Nat.le_mul_of_pos_right m hL
    simpa using key (m - 1) 0 (by omega) (z.length + 1) (by omega)
  · rfl

/-! ## 3. The (K4) case list along the natural chain -/

section Case
variable {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n} {J : ℕ → Fin (n + 1)} {z : Pos n}

/-- The depth to which the position must follow the natural chain. -/
def depthM (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) : ℕ := la L (lamK ω g Bbuf) + 4 * (L + b + 2)

theorem take_chain (hz : z.take (depthM L b Bbuf ω g) = SC.Phi.K4.chainPath J (depthM L b Bbuf ω g))
    {k : ℕ} (hk : k ≤ depthM L b Bbuf ω g) : z.take k = SC.Phi.K4.chainPath J k := by
  rw [← chainPath_take J hk, ← hz, List.take_take, Nat.min_eq_left hk]

theorem mul_le_la {k : ℕ} (hk : k ≤ la L (lamK ω g Bbuf) / L) : k * L ≤ la L (lamK ω g Bbuf) :=
  le_trans (Nat.mul_le_mul_right L hk) (Nat.div_mul_le_self _ _)

/-- Case (b): a non-regular chain root or an exit before `l_a` leaves no node that follows the
chain to depth `M`. -/
theorem not_mem_nodes_b (hbal : PTree.Balanced 4 T0)
    (hz : z.take (depthM L b Bbuf ω g) = SC.Phi.K4.chainPath J (depthM L b Bbuf ω g))
    (hlen : depthM L b Bbuf ω g ≤ z.length)
    (hb : (∃ k ≤ la L (lamK ω g Bbuf) / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
      (∃ j ≤ la L (lamK ω g Bbuf), SC.Phi.K4.exitsAt T0 J j)) :
    z ∉ nodes T0 := by
  intro hzn
  have hM : la L (lamK ω g Bbuf) ≤ depthM L b Bbuf ω g := Nat.le_add_right _ _
  rcases hb with ⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩
  · have hkL := mul_le_la hk
    have htk := take_chain hz (le_trans hkL hM)
    have hzs : z = SC.Phi.K4.chainPath J (k * L) ++ z.drop (k * L) := by
      rw [← htk, List.take_append_drop]
    rw [hzs] at hzn
    obtain ⟨s, hs, hu⟩ := sub_nodes_append hzn
    unfold SC.Phi.K4.notRegAt at hnr
    rw [hs] at hnr
    have h1 := length_lt_mx hu
    have h2 := (hbal.sub _ hs).mx_le
    rw [List.length_drop] at h1
    unfold depthM at hlen
    omega
  · have htk := take_chain hz (le_trans hj hM)
    have hpn : z.take j ∈ nodes T0 := P7.altAgy.nodes_of_prefix (List.take_prefix j z) hzn
    obtain ⟨c, hc⟩ := sub_node_of_mem hpn
    unfold SC.Phi.K4.exitsAt at hex
    rw [← htk, hc] at hex
    rcases hex with h | h <;> cases h

/-- Case (d): a stopped chain root before `l_a` is replaced by a piece of height `b + 1`. -/
theorem not_mem_nodes_d {sp : Pos n → Bool}
    (hz : z.take (depthM L b Bbuf ω g) = SC.Phi.K4.chainPath J (depthM L b Bbuf ω g))
    (hlen : depthM L b Bbuf ω g ≤ z.length)
    (hd : ∃ k ≤ la L (lamK ω g Bbuf) / L, sp (SC.Phi.K4.chainPath J (k * L)) = true) :
    z ∉ nodes (shortAt b T0 sp) := by
  intro hzn
  obtain ⟨k, hk, hsp⟩ := hd
  have hkL := mul_le_la hk
  have hM : la L (lamK ω g Bbuf) ≤ depthM L b Bbuf ω g := Nat.le_add_right _ _
  have htk := take_chain hz (le_trans hkL hM)
  have hpre : SC.Phi.K4.chainPath J (k * L) <+: z := htk ▸ List.take_prefix _ z
  have h1 := nodes_shortAt_stop b hzn hpre hsp
  rw [chainPath_length] at h1
  unfold depthM at hlen
  omega

/-- The chain hypothesis of the case list, or case (a). -/
def Follows (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n + 1)) (z : Pos n) : Prop :=
  la L (lamK ω g Bbuf) = 0 ∨
    (z.take (depthM L b Bbuf ω g) = SC.Phi.K4.chainPath J (depthM L b Bbuf ω g) ∧
      depthM L b Bbuf ω g ≤ z.length)

theorem k4a_prefix (hz : z.take (depthM L b Bbuf ω g) = SC.Phi.K4.chainPath J (depthM L b Bbuf ω g)) :
    k4a L Bbuf ω g J <+: z := by
  have htk := take_chain hz (Nat.le_add_right (la L (lamK ω g Bbuf)) (4 * (L + b + 2)))
  unfold k4a
  rw [← htk]
  exact List.take_prefix _ z

/-- **Before shortening**: the (K4) coefficient of a position following the chain is zero. -/
theorem k4C_zero (hL : 1 ≤ L) (hbal : PTree.Balanced 4 T0) (hf : Follows L b Bbuf ω g J z)
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) :
    k4C L b Bbuf ω g T0 J (fun _ => False) (promAt T0 st) (isRegOf L b T0 (fun _ => false))
      σu σ z = 0 := by
  unfold k4C
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) with
  | a => rfl
  | b =>
    have hc' := hc
    unfold SC.Phi.K4.k4case2 at hc'
    by_cases h0 : la L (lamK ω g Bbuf) = 0
    · simp only [h0, if_true] at hc'
      cases hc'
    · simp only [h0, if_false] at hc'
      rcases hf with hf | ⟨hz, hlen⟩
      · exact absurd hf h0
      by_cases hb : (∃ k ≤ la L (lamK ω g Bbuf) / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
          (∃ j ≤ la L (lamK ω g Bbuf), SC.Phi.K4.exitsAt T0 J j)
      · have hn := not_mem_nodes_b hbal hz hlen hb
        unfold k3C
        rw [if_neg (fun h => hn (P7.altAgy.nodes_promAt_sub T0 st h))]
      · rw [if_neg hb] at hc'
        split_ifs at hc' <;> cases hc'
  | d =>
    exfalso
    unfold SC.Phi.K4.k4case2 at hc
    dsimp only at hc
    split_ifs at hc with h1 h2 h3
    obtain ⟨_, _, h⟩ := h3
    exact h
  | c =>
    have hc2 : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => (fun _ => false) p = true) = .c := by
      have : (fun p : Pos n => (fun _ => false) p = true) = (fun _ => False) := by
        funext p; simp
      rw [this]; exact hc
    have hreach := SC.Proj.k4c_reach (b := b) hL hc2
    rcases hf with hf | ⟨hz, hlen⟩
    · exfalso
      unfold SC.Phi.K4.k4case2 at hc
      simp only [hf, if_true] at hc
      cases hc
    · exact expC_ov_zero hL hreach (k4a_prefix hz) σu σ

/-- **After shortening**: the complex (K4) coefficient of a position following the chain is zero. -/
theorem z4K_zero (hL : 1 ≤ L) (hbal : PTree.Balanced 4 T0) (hf : Follows L b Bbuf ω g J z)
    (sp st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) :
    SCShort.z4K L b Bbuf ω (some g) T0 J sp st σu σ w z = 0 := by
  simp only [SCShort.z4K]
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) with
  | a => rfl
  | b =>
    have hc' := hc
    unfold SC.Phi.K4.k4case2 at hc'
    by_cases h0 : la L (lamK ω g Bbuf) = 0
    · simp only [h0, if_true] at hc'
      cases hc'
    · simp only [h0, if_false] at hc'
      rcases hf with hf | ⟨hz, hlen⟩
      · exact absurd hf h0
      by_cases hb : (∃ k ≤ la L (lamK ω g Bbuf) / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
          (∃ j ≤ la L (lamK ω g Bbuf), SC.Phi.K4.exitsAt T0 J j)
      · have hn := not_mem_nodes_b hbal hz hlen hb
        unfold SCShort.z4C
        rw [if_neg (fun h => hn (nodes_actT_sub b T0 sp st h))]
      · rw [if_neg hb] at hc'
        split_ifs at hc' <;> cases hc'
  | d =>
    have hc' := hc
    unfold SC.Phi.K4.k4case2 at hc'
    by_cases h0 : la L (lamK ω g Bbuf) = 0
    · simp only [h0, if_true] at hc'
      cases hc'
    · simp only [h0, if_false] at hc'
      rcases hf with hf | ⟨hz, hlen⟩
      · exact absurd hf h0
      by_cases hb : (∃ k ≤ la L (lamK ω g Bbuf) / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
          (∃ j ≤ la L (lamK ω g Bbuf), SC.Phi.K4.exitsAt T0 J j)
      · show SCShort.z4C L b T0 sp st none σu σ w z = 0
        have hn := not_mem_nodes_b hbal hz hlen hb
        unfold SCShort.z4C
        rw [if_neg (fun h => hn (nodes_actT_sub b T0 sp st h))]
      · rw [if_neg hb] at hc'
        by_cases hd : ∃ k ≤ la L (lamK ω g Bbuf) / L, sp (SC.Phi.K4.chainPath J (k * L)) = true
        · show SCShort.z4C L b T0 sp st none σu σ w z = 0
          have hn := not_mem_nodes_d (T0 := T0) (sp := sp) hz hlen hd
          unfold SCShort.z4C
          rw [if_neg (fun h => hn (nodes_actT_sub_short b T0 sp st h))]
        · rw [if_neg hd] at hc'
          cases hc'
  | c =>
    have hreach := SC.Proj.k4c_reach (b := b) hL hc
    rcases hf with hf | ⟨hz, hlen⟩
    · exfalso
      unfold SC.Phi.K4.k4case2 at hc
      simp only [hf, if_true] at hc
      cases hc
    · exact z4C_ov_zero hL hreach (k4a_prefix hz) σu σ w

/-- The pre-shortening complex coefficient. -/
theorem z4KOrig_zero (hL : 1 ≤ L) (hbal : PTree.Balanced 4 T0) (hf : Follows L b Bbuf ω g J z)
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) :
    SCShort.z4KOrig L b Bbuf ω (some g) T0 J st σu σ z = 0 := by
  simp only [SCShort.z4KOrig]
  rw [k4C_zero hL hbal hf st σu σ]
  simp

end Case

end CritFPTAS.CA1V2J.P7K.S1.D1
end
