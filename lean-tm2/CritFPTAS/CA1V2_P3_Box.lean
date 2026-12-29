import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Rows

/-!
# P3. Coordinate restrictions under multiplication and absorption

K lists the forward incidences available for retention after classification.
The left factor of a join supplies no such incidence.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Coordinates
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d a b c e : ℕ} {f h : D3.Factor d} {K : List (ℕ × FM)}

structure Box (a b : ℕ) (f : D3.Factor d) (K : List (ℕ × FM)) : Prop where
  mul : Uses a b f.sides K f.mul
  side : ∀ j ∈ f.sides, a ≤ j.piv ∧ j.piv ≤ b
  fw : ∀ i ∈ f.forward, a ≤ i.1 ∧ i.1 ≤ b
  nd : f.sides.Nodup
  nd' : f.forward.Nodup
  cut : ∀ i ∈ K, a ≤ i.1 ∧ (∀ j ∈ f.sides, j.piv < i.1) ∧
    ∀ k ∈ f.forward, k ≠ i → k.1 < i.1
  sep : ∀ j ∈ f.sides, ∀ k ∈ f.forward, j.piv ≠ k.1

theorem Box.widen (hf : Box a b f K) (ha : c ≤ a) (hb : b ≤ e) : Box c e f K := by
  refine ⟨?_,fun j hj => ⟨ha.trans (hf.side j hj).1,(hf.side j hj).2.trans hb⟩,
    fun i hi => ⟨ha.trans (hf.fw i hi).1,(hf.fw i hi).2.trans hb⟩,hf.nd,hf.nd',
    fun i hi => ⟨ha.trans (hf.cut i hi).1,(hf.cut i hi).2⟩,hf.sep⟩
  intro σ τ hA hZ
  exact hf.mul _ _ (fun i hl hr => hA i (by omega) (by omega))
    (fun i j hl hr => hZ i j (by omega) (by omega))

theorem Box.forget (hf : Box a b f K) : Box a b f [] := by
  refine ⟨?_,hf.side,hf.fw,hf.nd,hf.nd',by simp,hf.sep⟩
  intro σ τ hA hZ
  exact hf.mul _ _ (fun i hl hr _ => hA i hl hr (by simp))
    (fun i j hl hr _ => hZ i j hl hr (by simp))

theorem Box.swap (hf : Box a b (f.times h) K) : Box a b (h.times f) K := by
  have hs : ∀ j, j ∈ (h.times f).sides ↔ j ∈ (f.times h).sides := by
    simp [D3.Factor.times,or_comm]
  have hw : ∀ i, i ∈ (h.times f).forward ↔ i ∈ (f.times h).forward := by
    simp [D3.Factor.times,or_comm]
  refine ⟨?_,fun _ hj => hf.side _ ((hs _).mp hj),fun _ hi => hf.fw _ ((hw _).mp hi),
    List.perm_append_comm.nodup_iff.mp hf.nd,List.perm_append_comm.nodup_iff.mp hf.nd',
    fun i hi => ⟨(hf.cut i hi).1,fun _ hj => (hf.cut i hi).2.1 _ ((hs _).mp hj),
      fun _ hk => (hf.cut i hi).2.2 _ ((hw _).mp hk)⟩,
    fun _ hj _ hk => hf.sep _ ((hs _).mp hj) _ ((hw _).mp hk)⟩
  intro σ τ hA hZ
  have ht := hf.mul _ _ hA (fun i j hl hr h hn => hZ i j hl hr h (mt (hs _).mp hn))
  change f.mul σ * h.mul σ = f.mul τ * h.mul τ at ht
  simpa only [D3.Factor.times,mul_comm] using ht

theorem Box.join (hf : Box a b f []) (hh : Box c e h K) (hbc : b < c)
    (hab : a ≤ c) (hce : b ≤ e) : Box a e (f.times h) K := by
  have left (i) (hi : i ∈ K) := (hh.cut i hi).1
  have sf := hf.side
  have sh := hh.side
  have ff := hf.fw
  have fh := hh.fw
  constructor
  · intro σ τ hA hZ
    simp only [D3.Factor.times] at hZ ⊢
    apply congrArg₂ (· * ·)
    · apply hf.mul
      · exact fun i hl hr _ => hA i hl (by omega) fun k hk => by have := left k hk; omega
      · intro i j hl hr _ hn
        apply hZ i j hl (by omega) (fun k hk => by have := left k hk; omega)
        rw [List.mem_append]
        exact fun h => h.elim hn fun hm => by have := (sh _ hm).1; simp only at this; omega
    · apply hh.mul
      · exact fun i hl hr => hA i (by omega) hr
      · intro i j hl hr hk hn
        apply hZ i j (by omega) hr hk
        rw [List.mem_append]
        exact fun h => h.elim (fun hm => by have := (sf _ hm).2; simp only at this; omega) hn
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · have := sf _ hj; omega
    · have := sh _ hj; omega
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · have := ff _ hi; omega
    · have := fh _ hi; omega
  · refine List.nodup_append.mpr ⟨hf.nd,hh.nd,?_⟩
    intro j hj j' hj' he; subst j'
    have := sf _ hj
    have := sh _ hj'
    omega
  · refine List.nodup_append.mpr ⟨hf.nd',hh.nd',?_⟩
    intro k hk k' hk' he; subst k'
    have := ff _ hk
    have := fh _ hk'
    omega
  · intro i hi
    obtain ⟨hu,hs,hw⟩ := hh.cut _ hi
    refine ⟨by omega,?_,?_⟩
    · intro j hj
      exact (List.mem_append.mp hj).elim (fun h => by have := sf _ h; omega) (hs j)
    · intro k hk hn
      exact (List.mem_append.mp hk).elim (fun h => by have := ff _ h; omega) (fun h => hw k h hn)
  · intro j hj k hk
    rcases List.mem_append.mp hj with hj|hj <;> rcases List.mem_append.mp hk with hk|hk
    · exact hf.sep _ hj _ hk
    · have := sf _ hj; have := fh _ hk; omega
    · have := sh _ hj; have := ff _ hk; omega
    · exact hh.sep _ hj _ hk

theorem Box.expose {v : WWord d} {F : Table d} (hf : OnWord v F) (hp : v.StPos) :
    Box v.s v.e (D3.expose v.st F) (keptForward v.st) := by
  refine ⟨hf,?_,?_,?_,?_,?_,?_⟩
  all_goals cases ht : v.st <;>
    simp [WWord.StPos,ht,D3.expose,keptSides,keptForward] at hp ⊢ <;> grind

theorem Box.unit (a b : ℕ) : Box a b (⟨1,[],[]⟩ : D3.Factor d) [] :=
  ⟨fun _ _ _ _ => rfl,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem Box.plain {u : Table d} {xs : List (Side d)}
    (hf : Uses a b xs [] u) (hs : ∀ j ∈ xs, a ≤ j.piv ∧ j.piv ≤ b) (hn : xs.Nodup) :
    Box a b (⟨u,xs,[]⟩ : D3.Factor d) [] :=
  ⟨hf,hs,by simp,hn,by simp,by simp,by simp⟩

private theorem erase_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} (h : xs.Nodup)
    (ys : List α) (hx : x ∈ ys.foldl List.erase xs) : x ∈ xs ∧ x ∉ ys := by
  induction ys generalizing xs with
  | nil => exact ⟨hx,by simp⟩
  | cons a ys ih =>
    obtain ⟨hm,hn⟩ := ih (h.erase a) hx
    obtain ⟨hne,he⟩ := h.mem_erase_iff.mp hm
    exact ⟨he,by simp [hne,hn]⟩

theorem Box.absorb (hf : Box a b f K) (xs : List (Side d)) (ys : List (ℕ × FM))
    (hy : ys ⊆ K) (hx : xs ⊆ f.sides) :
    Uses a b xs ys (D3.Factor.eval ⟨f.mul,xs.foldl List.erase f.sides,ys.foldl List.erase f.forward⟩) := by
  intro σ τ hA hZ
  have hu := hf.mul σ τ (fun i hl hr hi => hA i hl hr fun y h => hi y (hy h))
    (fun i j hl hr hi hn => hZ i j hl hr (fun y h => hi y (hy h)) fun h => hn (hx h))
  simp only [D3.Factor.eval,hu]
  congr 1
  · congr 1
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    obtain ⟨hm,hn⟩ := erase_mem hf.nd xs hj
    obtain ⟨hl,hr⟩ := hf.side j hm
    have hi : ∀ y ∈ ys, j.piv < y.1 := fun y h => (hf.cut _ (hy h)).2.1 _ hm
    rw [Spins.side,Spins.side,hA j.piv (by omega) (by omega) fun y h => (hi _ h).le,
      hZ j.piv j.lab hl hr hi hn]
  · refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    obtain ⟨hm,hn⟩ := erase_mem hf.nd' ys hi
    obtain ⟨hl,hr⟩ := hf.fw i hm
    have hh : ∀ y ∈ ys, i.1 < y.1 :=
      fun y h => (hf.cut _ (hy h)).2.2 _ hm (by rintro rfl; contradiction)
    have ha := hA i.1 (by omega) (by omega) (fun y h => (hh _ h).le)
    have hb := hA (i.1+1) (by omega) (by omega) (fun y h => hh _ h)
    have hz (j : Fin (d-1)) := hZ i.1 j hl hr hh (fun h => hf.sep _ (hx h) i hm rfl)
    simp only [Spins.forward,Spins.side,ha,hb,hz]

theorem Box.output {y : Item d} (hf : Box a b f K) (hs : Supplies f.sides K y)
    (hw : ∀ v, y = .wd v → (a,b) = (v.s,v.e)) : Output f (a,b) y := by
  cases y with
  | ob => exact hf.absorb [] [] (by simp) (by simp)
  | wd v =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hw v rfl)
    exact hf.absorb _ _ hs.2.subset hs.1.subset


theorem Box.emptyR (hf : Box a b f K) : Box a b (f.times ⟨1,[],[]⟩) K := by
  have he : f.times ⟨1,[],[]⟩ = f := by cases f; simp [D3.Factor.times]
  rwa [he]

theorem Box.emptyRuns (hf : Box a b f K) : Box a b (f.times (runProduct [])) K :=
  hf.emptyR

theorem Box.run {r : D3.Run d}
    (ha : ∀ j ≤ r.len+1, a ≤ r.pos j + 1 ∧ r.pos j ≤ b+1)
    (hz : ∀ j, 1 ≤ j → j ≤ r.len + r.label.isSome.toNat → a ≤ r.pos j ∧ r.pos j ≤ b)
    (hs : r.label.isSome → a ≤ r.pos (r.len+2)+1 ∧ r.pos (r.len+2) ≤ b+1)
    (hn : ∀ j, 1 ≤ j → j ≤ r.len → r.pos j ≠ r.pos (r.len+1)) :
    Box a b (runProduct [r]) [] := by
  apply Box.plain
  · intro σ τ hA hZ
    have aa (j) (hj : j ≤ r.len+1) := hA _ (ha j hj).1 (ha j hj).2 (by simp)
    have eq (j) (hj : 1 ≤ j) (hk : j ≤ r.len) :
        σ.blocked (r.pos j) = τ.blocked (r.pos j) := by
      obtain ⟨hl,hr⟩ := hz j hj (by omega)
      have he (i) := hZ _ i hl hr (by simp) (by
        simp [D3.Run.retained,Side.mk.injEq,Ne.symm (hn _ hj hk)])
      simp only [Spins.blocked,he]
    have ep : r.pattern σ = r.pattern τ := by
      apply List.map_congr_left
      intro j hj
      have h := List.mem_range.mp hj
      unfold D3.Run.integrated at h
      exact eq _ (by omega) (by split at h <;> omega)
    have ea : σ.a r.start = τ.a r.start := by
      have he : r.pos 0 = r.start := by simp [D3.Run.pos]; split <;> simp
      simpa only [he] using aa 0 (by omega)
    have path (j) (hj : j ≤ r.len) : σ.path (r.pos j) r.dir = τ.path (r.pos j) r.dir := by
      have he : (if r.dir = .L then r.pos j - 1 else r.pos j + 1) = r.pos (j+1) := by
        cases hd : r.dir <;> simp [D3.Run.pos,hd] <;> omega
      rw [Spins.path,Spins.path,he,aa _ (by omega),aa _ (by omega)]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      D3.Run.multiplier,ea,ep]
    cases ht : r.label with
    | none =>
      simp only
      split
      · have h := path 0 (by omega)
        have he : r.pos 0 = r.start := by simp [D3.Run.pos]; split <;> simp
        rwa [he] at h
      · rw [eq _ (by omega) le_rfl,path _ le_rfl]
    | some j =>
      obtain ⟨hl,hr⟩ := hs (by simp [ht])
      obtain ⟨hl',hr'⟩ := hz (r.len+1) (by omega) (by simp [ht])
      simp only [successTail,hA _ hl hr (by simp)]
      congr 1
      apply sum_congr rfl
      intro B _
      congr 1
      apply prod_congr rfl
      intro k hk
      have hne := (mem_erase.mp hk).1
      have h := hZ _ k hl' hr' (by simp) (by simp [D3.Run.retained,ht,hne])
      rw [Spins.side,Spins.side,aa _ le_rfl,h]
  · intro j hj
    cases ht : r.label <;> simp [D3.Run.retained,ht] at hj
    subst j
    exact hz _ (by omega) (by simp [ht])
  · cases ht : r.label <;> simp [D3.Run.retained,ht]

theorem Box.runPair {p q i j : ℕ} {rs rt : List (D3.Run d)}
    (hf : Box p q f []) (hl : Box i (p-1) (runProduct rs) [])
    (hr : Box (q+1) j (runProduct rt) []) (hp : 1 ≤ p) (hpq : p ≤ q) (hi : i ≤ p) (hj : q ≤ j) :
    Box i j (f.times (runProduct (rs ++ rt))) [] := by
  have h := ((hl.join hf (by omega) hi (by omega)).swap.join hr (by omega) (by omega) hj)
  have he : f.times (runProduct (rs ++ rt)) = (f.times (runProduct rs)).times (runProduct rt) := by
    simp [D3.Factor.times,runProduct,List.append_assoc,mul_assoc]
  rw [he]
  exact h

theorem Box.proj {v : WWord d} (hd : 2 ≤ d) (u : Table d) (ev : Ev d) (z : ℝ)
    (xs : List (Side d)) (hy : ((leaf v ev).getD (0,0)).2 ≠ 0)
    (hs : a ≤ v.s) (hw : v.s + width v ≤ b+1)
    (hx : ∀ j ∈ xs, a ≤ j.piv ∧ j.piv ≤ b) (hn : xs.Nodup)
    (ho : ∀ j ∈ xs, leafSite v.s j ∈ pins v ∨ leafSite v.s j = (leaf v ev).getD (0,0)) :
    Box a b (pairFactor v u ev z xs) [] := by
  refine Box.plain ?_ hx hn
  intro σ τ hA hZ
  refine congrArg (z * ·) (projected_omits v u hy ?_)
  ext y
  simp only [mem_erase,Spins.embed,mem_filter]
  by_cases he : y = (leaf v ev).getD (0,0)
  · simp [he]
  by_cases hm : y ∈ Cat.catFree d (width v) (pins v)
  · suffices σ.read v.s y = τ.read v.s y by rw [this]
    have hh := (mem_sdiff.mp hm).1
    simp only [Cat.catSites,mem_union,mem_product,mem_range] at hh
    rcases hh with ⟨h₁,h₂⟩|h
    · unfold Spins.read
      rw [hA (v.s+y.1) (by omega) (by omega) (by simp)]
      simp only [dif_pos h₂]
      split
      · rfl
      · split
        · apply hZ _ _ (by omega) (by omega) (by simp)
          intro hn
          have hh := ho _ hn
          have eq : leafSite v.s (⟨v.s+y.1,⟨y.2-1,by omega⟩⟩ : Side d) = y := by
            ext <;> simp [leafSite]; omega
          rw [eq] at hh
          exact hh.elim (mem_sdiff.mp hm).2 he
        · rfl
    · split at h
      · simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · simp [Spins.read,show d ≠ 0 by omega,hA (v.s-1) (by omega) (by omega) (by simp)]
        · simp [Spins.read,hA (v.s+(width v-1)+1) (by omega) (by omega) (by simp)]
      · contradiction
  · simp [hm]

end CritFPTAS.CA1V2J.P3.Coordinates
end
