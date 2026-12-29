import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Marks

/-!
# CA-1 v2, P3. The grouped sum

The initial reindexing is in P3_Initial. P3_Local and P3_Runs treat the
one-site and path identities. P3_Replay connects the reductions with
the root event lists and isolates the W7 contribution. P3_Geometry,
P3_Support and P3_Marks track obstacles, coordinate restrictions and
centered priorities. The two hypotheses of grouped_of_outputs are the
remaining local support and W7 pairing obligations.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P3
variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- Sufficiency of the local change formula and global coverage of the W7
orbits, with the same number of rounds as the actual reduction. -/
theorem grouped_of_orbits (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (u : U3) :
    let L := plan hd Q ε h
    (∀ i < rounds L p x (permanents x.P w), ∀ a ∈ layer L p x w i,
      changeAt Q L p x w ρ u a = loss (entry Q p x L w ρ u a)) →
    (∀ i < rounds L p x (permanents x.P w), ∃ H : List Orbit,
      ((layer L p x w i).filterMap (entry Q p x L w ρ u)).Perm (H.flatMap Orbit.entries)) →
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals L p x (permanents x.P w)).map (weight Q L p x w ρ u)).sum := by
  intro L hr hc
  apply (grouped_iff hd Q ε h p x ho w hw ρ u).mpr
  exact sum_eq_zero fun i hi =>
    layer_balance Q p x L w ρ u i (hr i (mem_range.mp hi)) (hc i (mem_range.mp hi))



namespace P3
open D3 SC.Phi.N.lemmaB_inj_aux AH.N.RD8S

variable (w : Word d x.t) (u : U3) (s : Source d x.t)

theorem bit_read (i : ℕ) (y : Site) (β : Beta d x.t) (I : Finset x.V) :
    (physical x w s β I).read i y = 0 ∨ (physical x w s β I).read i y = 1 := by
  have ha (k : ℕ) : (physical x w s β I).a k = 0 ∨ (physical x w s β I).a k = 1 := by
    simp only [physical,spinV]
    split_ifs <;> simp
  have hz (k : ℕ) (j : Fin (d-1)) :
      (physical x w s β I).z k j = 0 ∨ (physical x w s β I).z k j = 1 := by
    have h (o : Option x.V) : spinO I o = 0 ∨ spinO I o = 1 := by
      cases o <;> simp [spinO,spinV]
      tauto
    simp only [physical]
    split <;> first | exact h _ | simp
  unfold Spins.read
  split_ifs <;> first | exact ha _ | exact hz _ _ | simp

/-- In the physical integral, a pinned parent must be vacant wherever
the test is nonzero. The deleted leaf itself may have either spin. -/
structure ProjectOK (v : WWord d) (F A : Table d) : Prop where
  geom : ∀ β : Beta d x.t, ∃ z, Embeds x.P v F (fun I => A (physical x w s β I))
    (physical x w s β) z
  parent : ∀ β : Beta d x.t, ∀ I ∈ indepSets x.P.G x.P.S,
    A (physical x w s β I) ≠ 0 → ∀ y ∈ leaves v,
      (if (y.1,0) ∈ (physical x w s β I).embed v then (1:ℝ) else 0) =
        (physical x w s β I).a (v.s+y.1)


namespace Pinned

open SCAn.Poisson

variable {v : WWord d} {σ : Spins d} {i : ℕ}

structure Setup (v : WWord d) : Prop where
  start : 0 < v.s
  stop : v.s + width v ≤ v.e+1
  width_pos : 0 < width v
  pin_leaf : ∀ y ∈ pins v, (y.1,0) ∈ pins v
  incoming : (0,d) ∉ pins v

theorem site_lt (y : Site) (hy : y ∈ Cat.catSites d (width v)) :
    y.1 < width v := by
  simp only [Cat.catSites,mem_union,mem_product,mem_range] at hy
  rcases hy with h|h
  · exact h.1
  · split at h
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> dsimp <;> omega
    · contradiction

theorem free_pivot (hv : (i,0) ∈ pivots v) :
    i < width v :=
  site_lt _ (mem_sdiff.mp (mem_filter.mp hv).1).1

theorem pivot_occupied (hd : 2 ≤ d) (hi : i < width v)
    (hp : ∀ j < width v, (j,0) ∈ pins v → σ.a (v.s+j) = 0) :
    (i,0) ∈ σ.embed v ↔ σ.a (v.s+i) = 1 := by
  have hs : (i,0) ∈ Cat.catSites d (width v) :=
    mem_union_left _ (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (by omega)⟩)
  by_cases hn : (i,0) ∈ pins v
  · simp [Spins.embed,Cat.catFree,hn,hp i hi hn]
  · rw [Spins.embed,mem_filter]
    rw [Cat.catFree,and_iff_right (mem_sdiff.mpr ⟨hs,hn⟩)]
    simp [Spins.read]

theorem vacant_no_adj (hd : 2 ≤ d)
    (h : σ.a (v.s+i-1) = 0 ∧ σ.a (v.s+i+1) = 0 ∧ ∀ j, σ.z (v.s+i) j = 0) :
    ∀ y ∈ σ.embed v, ¬ (Cat.catGraph d (width v)).Adj (i,0) y := by
  rintro ⟨a,b⟩ hy e
  have he := (mem_filter.mp hy).2
  simp only [Cat.catGraph,SimpleGraph.fromRel_adj,Cat.catRel,Prod.mk.injEq] at e
  rcases e.2 with ⟨_,_,e⟩|⟨rfl,_,e⟩
  · rcases e with ⟨rfl,rfl,_⟩|⟨rfl,h₁,h₂⟩|⟨rfl,rfl,hbd⟩|⟨_,rfl,rfl⟩
    · simp [Spins.read,← Nat.add_assoc,h.2.1] at he
    · simp [Spins.read,show b ≠ 0 by omega,h₂,h.2.2] at he
    · subst b
      simp [Spins.read,show d ≠ 0 by omega,show σ.a (v.s-1) = 0 by simpa using h.1] at he
    · simp [Spins.read,h.2.1] at he
  · have e' : i = a+1 := by
      rcases e with h|h|h|h <;> omega
    have hh : σ.a (v.s+a) = 0 := by rw [show v.s+a = v.s+i-1 by omega,h.1]
    simp [Spins.read,hh] at he

theorem no_adj_vacant (hd : 2 ≤ d) (hs : Setup v) (hi : (i,0) ∈ pivots v)
    (hp : ∀ j < width v, (j,0) ∈ pins v → σ.a (v.s+j) = 0)
    (hb : Binary σ (v.s+i-1) (v.s+i) (v.s+i+1))
    (h : ∀ y ∈ σ.embed v, ¬ (Cat.catGraph d (width v)).Adj (i,0) y) :
    Vac σ (v.s+i-1) (v.s+i) (v.s+i+1) = 1 := by
  have hlt := free_pivot hi
  have hn := (mem_sdiff.mp (mem_filter.mp hi).1).2
  have leaf (j : ℕ) (hj : j ≠ 0) (hm : (i,j) ∈ Cat.catSites d (width v))
      (hj' : (i,j) ∉ pins v) : σ.read v.s (i,j) ≠ 1 := by
    intro he
    exact h _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hj'⟩,he⟩) (catGraph_adj_parent hm hj)
  have left := hb.1.resolve_right (by
    intro e
    cases i with
    | zero =>
      have hm : (0,d) ∈ Cat.catSites d (width v) := by simp [Cat.catSites,hs.width_pos]
      exact leaf d (by omega) hm hs.incoming (by simpa [Spins.read,show d ≠ 0 by omega] using e)
    | succ i =>
      have hocc := (pivot_occupied hd (by omega : i < width v) hp).mpr
        (by simpa [← Nat.add_assoc] using e)
      exact h _ hocc (by simp [Cat.catGraph,SimpleGraph.fromRel_adj,Cat.catRel,hlt,show i < width v by omega]))
  have right := hb.2.1.resolve_right (by
    intro e
    by_cases hlt' : i+1 < width v
    · have hocc := (pivot_occupied hd hlt' hp).mpr (by simpa [← Nat.add_assoc] using e)
      exact h _ hocc (by simp [Cat.catGraph,SimpleGraph.fromRel_adj,Cat.catRel,hlt,hlt'])
    · have hm : (i,d+1) ∈ Cat.catSites d (width v) := by
        simp [Cat.catSites,hs.width_pos,show width v-1 = i by omega]
      exact leaf (d+1) (by omega) hm (fun h' => hn (hs.pin_leaf _ h')) (by simp [Spins.read,e]))
  have sides (j : Fin (d-1)) : σ.z (v.s+i) j = 0 := by
    refine (hb.2.2 j).resolve_right fun e => ?_
    have hj : j.val+1 < d := by omega
    have hm : (i,j.val+1) ∈ Cat.catSites d (width v) :=
      mem_union_left _ (mem_product.mpr ⟨mem_range.mpr hlt,mem_range.mpr hj⟩)
    exact leaf _ (by omega) hm (fun h' => hn (hs.pin_leaf _ h')) (by simp [Spins.read,hj,e])
  simp [Vac,left,right,sides]



theorem setup_U1 (hd : 2 ≤ d) {j : Side d} (h : v.st = .U1 j)
    (h₀ : 0 < v.s) (h₁ : v.s ≤ j.piv) (h₂ : j.piv ≤ v.e) : Setup v := by
  have hx : width v = v.e+1-v.s := by simp [width,h,SC.Phi.Rec.span]
  refine ⟨h₀,by omega,by omega,?_,?_⟩
  · intro y hy
    simp only [pins,h,mem_insert,mem_singleton] at hy ⊢
    rcases hy with rfl|rfl <;> exact Or.inl rfl
  · have hh := j.lab.isLt
    simp [pins,h]
    omega

theorem setup_U2 (hd : 2 ≤ d) {i : ℕ} {f : FM} (h : v.st = .U2 i f)
    (h₀ : 0 < v.s) (h₁ : v.s ≤ i) (h₂ : i ≤ v.e) : Setup v := by
  have hx : width v = i+1-v.s := by simp [width,h]
  refine ⟨h₀,by omega,by omega,?_,?_⟩
  · intro y hy
    simp only [pins,h,mem_insert,mem_image] at hy ⊢
    rcases hy with rfl|rfl|⟨j,_,rfl⟩ <;> exact Or.inl rfl
  · simp [pins,h]
    omega

variable {x : Instc d} {w : Word d x.t} {g : ℕ} {b c : Item d}
    {s : Source d x.t} {β : Beta d x.t}

theorem star (hc : Clear x w g b v c) (hs : Setup v) (hw : x.P.live w)
    (s : Source d x.t) (β : Beta d x.t) (hi : i < width v) :
    Star x.P (SCB25.bareVtx x.P w (v.s+i)) (physical x w s β)
      (v.s+i-1) (v.s+i) (v.s+i+1) := by
  have h₀ := hs.start
  have he := hs.stop
  obtain ⟨hg,_,hr,ht,_⟩ := hc
  have hi' : v.s+i < x.t := by omega
  rw [SCB25.bareVtx_eq_pivAt _ _ _ hi']
  exact physical_star hw s β ⟨_,hi'⟩ ⟨v.s+i-1,by omega⟩ ⟨v.s+i+1,by omega⟩
    (by dsimp; omega) rfl

theorem nbr_iff (hd : 2 ≤ d) (hc : Clear x w g b v c) (hs : Setup v)
    (hw : x.P.live w) (hi : (i,0) ∈ pivots v)
    {I : Finset x.V} (hI : I ∈ indepSets x.P.G x.P.S)
    (hp : ∀ j < width v, (j,0) ∈ pins v → (physical x w s β I).a (v.s+j) = 0) :
    (∀ y ∈ (physical x w s β I).embed v, ¬ (Cat.catGraph d (width v)).Adj (i,0) y) ↔
    (∀ a ∈ I, ¬ x.P.G.Adj (SCB25.bareVtx x.P w (v.s+i)) a) := by
  have h := star hc hs hw s β (free_pivot hi)
  have hn := h.nbrs I ((mem_indepSets_iff _).mp hI).1
  constructor
  · intro e
    by_contra h'
    rw [if_neg h',no_adj_vacant hd hs hi hp (h.bit I) e] at hn
    exact one_ne_zero hn
  · intro e
    rw [if_pos e] at hn
    exact vacant_no_adj hd (all_zero (h.bit I) hn)

theorem feasible (hd : 2 ≤ d) (hc : Clear x w g b v c) (hs : Setup v)
    (hw : x.P.live w) {I : Finset x.V} (hI : I ∈ indepSets x.P.G x.P.S)
    (hp : ∀ j < width v, (j,0) ∈ pins v → (physical x w s β I).a (v.s+j) = 0) :
    (physical x w s β I).embed v ∈ indepSets (Cat.catGraph d (width v))
      (Cat.catFree d (width v) (pins v)) := by
  have ht (y : Site) (hy : y ∈ (physical x w s β I).embed v) (hy' : y.2 = 0) :
      ∀ z ∈ (physical x w s β I).embed v, ¬ (Cat.catGraph d (width v)).Adj y z := by
    obtain ⟨j,k⟩ := y
    change k = 0 at hy'
    subst k
    have hj : (j,0) ∈ pivots v := mem_filter.mpr ⟨(mem_filter.mp hy).1,rfl⟩
    apply (nbr_iff hd hc hs hw hj hI hp).mpr
    have hm := (pivot_occupied hd (free_pivot hj) hp).mp hy
    rw [(star hc hs hw s β (free_pivot hj)).pivot] at hm
    have hv : SCB25.bareVtx x.P w (v.s+j) ∈ I := by simpa [spinV] using hm
    exact ((mem_indepSets_iff _).mp hI).2 _ hv
  refine (mem_indepSets_iff _).mpr ⟨filter_subset _ _,?_⟩
  intro y hy z hz he
  have e := he
  rw [Cat.catGraph,SimpleGraph.fromRel_adj] at e
  exact e.2.elim (fun e' => ht y hy e'.1 z hz he) (fun e' => ht z hz e'.1 y hy he.symm)

theorem erase_pivot (hd : 2 ≤ d) (hc : Clear x w g b v c) (hs : Setup v)
    (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    (hi : (i,0) ∈ pivots v) (I : Finset x.V) :
    let z := SCB25.bareVtx x.P w (v.s+i)
    ((physical x w s β (insert z I)).embed v).erase (i,0) =
    ((physical x w s β (I.erase z)).embed v).erase (i,0) := by
  intro z
  have hi' := free_pivot hi
  have he := hs.stop
  have h₀ := hs.start
  obtain ⟨hg,hl,hr,ht,hf⟩ := hc
  let j : Fin x.t := ⟨v.s+i,by omega⟩
  have hz : z = pivAt x.P w j := SCB25.bareVtx_eq_pivAt _ _ _ _
  have ha (k : ℕ) (hk : k ≠ v.s+i) :
      (physical x w s β (insert z I)).a k = (physical x w s β (I.erase z)).a k := by
    by_cases h : k < x.t
    · have hn : pivAt x.P w ⟨k,h⟩ ≠ z := by
        rw [hz]
        intro h'
        exact hk (congrArg Fin.val (SCStatic.Tr.pivAt_inj x.P w
          (SCStatic.Tr.live_to_bareLive x.P w hw) h'))
      simp [physical,spinV,h,hn]
    · simp [physical,h]
  have hz' (k : ℕ) :
      (physical x w s β (insert z I)).z k = (physical x w s β (I.erase z)).z k := by
    apply physical_side_same hw
    intro a
    by_cases h : a = z
    · exact Or.inr ⟨j,hf _ (by dsimp [j]; omega) (by dsimp [j]; omega),h.trans hz⟩
    · exact Or.inl (by simp [h])
  ext y
  simp only [mem_erase,Spins.embed,mem_filter]
  by_cases hne : y = (i,0)
  · simp [hne]
  by_cases hm : y ∈ Cat.catFree d (width v) (pins v)
  · suffices (physical x w s β (insert z I)).read v.s y =
        (physical x w s β (I.erase z)).read v.s y by rw [this]
    have hy := (mem_sdiff.mp hm).1
    simp only [Cat.catSites,mem_union,mem_product,mem_range] at hy
    rcases hy with ⟨h₁,h₂⟩|hy
    · unfold Spins.read
      split
      · exact ha _ (by intro h; exact hne (Prod.ext (by omega) (by assumption)))
      · simp only [hz']
    · split at hy
      · simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl
        · simp [Spins.read,show d ≠ 0 by omega,ha (v.s-1) (by omega)]
        · simp [Spins.read,ha (v.s+(width v-1)+1) (by omega)]
      · contradiction
  · simp [hm]

/-- Pinned projection on the live graph from the omitted arguments of
the table, the pin vacancy, and the independence of the exterior. -/
theorem project (hd : 2 ≤ d) (hc : Clear x w g b v c) (hs : Setup v)
    (hw : x.P.live w) {A F : Table d}
    (hA : ∀ β : Beta d x.t, ∀ i, (i,0) ∈ pivots v → ∀ I,
      let z := SCB25.bareVtx x.P w (v.s+i)
      A (physical x w s β (insert z I)) = A (physical x w s β (I.erase z)))
    (hp : ∀ β : Beta d x.t, ∀ I ∈ indepSets x.P.G x.P.S, A (physical x w s β I) ≠ 0 →
      ∀ j < width v, (j,0) ∈ pins v → (physical x w s β I).a (v.s+j) = 0)
    (hF : ∀ β : Beta d x.t, ∀ I ∈ indepSets x.P.G x.P.S, A (physical x w s β I) ≠ 0 →
      F (formal d v.s (width v) ((physical x w s β I).embed v)) = F (physical x w s β I)) :
    ProjectOK x w s v F A := by
  constructor
  · intro β
    refine ⟨fun y => SCB25.bareVtx x.P w (v.s+y.1),?_,?_,?_,
      fun I hI h => feasible hd hc hs hw hI (hp β I hI h),hF β,?_,?_⟩
    · rintro ⟨i,j⟩ hi
      have hj : j = 0 := (mem_filter.mp hi).2
      subst j
      exact (star hc hs hw s β (free_pivot hi)).free
    · rintro ⟨i,j⟩ hi
      have hj : j = 0 := (mem_filter.mp hi).2
      subst j
      exact hA β i hi
    · rintro ⟨i,j⟩ hi
      have hj : j = 0 := (mem_filter.mp hi).2
      subst j
      exact erase_pivot hd hc hs hw s β hi
    · rintro ⟨i,j⟩ hi I hI h
      have hj : j = 0 := (mem_filter.mp hi).2
      subst j
      rw [pivot_occupied hd (free_pivot hi) (hp β I hI h),
        (star hc hs hw s β (free_pivot hi)).pivot]
      simp [spinV]
    · rintro ⟨i,j⟩ hi I hI h
      have hj : j = 0 := (mem_filter.mp hi).2
      subst j
      exact nbr_iff hd hc hs hw hi hI (hp β I hI h)
  · intro β I hI h y hy
    have hi := site_lt y (mem_sdiff.mp (mem_filter.mp hy).1).1
    simp only [pivot_occupied hd hi (hp β I hI h)]
    simp only [physical]
    split <;> simp [spinV]


/-- At an occupied parent every outgoing side, F and M vanish. -/
theorem occupied (hc : Clear x w g b v c) (hs : Setup v) (hw : x.P.live w)
    {I : Finset x.V} (hI : I ∈ indepSets x.P.G x.P.S)
    (hi : i < width v) (he : (physical x w s β I).a (v.s+i) = 1) :
    (∀ j, (physical x w s β I).side ⟨v.s+i,j⟩ = 0) ∧
    (∀ f, (physical x w s β I).forward (v.s+i,f) = 0) := by
  have h := star hc hs hw s β hi
  have hu : SCB25.bareVtx x.P w (v.s+i) ∈ I := by
    rw [h.pivot] at he
    simpa [spinV] using he
  have hh := h.nbrs I ((mem_indepSets_iff _).mp hI).1
  rw [if_pos (((mem_indepSets_iff _).mp hI).2 _ hu)] at hh
  obtain ⟨_,hy,hz⟩ := all_zero (h.bit I) hh
  constructor
  · intro j
    simp [Spins.side,yInc,he,hz]
  · intro f
    cases f <;> simp [Spins.forward,fPiv,Spins.side,yInc,he,hy,hz]

def Restricted (v : WWord d) (F : Table d) : Prop :=
  ∀ σ : Spins d, (∀ k, σ.a k = 0 ∨ σ.a k = 1) →
    (∀ k j, σ.z k j = 0 ∨ σ.z k j = 1) →
    (∀ j < width v, (j,0) ∈ pins v → σ.a (v.s+j) = 0) →
    F (formal d v.s (width v) (σ.embed v)) = F σ

/-- Independence of the retained incidence from changes at free pivots. -/
def Fixed (v : WWord d) (B : Table d) : Prop :=
  ∀ i, (i,0) ∈ pivots v → ∀ σ τ : Spins d, σ.z = τ.z →
    (∀ k, k ≠ v.s+i → σ.a k = τ.a k) → B σ = B τ

theorem retained_project (hd : 2 ≤ d) (hc : Clear x w g b v c) (hs : Setup v)
    (hw : x.P.live w) (s : Source d x.t) {A F B : Table d} (ha : Exterior b c A)
    (hF : Restricted v F) (hB : Fixed v B)
    (ho : ∀ i < width v, (i,0) ∈ pins v → ∀ σ : Spins d,
      (∀ j, σ.side ⟨v.s+i,j⟩ = 0) → (∀ f, σ.forward (v.s+i,f) = 0) → B σ = 0) :
    ProjectOK x w s v F (fun σ => A σ * B σ) := by
  have ha' (β : Beta d x.t) (I : Finset x.V) (k : ℕ) :
      (physical x w s β I).a k = 0 ∨ (physical x w s β I).a k = 1 :=
    by simpa [Spins.read] using bit_read x w s k (0,0) β I
  have hp (β : Beta d x.t) (I : Finset x.V) (hI : I ∈ indepSets x.P.G x.P.S)
      (h : A (physical x w s β I) * B (physical x w s β I) ≠ 0)
      (j : ℕ) (hj : j < width v) (hp : (j,0) ∈ pins v) :
      (physical x w s β I).a (v.s+j) = 0 := by
    refine (ha' β I _).resolve_right fun e => ?_
    have he := occupied hc hs hw hI hj e
    exact h (by rw [ho j hj hp _ he.1 he.2,mul_zero])
  refine project hd hc hs hw ?_ hp ?_
  swap
  · intro β I hI hn
    refine hF _ (ha' β I) ?_ (hp β I hI hn)
    intro k j
    have hj : j.val+1 < d := by omega
    simpa [Spins.read,hj] using bit_read x w s k (0,j.val+1) β I
  · intro β i hi I
    have hstop := hs.stop
    have hright := hc.right
    have hend := hc.ends
    have hi' := free_pivot hi
    have hidx : v.s+i < x.t := by omega
    let j : Fin x.t := ⟨v.s+i,hidx⟩
    dsimp only
    rw [SCB25.bareVtx_eq_pivAt _ _ _ hidx,ha.pivot_eq hc hw s β j (by simp [j])
      (by dsimp [j]; omega)]
    congr 1
    apply hB i hi
    · funext k
      apply physical_side_same hw
      intro a
      by_cases h : a = pivAt x.P w j
      · have hleft := hc.left
        exact Or.inr ⟨j,hc.free _ (by dsimp [j]; omega) (by dsimp [j]; omega),h⟩
      · simp [j] at h
        exact Or.inl (by simp [h])
    · intro k hk
      by_cases h : k < x.t
      · have hn : pivAt x.P w ⟨k,h⟩ ≠ pivAt x.P w ⟨v.s+i,hidx⟩ := fun e =>
          hk (congrArg Fin.val (SCStatic.Tr.pivAt_inj x.P w (SCStatic.Tr.live_to_bareLive x.P w hw) e))
        simp [physical,spinV,h,hn]
      · simp [physical,h]


theorem project_U1 (hd : 2 ≤ d) (hc : Clear x w g b v c) (hw : x.P.live w)
    (s : Source d x.t) {j : Side d} (hv : v.st = .U1 j) (h₁ : v.s ≤ j.piv)
    (h₂ : j.piv ≤ v.e) {A F : Table d} (ha : Exterior b c A) (hF : Restricted v F) :
    ProjectOK x w s v F (fun σ => A σ * σ.side j) := by
  have h₀ := hc.left
  refine retained_project hd hc (setup_U1 hd hv (by omega) h₁ h₂) hw s ha hF
    (B := fun σ => σ.side j) ?_ ?_
  · intro i hi σ τ hz he
    have hn := (mem_sdiff.mp (mem_filter.mp hi).1).2
    simp [pins,hv] at hn
    simp only [Spins.side,hz,he j.piv (by omega)]
  · intro i _ hi σ h _
    simp [pins,hv] at hi
    have e : v.s+i = j.piv := by omega
    rw [e] at h
    exact h j.lab

theorem project_U2 (hd : 2 ≤ d) (hc : Clear x w g b v c) (hw : x.P.live w)
    (s : Source d x.t) {j : ℕ} {f : FM} (hv : v.st = .U2 j f)
    (h₁ : v.s ≤ j) (h₂ : j ≤ v.e) {A F : Table d}
    (ha : Exterior b c A) (hF : Restricted v F) :
    ProjectOK x w s v F (fun σ => A σ * σ.forward (j,f)) := by
  have h₀ := hc.left
  have hwid : width v = j+1-v.s := by simp [width,hv]
  refine retained_project hd hc (setup_U2 hd hv (by omega) h₁ h₂) hw s ha hF
    (B := fun σ => σ.forward (j,f)) ?_ ?_
  · intro i hi σ τ hz he
    have ht := free_pivot hi
    have hn : i ≠ width v - 1 := fun e =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (by rw [e]; simp [pins,hv])
    simp only [Spins.forward,Spins.side,hz,he j (by omega),he (j+1) (by omega)]
  · intro i _ hi σ _ h
    have hn : i = width v - 1 := by
      simp only [pins,hv,mem_insert,mem_image,Prod.mk.injEq] at hi
      rcases hi with he|he|⟨_,_,he⟩
      · exact he.1
      · exact he.1
      · exact he.1.symm
    have e : v.s+i = j := by omega
    rw [e] at h
    exact h f

end Pinned

section Arguments

variable {F : Table d} {v : WWord d} {σ : Spins d}

private theorem bit_val {a : ℝ} (h : a = 0 ∨ a = 1) :
    (if a = 1 then (1:ℝ) else 0) = a := by rcases h with rfl|rfl <;> simp

private theorem embed_a (hd : 2 ≤ d) (hs : Pinned.Setup v)
    (ha : ∀ k, σ.a k = 0 ∨ σ.a k = 1)
    (hp : ∀ j < width v, (j,0) ∈ pins v → σ.a (v.s+j) = 0)
    (i : ℕ) (hl : v.s ≤ i+1) (hr : i ≤ v.s+width v)
    (he : i = v.s+width v → (width v-1,d+1) ∉ pins v) :
    (formal d v.s (width v) (σ.embed v)).a i = σ.a i := by
  have hw := hs.width_pos
  simp only [formal,hl,hr,true_and]
  by_cases h : i < v.s
  · have hm : (0,d) ∈ Cat.catFree d (width v) (pins v) :=
      mem_sdiff.mpr ⟨by simp [Cat.catSites,hw],hs.incoming⟩
    simp only [if_pos h,Spins.embed,mem_filter,hm,true_and]
    simpa [Spins.read,show d ≠ 0 by omega,show v.s-1 = i by omega] using bit_val (ha i)
  rw [if_neg h]
  by_cases h' : i < v.s+width v
  · simp only [if_pos h',Pinned.pivot_occupied hd (by omega : i-v.s < width v) hp,
      show v.s+(i-v.s) = i by omega]
    exact bit_val (ha i)
  · have hm : (width v-1,d+1) ∈ Cat.catFree d (width v) (pins v) :=
      mem_sdiff.mpr ⟨by simp [Cat.catSites,hw],he (by omega)⟩
    simp only [if_neg h',Spins.embed,mem_filter,hm,true_and]
    simpa [Spins.read,show v.s+(width v-1)+1 = i by omega] using bit_val (ha i)

private theorem embed_z (hz : ∀ k j, σ.z k j = 0 ∨ σ.z k j = 1)
    (i : ℕ) (j : Fin (d-1)) (hl : v.s ≤ i) (hr : i < v.s+width v)
    (hn : (i-v.s,j.val+1) ∉ pins v) :
    (formal d v.s (width v) (σ.embed v)).z i j = σ.z i j := by
  have hj : j.val+1 < d := by omega
  have hm : (i-v.s,j.val+1) ∈ Cat.catFree d (width v) (pins v) :=
    mem_sdiff.mpr ⟨mem_union_left _ (mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr hj⟩),hn⟩
  simp only [formal,hl,hr,Spins.embed,mem_filter,hm,true_and]
  simpa [Spins.read,hj,show v.s+(i-v.s) = i by omega] using bit_val (hz i j)

theorem restricted_side (hd : 2 ≤ d) (hs : 1 ≤ v.s) {j : Side d}
    (hst : v.st = .U1 j) (h₁ : v.s ≤ j.piv) (h₂ : j.piv ≤ v.e)
    (hF : Coordinates.OnWord v F) : Pinned.Restricted v F := by
  intro σ ha hz hp
  have hw : width v = v.e+1-v.s := by simp [width,hst,SC.Phi.Rec.span]
  apply hF
  · intro i hl hr _
    refine embed_a hd (Pinned.setup_U1 hd hst hs h₁ h₂) ha hp i hl (by omega) ?_
    intro _
    have h : d ≠ j.lab.val := by omega
    simp [pins,hst,h]
  · intro i k hl hr _ hn
    refine embed_z hz i k hl (by omega) ?_
    simp only [pins,hst,mem_insert,mem_singleton,Prod.mk.injEq]
    rintro (h|⟨e,e'⟩)
    · omega
    · have he : (⟨i,k⟩ : Side d) = j := by
        cases j
        simp only [Side.mk.injEq, Fin.ext_iff]
        simp only at h₁ e e'
        constructor <;> omega
      exact hn (by simp [keptSides,hst,he])

theorem restricted_forward (hd : 2 ≤ d) (hs : 1 ≤ v.s) {i : ℕ} {f : FM}
    (hst : v.st = .U2 i f) (h₁ : v.s ≤ i) (h₂ : i ≤ v.e)
    (hF : Coordinates.OnWord v F) : Pinned.Restricted v F := by
  intro σ ha hz hp
  have hw : width v = i+1-v.s := by simp [width,hst]
  have hm : (i,f) ∈ keptForward v.st := by simp [keptForward,hst]
  apply hF
  · intro k hl _ hh
    have hk : k ≤ i := hh _ hm
    exact embed_a hd (Pinned.setup_U2 hd hst hs h₁ h₂) ha hp k hl (by omega) (by omega)
  · intro k j hl _ hh _
    have hk : k < i := hh _ hm
    refine embed_z hz k j hl (by omega) ?_
    have he : k-v.s ≠ width v-1 := by omega
    simp [pins,hst,he,Ne.symm he]

end Arguments

theorem native_project (hd : 2 ≤ d) {v : WWord d} {F A : Table d}
    (hc : ProjectOK x w s v F A) :
    tableMass p x w u s (fun σ => A σ * F σ) =
      tableMass p x w u s (fun σ => A σ * (D3.mean v F + ∑ y ∈ leaves v, secondary v F σ y)) := by
  rw [table_project p x w u s v F A hc.geom hd]
  apply table_expect
  intro β
  refine sum_congr rfl fun I hi => ?_
  by_cases hA : A (physical x w s β I) = 0
  · simp [hA]
  have ht : ∑ y ∈ leaves v, leafValue v F (physical x w s β I) y =
      ∑ y ∈ leaves v, secondary v F (physical x w s β I) y := sum_congr rfl fun y hy =>
    leaf_eq v F (physical x w s β I) hy (hc.parent β I hi hA y hy) (bit_read x w s _ y β I)
  simp only [ht]

def jump (g : ℕ) (b c : Item d) (v : WWord d) (F A : Table d) :=
  interior (⟨b.hi+1+g,c.lo-(g+v.span),
    fun i => tableMass p x w u s (contribution v F A i)⟩,v.s)

structure ScalarOK (g : ℕ) (b c : Item d) (v : WWord d) (A : Table d) (e f : ℝ) : Prop where
  ht : pivot v + 1 < x.t
  clean : ChainClean x w s g b c v A e f
  exterior : ∀ β : Beta d x.t, ∀ I,
      A (physical x w s β (insert (pivAt x.P w ⟨pivot v,by omega⟩) I)) =
      A (physical x w s β (I.erase (pivAt x.P w ⟨pivot v,by omega⟩)))

structure RowBOK (g : ℕ) (b c : Item d) (v : WWord d) (F A : Table d) (j : Side d) : Prop where
  proj : ProjectOK x w s v F (fun σ => A σ * σ.side j)
  scalar : ScalarOK x w s g b c v A (D3.mean v F / ((d:ℝ)-1)) 0
  unmarked : ∀ k : Fin x.t, k.val = j.piv → k ∉ s.centered
  blind : Blind A j.piv
  left : PairOK x w s g b v c (some (v.s,0)) none
    (fun σ => A σ * σ.side j * projected v F (0,d) σ)
  right : PairOK x w s g b v c none (some (v.e,0))
    (fun σ => A σ * σ.side j * projected v F (width v-1,d+1) σ)

theorem scalar_B (hd : 2 ≤ d) (hw : x.P.live w)
    {g : ℕ} {b c : Item d} {v : WWord d} {A F : Table d} {j : Side d}
    (hl : b.hi + g < v.s) (hr : v.e + g < c.lo)
    (h₁ : v.s ≤ j.piv) (h₂ : j.piv ≤ v.e)
    (hv : v.st = .U1 j) (hm : v.mrk = false) (hc : RowBOK x w s g b c v F A j) :
    tableMass p x w u s (fun σ => A σ * (D3.mean v F * σ.side j)) -
      ((chainEvs g b v c j.piv).map fun es => eventMass p x w u s v F A (.rowB0 :: es)).sum =
      jump p x w u s g b c v F A := by
  have hp : pivot v = j.piv := by simp [pivot,hv]
  have hlt := hc.scalar.ht
  let i : Fin x.t := ⟨j.piv,by omega⟩
  have h := scalar_event p x w u s hd (F := F) _ _ .rowB0 hl hr
    (by rw [hp]; exact h₁) (by rw [hp]; exact h₂) (by simp [half,hv])
    hc.scalar.clean
    (by intro es; unfold primary; rw [hv,hp])
    (by intro es; unfold brOf; rw [hm,hv,hp]) hw hlt hc.scalar.exterior
  have hh := side_average p x w u s hd A i (hc.unmarked i rfl) hc.blind j.lab (D3.mean v F)
  change tableMass p x w u s (fun σ => A σ * (D3.mean v F * σ.side j)) = _ at hh
  rw [hh]
  simpa only [i,jump,hp,zero_mul,add_zero] using h

theorem event_B1 (v : WWord d) (A F : Table d) (j y : Side d)
    (hv : v.st = .U1 j) (hm : v.mrk = false) (hy : v.s ≤ y.piv) :
    eventMass p x w u s v F A [.rowB1 (y.piv-v.s) y.lab] =
      tableMass p x w u s (fun σ => A σ * σ.side j * secondary v F σ (leafSite v.s y)) := by
  unfold eventMass
  refine congrArg _ (funext fun σ => ?_)
  rw [secondary_side v F σ y hy]
  simp [primary,hv,hm,pairFactor,leaf,eventRuns,brOf,runProduct,D3.Factor.eval,
    Nat.add_sub_of_le hy,leafSite]
  ring

set_option maxHeartbeats 800000 in
theorem rowB (hd : 2 ≤ d) (hw : x.P.live w)
    {g : ℕ} {b c : Item d} {v : WWord d} {A F : Table d} {j : Side d}
    (hl : b.hi + g < v.s) (hr : v.e + g < c.lo)
    (h₁ : v.s ≤ j.piv) (h₂ : j.piv ≤ v.e)
    (hv : v.st = .U1 j) (hm : v.mrk = false) (hc : RowBOK x w s g b c v F A j) :
    tableMass p x w u s (rawTable A F v) -
      ((coreEvs g b v c).map (eventMass p x w u s v F A)).sum =
      jump p x w u s g b c v F A := by
  have gl : g ≤ gapB b (.wd v) := by simp only [gapB,Item.lo]; omega
  have gr : g ≤ gapB (.wd v) c := by simp only [gapB,Item.hi]; omega
  have hB2 := event_pair p x w u s hd gl gr (A := A) (F := F) .rowB2 _ hc.left
    (by intro es σ; simp [primary,hv,pairFactor,leaf,D3.Factor.eval]; ring)
    (by intro es; unfold eventRuns brOf; rw [hm,hv])
  have hB3 := event_pair p x w u s hd gl gr (A := A) (F := F) .rowB3 _ hc.right
    (by intro es σ; simp [primary,hv,pairFactor,leaf,D3.Factor.eval]; ring)
    (by intro es; unfold eventRuns brOf; rw [hm,hv])
  have hB1 : ((others v j).map fun y =>
      eventMass p x w u s v F A [.rowB1 (y.piv-v.s) y.lab]).sum =
      tableMass p x w u s (fun σ => ((others v j).map fun y =>
        A σ * σ.side j * secondary v F σ (leafSite v.s y)).sum) := by
    rw [table_sum]
    exact congrArg List.sum (List.map_congr_left fun y hy =>
      event_B1 p x w u s v A F j y hv hm
        (mem_sidesRange (List.mem_filter.mp hy).1).1)
  have hproj : rawTable A F v = fun σ => A σ * σ.side j * F σ := by
    funext σ
    simp [rawTable,hv,expose,D3.Factor.eval,keptSides,keptForward]
    ring
  rw [hproj,native_project p x w u s hd hc.proj]
  unfold coreEvs
  rw [hm,hv]
  simp only [List.map_append,List.map_map,Function.comp_def,List.sum_append]
  unfold others at hB1
  rw [hB1,hB2,hB3,← scalar_B p x w u s hd hw hl hr h₁ h₂ hv hm hc]
  rw [show ∀ a b c d e : ℂ, a - (b + c + d + e) = (a - (c + d + e)) - b from
    by intros;abel]
  rw [sub_left_inj]
  rw [← table_add,← table_add,← table_sub]
  refine congrArg _ (funext fun σ => ?_)
  rw [leaves_B hd v hv h₁ h₂,secondary_L v F hd,secondary_R v F hd σ
    (h₁.trans h₂) (by simp [width,hv])]
  simp only [pending,Option.map,Option.getD,List.sum_map_mul_left,others]
  ring


structure RowCOK (g : ℕ) (b c : Item d) (v : WWord d) (F A : Table d) (i : ℕ)
    (flag : FM) : Prop where
  proj : ProjectOK x w s v F (fun σ => A σ * σ.forward (i,flag))
  scalar : flag = .F → ScalarOK x w s g b c v A 0 (D3.mean v F)
  left : flag = .M → ∀ l, PairOK x w s g b v c (some (v.s,0)) none
    (fun σ => A σ * σ.side ⟨i,l⟩ * projected v F (0,d) σ)
  right : ∀ y ∈ sidesRange d v.s (i-v.s), PairOK x w s g b v c none (some (i,v.e-i))
    (fun σ => A σ * outgoing d flag * σ.side y * projected v F (leafSite v.s y) σ)
  both : PairOK x w s g b v c (some (v.s,0)) (some (i,v.e-i))
    (fun σ => A σ * outgoing d flag * projected v F (0,d) σ)

def cSides (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) (i : ℕ) :=
  ((labels d).flatMap fun l => (sidesRange d v.s (i-v.s)).map fun y =>
    [(Ev.rowC1 l (y.piv-v.s) y.lab : Ev d)]) ++
  (labels d).flatMap fun l => (pairEvs g b v c (some (v.s,0)) none).map (.rowC2 l :: ·)

def cPaths (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) (i : ℕ) :=
  ((sidesRange d v.s (i-v.s)).flatMap fun y =>
    (pairEvs g b v c none (some (i,v.e-i))).map (.rowC3 (y.piv-v.s) y.lab :: ·)) ++
  (pairEvs g b v c (some (v.s,0)) (some (i,v.e-i))).map (.rowC4 :: ·)


set_option maxHeartbeats 600000 in
theorem c_side_sum (hd : 2 ≤ d)
    {g : ℕ} {b c : Item d} {v : WWord d} {A F : Table d} {i : ℕ}
    (gl : g ≤ gapB b (.wd v)) (gr : g ≤ gapB (.wd v) c) (hi : v.s ≤ i)
    (hv : v.st = .U2 i .M) (hm : v.mrk = false) (hc : RowCOK x w s g b c v F A i .M) :
    ((cSides g b v c i).map (eventMass p x w u s v F A)).sum =
      tableMass p x w u s (fun σ =>
        A σ * sideSum σ i * ∑ y ∈ leaves v, secondary v F σ y) := by
  let J := sidesRange d v.s (i-v.s)
  have h₁ (l : Fin (d-1)) : (J.map fun y => eventMass p x w u s v F A
      [.rowC1 l (y.piv-v.s) y.lab]).sum =
      tableMass p x w u s (fun σ => A σ * σ.side ⟨i,l⟩ *
        (J.map fun y => secondary v F σ (leafSite v.s y)).sum) := by
    simp only [← List.sum_map_mul_left]
    rw [table_sum]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    have hy' := (mem_sidesRange hy).1
    unfold eventMass
    refine congrArg _ (funext fun σ => ?_)
    rw [secondary_side v F σ y hy']
    simp [primary,hv,hm,pairFactor,leaf,eventRuns,brOf,runProduct,D3.Factor.eval,
      Nat.add_sub_of_le hy',leafSite]
    ring
  have h₂ (l : Fin (d-1)) := event_pair p x w u s hd gl gr (A := A) (F := F)
    (.rowC2 l) _ (hc.left rfl l)
    (by intro es σ; simp [primary,hv,pairFactor,leaf,D3.Factor.eval]; ring)
    (by intro es; unfold eventRuns brOf; rw [hm,hv])
  unfold cSides
  unfold J at h₁
  rw [List.map_append,List.sum_append,SCGen.sum_map_flatMap,SCGen.sum_map_flatMap]
  simp only [List.map_map,Function.comp_def,h₁,h₂]
  rw [← table_sum,← table_sum,← table_add]
  refine congrArg _ (funext fun σ => ?_)
  rw [leaves_C hd v hv hi,secondary_L v F hd]
  simp only [pending,Option.map,Option.getD,mul_one,List.sum_map_mul_right,List.sum_map_mul_left]
  unfold labels sideSum
  rw [← Fin.sum_univ_def]
  ring

set_option maxHeartbeats 600000 in
theorem c_path_sum (hd : 2 ≤ d)
    {g : ℕ} {b c : Item d} {v : WWord d} {A F : Table d} {i : ℕ} {f : FM}
    (gl : g ≤ gapB b (.wd v)) (gr : g ≤ gapB (.wd v) c) (hi : v.s ≤ i)
    (hv : v.st = .U2 i f) (hm : v.mrk = false) (hc : RowCOK x w s g b c v F A i f) :
    ((cPaths g b v c i).map (eventMass p x w u s v F A)).sum =
      tableMass p x w u s (fun σ =>
        A σ * outgoing d f * σ.path i .R * ∑ y ∈ leaves v, secondary v F σ y) := by
  let J := sidesRange d v.s (i-v.s)
  have h₁ (y : Side d) (hy : y ∈ J) :
      ((pairEvs g b v c none (some (i,v.e-i))).map fun es => eventMass p x w u s v F A
        (.rowC3 (y.piv-v.s) y.lab :: es)).sum =
      tableMass p x w u s (fun σ => A σ * outgoing d f * σ.path i .R *
        secondary v F σ (leafSite v.s y)) := by
    have hy' := (mem_sidesRange hy).1
    rw [event_pair p x w u s hd gl gr (A := A) (F := F) (.rowC3 (y.piv-v.s) y.lab) _ (hc.right y hy)
      (by intro es σ; cases f <;> simp [primary,hv,pairFactor,leaf,D3.Factor.eval,
            Nat.add_sub_of_le hy',leafSite] <;> ring)
      (by intro es; unfold eventRuns brOf; cases f <;> rw [hm,hv])]
    refine congrArg _ (funext fun σ => ?_)
    rw [secondary_side v F σ y hy']
    simp only [pending,Option.map,Option.getD]
    ring
  have h₂ := event_pair p x w u s hd gl gr (A := A) (F := F) .rowC4 _ hc.both
    (by intro es σ; cases f <;> simp [primary,hv,pairFactor,leaf,D3.Factor.eval] <;> ring)
    (by intro es; unfold eventRuns brOf; cases f <;> rw [hm,hv])
  unfold cPaths
  rw [List.map_append,List.sum_append,SCGen.sum_map_flatMap]
  simp only [List.map_map,Function.comp_def,h₂]
  unfold J at h₁
  rw [List.map_congr_left h₁,← table_sum,← table_add]
  refine congrArg _ (funext fun σ => ?_)
  rw [leaves_C hd v hv hi,secondary_L v F hd]
  simp only [pending,Option.map,Option.getD,List.sum_map_mul_left]
  ring

set_option maxHeartbeats 700000 in
theorem rowC (hd : 2 ≤ d) (hw : x.P.live w)
    {g : ℕ} {b c : Item d} {v : WWord d} {A F : Table d} {i : ℕ} {f : FM}
    (hl : b.hi + g < v.s) (hr : v.e + g < c.lo)
    (h₁ : v.s ≤ i) (h₂ : i ≤ v.e)
    (hv : v.st = .U2 i f) (hm : v.mrk = false) (hc : RowCOK x w s g b c v F A i f) :
    tableMass p x w u s (rawTable A F v) -
      ((coreEvs g b v c).map (eventMass p x w u s v F A)).sum =
      if f = .F then jump p x w u s g b c v F A else 0 := by
  have gl : g ≤ gapB b (.wd v) := by simp only [gapB,Item.lo]; omega
  have gr : g ≤ gapB (.wd v) c := by simp only [gapB,Item.hi]; omega
  have he : rawTable A F v = fun σ => A σ * σ.forward (i,f) * F σ := by
    funext σ
    simp [rawTable,hv,expose,D3.Factor.eval,keptSides,keptForward]
    ring
  rw [he,native_project p x w u s hd hc.proj]
  have ht := c_path_sum p x w u s hd gl gr h₁ hv hm hc
  cases f with
  | M =>
    have hcore : coreEvs g b v c = [[.rowC0]] ++ cSides g b v c i ++ cPaths g b v c i := by
      unfold coreEvs
      rw [hm,hv]
      simp [cSides,cPaths,List.append_assoc]
    rw [hcore,if_neg (by decide),sub_eq_zero]
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      c_side_sum p x w u s hd gl gr h₁ hv hm hc,ht,eventMass]
    rw [← table_add,← table_add]
    refine congrArg _ (funext fun σ => ?_)
    simp [primary,hv,hm,eventRuns,brOf,runProduct,D3.Factor.eval,sideSum,outgoing,
      Spins.forward,Spins.path,yInc,fPiv]
    ring
  | F =>
    have hcore : coreEvs g b v c = (chainEvs g b v c i).map (.rowC0 :: ·) ++ cPaths g b v c i := by
      unfold coreEvs
      rw [hm,hv]
      simp [cPaths,List.append_assoc]
    have hp : pivot v = i := by simp [pivot,hv]
    have hs := hc.scalar rfl
    have h := scalar_event p x w u s hd (F := F) _ _ .rowC0 hl hr
      (by rw [hp]; exact h₁) (by rw [hp]; exact h₂) (by simp [half,hv])
      hs.clean
      (by intro es; unfold primary; rw [hv,hp])
      (by intro es; unfold brOf; rw [hm,hv,hp]) hw hs.ht hs.exterior
    simp only [hp,zero_mul,zero_add] at h
    rw [hcore,if_pos rfl,List.map_append,List.sum_append,ht,List.map_map]
    simp only [Function.comp_def]
    unfold jump
    rw [← h,add_comm (List.sum _),← sub_sub,sub_left_inj,← table_sub]
    refine congrArg _ (funext fun σ => ?_)
    simp [outgoing,Spins.forward,Spins.path,yInc,fPiv]
    ring


/-! ## Reattaching incidences

The output state reads at most the names supplied by the incoming
factors, the successful runs and the absorbed right word. Keep explicit
multiplicities, since the erase in Factor.multiplier consumes one name.
-/

section Supply

variable {g : ℕ} {b c y : Item d} {v : WWord d} {l : Layer d}

def Supplies (xs : List (Side d)) (ys : List (ℕ × FM)) : Item d → Prop
  | .ob .. => True
  | .wd u => (keptSides u.st).Subperm xs ∧ (keptForward u.st).Subperm ys

theorem Supplies.mono {xs xs' : List (Side d)} {ys ys' : List (ℕ × FM)}
    (h : Supplies xs ys y) (hx : xs.Subperm xs') (hy : ys.Subperm ys') : Supplies xs' ys' y := by
  cases y with
  | ob => trivial
  | wd => exact ⟨h.1.trans hx,h.2.trans hy⟩

theorem Supplies.left {xs : List (Side d)} {ys : List (ℕ × FM)}
    (h : Supplies xs ys y) (f : D3.Factor d) : Supplies (xs ++ f.sides) (ys ++ f.forward) y :=
  h.mono (List.sublist_append_left ..).subperm (List.sublist_append_left ..).subperm

theorem Supplies.right {xs : List (Side d)} {ys : List (ℕ × FM)}
    (h : Supplies xs ys y) (f : D3.Factor d) : Supplies (f.sides ++ xs) (f.forward ++ ys) y :=
  h.mono (List.sublist_append_right ..).subperm (List.sublist_append_right ..).subperm

theorem st_supply {m : Bool} {n : ℕ} {ord : List (Side d)} {j : Option ℕ}
    {st : WSt d} (h : stOf m n ord j = some st) :
    (keptSides st).Subperm ord ∧ (keptForward st).Subperm (j.toList.map fun i => (i,.M)) := by
  unfold stOf at h
  split_ifs at h
  · cases ord with
    | nil => contradiction
    | cons a l =>
      change some (.CP a) = some st at h
      cases h
      exact ⟨(List.subperm_cons a).mpr List.nil_subperm,List.nil_subperm⟩
  · rcases ord with _|⟨a,_|⟨b,l⟩⟩ <;> try contradiction
    change some (.CO a b) = some st at h
    cases h
    exact ⟨(List.subperm_cons a).mpr ((List.subperm_cons b).mpr List.nil_subperm),List.nil_subperm⟩
  · cases ord with
    | nil => cases j <;> contradiction
    | cons a l =>
      cases j with
      | none =>
        change some (.U1 a) = some st at h
        cases h
        exact ⟨(List.subperm_cons a).mpr List.nil_subperm,List.nil_subperm⟩
      | some i =>
        change some (.U3 a i) = some st at h
        cases h
        exact ⟨(List.subperm_cons a).mpr List.nil_subperm,List.Subperm.refl _⟩
  · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    subst j
    exact ⟨List.nil_subperm,List.Subperm.refl _⟩

theorem neighbor_supplies (l : Layer d) (j : Bool) (c : Item d) :
    (((jw j c).map fun u => u.st.sides).getD []).Subperm (l.neighbor j c).sides ∧
      (((jw j c).bind fun u => u.st.cdPiv).toList.map fun i => (i,FM.M)).Subperm
        (l.neighbor j c).forward := by
  cases j <;> rcases c with ⟨a,b,t⟩ | ⟨r,st,m⟩
  all_goals first
    | exact ⟨List.nil_subperm,List.nil_subperm⟩
    | cases st <;> constructor <;> first | exact List.nil_subperm | exact List.Subperm.refl _

theorem class_supply (l : Layer d) {r : SC.Phi.Rec d} {m jl jr : Bool}
    {xs : List (Side d)} (h : clNew b r m xs jl jr c = some y) :
    Supplies (xs ++ (l.neighbor jr c).sides) (l.neighbor jr c).forward y := by
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · unfold attNew at h
    split at h <;> first | contradiction | (cases h; trivial)
  obtain ⟨st,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h₁,h₂⟩ := st_supply hs
  obtain ⟨hn,hf⟩ := neighbor_supplies l jr c
  refine ⟨h₁.trans ?_,h₂.trans hf⟩
  exact (hn.append (List.reverse_perm _).subperm).trans List.perm_append_comm.subperm

def Emits (f : D3.Factor d) : Br d → Prop
  | .fin _ _ st _ => (keptSides st).Subperm f.sides ∧ (keptForward st).Subperm f.forward
  | .pair _ _ xs _ _ _ => xs = f.sides
  | .tp _ => True
  | .tm _ i => [(i-1,FM.F)].Subperm f.forward

theorem chain_emits (e f : ℝ) {es es' : List (Ev d)} {i : ℕ} {B : Br d}
    (h : chBr v es i es' = some B) : Emits (chain i e f es') B := by
  match es', h with
  | [.sM], h =>
    cases h
    exact ⟨List.nil_subperm,List.Subperm.refl _⟩
  | .sD sl bk fw :: tail, h =>
    rcases sl with _ | ⟨a,_ | ⟨b,sl⟩⟩
    · cases h; rfl
    · cases h; rfl
    · cases tail with
      | nil =>
        cases h
        exact ⟨(List.subperm_cons _).mpr ((List.subperm_cons _).mpr List.nil_subperm),List.nil_subperm⟩
      | cons => contradiction
  | [.sTp], h => cases h; trivial
  | [.sTm], h => cases h; exact List.Subperm.refl _

set_option maxHeartbeats 800000 in
theorem primary_emits (F : Table d) {es : List (Ev d)} {B : Br d}
    (h : brOf v es = some B) : Emits (primary v F es) B := by
  rcases v with ⟨r,st,m⟩
  cases m <;> rcases st with x | ⟨i,_|_⟩ | ⟨x,i⟩ | ⟨x,y⟩ | x | i
  all_goals unfold brOf at h
  all_goals first | split at h | contradiction
  all_goals (try simp only [reduceCtorEq,WSt.U1.injEq,WSt.U2.injEq,WSt.U3.injEq,
    Bool.false_eq_true,Bool.true_eq_false,and_true,and_false] at *)
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try casesm _ ∧ _)
  all_goals (try subst_vars)
  all_goals first
    | contradiction
    | (simp only [primary]; exact chain_emits _ _ h)
    | rfl
    | (constructor <;> first | exact List.nil_subperm | exact List.Subperm.refl _)


def won : ROut d → List (Side d)
  | .succ _ x => [x]
  | _ => []

theorem apply_won (dir : Dir) (r : SC.Phi.Rec d) (xs : List (Side d)) (o : ROut d) :
    (applyRun dir r xs o).2.1 = xs ++ won o := by
  cases o <;> simp [applyRun,won]

def runSides (l r : Option D3.Span) (es : List (Ev d)) :=
  (es.filterMap (runEvent l r)).flatMap D3.Run.retained

theorem run_decode_L {p q n : ℕ} (r : Option D3.Span) {e : Ev d} {o : ROut d}
    (h : decRun g p q n .L e = some o) :
    runSides (some (p,q)) r [e] = won o := by
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with he
  all_goals obtain ⟨rfl,_⟩ := he
  all_goals cases h; rfl

theorem run_decode_R {p q n : ℕ} (l : Option D3.Span) {e : Ev d} {o : ROut d}
    (h : decRun g p q n .R e = some o) :
    runSides l (some (p,q)) [e] = won o := by
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with he
  all_goals obtain ⟨rfl,_⟩ := he
  all_goals cases h; simp [runSides,runEvent,D3.Run.retained,D3.Run.pos,won,Nat.add_assoc]

theorem pair_supply (l : Layer d) {r : SC.Phi.Rec d} {xs : List (Side d)}
    {a z : Option D3.Span} {es : List (Ev d)}
    (h : nwPair g b v c r xs a z es = some y) :
    Supplies (xs ++ runSides a z es ++ (l.neighbor (jRE es) c).sides)
      (l.neighbor (jRE es) c).forward y := by
  have hp (o o' : ROut d) (hy : pairNew b v c r xs o o' = some y)
      (hs : runSides a z es = won o ++ won o') (hj : jRE es = isExh o') :
      Supplies (xs ++ runSides a z es ++ (l.neighbor (jRE es) c).sides)
        (l.neighbor (jRE es) c).forward y := by
    unfold pairNew at hy
    simp only [apply_won,applyRun_j] at hy
    rw [hs,hj,← List.append_assoc]
    exact class_supply l hy
  unfold nwPair at h
  split at h
  · exact hp .none .none h rfl rfl
  · obtain ⟨o,ho,hy⟩ := Option.bind_eq_some_iff.mp h
    exact hp o .none hy (by rw [run_decode_L _ ho]; simp [won])
      (by simp [jRE,(decRun_L ho).2,isExh])
  · obtain ⟨o,ho,hy⟩ := Option.bind_eq_some_iff.mp h
    exact hp .none o hy (run_decode_R _ ho)
      (by simp [jRE,(decRun_R ho).1])
  · rename_i e e'
    obtain ⟨o,ho,hy⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o',ho',hy⟩ := Option.bind_eq_some_iff.mp hy
    refine hp o o' hy ?_ (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1])
    rw [show [e,e'] = [e] ++ [e'] by rfl]
    unfold runSides
    rw [List.filterMap_append,List.flatMap_append]
    exact congrArg₂ List.append (run_decode_L _ ho) (run_decode_R _ ho')
  · contradiction


theorem plus_supply (l : Layer d) {r : SC.Phi.Rec d} (hy : tpNew v c r = some y) :
    Supplies (l.neighbor true c).sides (l.neighbor true c).forward y := by
  rcases c with ⟨a,b,att⟩ | ⟨r',st,m⟩
  · cases hy; trivial
  · cases st <;> first
      | contradiction
      | (cases hy; exact ⟨List.Subperm.refl _,List.Subperm.refl _⟩)

theorem minus_supply (f : D3.Factor d) {r : SC.Phi.Rec d} {i : ℕ}
    (hy : tmNew b r i = some y) (hf : [(i-1,FM.F)].Subperm f.forward) :
    Supplies f.sides f.forward y := by
  cases b with
  | ob => cases hy; trivial
  | wd u =>
    simp only [tmNew] at hy
    split at hy
    · cases hy; exact ⟨List.nil_subperm,hf⟩
    · contradiction

theorem product_keeps (l : Layer d) (pre post : List (Item d)) {es : List (Ev d)}
    (hy : nw g b v c es = some y) :
    Keeps (l.product ⟨pre,b,v,c,post,es,y⟩) y := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  have hm := primary_emits (l.free v) hB
  obtain ⟨he,hcl⟩ := brOf_spec hB
  let f := primary v (l.free v) es
  let runs := runProduct (eventRuns v es)
  let left := l.neighbor (jLE es) b
  let right := l.neighbor (jRE es) c
  suffices hs : Supplies (((f.times runs).times right).times left).sides
      (((f.times runs).times right).times left).forward y by
    cases y <;> exact hs
  apply Supplies.left (f := left)
  cases B with
  | fin ev wi st mk =>
    apply Supplies.left (f := right)
    apply Supplies.left (f := runs)
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    exact hm
  | tp ev =>
    apply Supplies.right (f := f.times runs)
    have hj : jRE es = true := by
      rw [he,brEvs,jRE_clean (show clean ev from hcl)]
      rfl
    unfold right
    rw [hj]
    simp only [nwBr] at ho
    split at ho
    · exact plus_supply l ho
    · contradiction
  | tm ev i =>
    apply Supplies.left (f := right)
    apply Supplies.left (f := runs)
    simp only [nwBr] at ho
    split at ho
    · exact minus_supply f ho hm
    · contradiction
  | pair ev wi xs a z tail =>
    have hj : jRE es = jRE tail := by
      rw [he,brEvs,jRE_clean (show clean ev from hcl)]
    have heq : (f.times runs).sides = xs ++ runSides a z tail := by
      change xs = f.sides at hm
      simp only [D3.Factor.times,runs,eventRuns,hB,runProduct,runSides,hm]
    have hr : Supplies (xs ++ runSides a z tail ++ right.sides) right.forward y := by
      unfold right
      rw [hj]
      exact pair_supply l ho
    simp only [D3.Factor.times] at heq ⊢
    rw [heq]
    exact hr.mono (List.Subperm.refl _) (List.sublist_append_right ..).subperm

theorem move_keeps (g : ℕ) (l : Layer d) (r : Move d) (hr : r ∈ moves g l.work) :
    Keeps (l.product r) r.result := by
  unfold moves at hr
  cases hf : focus l.work with
  | none => simp [hf] at hr
  | some win =>
    obtain ⟨pre,b,v,c,post⟩ := win
    rw [hf] at hr
    obtain ⟨es,_,h⟩ := List.mem_filterMap.mp hr
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact product_keeps l pre post hy

end Supply


/-- The local geometric obligations after choosing a reachable window. -/
def WindowOK (g : ℕ) (b c : Item d) (v : WWord d) (F A : Table d) : Prop :=
  match v.mrk, v.st with
  | false, .U1 j => RowBOK x w s g b c v F A j
  | false, .U2 i f => RowCOK x w s g b c v F A i f
  | true, .U2 i f => PairOK x w s g b v c none (some (i,v.e-i))
      (fun σ => A σ * (outgoing d f * F σ))
  | false, .U3 j i => PairOK x w s g b v c none (some (i,v.e-i))
      (fun σ => A σ * (outgoing d .M * F σ * σ.side j))
  | _, _ => True


section Reads

variable {b c : Item d} {v : WWord d} {A F : Table d} {g : ℕ}

/-- The only requirements on the reachable tables. Unmarked entries
permit projection. For a continuing marked entry the old multiplier
omits the forward tail. -/
def Reads (b c : Item d) (v : WWord d) (F A : Table d) : Prop :=
  Exterior b c A ∧
  match v.mrk, v.st with
  | false, .U1 j =>
      Pinned.Restricted v F ∧
      ∀ k : Fin x.t, k.val = j.piv → k ∉ s.centered
  | false, .U2 _ _ => Pinned.Restricted v F
  | true, .U2 i _ | false, .U3 _ i => Inside b c (v.s-1) i F
  | _, _ => True

theorem scalar_of_reads (hw : x.P.live w) (hc : Clear x w g b v c) (ha : Exterior b c A)
    (h₁ : v.s ≤ pivot v) (h₂ : pivot v ≤ v.e) (e f : ℝ) :
    ScalarOK x w s g b c v A e f := by
  have h₃ := hc.right
  have h₄ := hc.size
  have h₅ := hc.ends
  refine ⟨by omega,ha.chain hc hw s h₁ h₂ e f,fun β I => ?_⟩
  exact ha.pivot_eq hc hw s β ⟨pivot v,by omega⟩ h₁ h₂ I

set_option maxHeartbeats 1200000 in
theorem window_of_reads (hd : 2 ≤ d) (hw : x.P.live w) (hc : Clear x w g b v c)
    (hp : v.StPos) (_hs : v.st.unfinished = true) (hr : Reads x s b c v F A) :
    WindowOK x w s g b c v F A := by
  have hL := hc.left
  have hR := hc.right
  have hg := hc.size
  obtain ⟨ha,hread⟩ := hr
  cases hst : v.st <;> cases hmk : v.mrk <;>
    simp only [WindowOK,hmk,hst] at hread ⊢ <;>
    simp only [WWord.StPos,hst] at hp <;>
    simp only [hst,WSt.unfinished] at _hs <;> try contradiction
  · rename_i j
    have hwid : width v = v.e+1-v.s := by simp [width,hst,SC.Phi.Rec.span]
    have he : pivot v = j.piv := by simp [pivot,hst]
    refine ⟨Pinned.project_U1 hd hc hw s hst hp.1 hp.2 ha hread.1,scalar_of_reads x w s hw hc ha (by rw [he]; exact hp.1) (by rw [he]; exact hp.2) _ _,
      hread.2,ha.blind (by omega) (by omega),?_,?_⟩
    · have ht : Inside b c v.s (v.e+1)
          (fun σ => A σ * σ.side j * projected v F (0,d) σ) := by
        exact ((ha.inside _ _).mul (Inside.side hp.1 (by omega))).mul
          (Inside.project hd (by simp; omega) _ le_rfl (by omega) (fun _ => rfl) (by omega))
      simpa using ht.pair hw s hc (i := v.s) (j := v.e) le_rfl (by omega) le_rfl
        true false (fun _ => le_rfl) (by simp)
    · have ht : Inside b c (v.s-1) v.e
          (fun σ => A σ * σ.side j * projected v F (width v-1,d+1) σ) := by
        exact ((ha.inside _ _).mul (Inside.side (by omega) hp.2)).mul
          (Inside.project hd (by simp) _ (by omega) (by omega) (by omega) (fun _ => Or.inl rfl))
      simpa using ht.pair hw s hc (i := v.s) (j := v.e) le_rfl (by omega) le_rfl
        false true (by simp) (fun _ => le_rfl)
  · rename_i i flag
    have hwid : width v = i+1-v.s := by simp [width,hst]
    have he : pivot v = i := by simp [pivot,hst]
    have hpin : (width v - 1,d+1) ∈ pins v := by simp [pins,hst]
    have proj : Inside b c v.s i (projected v F (0,d)) :=
      Inside.project hd (by simp; omega) _ le_rfl (by omega) (fun _ => rfl) (fun _ => Or.inr hpin)
    refine ⟨Pinned.project_U2 hd hc hw s hst hp.1 hp.2 ha hread,fun _ => scalar_of_reads x w s hw hc ha (by rw [he]; exact hp.1) (by rw [he]; exact hp.2) _ _,
      ?_,?_,?_⟩
    · intro _ l
      have ht : Inside b c v.s i
          (fun σ => A σ * σ.side ⟨i,l⟩ * projected v F (0,d) σ) :=
        ((ha.inside _ _).mul (Inside.side (j := ⟨i,l⟩) hp.1 le_rfl)).mul proj
      simpa using ht.pair hw s hc le_rfl hp.1 hp.2 true false (fun _ => le_rfl) (by simp)
    · intro y hy
      have hy' := (side_mem_iff.mp hy)
      have ht : Inside b c (v.s-1) i
          (fun σ => A σ * outgoing d flag * σ.side y * projected v F (leafSite v.s y) σ) := by
        exact (((ha.inside _ _).mul (Inside.const _)).mul (Inside.side (by omega) (by omega))).mul
          (Inside.project hd (by simp [leafSite]) _ (by omega) (by omega) (by omega)
            (fun _ => Or.inr hpin))
      simpa using ht.pair hw s hc le_rfl hp.1 hp.2 false true (by simp) (fun _ => le_rfl)
    · have ht : Inside b c v.s i
          (fun σ => A σ * outgoing d flag * projected v F (0,d) σ) :=
        ((ha.inside _ _).mul (Inside.const _)).mul proj
      simpa using ht.pair hw s hc le_rfl hp.1 hp.2 true true (fun _ => le_rfl) (fun _ => le_rfl)
  · rename_i i flag
    have ht := (ha.inside _ _).mul ((Inside.const (outgoing d flag)).mul hread)
    simpa using ht.pair hw s hc le_rfl hp.1 hp.2 false true (by simp) (fun _ => le_rfl)
  · rename_i y i
    have ht := (ha.inside _ _).mul (((Inside.const (outgoing d .M)).mul hread).mul
      (Inside.side (j := y) (by omega) (by omega)))
    simpa using ht.pair hw s hc (i := v.s) (j := i) le_rfl (by omega) hp.2.2
      false true (by simp) (fun _ => le_rfl)

theorem reads_of_valid (hd : 2 ≤ d) {l : Layer d} {pre post : List (Item d)}
    (hi : SC.Phi.Inv g l.work) (he : l.work = pre ++ b :: .wd v :: c :: post)
    (h : Coordinates.Valid s l) :
    Reads x s b c v (l.free v) (outside l (pre ++ [b]) (c :: post)) := by
  have hm : .wd v ∈ l.work := by rw [he]; simp
  obtain ⟨hs,hp⟩ := hi.pos v (mem_words hm)
  have hF := h.mult v hm
  have hinside (i : ℕ) (hi : ∃ f, (i,f) ∈ keptForward v.st) :
      Inside b c (v.s-1) i (l.free v) := by
    intro σ τ hz ha
    refine hF σ τ ?_ (fun k j _ _ _ _ => by rw [hz])
    intro k hl _ hk
    obtain ⟨f,hf⟩ := hi
    exact ha k (.inr (.inr ⟨by omega,hk _ hf⟩))
  refine ⟨h.exterior hi he,?_⟩
  cases hst : v.st <;> cases hmk : v.mrk <;> simp only [WWord.StPos,hst] at hp <;> try trivial
  · rename_i j
    refine ⟨restricted_side hd hs hst hp.1 hp.2 hF,?_⟩
    intro k hk hcen
    exact h.mark v hm hmk k hcen (mem_Icc.mpr (by rw [hk]; exact hp))
  · exact restricted_forward hd hs hst hp.1 hp.2 hF
  · exact hinside _ (by simp [keptForward,hst])
  · exact hinside _ (by simp [keptForward,hst])

end Reads

def LayerOK (Q : Quadrature d m) (L : Plan d) (ρ : Fin x.t → Fin m) (n : ℕ) : Prop :=
  ∀ a ∈ layer L p x w n, ∀ l,
    replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l →
    ∀ pre b v c post, focus l.work = some (pre,b,v,c,post) →
    WindowOK x w a.src L.block.g b c v (l.free v) (outside l (pre ++ [b]) (c :: post))


def LayerReads (Q : Quadrature d m) (L : Plan d) (ρ : Fin x.t → Fin m) (n : ℕ) : Prop :=
  ∀ a ∈ layer L p x w n, ∀ l,
    replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l →
    ∀ pre b v c post, focus a.work = some (pre,b,v,c,post) →
    Reads x a.src b c v (l.free v) (outside l (pre ++ [b]) (c :: post))

theorem layer_reads_zero (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d)
    (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) : LayerReads p x w Q L ρ 0 := by
  intro a ha l hl pre b v c post hf
  have hi := (layer_valid p x L w hr hg ha).1
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  change some (D3.initial Q (draw w ρ) (start L p x (permanents x.P w) s)) = some l at hl
  obtain rfl := Option.some.inj hl
  exact reads_of_valid x s hd (l := D3.initial Q (draw w ρ) (start L p x (permanents x.P w) s)) hi (focus_spec hf).1
    (Coordinates.initial_valid Q (draw w ρ) (by omega) (perm_bound x w) hs)

theorem layer_reads_of_outputs (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d)
    (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ}
    (ho : Coordinates.Outputs Q p x L w ρ n) : LayerReads p x w Q L ρ n := by
  intro a ha l hl pre b v c post hf
  have hv := Coordinates.layer_valid_of_outputs Q p x L w ρ hr hg ha hl ho
  obtain ⟨l',hl',hw⟩ := layer_replay Q L p x w ρ n ha
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  refine reads_of_valid x a.src (g := L.block.g) hd ?_ ?_ hv
  · rw [hw]
    exact (layer_valid p x L w hr hg ha).1
  · rw [hw]
    exact (focus_spec hf).1

theorem layer_of_reads (hd : 2 ≤ d) (hw : x.P.live w) (Q : Quadrature d m) (L : Plan d)
    (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} (hok : LayerReads p x w Q L ρ n) : LayerOK p x w Q L ρ n := by
  intro a ha l hl pre b v c post hf
  obtain ⟨l',hl',he⟩ := layer_replay Q L p x w ρ n ha
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  rw [he] at hf
  have hv : v ∈ words a.work := by rw [(focus_spec hf).1]; simp [words]
  exact window_of_reads x w a.src hd hw (Barrier.layer_clear p x L w hr hg ha hf)
    ((layer_valid p x L w hr hg ha).1.pos v hv).2 (focus_spec hf).2.1 (hok a ha _ hl _ _ _ _ _ hf)

set_option maxHeartbeats 600000 in
theorem change_eq_loss (hd : 2 ≤ d) (hw : x.P.live w) (Q : Quadrature d m) (L : Plan d)
    (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} (hok : LayerOK p x w Q L ρ n) (a : Replay d x.t) (ha : a ∈ layer L p x w n) :
    changeAt Q L p x w ρ u a = loss (entry Q p x L w ρ u a) := by
  cases hu : unfinishedAny a.work with
  | false => exact change_done Q p x L w ρ u ha hu
  | true =>
    obtain ⟨pre,b,v,c,post,hf,hun,hL,hse,hR,hdec⟩ := layer_focus p x L w hr hg ha hu
    obtain ⟨l,hl,he⟩ := layer_replay Q L p x w ρ n ha
    have hf' : focus l.work = some (pre,b,v,c,post) := by rw [he,hf]
    have hk := move_keeps L.block.g l
    have hc := hok a ha l hl pre b v c post hf'
    have hi := (layer_valid p x L w hr hg ha).1
    have hv : v ∈ words a.work := by rw [(focus_spec hf).1]; simp [words]
    have hp := (hi.pos v hv).2
    have gl : L.block.g ≤ gapB b (.wd v) := by simp only [gapB,Item.lo]; omega
    have gr : L.block.g ≤ gapB (.wd v) c := by simp only [gapB,Item.hi]; omega
    have ht := focus_change Q p x w u L ρ hr hg ha hl he hf' hk
    let A := outside l (pre ++ [b]) (c :: post)
    change changeAt Q L p x w ρ u a = tableMass p x w u a.src (rawTable A (l.free v) v) -
      ((coreEvs L.block.g b v c).map (eventMass p x w u a.src v (l.free v) A)).sum at ht
    have hh : entry Q p x L w ρ u a =
        if !v.mrk && scalarRow v.st then
          some (⟨b.hi+1+L.block.g,c.lo-(L.block.g+v.span),fun i =>
            tableMass p x w u a.src (contribution v (l.free v) A i)⟩,v.s)
        else none := by rw [entry_eq Q p x L w ρ u hl,record,hf']
    cases hst : v.st <;> cases hmk : v.mrk <;>
      simp only [WindowOK,hmk,hst] at hc <;>
      simp only [WWord.StPos,hst] at hp <;>
      simp only [hst,WSt.unfinished] at hun <;> try contradiction
    · rw [ht,hh,rowB p x w u a.src hd hw hL hR hp.1 hp.2 hst hmk hc,hmk,hst]
      rfl
    · exact rowA Q p x ρ u hr hg ha hl he hf' hmk _ (Or.inl hst)
    · rw [ht,hh,rowC p x w u a.src hd hw hL hR hp.1 hp.2 hst hmk hc,hmk,hst]
      rename_i i f
      cases f <;> rfl
    · rw [ht,hh,rowD p x w u a.src hd gl gr A (l.free v) hst hmk hc,sub_self,hmk]
      rfl
    · rw [ht,hh,rowE p x w u a.src hd gl gr A (l.free v) hst hmk hc,sub_self,hmk,hst]
      rfl
    · exact rowA Q p x ρ u hr hg ha hl he hf' hmk _ (Or.inr ⟨_,hst⟩)



section Shift

open D3 SC.Phi.N.lemmaB_inj_aux

/-- A translated active word carries a translated multiplier. Only its
formal values on the pinned graph enter the scalar W7 contribution. -/
theorem test_shift (δ : ℕ) (v : WWord d) (F F' A A' : Table d) (s' : Source d x.t)
    (hF : ∀ I, F' (formal d (v.s+δ) (width v) I) = F (formal d v.s (width v) I))
    (hA : ∀ β I, A' (physical x w s' β I) = A (physical x w s β I))
    (hs : s'.sign = s.sign) (hd : s'.degree p.R = s.degree p.R) :
    (fun i => tableMass p x w u s' (contribution (shW δ v) F' A' i)) =
      fun i => tableMass p x w u s (contribution v F A i) := by
  simp only [contribution_shift δ v F F' A' hF]
  funext i
  have he (β : Beta d x.t) (I : Finset x.V) :
      contribution v F A' i (physical x w s' β I) = contribution v F A i (physical x w s β I) := by
    unfold contribution
    rw [hA]
    rfl
  simp only [tableMass,hd,hs,he]

theorem record_shift {g δ : ℕ} {l l' : Layer d} {s' : Source d x.t}
    {pre post pre' post' : List (Item d)} {b c b' c' : Item d} {v : WWord d}
    (hf : focus l.work = some (pre,b,v,c,post))
    (hf' : focus l'.work = some (pre',b',shW δ v,c',post'))
    (hb : b'.hi = b.hi) (hc : c'.lo = c.lo)
    (hF : ∀ I, l'.free (shW δ v) (formal d (v.s+δ) (width v) I) =
      l.free v (formal d v.s (width v) I))
    (hA : ∀ β I, outside l' (pre' ++ [b']) (c' :: post') (physical x w s' β I) =
      outside l (pre ++ [b]) (c :: post) (physical x w s β I))
    (hs : s'.sign = s.sign) (hd : s'.degree p.R = s.degree p.R) :
    record p x w u g s' l' =
      (record p x w u g s l).map fun r => (r.1,r.2+δ) := by
  have he : scalarRow (shW δ v).st = scalarRow v.st := by
    cases ht : v.st <;> simp [shW,shSt,ht,scalarRow]
    rename_i i f
    cases f <;> rfl
  have ht := test_shift p x w u s δ v (l.free v) (l'.free (shW δ v))
    (outside l (pre ++ [b]) (c :: post)) (outside l' (pre' ++ [b']) (c' :: post')) s' hF hA hs hd
  have hspan : (shW δ v).span = v.span := by simp [shW,shR,SC.Phi.Rec.span]; omega
  simp only [record,hf,hf',hb,hc,he,hspan,shW_mrk,ht]
  split <;> rfl

end Shift


/-- Pair occurrences directly, so equal copies are still separate indices.
An edge goes from an occurrence with space on the right to its one-step
translate with space on the left. -/
def Matches (xs : List (Orbit × ℕ)) : Prop :=
  ∃ f : Fin xs.length → Fin xs.length,
    (∀ i : Fin xs.length, (xs.get i).2 ≠ (xs.get i).1.hi →
      (xs.get (f i)).2 ≠ (xs.get (f i)).1.lo ∧ (xs.get (f i)) = ((xs.get i).1,(xs.get i).2+1)) ∧
    (∀ i j : Fin xs.length, (xs.get i).2 ≠ (xs.get i).1.hi → (xs.get j).2 ≠ (xs.get j).1.hi → f i = f j → i = j) ∧
    (∀ j : Fin xs.length, (xs.get j).2 ≠ (xs.get j).1.lo → ∃ i : Fin xs.length, (xs.get i).2 ≠ (xs.get i).1.hi ∧ f i = j)

theorem matched_sum (xs : List (Orbit × ℕ)) (h : Matches xs) :
    (xs.map interior).sum = 0 := by
  obtain ⟨f,hf,hinj,hsurj⟩ := h
  rw [← Fin.sum_univ_fun_getElem]
  change ∑ i : Fin xs.length, interior (xs.get i) = 0
  simp only [interior, Orbit.delta,sum_sub_distrib,sub_eq_zero]
  have H : (∑ i : Fin xs.length with (xs.get i).2 ≠ (xs.get i).1.hi, (xs.get i).1.test (xs.get i).2) =
      ∑ i : Fin xs.length with (xs.get i).2 ≠ (xs.get i).1.lo, (xs.get i).1.test ((xs.get i).2-1) := by
    refine sum_bij (fun i _ => f i) ?_ ?_ ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(hf i (mem_filter.mp hi).2).1⟩
    · exact fun i hi j hj he => hinj i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 he
    · intro j hj
      obtain ⟨i,h₁,h₂⟩ := hsurj j (mem_filter.mp hj).2
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩
    · intro i hi
      rw [(hf i (mem_filter.mp hi).2).2]
      rfl
  simpa only [sum_filter,ne_eq,ite_not] using H

theorem matched_balance (Q : Quadrature d m) (L : Plan d) (ρ : Fin x.t → Fin m)
    (i : ℕ) (hr : ∀ a ∈ layer L p x w i,
      changeAt Q L p x w ρ u a = loss (entry Q p x L w ρ u a))
    (hc : Matches ((layer L p x w i).filterMap (entry Q p x L w ρ u))) :
    ((layer L p x w i).map (changeAt Q L p x w ρ u)).sum = 0 := by
  refine Eq.trans ?_ (matched_sum _ hc)
  rw [List.map_congr_left hr]
  clear hr hc
  generalize layer L p x w i = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases h : entry Q p x L w ρ u a <;>
      simp only [List.map_cons,List.sum_cons,List.filterMap_cons,h,loss,Option.map,
        Option.getD,zero_add]

end P3


/-- Reduction to the free-coordinate invariant at the focus and the W7
multiplicity statement. All row sums are taken in the event-list order. -/
theorem grouped_of_layers (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (u : U3) :
    let L := plan hd Q ε h
    (∀ i < rounds L p x (permanents x.P w), LayerOK p x w Q L ρ i) →
    (∀ i < rounds L p x (permanents x.P w), ∃ H : List Orbit,
      ((layer L p x w i).filterMap (entry Q p x L w ρ u)).Perm (H.flatMap Orbit.entries)) →
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals L p x (permanents x.P w)).map (weight Q L p x w ρ u)).sum := by
  intro L hl hc
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact grouped_of_orbits hd Q ε h p x ho w hw ρ u
    (fun n hn => change_eq_loss p x w u hd hw Q L ρ ho.1 hg (hl n hn)) hc


/-- Adjacent pairing suffices even with repeated occurrences in a layer. -/
theorem grouped_of_matches (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (u : U3) :
    let L := plan hd Q ε h
    (∀ i < rounds L p x (permanents x.P w), LayerReads p x w Q L ρ i) →
    (∀ i < rounds L p x (permanents x.P w),
      Matches ((layer L p x w i).filterMap (entry Q p x L w ρ u))) →
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals L p x (permanents x.P w)).map (weight Q L p x w ρ u)).sum := by
  intro L hl hc
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply (grouped_iff hd Q ε h p x ho w hw ρ u).mpr
  refine sum_eq_zero fun i hi => matched_balance p x w u Q L ρ i ?_ (hc i (mem_range.mp hi))
  have hh := layer_of_reads p x w hd hw Q L ρ ho.1 hg (hl _ (mem_range.mp hi))
  exact change_eq_loss p x w u hd hw Q L ρ ho.1 hg hh

/-- Local support for each new factor, together with occurrence-wise
pairing of the bare differences, suffices for the grouped identity. -/
theorem grouped_of_outputs (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (u : U3) :
    let L := plan hd Q ε h
    Coordinates.Outputs Q p x L w ρ (rounds L p x (permanents x.P w)) →
    (∀ i < rounds L p x (permanents x.P w),
      Matches ((layer L p x w i).filterMap (entry Q p x L w ρ u))) →
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals L p x (permanents x.P w)).map (weight Q L p x w ρ u)).sum := by
  intro L hout hpair
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  refine grouped_of_matches hd Q ε h p x ho w hw ρ u (fun i hi => ?_) hpair
  exact layer_reads_of_outputs p x w hd Q L ρ ho.1 hg (fun j hj => hout j (hj.trans hi))

end CritFPTAS.CA1V2J
end
