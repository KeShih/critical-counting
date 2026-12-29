import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12
import CritFPTAS.CA1V2_P12_alt_codex_Fixed
import CritFPTAS.CA1V2_P12_alt_codex_Slots

noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Classical Finset AH AH.N.RD8S ReadoutAsm CA2 SC.Phi SC.Words P21.Path D4
variable {d t m : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

section
variable {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
  {I : Part d x.t} {n : Name L p x}

theorem one_part (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x ∅) (hc : [I] ∈ split L p x a) (hf : D9.fits L p x n I) :
    ∃ B : Block d, ∃ v, [B] ∈ group L.block.g a a.work [] ∧ B.terminal = .wd v ∧
      I.hist = restrictTo L.block.g p.R a B ∧ words a.work = B.stretch ++ [v] := by
  have hk := hf.1
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨v,hv,_⟩ := split_marks hc List.mem_cons_self hk.1.1.1
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · simp at hc
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  have he := menu_hist L p x (mem_toList.mp (List.mem_filter.mp hm).1)
  have hl := congrArg List.length he
  simp only [List.length_map,List.length_singleton] at hl
  obtain ⟨B,rfl⟩ := List.length_eq_one_iff.mp hl.symm
  have hist : I.hist = restrictTo L.block.g p.R a B := (List.cons.inj he).1
  have ht : B.terminal = .wd v := by
    rw [hist] at hv
    change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _ at hv
    simpa using hv
  exact ⟨B,v,hbs,ht,hist,(P23.single_free hd L p x hr hg ha hbs ht).1⟩

theorem same_history (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x ∅) (hc : [I] ∈ split L p x a) (hf : D9.fits L p x n I)
    {J : Part d x.t} {n' : Name L p x}
    (hc' : [J] ∈ split L p x a) (hf' : D9.fits L p x n' J) : I.hist = J.hist := by
  obtain ⟨⟨s,t⟩,v,_,ht,hi,hs⟩ := one_part hd hr hg ha hc hf
  obtain ⟨⟨s',t'⟩,v',_,ht',hi',hs'⟩ := one_part hd hr hg ha hc' hf'
  have he := congrArg List.reverse (hs.symm.trans hs')
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq,
    List.reverse_inj] at he
  rw [hi,hi']
  dsimp only at ht ht' he
  rw [ht,ht',he.1,he.2]

end


variable (p : Par) (x : Instc d) (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem present_ne (w : Word d x.t) (η : Ω L₀ p x)
    (n : Name L₀ p x) (I : Part d x.t)
    (hi : D9.fits L₀ p x n I) (hc : historyPrice p x hd Q ε h w η n I ≠ 0) :
    ∀ q ∈ D4.rows I.recd, Present x (D9.slots (iv L₀ p x n) w) q := by
  have hs := hi.1
  simp only [IRec.implicitShape,Bool.and_eq_true] at hs
  intro q hq
  refine ⟨List.all_eq_true.mp hs.1.1.2 q.1 (List.of_mem_zip hq).1,?_⟩
  intro hq'
  by_contra hh
  apply hc
  unfold historyPrice
  dsimp only
  rw [List.prod_eq_zero (List.mem_map.mpr ⟨q,hq,by simp [rowPrice,hq',hh]⟩),mul_zero]

def priceTable (z : Profile d) :=
  ∏ i : Fin (z.1+1), ((2:ℝ)^d)^(z.2.1 i) * |weight hd ε (z.2.2.2.2 i)|

/-- The sole remaining estimate is for an individual spin evaluation.
The slot multiplicity and number of recipes occur on the left. -/
def SpinBound : Prop :=
  ∀ (w : Word d x.t) (η : Ω L₀ p x) (a : SchedInterval (x.t+1) (H p x))
    (k l G : ℕ), 2 * (L₀).block.g + G + 2 ≤ x.t →
    ∀ z ∈ profiles hd ε h k l G, ∀ (b : Replay d x.t), b ∈ finals L₀ p x ∅ →
    ∀ (I : Part d x.t) (n : Name L₀ p x),
      [I] ∈ split L₀ p x b → D9.fits L₀ p x n I → FitsProfile I z →
      iv L₀ p x n = a → CA1V2J.shape L₀ p x n = (k,l,G) →
      (d:ℝ)^3 * routeCount hd Q ε h k z *
        (2 ^ I.hist.src.centered.card * ‖D9.replay L₀ p x w η a.cls I‖) ≤
        4 * (d:ℝ) * (1 + a.len)^3 * priceTable hd ε z

theorem route_of_spin (hr : 1 ≤ p.R) (hs : SpinBound p x hd Q ε h) :
    RouteBound p x hd Q ε h := by
  intro w η a k l G kd ht z hz i hi
  obtain ⟨hi,J,n',hc',hf',_⟩ := hi
  let b := replayAt L₀ p x ∅ i
  let W := D9.slots a w
  have ha : b ∈ finals L₀ p x ∅ := final_at hi
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hin := (P23.sentinel_valid L₀ p x (n:=rounds L₀ p x ∅) hr hg ha).1
  let f := splitValue p x hd Q ε h w η a k l G kd z
  let T := (split L₀ p x b).toFinset
  let A := T.filter fun c => f c ≠ 0
  have data : ∀ c ∈ A, ∃ I n, c = [I] ∧ [I] ∈ split L₀ p x b ∧
      D9.fits L₀ p x n I ∧ FitsProfile I z ∧ iv L₀ p x n = a ∧
      CA1V2J.shape L₀ p x n = (k,l,G) ∧ f c = historyPrice p x hd Q ε h w η n I ∧
      ∀ q ∈ D4.rows I.recd, Present x W q := by
    intro c hc
    obtain ⟨hm,hne⟩ := mem_filter.mp hc
    obtain ⟨I,n,rfl,hf,hp,he,ht,hv⟩ := splitValue_ne p x hd Q ε h w η a k l G kd z c hne
    refine ⟨I,n,rfl,List.mem_toFinset.mp hm,hf,hp,he,ht,hv,?_⟩
    have hh := present_ne p x hd Q ε h w η n I hf (fun h0 => hne (hv.trans h0))
    rw [he] at hh
    exact hh
  let F := fun j => [decorated L₀ p x W J.hist j]
  have hcard : (A.card:ℝ) ≤ (d:ℝ)^3 := by
    have sub : A ⊆ univ.image F := by
      intro c hc
      obtain ⟨I,n,rfl,hi,hf,_,_,_,_,hp⟩ := data c hc
      have he := same_history hd hr hg ha hi hf hc' hf'
      obtain ⟨j,hj⟩ := decode_split hi hf.1 hp
      rw [he] at hj
      exact mem_image.mpr ⟨j,mem_univ _,congrArg (fun u => [u]) hj.symm⟩
    have hcard := (card_le_card sub).trans card_image_le
    simpa [pow_succ,mul_assoc] using (Nat.cast_le.mpr hcard :
      (A.card:ℝ) ≤ (↑(univ : Finset (Fin d × Fin d × Fin d)).card : ℝ))
  let N := routeCount hd Q ε h k z
  let P := profilePrice hd ε a.len z
  have hh (c) (hc : c ∈ A) : (d:ℝ)^3 * (f c * N) ≤ P := by
    obtain ⟨I,n,_,hi,hf,hp,he,ht',hv,hq⟩ := data c hc
    have hs' := hs W η a k l G ht z hz b ha I n hi hf hp he ht'
    have hj : 0 ≤ ∏ j : Fin z.1, jumpPrice hd ε (z.2.2.2.1 j) := by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have := sub_nonneg.mpr hd'
      apply prod_nonneg
      intro j _
      unfold jumpPrice
      positivity
    rw [hv,historyPrice]
    rw [he]
    dsimp only
    rw [row_prices hi hf.1 hq hin hd ε hp]
    change _ ≤ 4 * (d:ℝ) * (1 + a.len)^3 *
      ((∏ j : Fin z.1, jumpPrice hd ε (z.2.2.2.1 j)) * priceTable hd ε z)
    let U := (2:ℝ) ^ I.hist.src.centered.card * ‖D9.replay L₀ p x W η a.cls I‖
    let V := ∏ j : Fin z.1, jumpPrice hd ε (z.2.2.2.1 j)
    change (d:ℝ)^3 * (U * V * N) ≤ _
    rw [show (d:ℝ)^3 * (U * V * N) = (d:ℝ)^3 * N * U * V by ring,
      mul_comm V (priceTable hd ε z),← mul_assoc _ (priceTable hd ε z) V]
    exact mul_le_mul_of_nonneg_right hs' hj
  have he : routeMass p x hd Q ε h w η a k l G kd z i = ∑ c ∈ A, f c :=
    (sum_subset (filter_subset _ _) (fun c hc hn =>
      Classical.byContradiction fun hne => hn (mem_filter.mpr ⟨hc,hne⟩))).symm
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [he,sum_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hd' 3)
  rw [mul_sum]
  exact (sum_le_sum hh).trans (by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (profile_nonneg hd ε _ _))

theorem profile_of_spin (hr : 1 ≤ p.R) (hs : SpinBound p x hd Q ε h) :
    ProfileBound p x hd Q ε h :=
  profile_of_route p x hd Q ε h hr (route_of_spin p x hd Q ε h hr hs)

end CritFPTAS.CA1V2J.P12.altCodex
end
