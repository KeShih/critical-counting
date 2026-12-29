import CritFPTAS.CA1V2_P16K3_WallRoutes
import CritFPTAS.CA1V2_P16K3_WallCover
import CritFPTAS.CA1V2_P16K3_WallSites

/-! # Uniform count of wall paths from a source -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N D2 D3 P21.Path P3 P16
open scoped Classical
open private Spread.init_cover Spread.initial_pot from CritFPTAS.CA1V2_P16K3_WallCover
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d g k : ℕ} {xs : List (Item d)} {q : ℝ}

private theorem budget_bound {C : Finset ℕ} (hp : xs.Pairwise (fun a b => a.hi + g < b.lo))
    (hw : ∀ v : WWord d, .wd v ∈ xs → Icc v.s (v.e+g) ⊆ C) :
    budget xs ≤ C.card := by
  induction xs generalizing C with
  | nil => simp [budget,words]
  | cons z xs ih =>
    obtain ⟨hh,hp1⟩ := List.pairwise_cons.mp hp
    cases z with
    | ob =>
      exact ih hp1 (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    | wd v =>
      have he := hw v List.mem_cons_self
      let V := Icc v.s (v.e+g)
      have hb : budget xs ≤ (C \ V).card := by
        apply ih hp1
        intro u hu i hi
        have hs : v.e + g < u.s := hh _ hu
        have hlo := (mem_Icc.mp hi).1
        exact mem_sdiff.mpr ⟨hw u (List.mem_cons_of_mem _ hu) hi,fun h =>
          (hs.trans_le hlo).not_ge (mem_Icc.mp h).2⟩
      rw [card_sdiff_of_subset he] at hb
      have hc := card_le_card he
      have hv : freeSlots v ≤ V.card := by
        unfold V; rw [Nat.card_Icc]
        unfold freeSlots SC.Phi.Rec.span
        split <;> omega
      change freeSlots v + budget xs ≤ _
      unfold V at hv
      omega

theorem start_bound (p : Par) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ g) {s : Source d x.t} (hs : s ∈ original x)
    (hk : altCodex2.degree p.R s ≤ k) :
    let xs := (beginReplay g p.R (permanents x.P w) s).work
    Sound g xs ∧ pot xs ≤ 2*k ∧ reserve g xs ≤ allowance g k := by
  let xs := (beginReplay g p.R (permanents x.P w) s).work
  have hP : ∀ i ∈ insert 0 (insert x.t (permanents x.P w)), i ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w i hi
  have hsound : Sound g xs := ⟨hg,_,_,initial_ok hs hr (by omega) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)),Reach.refl⟩
  have hpot : pot xs ≤ 2*k := (Spread.initial_pot p x w hr hg hs).trans (Nat.mul_le_mul_left _ hk)
  obtain ⟨hc,hf⟩ := Spread.init_cover (g := g) p x w hs
  have hpair := Barrier.all_gaps hsound.inv.gap hsound.inv.lohi
  have hbd : budget xs ≤ (2*k+2)*(3*g+1) := (budget_bound hpair hc.word).trans
    (hf.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      ((altCodex2.support_le hr hs).trans (Nat.mul_le_mul_left _ hk)) _)))
  refine ⟨hsound,hpot,Nat.add_le_add hbd ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul hpot (Nat.mul_le_mul_right _ (by decide))

theorem bounded_initial (p : Par) (x : Instc d) (w : Word d x.t)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ g) (hq : 0 < q) (hh : q < 1)
    {s : Source d x.t} (hs : s ∈ original x)
    (hk : altCodex2.degree p.R s ≤ k) (n T : ℕ)
    (A : Finset (List (P21.Path.Choice d))) (ha : ∀ path ∈ A,
      path ∈ enumerate g n (beginReplay g p.R (permanents x.P w) s).work ∧ duration path ≤ T) :
    (A.card : ℝ) ≤ routeCap d q ^ (2*k) * q⁻¹ ^ allowance g k * (q⁻¹ ^ 2)^T := by
  obtain ⟨hi,hp,hr⟩ := start_bound p x w hr hg hs hk
  have hcap : 1 ≤ routeCap d q := le_max_left _ _
  have hcap' : 0 ≤ routeCap d q := zero_le_one.trans hcap
  exact (bounded_routes hd hq hh hi n T A ha).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hcap hp)
      (pow_le_pow_right₀ ((one_le_inv₀ hq).mpr hh.le) hr) (by positivity) (by positivity))
      (by positivity))

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
