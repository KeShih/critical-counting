import CritFPTAS.CA1V2_P12_Price

/-!
# P12. Recording the shapes, links and W3 descriptions

Put the terminal at index zero, with the preceding stretch in spatial
order at the successor indices. The link at i belongs to word i+1.
This is the order of the products in Probe2A6A4.skelSum.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset SC.Phi SC.Words Probe2A6A4
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
set_option maxHeartbeats 1000000

abbrev Profile (d : ℕ) := Σ r : ℕ, Σ _ : Fin (r+1) → ℕ, Σ _ : Fin (r+1) → ℕ,
  Σ _ : Fin r → ℕ, Fin (r+1) → WWord d

def profiles (k l G : ℕ) : Finset (Profile d) :=
  (range k).sigma fun r =>
    (Fintype.piFinset (fun _ : Fin (r+1) => Ico 1 (k+1))).sigma fun kk =>
    (Fintype.piFinset (fun _ : Fin (r+1) => range (l+1))).sigma fun ll =>
    (Fintype.piFinset (fun _ : Fin r => Ico 1 (G+1))).sigma fun gg =>
    if ∑ i, kk i = k ∧ ∑ i, ll i = l ∧ ∑ i, gg i = G then
      Fintype.piFinset (fun i => descriptions hd ε h (kk i) (ll i))
    else ∅

def jumpPrice (g : ℕ) : ℝ :=
  ((d:ℝ)-1) * |D0.proj5 hd ε| * (Real.exp (ε/128) / d) ^ g

def profilePrice (m : ℕ) (p : Profile d) : ℝ :=
  let ⟨r,kk,_,gg,z⟩ := p
  4 * (d:ℝ) * (1 + m)^3 * ((∏ i, jumpPrice hd ε (gg i)) *
    ∏ i : Fin (r+1), ((2:ℝ)^d)^(kk i) * |weight hd ε (z i)|)

theorem profiles_sum (m k l G : ℕ) :
    ∑ p ∈ profiles hd ε h k l G, profilePrice hd ε m p = descTotal hd ε h m k l G := by
  unfold profiles descTotal skelSum
  rw [sum_sigma,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_sigma,mul_sum]
  refine sum_congr rfl fun kk _ => ?_
  rw [sum_sigma,mul_sum]
  refine sum_congr rfl fun ll _ => ?_
  rw [sum_sigma,mul_sum]
  refine sum_congr rfl fun gg _ => ?_
  split
  · simp only [profilePrice,← mul_sum]
    rw [← prod_univ_sum (f := fun i z => ((2:ℝ)^d)^(kk i) * |weight hd ε z|),
      Fin.prod_univ_succ]
    simp only [descLink,descPrice,mass,← mul_sum,prod_mul_distrib,jumpPrice]
    ring
  · rw [sum_empty,mul_zero]

theorem profile_exists (u : WWord d) (ws : List (WWord d)) (gs : List ℕ)
    (hdeg : ∀ v ∈ u :: ws, 1 ≤ v.deg)
    (hw : ∀ v ∈ u :: ws, descOf v ∈ descriptions hd ε h v.deg v.l)
    (hg : ∀ i ∈ gs, 1 ≤ i) (hlen : gs.length = ws.length) :
    ∃ p ∈ profiles hd ε h ((ws.map (fun z : WWord d => z.deg)).sum + u.deg) ((ws.map (fun z : WWord d => z.l)).sum + u.l) gs.sum,
      List.ofFn p.2.2.2.2 = (u :: ws).map descOf ∧ List.ofFn p.2.2.2.1 = gs := by
  let v : Fin (ws.length+1) → WWord d := (u :: ws).get
  let kk := fun i => (v i).deg
  let ll := fun i => (v i).l
  let gg := fun i : Fin ws.length => gs.get (i.cast hlen.symm)
  have he : List.ofFn v = u :: ws := List.ofFn_get _
  have he' : List.ofFn gg = gs := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  have hk : (∑ i, kk i) = (ws.map (fun z : WWord d => z.deg)).sum + u.deg := by
    rw [← List.sum_ofFn,show List.ofFn kk = (List.ofFn v).map (fun z : WWord d => z.deg) by
      rw [List.map_ofFn]; rfl,he]
    simp [add_comm]
  have hl : (∑ i, ll i) = (ws.map (fun z : WWord d => z.l)).sum + u.l := by
    rw [← List.sum_ofFn,show List.ofFn ll = (List.ofFn v).map (fun z : WWord d => z.l) by
      rw [List.map_ofFn]; rfl,he]
    simp [add_comm]
  have hG : (∑ i, gg i) = gs.sum := by rw [← List.sum_ofFn,he']
  have hm (i) : v i ∈ u :: ws := List.get_mem _ _
  have hk' (i) : 1 ≤ kk i := hdeg (v i) (hm i)
  have hg' (i) : 1 ≤ gg i := hg _ (List.get_mem _ _)
  have hr : ws.length + 1 ≤ (ws.map (fun z : WWord d => z.deg)).sum + u.deg := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,hk] using
      (sum_le_sum (s := univ) fun i _ => hk' i)
  refine ⟨⟨ws.length,kk,ll,gg,fun i => descOf (v i)⟩,?_,?_,he'⟩
  · simp only [profiles,mem_sigma,mem_range,Fintype.mem_piFinset,mem_Ico,
      if_pos (And.intro hk (And.intro hl hG))]
    refine ⟨hr,fun i => ⟨hk' i,?_⟩,fun i => ?_,fun i => ⟨hg' i,?_⟩,fun i => hw _ (hm i)⟩
    · rw [← hk]
      exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    · rw [← hl]
      exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    · rw [← hG]
      exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  · have hh := congrArg (List.map descOf) he
    rw [List.map_ofFn] at hh
    exact hh

end CritFPTAS.CA1V2J.P12
end
