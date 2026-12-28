import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P13

/-!
# CA-1 v2, P18. Reach and routing of successful requests

The positive test in D10 already pays for the pivot, any lag partner and
the entire row window. The bounds here concern every successful raw index,
before register selection or cancellation (packets.md:44, CA1V2JA:852).
One serial can occur in all three event channels. For each of at most
three centers there are at most `(d+2)^q` issuers, eight trials per
issuer and `(d+2)^q` raw strings per trial. D0's trial base absorbs
this bound for every positive length, independently of the horizon.

The two assembly theorems retain P17's issuance and wall fields. Only
issuance is needed to match a successful index to a request. The proof
applies to every forecast value and does not use a norm estimate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open AH CA2 ReadoutAsm Finset

variable {d m : ℕ}

namespace P18
open D10

private theorem site_price (d : ℕ) (δ : ℝ) : 2 ≤ D0.sitePrice d δ := by
  unfold D0.sitePrice
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  omega

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private theorem support_bound (hs : 2 ≤ L.site) (v : View x.V d) (hn : v.code ≠ []) :
    (supports x v).card ≤ L.site * v.code.length := by
  have hp := List.length_pos_iff.mpr hn
  refine (List.toFinset_card_le _).trans ((AH.decode_length_le x.P v.site v.code).trans ?_)
  exact le_trans (by omega : v.code.length + 1 ≤ 2 * v.code.length) (Nat.mul_le_mul_right _ hs)

private theorem request_support (hs : 2 ≤ L.site) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (i : Request x.V d) (hi : i ∈ requests L p x w ρ η) :
    i.site ∈ i.required ∧ i.required ⊆ i.support ∧ 1 ≤ i.charge ∧
      i.support.card ≤ L.site * i.charge := by
  obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp hi
  simp only [issue, attempt, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hy
  obtain ⟨_,⟨hn,_,hsite,hsub⟩,r,_,rfl⟩ := hy
  exact ⟨hsite,hsub,List.length_pos_iff.mpr hn,support_bound L x hs _ hn⟩

/-! ## Locating the pivot from the serial

The even row serial recovers the original index, including the offset.
The odd supplement serial recovers the position by division by two.
The geometric channel uses the position itself. Keep all three candidates
even when a serial is invalid in one of the channels.
-/

private def rowCenter (d t n : ℕ) : ℕ :=
  let i := (Encodable.decode (Nat.unpair (n / 2)).1 : Option (D6.Index d t))
  (i.map fun a => a.st + a.off).getD 0

private theorem rowCenter_eq {t : ℕ} (i : D6.Index d t) (r : ℕ) :
    rowCenter d t (D6.rowEvent i r).serial = (D6.rowEvent i r).center := by
  simp only [rowCenter, D6.rowEvent, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.unpair_pair, Encodable.encodek, Option.map_some, Option.getD_some]

private def centers (d t n : ℕ) : Finset ℕ := {rowCenter d t n, n / 2, n}

private theorem center_mem (η : Ω L p x) (e : Event) (he : e ∈ recipients L p x w η) :
    e.center ∈ centers d x.t e.serial := by
  classical
  unfold recipients pool at he
  simp only [centers, mem_insert, mem_singleton]
  rcases mem_union.mp he with he | he
  · rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he | he
      · obtain ⟨⟨i,r⟩,_,rfl⟩ := mem_image.mp he
        exact Or.inl (rowCenter_eq i r).symm
      · obtain ⟨z,_,rfl⟩ := mem_image.mp he
        right
        left
        change z.1 = (2 * z.1 + 1) / 2
        omega
    · obtain ⟨z,_,rfl⟩ := mem_image.mp he
      exact Or.inr (Or.inr rfl)
  · obtain ⟨⟨i,g,r⟩,_,rfl⟩ := mem_image.mp he
    left
    simp only [rowCenter, D10.shiftedEvent, D10.shiftedSerial,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.unpair_pair, Encodable.encodek, Option.map_some, Option.getD_some]

private def issuers (q n : ℕ) : Finset x.V :=
  (centers d x.t n).biUnion fun j => x.P.gsBall q (D6.vertex x w j)

private theorem issuers_card (q n : ℕ) :
    (issuers x w q n).card ≤ 3 * (d + 2)^q := by
  have hc : (centers d x.t n).card ≤ 3 := by
    unfold centers
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by rw [card_singleton])))
  exact (card_biUnion_le_card_mul _ _ _ fun _ _ => x.P.gsBall_card_le q _).trans
    (Nat.mul_le_mul_right _ hc)

private theorem issuer_mem (η : Ω L p x) (e : Event) (he : e ∈ recipients L p x w η)
    {q : ℕ} {u : x.V} (hb : D6.vertex x w e.center ∈ x.P.gsBall q u) :
    u ∈ issuers x w q e.serial :=
  mem_biUnion.mpr ⟨e.center,center_mem L p x w η e he,(x.P.mem_gsBall_comm q _ _).mp hb⟩

/-! ## Counting indices with a fixed token

Keep the entire raw label. Equal decoded walks need not be equal labels.
For a fixed trial and issuer, simplicity determines the real departure.
Every terminal trial instead comes from raw departure zero.
-/

private theorem trial_spec (j : Fin x.t) (b : Trial) (u : x.V)
    (hat : if b.val < 4 then trace x w (Fin.rev j).val = some u
           else j.val = 0 ∧ trace x w x.t = some u) :
    D6.vertex x w (time j b) = u ∧ (4 ≤ b.val → j.val = 0) := by
  have htrace : trace x w (time j b) = some u := by
    unfold time
    split_ifs at hat ⊢
    · exact hat
    · exact hat.2
  constructor
  · have ht : time j b ≤ x.t := by
      unfold time
      split
      · exact (Fin.rev j).isLt.le
      · exact le_rfl
    simp only [trace,dif_pos ht,Option.map_eq_some_iff] at htrace
    obtain ⟨s,hs,rfl⟩ := htrace
    simp only [D6.vertex,SCB25.bareVtx,dif_pos ht,hs]
  · intro hb
    rw [if_neg (not_lt.mpr hb)] at hat
    exact hat.1

/-- The fixed-length enumeration of CA1V2JB:1831–1847, with the two
trial coordinates left out. This also covers lengths beyond the cutoff. -/
private theorem label_count (K d q : ℕ) :
    ((univ : Finset (ReqLab K d)).filter fun s => s.1.val = q).card ≤ (d+2)^q := by
  classical
  by_cases hQ : q < K + 1
  · let f : (Fin q → Fin (d+2)) → ReqLab K d := fun s => ⟨⟨q,hQ⟩,s⟩
    refine le_trans (b := (univ.image f).card) (card_le_card ?_) ?_
    · rintro ⟨⟨n,hn⟩,s⟩ hs
      have heq : n = q := (mem_filter.mp hs).2
      subst n
      exact mem_image.mpr ⟨s,mem_univ _,rfl⟩
    · exact card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_fin])
  · have hem : ((univ : Finset (ReqLab K d)).filter fun s => s.1.val = q) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      exact hQ ((mem_filter.mp hs).2 ▸ s.1.isLt)
    rw [hem,card_empty]
    exact Nat.zero_le _

private theorem index_count (hw : (x.P.bareRun w).isSome) (q : ℕ) (U : Finset x.V)
    (Y : Finset (Idx p x))
    (hy : ∀ y ∈ Y, y.2.2.1.val = q ∧ D6.vertex x w (time y.1 y.2.1) ∈ U ∧
      (4 ≤ y.2.1.val → y.1.val = 0)) :
    Y.card ≤ U.card * (8 * (d+2)^q) := by
  classical
  let labs := (univ : Finset (ReqLab (cutL p.CQ x.n x.s) d)).filter fun s => s.1.val = q
  let f : Idx p x → x.V × Trial × ReqLab (cutL p.CQ x.n x.s) d :=
    fun y => (D6.vertex x w (time y.1 y.2.1),y.2)
  refine le_trans (b := (U ×ˢ (univ : Finset Trial) ×ˢ labs).card)
    (card_le_card_of_injOn f ?_ ?_) ?_
  · intro y h
    obtain ⟨he,hu,_⟩ := hy y h
    exact mem_product.mpr ⟨hu,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  · rintro ⟨j,b,s⟩ hj ⟨k,c,r⟩ hk he
    obtain ⟨hv,hr⟩ := Prod.mk.inj he
    obtain ⟨hb,hs⟩ := Prod.mk.inj hr
    subst c r
    have hjk : j = k := by
      by_cases h : b.val < 4
      · change D6.vertex x w (time j b) = D6.vertex x w (time k b) at hv
        simp only [time, if_pos h] at hv
        exact Fin.rev_injective (Fin.ext ((SCB25.bare_path_props x.P w hw).2.2.1 _ _
          (Fin.rev j).isLt.le (Fin.rev k).isLt.le hv))
      · exact Fin.ext (((hy _ hj).2.2 (le_of_not_gt h)).trans
          ((hy _ hk).2.2 (le_of_not_gt h)).symm)
    rw [hjk]
  · rw [card_product,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (label_count _ _ _))

/-- D0.trial already pays for the three channels and the eight trials
at length one. The polynomial factor can be left unused. -/
private theorem price (hd : 2 ≤ d) (ε : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    3 * (d + 2)^q * (8 * (d + 2)^q) ≤ (1+q)^(D0.multiplicity d) * (D0.trial hd ε)^q := by
  have hroles : 24 ≤ 8 * (D0.roles d + 1) := by unfold D0.roles; omega
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ = 24 * ((d+2)^2)^q := by rw [sq,mul_pow]; ring
    _ ≤ (8 * (D0.roles d + 1))^q * ((d+2)^(D0.radius hd ε + 2))^q := by
      exact Nat.mul_le_mul (hroles.trans (Nat.le_self_pow (by omega) _))
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) _)
    _ = (D0.trial hd ε)^q := (mul_pow _ _ _).symm

end P18

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

local notation "L₀" => plan hd Q ε h
local notation "D₀" => make hd Q ε h p x

/-- Both parts of the reach estimate use the same issued piece. -/
theorem reach_proof (_hx : OK (L₀).K ε p x) (_h_issue : Issuance (D₀))
    (_h_wall : CoveredWall (D₀)) : Reach (D₀) := by
  intro w hw ρ η i hi
  obtain ⟨hu,hs,hq,hc⟩ := P18.request_support L₀ p x w
    (P18.site_price d (D0.small hd ε)) ρ η i hi
  obtain ⟨he,hr,_⟩ := D10.route_spec L₀ p x w hw ρ η i hi
  exact ⟨hu,hs,hq,hc,he,hr⟩

/-- Charge every successful raw index to the token of its own request.
The count uses the positive test, independently of wall retention. -/
theorem funding.routed_proof (_hx : OK (L₀).K ε p x) (h_issue : Issuance (D₀))
    (_h_wall : CoveredWall (D₀)) : Routed (D₀) (aux hd Q ε h p x).count := by
  classical
  refine ⟨D10.token,fun _ => rfl,?_⟩
  intro w hw ρ η H' q hq
  let Y := (sys (D₀)).succSet w ρ η H' q
  let C := (aux hd Q ε h p x).count
  obtain ⟨hcodes,hsucc⟩ := h_issue w hw ρ η
  have hpay : ∀ y ∈ Y, ∃ e : D10.Token,
      (∃ i ∈ requests L₀ p x w ρ η, AtTrial (D₀) w y.1 i ∧ i.trial = y.2.1 ∧
        i.code = List.ofFn y.2.2.2 ∧ e = D10.token (route L₀ p x w ρ η i)) ∧
      (e ∈ C.geo w ∨ e ∈ C.stat w (C.spin η) (C.env η)) ∧
      e.2 ≤ (L₀).stepRadius * q ∧
      D6.vertex x w (D10.time y.1 y.2.1) ∈ P18.issuers x w q e.1 ∧
      (4 ≤ y.2.1.val → y.1.val = 0) := by
    intro y hy
    obtain ⟨hlen,_,hs⟩ := (mem_filter.mp hy).2
    obtain ⟨i,hi,hat,hb,hc⟩ := (hsucc y.1 y.2.1 (List.ofFn y.2.2.2)).mp hs
    have hcharge : i.charge = q := by
      rw [← (hcodes i hi).1,hc,List.length_ofFn,hlen]
    obtain ⟨he,hr,_,hball⟩ := D10.route_spec L₀ p x w hw ρ η i hi
    rw [hcharge] at hr hball
    have ht := P18.trial_spec x w y.1 i.trial i.site hat
    rw [hb] at ht
    refine ⟨D10.token (route L₀ p x w ρ η i),⟨i,hi,hat,hb,hc,rfl⟩,
      D10.pool_token L₀ p x w η _ he,hr,?_,ht.2⟩
    rw [ht.1]
    exact P18.issuer_mem L₀ p x w η _ he hball
  choose! ch hch using hpay
  refine ⟨ch,?_,?_⟩
  · intro y hy
    obtain ⟨hi,he,hr,_⟩ := hch y hy
    exact ⟨hi,he,hr⟩
  · intro e
    refine le_trans (P18.index_count p x w hw q (P18.issuers x w q e.1) _ ?_)
      ((Nat.mul_le_mul_right _ (P18.issuers_card x w q e.1)).trans (P18.price hd ε hq))
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have ht := (hch y hy).2.2.2
    rw [he] at ht
    exact ⟨(mem_filter.mp hy).2.1,ht⟩

end CritFPTAS.CA1V2J
end
