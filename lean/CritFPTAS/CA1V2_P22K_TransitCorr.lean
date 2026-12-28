import CritFPTAS.CA1V2_P22K_TransitWins
import CritFPTAS.CA1V2_P22K_TransitSign

/-! # P22K. Transport of all physical exclusions (packets.md:106–123)

A chosen address has a numerical realization on the target path. On the
reported pad its spelling determines the displacement of every mark and
of the terminal site. Thus each of the three record-based exclusions
persists, in addition to the exclusion by permanent obstacles.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}

private theorem decodeMarks {g : ℕ} {a b : D7.Numerical d}
    (ha : a.key.markSet ⊆ a.key.padPos)
    (hs : ∀ i ∈ a.key.padPos, σ i + a.key.st = b.key.st + i)
    (he : D7.spelling g a = D7.spelling g b) :
    σ a.key.site = b.key.site ∧ a.key.markSet.image σ ⊆ b.key.markSet := by
  have decodeSigned : Function.Injective D7.signed := by
    have e : D7.signed = ⇑Equiv.intEquivNat := by
      funext z
      cases z <;> rfl
    rw [e]
    exact Equiv.intEquivNat.injective
  simp only [D7.spelling,List.cons_append,List.nil_append,List.cons.injEq] at he
  obtain ⟨_,_,_,_,_,hstart,hsite,hn,htail⟩ := he
  have hm := List.map_injective_iff.mpr decodeSigned
    (List.append_inj_left htail (by rw [List.length_map,List.length_map,hn]))
  have ht := decodeSigned hstart
  have hu := decodeSigned hsite
  simp only [CA1B.relative] at ht hu hm
  have es : σ a.key.site = b.key.site := by
    have hv := hs a.key.site (ha (mem_insert_self _ _))
    omega
  refine ⟨es,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hv := hs i (ha hi)
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_insert.mpr (Or.inl es)
  -- In CA1B.relative the list is coerced to integers before subtraction.
  change (a.key.marks.flatMap fun n : ℕ => [(n : ℤ)]).map
      (fun z : ℤ => z - (a.key.st + a.key.off : ℕ)) =
    (b.key.marks.flatMap fun n : ℕ => [(n : ℤ)]).map
      (fun z : ℤ => z - (b.key.st + b.key.off : ℕ)) at hm
  have hz₀ : (i : ℤ) ∈ a.key.marks.flatMap (fun n : ℕ => [(n : ℤ)]) :=
    List.mem_flatMap.mpr ⟨i,List.mem_toFinset.mp hi,List.mem_singleton.mpr rfl⟩
  have hz := List.mem_map_of_mem (f := fun z : ℤ => z - (a.key.st + a.key.off : ℕ)) hz₀
  rw [hm] at hz
  obtain ⟨z,hz,hzi⟩ := List.mem_map.mp hz
  obtain ⟨k,hk,hkz⟩ := List.mem_flatMap.mp hz
  have hk' : z = (k : ℤ) := List.mem_singleton.mp hkz
  have ek : σ i = k := by omega
  exact mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (ek.symm ▸ hk)))

section Transport
variable (P : Pass L p x v w q σ)
include P

private theorem Pass.name_shift (n m : Name L p x) (hn : D9.address L p x v n ∈ q.neg)
    (he : key L p x v n = key L p x w m) :
    ∀ i ∈ n.val.key.padPos, σ i + n.val.key.st = m.val.key.st + i := by
  have hne : D9.address L p x v n = D9.address L p x w m := Subtype.ext he
  obtain ⟨_,hv,hw⟩ := Dictionary.aligned_pad L p x w v P.liveW P.liveV q P.record P.agree P.sign _ hn
  rw [hne,address_pad L p x w P.liveW,← Dictionary.key_pad] at hw
  obtain ⟨hl,hshift⟩ := Dictionary.pad_match L p x w v P.liveW P.liveV q P.agree n m hn he
  intro i hi
  have hi' : i ∈ D11.pad x v (D9.address L p x v n).val := by
    rwa [address_pad L p x v P.liveV,← Dictionary.key_pad]
  have ht := Nat.le_of_lt_succ (mem_range.mp (hv hi'))
  obtain ⟨hσ,hraw⟩ := P.clock i ht (Contour.core_mem p x L v _ _ i ht
    (mem_union_right _ (mem_biUnion.mpr ⟨_,hn,hi'⟩)))
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  have hs := hshift (i - n.val.key.st) (by omega)
  rw [Nat.add_sub_of_le ha] at hs
  have hj : m.val.key.st + (i - n.val.key.st) ∈ m.val.key.padPos := mem_Ico.mpr (by omega)
  have e := Reports.simple x w P.liveW _ _ hσ (Nat.le_of_lt_succ (mem_range.mp (hw hj)))
    (congrArg Prod.fst (hraw.symm.trans hs))
  omega

private theorem Pass.transfer_ban (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (n m : Name L p x) (hn : D9.address L p x v n ∈ q.neg)
    (he : key L p x v n = key L p x w m)
    {c : List (Part d x.t)} (hc : Matches σ q.parts c)
    (hb : ban L p x v q.parts n) : ban L p x w c m := by
  rcases hb with hobs | ⟨I,hI,hf⟩
  · have h := (Dictionary.permanent_ban L p x w v P.liveW P.liveV q P.agree
      P.verdict n m hn he).mp (Or.inl hobs)
    rcases h with h | ⟨J,hJ,_⟩
    · exact Or.inl h
    · contradiction
  obtain ⟨l,hl,hpair⟩ := hc
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hI
  have hk' : k.val < l.length := by rw [← hpair.length_eq]; exact k.isLt
  have eh : (l.get ⟨k.val,hk'⟩).recd = recd σ I.recd := by
    rw [← hk]
    exact (hpair.get k.isLt hk').recEq
  refine Or.inr ⟨_,hl.mem_iff.mp (List.get_mem l ⟨k.val,hk'⟩),?_⟩
  rw [eh]
  change ¬ Disjoint m.val.key.padPos ((base σ I.recd.base).pad L.block.toV1) ∨
    ¬ Disjoint m.val.key.markSet (base σ I.recd.base).forb ∨
    m.val.key.site ∈ (base σ I.recd.base).tgts
  have hg1 : 1 ≤ L.block.g := by omega
  rw [P.forb_eq hg1 hI]
  have hspell : D7.spelling L.block.g n.val = D7.spelling L.block.g m.val := congrArg Prod.snd he
  obtain ⟨hes,hem⟩ := decodeMarks (Dictionary.marks_in_pad L p x hr hg n)
    (P.name_shift n m hn he) hspell
  rcases hf with hpad | hmark | hsite
  · have hne : D9.address L p x v n = D9.address L p x w m := Subtype.ext he
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hpad
    obtain ⟨_,hv,_⟩ := Dictionary.aligned_pad L p x w v P.liveW P.liveV q P.record P.agree P.sign _ hn
    rw [address_pad L p x v P.liveV,← Dictionary.key_pad] at hv
    have hit := Nat.le_of_lt_succ (mem_range.mp (hv hi))
    have ep := P.sign_pad _ hn
    rw [hne,address_pad L p x w P.liveW,← Dictionary.key_pad,← hne,address_pad L p x v P.liveV,
      ← Dictionary.key_pad] at ep
    rw [ep]
    refine Or.inl (not_disjoint_iff.mpr ⟨σ i,mem_image_of_mem _ hi,?_⟩)
    have hf : (base σ I.recd.base).first = σ I.recd.base.first := by
      unfold IRec.first base
      cases I.recd.base.str <;> rfl
    have hend : (base σ I.recd.base).last = σ I.recd.base.last := rfl
    have hwf := wf4_of_records L p x hg1 P.record hI
    have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
    have hlt := hwf.last_le hg1
    simp only [IRec.pad,padIv,ell0,hf,hend,mem_Icc] at hi' ⊢
    change _ ∧ i ≤ I.recd.base.last + L.block.g - 1 at hi'
    change _ ∧ σ i ≤ σ I.recd.base.last + L.block.g - 1
    have ha := (P.window hg1 hI (i := i) (by omega) (by omega)).2.2.1
    have hb := (P.window hg1 hI (i := I.recd.base.last) (by omega) (by omega)).2.2.1
    omega
  · obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hmark
    exact Or.inr (Or.inl (not_disjoint_iff.mpr
      ⟨σ i,hem (mem_image_of_mem _ hi),mem_image_of_mem _ hi'⟩))
  · obtain ⟨r,hr',ht⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hsite)
    refine Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨row σ r,List.mem_map_of_mem (f := row σ) hr',?_⟩)))
    simp only [row,ht,Option.map_some,hes]

theorem Pass.subsets (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : Matches σ q.parts c) : q.neg ∈ D11.subsets L p x w c := by
  classical
  obtain ⟨ha,hlen,hdis⟩ := mem_filter.mp (Contour.record_data p x L v q P.record).2.1
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hlen,?_⟩
  · intro a hmem
    obtain ⟨m,_,rfl⟩ := mem_image.mp (P.sign hmem)
    have hprev := mem_powerset.mp ha hmem
    obtain ⟨n,hn,hk⟩ := mem_image.mp (mem_filter.mp hprev).2
    have hne : D9.address L p x v n = D9.address L p x w m := Subtype.ext hk
    apply (address_banned L p x w c P.liveW m).mpr
    exact P.transfer_ban hr hg n m (hne.symm ▸ hmem) hk hc (mem_filter.mp hn).2
  · intro a ha' b hb' hab
    rw [P.sign_pad a ha',P.sign_pad b hb',Finset.disjoint_image σ.injective]
    exact hdis ha' hb' hab

end Transport

theorem corrections_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Corrections hd Q ε h p x := by
  intro hx v w σ q P c _ hc
  exact P.subsets hx.1 (le_trans (by decide : 2 ≤ 6) (le_max_left _ _)) hc

#print axioms decodeMarks
#print axioms Pass.name_shift
#print axioms Pass.transfer_ban
#print axioms Pass.subsets
#print axioms corrections_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
