import CritFPTAS.ConcreteCDefs

/-!
# ConcreteC node `i4At_of_site` (proof, sorry-free)

`SCShortFinal.lean:243` (`i4_dist`), `SCShortDefs.lean:75, 892` (`armOf`, `I4Stmt`),
`SCPhi2Filter.lean:111` (`I4At`), `Mathlib.Combinatorics.SimpleGraph.Walk.Basic` (`ofSupport`).
-/

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

variable {V : Type} [DecidableEq V]

private lemma mapM_id_eq_some {α : Type*} :
    ∀ {l : List (Option α)} {vs : List α}, l.mapM id = some vs → l = vs.map some
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | none :: _, _, h => by simp [List.mapM_cons] at h
  | some _ :: xs, _, h => by
    simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some] at h
    cases hxs : xs.mapM id with
    | none => simp [hxs] at h
    | some _ =>
      simp only [hxs, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [List.map_cons, mapM_id_eq_some hxs]

/-- Proof of the node `i4At_of_site` (`SCShortFinal.lean:243`, `SCPhi2Filter.lean:111`). -/
theorem i4At_of_site_proof {n : ℕ} (hn : 2 ≤ n + 1) (K : PhiConst2) (hK : K.Ok) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (X : FGeom V) (geo : V → V → List V)
    (hgeo : SCShort.IsGeoMap X.G geo) (i o : ℕ) (T0 : Probe2Layout.PTree n)
    (Rl : SC.Proj.Realize X.G (X.v i) T0) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (θ : SC.Proj.Pos n → ℝ) (hθ : SCShort.ThOK θ) (hm : SCShort.MultOK Ostar mult)
    (s : SC.Proj.Pos n) (ws : V) (g : ℕ) (off : Prop)
    (hG : SCShort.GenuineSiteGeom X.G X.v geo K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 i o T0
      Rl Ostar mult θ lam s ws g off)
    (L : List V) (hL : SCShort.armOf (X.v i) Rl.lab s = some L) :
    ∀ w', L.getLast? = some w' → X.I4At K.deltaZ1 K.CZ o w' (L.length - 1) := by
  intro w' hlast κ hκ hhead hκlast
  obtain ⟨_, _, _, _, hs_lab, _, hreach_s, _, _, _⟩ := hG.hpiece
  unfold SCShort.armOf at hL
  dsimp only at hL
  cases hmap : ((List.range (s.length + 1)).map (fun k => Rl.lab (s.take k))).mapM id with
  | none => simp [hmap] at hL
  | some vs =>
    simp only [hmap, Option.some.injEq] at hL
    subst hL
    have hvs : (List.range (s.length + 1)).map (fun k => Rl.lab (s.take k)) = vs.map some :=
      mapM_id_eq_some hmap
    have hvslen : vs.length = s.length + 1 := by
      have hlen := congrArg List.length hvs
      simp only [List.length_map, List.length_range] at hlen
      omega
    have hvs_last : vs[s.length]? = some w' := by
      rw [List.getLast?_eq_getElem?] at hlast
      simpa [hvslen] using hlast
    have hw' : w' = ws := by
      have hget := congrArg (fun l => l[s.length]?) hvs
      rw [List.getElem?_map, List.getElem?_range (Nat.lt_succ_self s.length), Option.map_some,
        List.take_length, hs_lab, List.getElem?_map, hvs_last, Option.map_some] at hget
      exact (Option.some.inj (Option.some.inj hget)).symm
    have hfin : X.G.edist ws (X.v o) ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach_s
    set ds : ℕ := (X.G.edist ws (X.v o)).toNat
    have hds : X.G.edist ws (X.v o) = (ds : ℕ∞) := (ENat.natCast_toNat hfin).symm
    have hi4 : K.deltaZ1 * ((s.length + 1 : ℕ) : ℝ) - K.CZ ≤ (ds : ℝ) :=
      SCShort.i4_dist n K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 lam
        hn hK.2.1 hK.2.2.1 hK.param hlam0 hlam1 X.G X.v geo hgeo i o T0 Rl Ostar mult θ
        hθ hm s ws g off hG ds hds
    have hκh : κ.head hκ.1 = X.v o :=
      Option.some.inj ((List.head?_eq_some_head hκ.1).symm.trans hhead)
    have hκl : κ.getLast hκ.1 = ws :=
      (Option.some.inj ((List.getLast?_eq_some_getLast hκ.1).symm.trans hκlast)).trans hw'
    have hed : X.G.edist (X.v o) ws ≤ ((κ.length - 1 : ℕ) : ℕ∞) := by
      have hle := SimpleGraph.edist_le (SimpleGraph.Walk.ofSupport κ hκ.1 hκ.2)
      rw [SimpleGraph.Walk.length_ofSupport, hκh, hκl] at hle
      exact hle
    have hds_le : ds ≤ κ.length - 1 := by
      rw [X.G.edist_comm, hds] at hed
      exact_mod_cast hed
    have hds_real : (ds : ℝ) ≤ ((κ.length - 1 : ℕ) : ℝ) := by exact_mod_cast hds_le
    simpa [hvslen] using hi4.trans hds_real

end CritFPTAS.ConcreteC.N
