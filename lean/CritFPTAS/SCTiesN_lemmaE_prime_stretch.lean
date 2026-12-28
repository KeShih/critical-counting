import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `lemmaE_prime_stretch` (`cover.md:23,28,32,62`, `geometry.md:93`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open CritFPTAS.Probe2A2

/-- Lemma E′: every intra-word arrow is a stretch hit on the first carrier at depth 0 (`cover.md:23,28,32,62`, `geometry.md:93`). -/
theorem lemmaE_prime_stretch_proof : LemmaEPrimeStmt := by
  intro Row Word SetId A hconv
  have h1 : ∀ {a b : Row}, A.word a = A.word b → A.edge a b →
      A.out a = .demand (.stretch (A.word b)) b ∧ b = A.carrier (A.word b) := by
    intro a b hw he
    rcases he with ⟨t, ht⟩ | ht
    · cases t with
      | set s =>
          have hland := hconv.land a s b ht
          have hc2 := hconv.c2 a s b ht
          exact absurd (hconv.c1 s (A.ownSet a) (by rw [← hland, hconv.own a, hw])) hc2
      | stretch w =>
          have hb := hconv.c3 a w b ht
          have hwb : A.word b = w := by rw [hb]; exact hconv.carrierWord w
          rw [hwb]
          exact ⟨ht, hb⟩
    · exact absurd hw.symm (hconv.c4 a b ht)
  refine ⟨h1, ?_, ?_⟩
  · intro depth hsz a b hw he
    exact hsz a (A.word b) b (h1 hw he).1
  · intro a b hw hm
    exact hconv.c4 a b hm hw.symm

end CritFPTAS.SCTies.N
