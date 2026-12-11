import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace PC005395

def SupportEdge {S T : Type*} (support : S → T → Prop) : S ⊕ T → S ⊕ T → Prop
  | .inl s, .inr t => support s t
  | _, _ => False

/-- Matching conditional laws on each supported pair factor through its component. -/
theorem conditionalLaws_factor {S T Law : Type*} (support : S → T → Prop)
    (left : S → Law) (right : T → Law)
    (agree : ∀ s t, support s t → left s = right t) :
    ∃ common : Quot (SupportEdge support) → Law,
      (∀ s, common (Quot.mk _ (.inl s)) = left s) ∧
      (∀ t, common (Quot.mk _ (.inr t)) = right t) := by
  refine ⟨Quot.lift (Sum.elim left right) ?_, fun _ => rfl, fun _ => rfl⟩
  intro x y edge
  cases x <;> cases y
  · exact False.elim edge
  · exact agree _ _ edge
  · exact False.elim edge
  · exact False.elim edge

/-- If every pair of marginal values occurs, edgewise conditional-law agreement forces constancy. -/
theorem conditionalLaw_constant {B C E Law : Type*} (support : B → C → E → Prop)
    (left : B → Law) (right : C → Law) (c₀ : C)
    (full : ∀ b c, ∃ e, support b c e)
    (agree : ∀ b c e, support b c e → left b = right c) :
    ∀ b b', left b = left b' := by
  intro b b'
  obtain ⟨e, he⟩ := full b c₀
  obtain ⟨e', he'⟩ := full b' c₀
  exact (agree b c₀ e he).trans (agree b' c₀ e' he').symm

#print axioms PC005395.conditionalLaws_factor
#print axioms PC005395.conditionalLaw_constant

/- The bit masks 1, 2, 4, 8, 16 label A, B, C, D, E.
   Mask 32 labels the common-information variable G. -/

theorem ray333_contradiction (H : ℕ → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (s1 : 0 ≤ H 63 - H 31)
    (s2 : 0 ≤ H 33 + H 48 - H 49 - H 32)
    (s3 : 0 ≤ H 3 + H 34 - H 35 - H 2)
    (s4 : 0 ≤ H 13 + H 44 - H 45 - H 12)
    (s5 : 0 ≤ H 35 + H 37 - H 39 - H 33)
    (s6 : 0 ≤ H 31 + H 61 - H 63 - H 29)
    (s7 : 0 ≤ H 21 + H 49 - H 53 - H 17)
    (s8 : 0 ≤ H 45 + H 53 - H 61 - H 37)
    (s9 : 0 ≤ H 15 + H 39 - H 47 - H 7)
    (s10 : 0 ≤ H 30 + H 46 - H 62 - H 14)
    (s11 : 0 ≤ H 31 + H 47 - H 63 - H 15)
    (e1 : H 3 = 5 * scale)
    (e2 : H 17 = 5 * scale)
    (e3 : H 7 = 6 * scale)
    (e4 : H 13 = 5 * scale)
    (e5 : H 21 = 5 * scale)
    (e6 : H 14 = 5 * scale)
    (e7 : H 29 = 6 * scale)
    (e8 : H 30 = 6 * scale)
    (e9 : H 34 - H 2 = 0)
    (e10 : H 44 - H 12 = 0)
    (e11 : H 48 + H 46 - H 62 - H 32 = 0) : False := by
  linarith only [hscale, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

#print axioms PC005395.ray333_contradiction

theorem ray419_contradiction (H : ℕ → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (s1 : 0 ≤ H 63 - H 31)
    (s2 : 0 ≤ H 35 + H 42 - H 43 - H 34)
    (s3 : 0 ≤ H 37 + H 44 - H 45 - H 36)
    (s4 : 0 ≤ H 31 + H 62 - H 63 - H 30)
    (s5 : 0 ≤ H 34 + H 36 - H 38 - H 32)
    (s6 : 0 ≤ H 43 + H 57 - H 59 - H 41)
    (s7 : 0 ≤ H 46 + H 60 - H 62 - H 44)
    (s8 : 0 ≤ H 3 + H 33 - H 35 - H 1)
    (s9 : 0 ≤ H 11 + H 41 - H 43 - H 9)
    (s10 : 0 ≤ H 26 + H 56 - H 58 - H 24)
    (s11 : 0 ≤ H 45 + H 57 - H 61 - H 41)
    (s12 : 0 ≤ H 46 + H 58 - H 62 - H 42)
    (s13 : 0 ≤ H 5 + H 33 - H 37 - H 1)
    (s14 : 0 ≤ H 15 + H 43 - H 47 - H 11)
    (s15 : 0 ≤ H 28 + H 56 - H 60 - H 24)
    (s16 : 0 ≤ H 14 + H 38 - H 46 - H 6)
    (s17 : 0 ≤ H 31 + H 47 - H 63 - H 15)
    (e1 : H 3 = 6 * scale)
    (e2 : H 5 = 6 * scale)
    (e3 : H 9 = 6 * scale)
    (e4 : H 6 = 6 * scale)
    (e5 : H 14 = 7 * scale)
    (e6 : H 26 = 6 * scale)
    (e7 : H 28 = 6 * scale)
    (e8 : H 30 = 8 * scale)
    (e9 : H 33 - H 1 = 0)
    (e10 : H 56 - H 24 = 0)
    (e11 : H 34 + H 57 - H 59 - H 32 = 0)
    (e12 : H 36 + H 57 - H 61 - H 32 = 0) : False := by
  linarith only [hscale, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    s15, s16, s17, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

#print axioms PC005395.ray419_contradiction

theorem ray612_contradiction (H : ℕ → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (s1 : 0 ≤ H 63 - H 31)
    (s2 : 0 ≤ H 37 + H 38 - H 39 - H 36)
    (s3 : 0 ≤ H 41 + H 42 - H 43 - H 40)
    (s4 : 0 ≤ H 31 + H 62 - H 63 - H 30)
    (s5 : 0 ≤ H 14 + H 44 - H 46 - H 12)
    (s6 : 0 ≤ H 36 + H 40 - H 44 - H 32)
    (s7 : 0 ≤ H 39 + H 51 - H 55 - H 35)
    (s8 : 0 ≤ H 46 + H 58 - H 62 - H 42)
    (s9 : 0 ≤ H 5 + H 33 - H 37 - H 1)
    (s10 : 0 ≤ H 7 + H 35 - H 39 - H 3)
    (s11 : 0 ≤ H 22 + H 50 - H 54 - H 18)
    (s12 : 0 ≤ H 43 + H 51 - H 59 - H 35)
    (s13 : 0 ≤ H 46 + H 54 - H 62 - H 38)
    (s14 : 0 ≤ H 9 + H 33 - H 41 - H 1)
    (s15 : 0 ≤ H 26 + H 50 - H 58 - H 18)
    (s16 : 0 ≤ H 31 + H 55 - H 63 - H 23)
    (s17 : 0 ≤ H 23 + H 39 - H 55 - H 7)
    (e1 : H 3 = 5 * scale)
    (e2 : H 5 = 4 * scale)
    (e3 : H 9 = 4 * scale)
    (e4 : H 12 = 4 * scale)
    (e5 : H 14 = 5 * scale)
    (e6 : H 22 = 5 * scale)
    (e7 : H 26 = 5 * scale)
    (e8 : H 30 = 6 * scale)
    (e9 : H 33 - H 1 = 0)
    (e10 : H 50 - H 18 = 0)
    (e11 : H 36 + H 51 - H 55 - H 32 = 0)
    (e12 : H 40 + H 51 - H 59 - H 32 = 0) : False := by
  linarith only [hscale, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    s15, s16, s17, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

#print axioms PC005395.ray612_contradiction

theorem ray874_contradiction (H : ℕ → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (s1 : 0 ≤ H 63 - H 31)
    (s2 : 0 ≤ H 35 + H 42 - H 43 - H 34)
    (s3 : 0 ≤ H 37 + H 44 - H 45 - H 36)
    (s4 : 0 ≤ H 45 + H 60 - H 61 - H 44)
    (s5 : 0 ≤ H 31 + H 62 - H 63 - H 30)
    (s6 : 0 ≤ H 34 + H 36 - H 38 - H 32)
    (s7 : 0 ≤ H 31 + H 61 - H 63 - H 29)
    (s8 : 0 ≤ H 5 + H 33 - H 37 - H 1)
    (s9 : 0 ≤ H 28 + H 56 - H 60 - H 24)
    (s10 : 0 ≤ H 40 + H 48 - H 56 - H 32)
    (s11 : 0 ≤ H 10 + H 34 - H 42 - H 2)
    (s12 : 0 ≤ H 14 + H 38 - H 46 - H 6)
    (s13 : 0 ≤ H 19 + H 35 - H 51 - H 3)
    (s14 : 0 ≤ H 30 + H 46 - H 62 - H 14)
    (e1 : H 3 = 5 * scale)
    (e2 : H 5 = 5 * scale)
    (e3 : H 6 = 6 * scale)
    (e4 : H 10 = 4 * scale)
    (e5 : H 24 = 4 * scale)
    (e6 : H 19 = 6 * scale)
    (e7 : H 28 = 5 * scale)
    (e8 : H 29 = 6 * scale)
    (e9 : H 33 - H 1 = 0)
    (e10 : H 34 - H 2 = 0)
    (e11 : H 40 + H 35 - H 43 - H 32 = 0)
    (e12 : H 48 + H 35 - H 51 - H 32 = 0) : False := by
  linarith only [hscale, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
    s14, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

#print axioms PC005395.ray874_contradiction

end PC005395
