import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.SmallGrowth

/-! V121: the anchor multiplication and translated-output separation
arguments, with explicit finite boxes and annular error hypotheses.
The construction of the actual four ranges and the full slab cover
from real progression data is still required. -/
namespace OpenAI086

/-- An anchor and a local point give an injective packing of their
sumset when the same-anchor and different-anchor collisions are excluded.
This is the step that removes the third factor of M in the slab count. -/
theorem v121_anchor_packing {G : Type*} [Add G] (A P T : Finset G)
    (near : G → G → Prop) (hrefl : ∀ x, near x x)
    (hwithin : ∀ a ∈ A, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ near (a+p) (a+q))
    (hacross : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p ∈ P, ∀ q ∈ P, ¬ near (a+p) (b+q))
    (hsub : v120Sumset A P ⊆ T) :
    A.card * P.card ≤ T.card := by
  classical
  have hi : Set.InjOn (fun x : G × G => x.1+x.2) (↑(A.product P) : Set (G × G)) := by
    intro x hx y hy he
    have hx' := Finset.mem_product.mp (show x ∈ A.product P from hx)
    have hy' := Finset.mem_product.mp (show y ∈ A.product P from hy)
    have hnear : near (x.1+x.2) (y.1+y.2) := by rw [he]; exact hrefl _
    have ha : x.1 = y.1 := by
      by_contra hn
      exact hacross _ hx'.1 _ hy'.1 hn _ hx'.2 _ hy'.2 hnear
    have hp : x.2 = y.2 := by
      by_contra hn
      apply hwithin _ hx'.1 _ hx'.2 _ hy'.2 hn
      simpa only [ha] using hnear
    exact Prod.ext ha hp
  have hc : (v120Sumset A P).card = (A.product P).card := Finset.card_image_iff.mpr hi
  rw [Finset.card_product] at hc
  rw [← hc]
  exact Finset.card_le_card hsub

/-- If one of two second-range scales dominates all three other
annular residuals, its translated-output residual stays in the annulus. -/
theorem v121_annular_difference (a b c e μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (ha : μ*R ≤ a) (ha' : a ≤ ν*R)
    (hsmall : |b|+|c|+|e| ≤ μ*R/10) :
    9*μ*R/10 ≤ |a-b+c-e| ∧ |a-b+c-e| ≤ 2*ν*R := by
  have hb := abs_le.mp (show |b| ≤ μ*R/10 by linarith [abs_nonneg c,abs_nonneg e])
  have hc := abs_le.mp (show |c| ≤ μ*R/10 by linarith [abs_nonneg b,abs_nonneg e])
  have he := abs_le.mp (show |e| ≤ μ*R/10 by linarith [abs_nonneg b,abs_nonneg c])
  have herr : |(-b)+c-e| ≤ μ*R/10 := by
    calc
      _ ≤ |(-b)+c|+|e| := v24_abs_sub_le _ _
      _ ≤ |b|+|c|+|e| := by linarith [abs_add_le (-b) c, abs_neg b]
      _ ≤ _ := hsmall
  have hr := abs_le.mp herr
  have hpos : 0 ≤ a-b+c-e := by nlinarith only [ha,hr.1,mul_pos hμ hR]
  rw [abs_of_nonneg hpos]
  constructor <;> nlinarith only [ha,ha',hr.1,hr.2,mul_nonneg (sub_nonneg.mpr hν) hR.le, mul_pos hμ hR]

/-- The largest annular witness may be negative. Its modulus, not its
sign, dominates the three smaller residuals. -/
theorem v203_abs_annular_difference (a b c e μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (ha : μ*R ≤ |a|) (ha' : |a| ≤ ν*R)
    (hsmall : |b|+|c|+|e| ≤ μ*R/10) :
    9*μ*R/10 ≤ |a-b+c-e| ∧ |a-b+c-e| ≤ 2*ν*R := by
  have herr : |(-b)+c-e| ≤ μ*R/10 := by
    calc
      _ ≤ |(-b)+c|+|e| := v24_abs_sub_le _ _
      _ ≤ |b|+|c|+|e| := by linarith [abs_add_le (-b) c,abs_neg b]
      _ ≤ _ := hsmall
  have hupper := abs_add_le a ((-b)+c-e)
  rw [show a+((-b)+c-e)=a-b+c-e by ring] at hupper
  have hlower := v24_abs_sub_le (a-b+c-e) ((-b)+c-e)
  rw [show (a-b+c-e)-((-b)+c-e)=a by ring] at hlower
  constructor <;> nlinarith only [ha,ha',herr,hupper,hlower,
    mul_nonneg (sub_nonneg.mpr hν) hR.le,mul_pos hμ hR]

/-- Use the actual pure-horizontal gap of Lemma 9.1 to rule out a
collision. The error from the candidate cover box must be at most
μR/10, and the combined integer shift must fit the reserve Q. -/
theorem v121_gap_excludes_collision {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres) (s : ℤ) (hs : s ∈ D.scales)
    (hocc : (D.tuples s).Nonempty) (res err : ℝ) (n : Fin d → ℤ)
    (hn : v116ShiftBound n D.Q)
    (hlo : 9*D.μ*D.radius s/10 ≤ |res|) (hhi : |res| ≤ 2*D.ν*D.radius s)
    (herr : |err| ≤ D.μ*D.radius s/10)
    (he : res = v116Shift n D.zeta + err) : False := by
  have hr : 0 < D.radius s := by
    unfold V116ProgressionData.radius
    have h := H.radius_pos
    positivity
  have hμν : D.μ ≤ D.ν := H.mu_le.trans H.nu_ge
  have h1 : |res| ≤ |v116Shift n D.zeta|+|err| := by rw [he]; exact abs_add_le _ _
  have h2 : |v116Shift n D.zeta| ≤ |res|+|err| := by
    rw [show v116Shift n D.zeta = res-err by linarith]
    exact v24_abs_sub_le _ _
  apply H.pure_shift_gap s hs hocc n hn
  constructor <;> nlinarith only [hlo,hhi,herr,h1,h2,mul_pos H.mu_pos hr,
    mul_nonneg (sub_nonneg.mpr hμν) hr.le]

/-- The exact finite counting step: assign each indexed output to a
cover box containing it, and use separation to prove injectivity.
The assignment is a premise; the slab cover must be constructed. -/
theorem v121_box_count {A B K : Type*} (T : Finset A) (F : Finset B) (Boxes : Finset K)
    (box : A × B → K) (hbox : ∀ a ∈ T, ∀ b ∈ F, box (a,b) ∈ Boxes)
    (hsep : ∀ a ∈ T, ∀ b ∈ F, ∀ c ∈ T, ∀ e ∈ F, box (a,b) = box (c,e) → a = c ∧ b = e) :
    T.card*F.card ≤ Boxes.card := by
  classical
  have hi : Set.InjOn box (↑(T.product F) : Set (A × B)) := by
    intro x hx y hy he
    have hx' := Finset.mem_product.mp (show x ∈ T.product F from hx)
    have hy' := Finset.mem_product.mp (show y ∈ T.product F from hy)
    obtain ⟨h1,h2⟩ := hsep x.1 hx'.1 x.2 hx'.2 y.1 hy'.1 y.2 hy'.2 he
    exact Prod.ext h1 h2
  have hs : (T.product F).image box ⊆ Boxes := by
    intro k hk
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hk
    exact hbox a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_iff.mpr hi,Finset.card_product] at hc
  exact hc

/-- Combine the two global sumset cover sizes and the local third-box
bound, once the cover boxes have actually been counted. -/
theorem v121_slab_budget (r L ρ M C : ℝ) (A B K : ℕ)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hρ : 0 < ρ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : (A:ℝ) ≤ r^2*M) (hB : (B:ℝ) ≤ r^2*M)
    (hK : (K:ℝ) ≤ C*r^3*L/ρ) :
    (A:ℝ)*B*K ≤ C*r^7*(L/ρ)*M^2 := by
  calc
    _ ≤ (r^2*M)*(r^2*M)*(C*r^3*L/ρ) := by
      exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) hK (by positivity) (by positivity)
    _ = _ := by ring

end OpenAI086
