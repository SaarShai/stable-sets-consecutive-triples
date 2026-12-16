import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
The algebra of the last-majority proof, §5. A probability table can encode
the joint distribution of finitely many finite-valued measurable functions.
The geometric inputs are named hypotheses, not formalized Haar theory.
-/
namespace Shai.Chain
open Finset

/-- Finite normalized weights. The index type itself need not be finite. -/
structure Weights (ι : Type*) where
  points : Finset ι
  wt : ι → ℝ
  nonneg : ∀ z ∈ points, 0 ≤ wt z
  normed : (∑ z ∈ points, wt z) = 1

namespace Weights
variable {ι : Type*} (P : Weights ι)

def avg (f : ι → ℝ) : ℝ := ∑ z ∈ P.points, P.wt z * f z

theorem mono {f g : ι → ℝ} (h : ∀ z ∈ P.points, f z ≤ g z) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (P.nonneg z hz)

theorem cst (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, P.normed, one_mul]

theorem add (f g : ι → ℝ) :
    P.avg (fun z => f z + g z) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem mul (a : ℝ) (f : ι → ℝ) :
    P.avg (fun z => a * f z) = a * P.avg f := by
  simp only [avg, mul_left_comm _ a, mul_sum]

theorem sumOver {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    P.avg (fun z => ∑ n ∈ s, f n z) = ∑ n ∈ s, P.avg (f n) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

end Weights

variable {ι : Type*}

/-- x,y are the current two signs; u,v are their respective successors.
The last two bounds follow from avoidance at the next level. -/
theorem overlap_step {x y u v w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x+u ≤ w) (hyv : y+v ≤ w)
    (hu : w+u ≤ 1) (hv : w+v ≤ 1)
    (hi : 0 < x → 0 < y → (x+y)+(u+v) ≤ 1) :
    (x+y)+(u+v) ≤ 1 := by
  rcases hx.eq_or_lt with h | h
  · linarith
  rcases hy.eq_or_lt with h' | h'
  · linarith
  exact hi h h'

def Both (x y : ℕ → ι → ℝ) (r : ℕ) (z : ι) := 0 < x r z ∧ 0 < y r z

/-- Conditioned finite averages over the preimages at one level. -/
def Push (P : ℕ → ι → Weights ι) (f : ℕ → ι → ℝ) :=
  ∀ r z, f (r+1) z = (P r z).avg (f r)

/-- No finite bound on the number of lifting levels or the fiber sizes. -/
theorem overlap (P : ℕ → ι → Weights ι) (x y u v w : ℕ → ι → ℝ)
    (px : Push P x) (py : Push P y) (pu : Push P u) (pv : Push P v)
    (base : ∀ z, ¬ Both x y 0 z)
    (disj : ∀ r b, 0 ≤ x r b ∧ 0 ≤ y r b ∧
      x r b + u r b ≤ w r b ∧ y r b + v r b ≤ w r b)
    (avoid : ∀ r z, Both x y (r+1) z → ∀ b ∈ (P r z).points,
      w r b + u r b ≤ 1 ∧ w r b + v r b ≤ 1) :
    ∀ r z, Both x y r z → (x r z + y r z) + (u r z + v r z) ≤ 1 := by
  intro r
  induction r with
  | zero => exact fun z h => (base z h).elim
  | succ r ih =>
    intro z hz
    rw [px r z, py r z, pu r z, pv r z, ← Weights.add, ← Weights.add,
      ← Weights.add, ← (P r z).cst 1]
    apply Weights.mono
    intro b hb
    obtain ⟨hx,hy,hxu,hyv⟩ := disj r b
    obtain ⟨hu,hv⟩ := avoid r z hz b hb
    exact overlap_step hx hy hxu hyv hu hv (fun hx hy => ih b ⟨hx,hy⟩)

def cap (w : ℝ) := min (2*w) 1
def excess (q p : ℝ) := max 0 (2*q-p)

/-- The unpaired positive remainder is charged to a single following term. -/
private theorem pay {a b p : ℝ}
    (h : 0 < 2*a-p → p = 1 ∧ a+b ≤ 1) :
    excess a p + (2*b-p) ≤ excess b p := by
  unfold excess
  rcases le_or_gt (2*a-p) 0 with hn | hp
  · rw [max_eq_left hn, zero_add]
    exact le_max_right _ _
  · have hh := h hp
    rw [max_eq_right hp.le]
    exact (show 2*a-p + (2*b-p) ≤ 0 by linarith [hh.1,hh.2]).trans (le_max_left _ _)

/-- A chain of N=k+1 terms. The displayed sum stops before its last term. -/
theorem cancel (k : ℕ) (q : ℕ → ℝ) (w : ℝ)
    (hw : w ≤ 1) (hk : 0 ≤ q k)
    (hq : ∀ n ≤ k, q n ≤ w)
    (ho : ∀ n < k, 1 < 2*q n → q n + q (n+1) ≤ 1) :
    2*(∑ i ∈ range k, q i) + q k ≤ ((k:ℝ)+1) * cap w := by
  let p := cap w
  have budget (l : ℕ) (hl : l ≤ k) :
      2*(∑ i ∈ range (l+1), q i) ≤ ((l:ℝ)+1)*p + excess (q l) p := by
    induction l with
    | zero =>
      simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, one_mul]
      linarith [show 2*q 0 - p ≤ excess (q 0) p from le_max_right _ _]
    | succ l ih =>
      have hp := pay (a := q l) (b := q (l+1)) (p := p) (by
        intro h
        have hq' := hq l (by omega)
        have hp' : p = 1 := by
          dsimp [p,cap] at h ⊢
          rcases min_choice (2*w) 1 with he | he
          · linarith
          · exact he
        exact ⟨hp', ho l hl (by linarith)⟩)
      rw [sum_range_succ _ (l+1), Nat.cast_succ]
      linarith [ih (by omega)]
  have hl := budget k le_rfl
  rw [sum_range_succ] at hl
  have htail : excess (q k) p ≤ q k := by
    apply max_le
    · exact hk
    · dsimp [p,cap]
      have hq' := hq k le_rfl
      rcases min_choice (2*w) 1 with he | he <;> linarith
  change _ ≤ _ * p
  linarith

/-- A layer on a common grid with 2D times the fraction given by cnt. -/
def cut (cnt : ι → ℕ) (j : ℕ) (z : ι) : ℝ := if j < cnt z then 1 else 0

private theorem layer_point (a D : ℕ) (x : ℝ) (h : (D:ℝ)*(2*x) = (a:ℝ)) :
    (∑ j ∈ range D, if j < a then (1:ℝ) else 0) = (D:ℝ)*cap x := by
  have hf : (range D).filter (fun j => j < a) = range (min a D) := by
    ext i
    simp only [mem_filter, mem_range, lt_min_iff]
    exact and_comm
  rw [sum_boole, hf, card_range, Nat.cast_min, cap, mul_min_of_nonneg _ _ (Nat.cast_nonneg D),
    mul_one, h]

theorem layers (P : Weights ι) (f : ι → ℝ) (cnt : ι → ℕ) (D : ℕ)
    (grid : ∀ z, (D:ℝ)*(2*f z) = (cnt z : ℝ)) :
    (∑ j ∈ range D, P.avg (cut cnt j)) = (D:ℝ)*P.avg (fun z => cap (f z)) := by
  rw [← P.sumOver (range D) (cut cnt), ← P.mul]
  have he : (fun z => ∑ j ∈ range D, cut cnt j z) = (fun z => (D:ℝ)*cap (f z)) :=
    funext fun z => layer_point _ D _ (grid z)
  rw [he]

/-- The case with no opposite majority uses m=0. In the other case m
is the largest majority measure. The layer bounds are geometric inputs. -/
theorem last_majority (P : Weights ι) (g w : ι → ℝ) (a b : ι → ℕ)
    (D : ℕ) (hD : 0 < D) (m η : ℝ)
    (ga : ∀ z, (D:ℝ)*(2*g z) = (a z : ℝ))
    (gb : ∀ z, (D:ℝ)*(2*w z) = (b z : ℝ))
    (hg : ∀ z ∈ P.points, g z ≤ 1)
    (hmeas : η ≤ P.avg g)
    (hmax : P.avg (cut a D) ≤ m)
    (cross : ∀ j < D, m + P.avg (cut a j) + P.avg (cut b (D-1-j)) ≤ 1) :
    P.avg (fun z => cap (w z)) ≤ 1-2*η := by
  have hD' : (0:ℝ) < (D:ℝ) := Nat.cast_pos.mpr hD
  have bound := sum_le_sum (s := range D) (f := fun j =>
    m + P.avg (cut a j) + P.avg (cut b (D-1-j))) (g := fun _ => (1:ℝ))
    (fun j hj => cross j (mem_range.mp hj))
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, sum_range_reflect (fun j => P.avg (cut b j)),
      layers P g a D ga, layers P w b D gb] at bound
  have hm : 2*P.avg g ≤ P.avg (fun z => cap (g z)) + P.avg (cut a D) := by
    rw [← P.mul, ← P.add]
    apply P.mono
    intro z hz
    dsimp [cut, cap]
    split
    · have h := hg z hz
      rcases min_choice (2*g z) 1 with he | he <;> linarith
    · rename_i hn
      have h1 : (a z : ℝ) ≤ (D:ℝ) := Nat.cast_le.mpr (le_of_not_gt hn)
      rw [← ga] at h1
      have h2 : 2*g z ≤ 1 := le_of_mul_le_mul_left (by simpa using h1) hD'
      rw [min_eq_left h2, add_zero]
  have total : m + P.avg (fun z => cap (g z)) + P.avg (fun z => cap (w z)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hD'
    rwa [mul_add, mul_add, mul_one]
  linarith

/-- Integrate the pointwise accounting on the finite joint partition.
The conclusion is (6N-2)η ≤ N, with N = k+1. -/
theorem chain_bound (k : ℕ) (η : ℝ) (P : Weights ι)
    (x y : ℕ → ι → ℝ) (w : ι → ℝ)
    (hw : ∀ z ∈ P.points, w z ≤ 1)
    (hb : ∀ n ≤ k, ∀ z ∈ P.points,
      0 ≤ x n z ∧ 0 ≤ y n z ∧ 2*x n z ≤ 1 ∧ 2*y n z ≤ 1 ∧ x n z + y n z ≤ w z)
    (ho : ∀ n < k, ∀ z ∈ P.points, 0 < x n z → 0 < y n z →
      (x n z + y n z) + (x (n+1) z + y (n+1) z) ≤ 1)
    (hm : ∀ n ≤ k, η ≤ P.avg (x n) ∧ η ≤ P.avg (y n))
    (hc : P.avg (fun z => cap (w z)) ≤ 1 - 2*η) :
    (6*((k:ℝ)+1)-2)*η ≤ (k:ℝ)+1 := by
  let q : ℕ → ι → ℝ := fun n z => x n z + y n z
  have hq (n : ℕ) (hn : n ≤ k) : 2*η ≤ P.avg (q n) := by
    dsimp [q]
    rw [P.add]
    linarith [(hm n hn).1,(hm n hn).2]
  have hs := sum_le_sum (s := range k) (f := fun _ => 2*η)
    (g := fun n => P.avg (q n)) (fun n hn => hq n (mem_range.mp hn).le)
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have main : P.avg (fun z => 2*(∑ n ∈ range k, q n z) + q k z) ≤
      P.avg (fun z => ((k:ℝ)+1)*cap (w z)) := by
    apply P.mono
    intro z hz
    have hlast : 0 ≤ q k z := add_nonneg (hb k le_rfl z hz).1 (hb k le_rfl z hz).2.1
    refine cancel k (fun n => q n z) (w z) (hw z hz) hlast
      (fun n hn => (hb n hn z hz).2.2.2.2) ?_
    intro n hn h
    obtain ⟨_,_,hx,hy,_⟩ := hb n hn.le z hz
    dsimp [q] at h ⊢
    exact ho n hn z hz (by linarith) (by linarith)
  rw [P.add, P.mul, P.sumOver (range k) q, P.mul] at main
  have hi := mul_le_mul_of_nonneg_left hc (add_nonneg (Nat.cast_nonneg k) zero_le_one)
  linarith [hq k le_rfl]

private theorem cut_le (P : Weights ι) (a : ι → ℕ) (j : ℕ) :
    P.avg (cut a j) ≤ 1 := by
  rw [← P.cst 1]
  apply P.mono
  intro z _
  dsimp [cut]
  split <;> simp

private theorem cut_anti (P : Weights ι) (a : ι → ℕ) {j k : ℕ} (h : j ≤ k) :
    P.avg (cut a k) ≤ P.avg (cut a j) := by
  apply P.mono
  intro z _
  dsimp [cut]
  split
  · rename_i he
    rw [if_pos (h.trans_lt he)]
  · split <;> simp

/-- Handle all empty or null layer cases. The last two geometric hypotheses
are needed only when the corresponding layers have positive mass. -/
theorem mass_bound (P : Weights ι) (g w : ι → ℝ) (a b : ι → ℕ)
    (D : ℕ) (hD : 0 < D) (m η : ℝ)
    (ga : ∀ z, (D:ℝ)*(2*g z) = (a z : ℝ))
    (gb : ∀ z, (D:ℝ)*(2*w z) = (b z : ℝ))
    (hg : ∀ z ∈ P.points, g z ≤ 1)
    (hmeas : η ≤ P.avg g)
    (hm : 0 ≤ m) (hmax : P.avg (cut a D) ≤ m)
    (lift : P.avg (cut a 0) ≤ P.avg (cut b 0))
    (maj : 0 < P.avg (cut a D) → m + P.avg (cut a D) + P.avg (cut b 0) ≤ 1)
    (cross : ∀ j < D, 0 < P.avg (cut a j) → 0 < P.avg (cut b (D-1-j)) →
      m + P.avg (cut a j) + P.avg (cut b (D-1-j)) ≤ 1) :
    P.avg (fun z => cap (w z)) ≤ 1-2*η := by
  rcases le_or_gt (P.avg (cut a D)) 0 with he | he
  · apply last_majority P g w a b D hD 0 η ga gb hg hmeas he
    intro j hj
    rcases le_or_gt (P.avg (cut a j)) 0 with hx | hx
    · linarith [cut_le P b (D-1-j)]
    rcases le_or_gt (P.avg (cut b (D-1-j))) 0 with hy | hy
    · linarith [cut_le P a j]
    linarith [cross j hj hx hy]
  · apply last_majority P g w a b D hD m η ga gb hg hmeas hmax
    intro j hj
    have hx := he.trans_le (cut_anti P a hj.le)
    rcases le_or_gt (P.avg (cut b (D-1-j))) 0 with hy | hy
    · linarith [cut_anti P a (Nat.zero_le j), maj he]
    exact cross j hj hx hy

/-- Limit in N, expressed without division by the integer chain length. -/
theorem sixth {η : ℝ}
    (h : ∀ k : ℕ, (6*((k:ℝ)+1)-2)*η ≤ (k:ℝ)+1) : η ≤ 1/6 := by
  by_contra! he
  have hpos : 0 < 6*η-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*η)/(6*η-1))
  have hl := (div_lt_iff₀ hpos).mp hk
  linarith [h k]

#print axioms overlap
#print axioms cancel
#print axioms last_majority
#print axioms mass_bound
#print axioms chain_bound
#print axioms sixth
end Shai.Chain
