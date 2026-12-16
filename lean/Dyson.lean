import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Nat.Prime.Basic

/-!
Finite sumset obstruction in §5.
A proof by the Dyson transform. No measure theory or analytic hypotheses.
A finite set is represented by a Finset. All sizes are cardinalities.
-/

open scoped Pointwise
open Finset

namespace Shai.Dyson

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private def periodSet (A : Finset G) : Finset G := univ.filter (fun t =>
  ∀ x, x ∈ A ↔ x + t ∈ A)

private theorem period_iff (A : Finset G) (t : G) :
    t ∈ periodSet A ↔ ∀ x, x ∈ A ↔ x + t ∈ A := by
  simp [periodSet]

private theorem has_zero (A : Finset G) : (0 : G) ∈ periodSet A := by
  simp [period_iff]

private theorem shift (A : Finset G) {t : G} (ht : t ∈ periodSet A) (u : G) :
    u ∈ periodSet A ↔ u + t ∈ periodSet A := by
  rw [period_iff, period_iff]
  apply forall_congr'
  intro x
  rw [← add_assoc, ← (period_iff A t).mp ht (x + u)]

/-- Count by removing one orbit at a time. -/
private theorem tile (A S : Finset G)
    (hi : ∀ t ∈ periodSet A, ∀ x, x ∈ S ↔ x + t ∈ S) :
    #(periodSet A) ∣ #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x, hx⟩ := h
      let C := ({x} : Finset G) + periodSet A
      have hC : C ⊆ S := by
        intro z hz
        obtain ⟨y, hy, t, ht, rfl⟩ := mem_add.mp hz
        rw [mem_singleton.mp hy]
        exact (hi t ht x).mp hx
      have hne : C.Nonempty := ⟨x + 0, add_mem_add (mem_singleton_self x) (has_zero A)⟩
      have hc (z : G) : z ∈ C ↔ z - x ∈ periodSet A := by
        constructor
        · intro hz
          obtain ⟨y, hy, u, hu, rfl⟩ := mem_add.mp hz
          rw [mem_singleton.mp hy, add_comm, add_sub_cancel_right]
          exact hu
        · intro hz
          exact mem_add.mpr ⟨x, mem_singleton_self x, z-x, hz, add_sub_cancel _ _⟩
      have hrest : #(periodSet A) ∣ #(S \ C) := by
        apply ih _ (sdiff_ssubset hC hne)
        intro t ht z
        rw [mem_sdiff, mem_sdiff, hc, hc, hi t ht z, add_sub_right_comm, ← shift A ht]
      rw [← card_sdiff_add_card_eq_card hC, show #C = #(periodSet A) from card_singleton_add _ _]
      exact dvd_add hrest (dvd_refl _)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact dvd_zero _

private theorem next_multiple {a d n : ℕ} (hp : 0 < a)
    (ha : d ∣ a) (hn : d ∣ 2 ^ n) (hlt : 2 * a < 2 ^ n) :
    2 * (a + d) ≤ 2 ^ n := by
  cases n with
  | zero => simp at hlt; omega
  | succ n =>
    rw [pow_succ] at hlt ⊢
    obtain ⟨k, hk, hkd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
    have hda := Nat.le_of_dvd hp ha
    have hkn : k ≤ n := by
      by_contra! h
      have he : k = n + 1 := by omega
      rw [he, pow_succ] at hkd
      omega
    have hd : d ∣ 2 ^ n := hkd.symm ▸ Nat.pow_dvd_pow 2 hkn
    obtain ⟨m, hm⟩ := ha
    obtain ⟨l, hl⟩ := hd
    have hml : m < l := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [← hm, ← hl]
      omega
    have hle := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hml)
    rw [Nat.mul_succ, ← hm, ← hl] at hle
    omega

/-- Exceptional case in which every translate of B meeting A is contained in A. -/
private theorem terminal (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty)
    {n : ℕ} (hg : Fintype.card G = 2 ^ n)
    (h : 2 * #(A + B) < Fintype.card G)
    (hc : ∀ t : G, (A ∩ (B + {t})).Nonempty → B + {t} ⊆ A) :
    2 * (#A + #B) ≤ Fintype.card G := by
  obtain ⟨y, hy⟩ := hb
  have ht (x u v : G) (hx : x ∈ A) (hu : u ∈ B) (hv : v ∈ B) : x + (u-v) ∈ A := by
    have hx' : x ∈ B + {x - v} :=
      mem_add.mpr ⟨v, hv, x-v, mem_singleton_self _, add_sub_cancel _ _⟩
    apply hc (x - v) ⟨x, mem_inter.mpr ⟨hx, hx'⟩⟩
    exact mem_add.mpr ⟨u, hu, x-v, mem_singleton_self _, by rw [← add_sub_assoc, add_comm u, add_sub_assoc]⟩
  have hbp : #B ≤ #(periodSet A) := by
    apply card_le_card_of_injOn (fun u => u - y)
    · intro u hu
      change u - y ∈ periodSet A
      rw [period_iff]
      intro x
      refine ⟨fun hx => ht x u y hx hu hy, ?_⟩
      intro hx
      have hx' := ht _ y u hx hy hu
      rwa [add_assoc, sub_add_sub_cancel, sub_self, add_zero] at hx'
    · intro u _ v _ huv
      exact sub_left_inj.mp huv
  have hAa : #A ≤ #(A+B) := by
    have hs := card_le_card (add_subset_add_left (s := A) (singleton_subset_iff.mpr hy))
    rwa [card_add_singleton] at hs
  have hpa := tile A A (fun t => (period_iff A t).mp)
  have hpg := tile A univ (fun _ _ _ => by simp)
  rw [card_univ, hg] at hpg
  rw [hg] at h ⊢
  have h' := next_multiple (card_pos.mpr ha) hpa hpg (by omega)
  omega

/-- If a sumset has strictly less than half of a finite abelian 2-group,
the two nonempty summands together have at most half of its cardinality. -/
theorem half_sumset {n : ℕ} (hg : Fintype.card G = 2 ^ n)
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : 2 * #(A + B) < Fintype.card G) :
    2 * (#A + #B) ≤ Fintype.card G := by
  induction hk : #B using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    by_cases hc : ∀ t : G, (A ∩ (B + {t})).Nonempty → B + {t} ⊆ A
    · rw [← hk]
      exact terminal A B ha hb hg h hc
    push Not at hc
    obtain ⟨t, ht, hbad⟩ := hc
    let C := B + {t}
    have hC : #C = #B := card_add_singleton _ _
    have hs : A ∩ C ⊂ C := by
      refine ssubset_def.mpr ⟨inter_subset_right, ?_⟩
      intro he
      exact hbad (Subset.trans he inter_subset_left)
    have hsize : #(A ∩ C) < k := by rw [← hk, ← hC]; exact card_lt_card hs
    have hh : (A ∪ C) + (A ∩ C) ⊆ A + C := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
      rcases mem_union.mp hu with hu | hu
      · exact add_mem_add hu (mem_inter.mp hv).2
      · rw [add_comm u]
        exact add_mem_add (mem_inter.mp hv).1 hu
    have hc' : #(A + C) = #(A + B) := by
      change #(A + (B + {t})) = _
      rw [← add_assoc, card_add_singleton]
    have hsmall := card_le_card hh
    rw [hc'] at hsmall
    have hup : (A ∪ C).Nonempty := ha.mono subset_union_left
    have he := ih _ hsize (A ∪ C) (A ∩ C) hup ht (by omega) rfl
    rwa [card_union_add_card_inter, hC, hk] at he

private theorem avoiding {n : ℕ} (hg : Fintype.card G = 2 ^ n)
    {A B C : Finset G} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : ∀ x ∈ A, ∀ y ∈ B, x + y ∉ C) :
    #A + #C ≤ Fintype.card G ∧ #B + #C ≤ Fintype.card G ∧
    (Fintype.card G < 2 * #C → 2 * (#A + #B) ≤ Fintype.card G) := by
  have hs : Disjoint (A + B) C := by
    rw [disjoint_left]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    exact hd x hx y hy
  have hcard := card_le_univ ((A+B) ∪ C)
  rw [card_union_of_disjoint hs] at hcard
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have h1 := card_le_card (add_subset_add_left (s := A) (singleton_subset_iff.mpr hy))
  have h2 := card_le_card (Finset.add_subset_add (singleton_subset_iff.mpr hx) (Subset.refl B))
  rw [card_add_singleton] at h1
  rw [card_singleton_add] at h2
  refine ⟨by omega, by omega, ?_⟩
  intro hc
  exact half_sumset hg A B ⟨x,hx⟩ ⟨y,hy⟩ (by omega)

/-- All three directions of the fiber bound. Strict majority in any one
slot forces the other two slots to have combined density at most one half. -/
theorem fiber_three {n : ℕ} (hg : Fintype.card G = 2 ^ n)
    (A B C : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hd : ∀ x ∈ A, ∀ y ∈ B, x + y ∉ C) :
    #A + #C ≤ Fintype.card G ∧ #B + #C ≤ Fintype.card G ∧
    #A + #B ≤ Fintype.card G ∧
    (Fintype.card G < 2 * #C → 2 * (#A + #B) ≤ Fintype.card G) ∧
    (Fintype.card G < 2 * #A → 2 * (#C + #B) ≤ Fintype.card G) ∧
    (Fintype.card G < 2 * #B → 2 * (#C + #A) ≤ Fintype.card G) := by
  have hp := avoiding hg ha hb hd
  have hu : ∀ z ∈ C, ∀ t ∈ -B, z + t ∉ A := by
    intro z hz t ht he
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp ht
    exact hd _ he _ hy (by simpa using hz)
  have hv : ∀ z ∈ C, ∀ t ∈ -A, z + t ∉ B := by
    intro z hz t ht he
    obtain ⟨x, hx, rfl⟩ := mem_neg.mp ht
    exact hd _ hx _ he (by rw [add_comm x]; simpa using hz)
  have hq := avoiding hg hc hb.neg hu
  have hr := avoiding hg hc ha.neg hv
  rw [card_neg] at hq hr
  exact ⟨hp.1, hp.2.1, hr.2.1, hp.2.2, hq.2.2, hr.2.2⟩

#print axioms half_sumset
#print axioms fiber_three

end Shai.Dyson
