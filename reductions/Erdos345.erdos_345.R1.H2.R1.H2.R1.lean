import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1

/-! Following the disjoint group construction and the 128-set interval theorem of
Howe, Huffman, Kohlmeyer and Kruer (Ghuffy1/erdos345, commit 78012848).
The cardinality and diameter parameters are shared by the groups. -/
open Finset Filter
namespace OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1

/-- Lev's interval bound for a sum of 128 dense primitive sets. -/
def H1 : Prop := ∀ (A : Fin 128 → Finset ℕ) (n l : ℕ), 2 ≤ n →
    (∀ j, n ≤ (A j).card) → (∀ j, 0 ∈ A j) →
    (∀ (j : Fin 128) (d r : ℕ), (∀ v ∈ A j, v % d = r % d) → d = 1) →
    (∀ j, A j ⊆ Icc 0 l) → l ≤ 33 * (n - 2) + 1 →
    ∃ a : ℕ, ∀ t ≤ 128 * (n - 1), ∃ f : Fin 128 → ℕ,
      (∀ j, f j ∈ A j) ∧ ∑ j, f j = a + t

/-- The cosine input supplies disjoint groups with dense primitive sets of power sums. -/
def H2 : Prop := (∀ J : ℕ, 0 < J → ∃ (w : ℕ → ℕ) (b : ℝ),
    AntitoneOn w (Set.Iio J) ∧ (∑ i ∈ range J, w i) = J ∧
    (∀ θ : ℝ, 0 ≤ b + ∑ i ∈ range J, (w i : ℝ)*Real.cos (((i+1:ℕ):ℝ)*θ)) ∧
    b ≤ (2:ℝ)^32*(1+Real.log (J:ℝ))^5) →
    ∀ᶠ Y : ℕ in atTop, ∃ k N n l : ℕ, ∃ B A : Fin 128 → Finset ℕ,
    Y ≤ k ∧ k ≤ 2*Y ∧ 0 < k ∧ 2*k ≤ N+1 ∧
    Real.log (N : ℝ) ≤ (1 + Real.log (2*(k:ℝ)))^8 + 2 ∧
    2 ≤ n ∧ (N+1)^k ≤ 128*(n-1) ∧ l ≤ 33*(n-2)+1 ∧
    (∀ j, B j ⊆ Icc 1 N) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ j, n ≤ (A j).card) ∧ (∀ j, 0 ∈ A j) ∧
    (∀ (j : Fin 128) (d r : ℕ), (∀ v ∈ A j, v % d = r % d) → d = 1) ∧
    (∀ j, A j ⊆ Icc 0 l) ∧
    (∀ j, ∀ v ∈ A j, ∃ T ⊆ B j, ∑ i ∈ T, i^k = v)

private lemma assemble (k N : ℕ) (B : Fin 128 → Finset ℕ)
    (hB : ∀ j, B j ⊆ Icc 1 N) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (f : Fin 128 → ℕ) (hf : ∀ j, ∃ T ⊆ B j, ∑ i ∈ T, i^k = f j) :
    ∃ S ⊆ Icc 1 N, ∑ i ∈ S, i^k = ∑ j, f j := by
  classical
  choose T hT hs using hf
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact hB j (hT j hj)
  · have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 128)) : Set _) T :=
      fun i _ j _ hij => (hd i j hij).mono (hT i) (hT j)
    rw [Finset.sum_biUnion hdis]
    exact Finset.sum_congr rfl (fun j _ => hs j)

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H2_R1.H2 := by
  intro interval groups cosInput
  filter_upwards [groups cosInput] with Y h
  obtain ⟨k,N,n,l,B,A,hY,hkY,hk,hN,hlog,hn,hnext,hl,hB,hd,hc,hz,hp,hA,hrep⟩ := h
  obtain ⟨a,ha⟩ := interval A n l hn hc hz hp hA hl
  have rep (t : ℕ) (ht : t ≤ 128*(n-1)) :
      ∃ S ⊆ Icc 1 N, ∑ i ∈ S, i^k = a+t := by
    obtain ⟨f,hf,hs⟩ := ha t ht
    obtain ⟨S,hS,he⟩ := assemble k N B hB hd f (fun j => hrep j _ (hf j))
    exact ⟨S,hS,he.trans hs⟩
  refine ⟨k,N,a,128*(n-1),hY,hkY,hk,hN,hnext,?_,?_⟩
  · obtain ⟨S,hS,hs⟩ := rep 0 (Nat.zero_le _)
    have hab : a ≤ N^(k+1) := calc
      a = ∑ i ∈ S, i^k := by simpa using hs.symm
      _ ≤ ∑ i ∈ Icc 1 N, N^k :=
        (sum_le_sum (fun i hi => Nat.pow_le_pow_left (mem_Icc.mp (hS hi)).2 k)).trans
          (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity))
      _ = N^(k+1) := by simp [pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ N := by omega
    have hNk : (1:ℝ) ≤ (N:ℝ)^(k+1) := one_le_pow₀ (by exact_mod_cast hpos)
    have hle : max 1 (a:ℝ) ≤ (N:ℝ)^(k+1) := max_le hNk (by exact_mod_cast hab)
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle
    rw [Real.log_pow] at h
    let X := (1 + Real.log (2*(k:ℝ)))^8
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hx : (1:ℝ) ≤ X := one_le_pow₀ (by linarith [Real.log_nonneg (show 1 ≤ 2*(k:ℝ) by linarith)])
    have hb := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((k+1:ℕ):ℝ) by positivity)
    change _ ≤ _ * (X+2) at hb
    change _ ≤ 512*(k:ℝ)*X
    push_cast at h hb
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_right hk1 (by linarith : 0 ≤ X)]
  · intro t ht
    obtain ⟨S,hS,hs⟩ := rep t ht
    exact ⟨S,fun i hi => mem_Icc.mp (hS hi),hs⟩

end OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1
