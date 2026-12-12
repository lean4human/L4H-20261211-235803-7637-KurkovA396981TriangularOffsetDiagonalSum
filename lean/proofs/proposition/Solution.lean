import Target

open scoped BigOperators

private theorem Kurkov.upperExists (q : ℕ) : ∃ s : ℕ, 2 * q ≤ s * (s + 1) := by
  refine ⟨2 * q, ?_⟩
  nlinarith

private noncomputable def Kurkov.block (q : ℕ) : ℕ :=
  Nat.find (Kurkov.upperExists q)

private def Kurkov.tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => Kurkov.tri n + (n + 1)

private theorem Kurkov.tri_succ (n : ℕ) :
    Kurkov.tri (n + 1) = Kurkov.tri n + (n + 1) := rfl

private theorem Kurkov.two_tri (n : ℕ) : 2 * Kurkov.tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Kurkov.tri]
    nlinarith

private theorem Kurkov.tri_mono : Monotone Kurkov.tri :=
  monotone_nat_of_le_succ fun n => by
    rw [Kurkov.tri]
    omega

private theorem Kurkov.at_block {q s : ℕ} (lo : Kurkov.tri s < q)
    (hi : q ≤ Kurkov.tri (s + 1)) : Kurkov.block q = s + 1 := by
  unfold Kurkov.block
  apply (Nat.find_eq_iff (Kurkov.upperExists q)).mpr
  constructor
  · rw [← Kurkov.two_tri]
    omega
  · intro t ht
    rw [← Kurkov.two_tri]
    have h := Kurkov.tri_mono (show t ≤ s by omega)
    omega

private theorem Kurkov.block_pos {q : ℕ} (hq : 0 < q) : 0 < Kurkov.block q := by
  have h := Nat.find_spec (Kurkov.upperExists q)
  change 2 * q ≤ Kurkov.block q * (Kurkov.block q + 1) at h
  by_contra hz
  rw [show Kurkov.block q = 0 by omega] at h
  simp at h
  omega

private theorem Kurkov.block_le {q : ℕ} (hq : 0 < q) : Kurkov.block q ≤ q := by
  apply Nat.find_min'
  have h := Nat.mul_le_mul_left q (show 2 ≤ q + 1 by omega)
  simpa [Nat.mul_comm 2 q] using h

private theorem Kurkov.bounds {q s : ℕ} (hb : Kurkov.block q = s + 1) :
    Kurkov.tri s < q ∧ q ≤ Kurkov.tri (s + 1) := by
  have h : Nat.find (Kurkov.upperExists q) = s + 1 := hb
  obtain ⟨hi, lo⟩ := (Nat.find_eq_iff (Kurkov.upperExists q)).mp h
  rw [← Kurkov.two_tri] at hi
  specialize lo s (by omega)
  rw [← Kurkov.two_tri] at lo
  omega

private def Kurkov.IsArray (A : ℕ → ℕ → ℕ) : Prop :=
  (∀ q : ℕ, A 0 q = 1) ∧
  (∀ n : ℕ, 1 ≤ n → A n 0 = 0) ∧
  (∀ n q : ℕ, 1 ≤ n → 1 ≤ q →
    A n q = A n (q - Kurkov.block q) + (n + Kurkov.block q - 1) * A (n - 1) q)

private noncomputable def Kurkov.array : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, q + 1 =>
    Kurkov.array (n + 1) (q + 1 - Kurkov.block (q + 1)) +
      (n + 1 + Kurkov.block (q + 1) - 1) * Kurkov.array n (q + 1)
termination_by n q => (n, q)
decreasing_by
  · apply Prod.Lex.right
    have h := Kurkov.block_pos (q := q + 1) (by omega)
    omega
  · exact Prod.Lex.left _ _ (by omega)

private theorem Kurkov.array_valid : Kurkov.IsArray Kurkov.array := by
  refine ⟨fun q => by rw [Kurkov.array], ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Kurkov.array]
  · intro n q hn hq
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    conv_lhs => rw [Kurkov.array]
    rfl

private theorem Kurkov.first_row {A : ℕ → ℕ → ℕ} (hA : Kurkov.IsArray A) (q : ℕ) :
    A 1 q = q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 0
    · subst q
      exact hA.2.1 1 (by omega)
    have hpos := Kurkov.block_pos (q := q) (by omega)
    have hle := Kurkov.block_le (q := q) (by omega)
    rw [hA.2.2 1 q (by omega) (by omega), ih _ (by omega), hA.1]
    simp
    omega

private theorem Kurkov.adjacent {A : ℕ → ℕ → ℕ} (hA : Kurkov.IsArray A) (n : ℕ) :
    ∀ q : ℕ, 0 < q →
      A (n + 1) q = A (n + 1) (q - 1) + A n (q + Kurkov.block q) := by
  induction n with
  | zero =>
    intro q hq
    rw [Kurkov.first_row hA, Kurkov.first_row hA, hA.1]
    omega
  | succ n ih =>
    intro q
    induction q using Nat.strong_induction_on with
    | h q iq =>
      intro hq
      obtain ⟨s, hb⟩ : ∃ s, Kurkov.block q = s + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Kurkov.block_pos hq).ne'
      have ⟨lo, hi⟩ := Kurkov.bounds hb
      have next : Kurkov.block (q + Kurkov.block q) = s + 2 := by
        rw [hb]
        apply Kurkov.at_block
        · rw [Kurkov.tri_succ s]
          omega
        · rw [show s + 2 = (s + 1) + 1 by omega, Kurkov.tri_succ (s + 1)]
          omega
      have col : q + Kurkov.block q - Kurkov.block (q + Kurkov.block q) = q - 1 := by
        rw [next, hb]
        omega
      have row_eq := hA.2.2 (n + 2) q (by omega) (by omega)
      rw [hb] at row_eq
      have previous_eq := hA.2.2 (n + 1) (q + Kurkov.block q) (by omega) (by omega)
      rw [col, next] at previous_eq
      rw [show n + 2 - 1 = n + 1 by omega] at row_eq
      rw [show n + 1 - 1 = n by omega] at previous_eq
      have coeff : n + 2 + (s + 1) - 1 = n + 1 + (s + 2) - 1 := by omega
      rw [← coeff] at previous_eq
      change A (n + 2) q = A (n + 2) (q - 1) + A (n + 1) (q + Kurkov.block q)
      rw [row_eq, previous_eq, ih q hq, Nat.mul_add]
      by_cases hfirst : q = Kurkov.tri s + 1
      · by_cases hs : s = 0
        · subst s
          have hq1 : q = 1 := by simpa [Kurkov.tri] using hfirst
          rw [hq1]
          simp [hA.2.1 (n + 2) (by omega), hA.2.1 (n + 1) (by omega)]
        · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := Nat.exists_eq_succ_of_ne_zero hs
          have bp : Kurkov.block (q - 1) = t + 1 := by
            apply Kurkov.at_block
            · rw [Kurkov.tri_succ t] at hfirst
              omega
            · omega
          have ep := hA.2.2 (n + 2) (q - 1) (by omega) (by
            rw [Kurkov.tri_succ t] at hfirst
            omega)
          rw [bp, show n + 2 - 1 = n + 1 by omega] at ep
          rw [ep, show q - 1 - (t + 1) = q - (t + 1 + 1) by omega]
          rw [show n + 2 + (t + 1 + 1) - 1 = (n + 2 + (t + 1) - 1) + 1 by omega,
            Nat.add_mul]
          simp only [Nat.one_mul]
          ac_rfl
      · have hs : s ≠ 0 := by
          intro hz
          subst s
          simp [Kurkov.tri] at lo hi hfirst
          omega
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := Nat.exists_eq_succ_of_ne_zero hs
        have bp : Kurkov.block (q - 1) = t + 1 + 1 := by
          apply Kurkov.at_block <;> omega
        have bprev : Kurkov.block (q - (t + 1 + 1)) = t + 1 := by
          apply Kurkov.at_block
          · rw [Kurkov.tri_succ t] at lo hfirst
            omega
          · rw [Kurkov.tri_succ (t + 1)] at hi
            omega
        have hp : 0 < q - (t + 1 + 1) := by
          rw [Kurkov.tri_succ t] at lo hfirst
          omega
        have sub_eq : q - (t + 1 + 1) - 1 = q - 1 - (t + 1 + 1) := by omega
        have add_eq : q - (t + 1 + 1) + Kurkov.block (q - (t + 1 + 1)) = q - 1 := by
          rw [bprev]
          omega
        have ep := hA.2.2 (n + 2) (q - 1) (by omega) (by omega)
        rw [bp, show n + 2 - 1 = n + 1 by omega] at ep
        have reduced := iq (q - (t + 1 + 1)) (by omega) hp
        rw [sub_eq, add_eq] at reduced
        rw [reduced, ep]
        ac_rfl

private theorem Kurkov.block_eq_sqrt (q : ℕ) :
    Kurkov.block q = (Nat.sqrt (8 * q) + 1) / 2 := by
  by_cases hq : q = 0
  · subst q
    unfold Kurkov.block
    have h := Nat.find_min' (Kurkov.upperExists 0) (m := 0) (by omega)
    simp
  obtain ⟨s, hb⟩ : ∃ s, Kurkov.block q = s + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Kurkov.block_pos (by omega : 0 < q)).ne'
  obtain ⟨lo, hi⟩ := Kurkov.bounds hb
  have hs := Kurkov.two_tri s
  have ht := Kurkov.two_tri (s + 1)
  have hl : 2 * s + 1 ≤ Nat.sqrt (8 * q) := by
    apply Nat.le_sqrt.mpr
    have : Kurkov.tri s + 1 ≤ q := by omega
    nlinarith
  have hu : Nat.sqrt (8 * q) < 2 * s + 3 := by
    apply Nat.sqrt_lt.mpr
    nlinarith
  omega

private theorem Kurkov.tri_eq_div (n : ℕ) :
    Kurkov.tri n = n * (n + 1) / 2 := by
  have h := Kurkov.two_tri n
  omega

private theorem Kurkov.diagonal {A : ℕ → ℕ → ℕ} (hA : Kurkov.IsArray A)
    (n k m : ℕ) :
    (∑ j ∈ Finset.range (n + 1), A (n - j) (k + Kurkov.tri (k + m + j))) =
      A n (k + Kurkov.tri (k + m) + 1) := by
  induction n generalizing m with
  | zero => simp [hA.1]
  | succ n ih =>
    let q := k + Kurkov.tri (k + m) + 1
    have hq : 0 < q := by dsimp [q]; omega
    have block_q : Kurkov.block q = k + m + 1 := by
      apply Kurkov.at_block
      · dsimp [q]
        omega
      · dsimp [q]
        rw [Kurkov.tri_succ]
        omega
    have step := Kurkov.adjacent hA n q hq
    have hcol : q - 1 = k + Kurkov.tri (k + m) := by simp [q]
    have hshift : q + Kurkov.block q = k + Kurkov.tri (k + (m + 1)) + 1 := by
      rw [block_q, show k + (m + 1) = k + m + 1 by omega, Kurkov.tri_succ]
      dsimp [q]
      omega
    rw [hcol, hshift] at step
    change _ = A (n + 1) q
    rw [step, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [Nat.add_comm (A (n + 1) (k + Kurkov.tri (k + m)))]
    congr 1
    convert ih (m + 1) using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show n + 1 - (j + 1) = n - j by omega,
      show k + m + (j + 1) = k + (m + 1) + j by omega]

theorem wishpool_solution : wishpool_target_prop := by
  let T := fun t : ℕ => t * (t + 1) / 2
  let block := fun q : ℕ => (Nat.sqrt (8 * q) + 1) / 2
  have hblock : block = Kurkov.block := funext fun q => (Kurkov.block_eq_sqrt q).symm
  have hT : T = Kurkov.tri := funext fun n => (Kurkov.tri_eq_div n).symm
  change (∃ A : ℕ → ℕ → ℕ,
      (∀ k, A 0 k = 1) ∧ (∀ n, 0 < n → A n 0 = 0) ∧
        (∀ n k, 0 < n → 0 < k →
          A n k = A n (k - block k) + (n + block k - 1) * A (n - 1) k)) ∧
     ∀ A : ℕ → ℕ → ℕ, ((∀ k, A 0 k = 1) ∧ (∀ n, 0 < n → A n 0 = 0) ∧
        (∀ n k, 0 < n → 0 < k →
          A n k = A n (k - block k) + (n + block k - 1) * A (n - 1) k)) →
      ∀ n k m, (∑ j ∈ Finset.range (n + 1), A (n - j) (k + T (k + m + j))) =
        A n (T (k + m + 1) - m)
  rw [hblock, hT]
  simp only [Nat.lt_iff_add_one_le, Nat.zero_add]
  change (∃ A, Kurkov.IsArray A) ∧ ∀ A, Kurkov.IsArray A → _
  refine ⟨⟨Kurkov.array, Kurkov.array_valid⟩, ?_⟩
  intro A hA n k m
  rw [Kurkov.diagonal hA, Kurkov.tri_succ]
  congr 1
  omega
