import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

open Mathoverflow75792

private theorem pred_times_succ (x : ℕ) :
    (x - 1) * (x + 1) = x * x - 1 := by
  cases x with
  | zero => decide
  | succ n =>
    change n * (n + 1 + 1) = (n + 1) * (n + 1) - 1
    have h : (n + 1) * (n + 1) = n * (n + 1 + 1) + 1 := by
      simp [Nat.add_mul, Nat.mul_add] <;> omega
    rw [h, Nat.add_sub_cancel]

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  induction j with
  | zero =>
    exact ⟨1, Reachable.one, by decide⟩
  | succ j ih =>
    obtain ⟨b, hb, hc⟩ := ih
    have ha : Reachable (2 ^ (2 ^ j)) (2 * (2 ^ j)) :=
      Reachable.pow 2 (2 ^ j) (by decide) (Nat.pow_pos (by decide))
    have h := hb.mul (ha.add Reachable.one)
    refine ⟨b + (2 * (2 ^ j) + 1), ?_, ?_⟩
    · rw [pred_times_succ] at h
      rw [Nat.pow_succ 2 j, show 2 ^ j * 2 = 2 ^ j + 2 ^ j by omega, Nat.pow_add]
      exact h
    · rw [Nat.pow_succ 2 j]
      omega
