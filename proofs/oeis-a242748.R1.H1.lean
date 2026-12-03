import OMAReductions.R_oeis_a242748_R1

import Mathlib.Tactic.IntervalCases

namespace Scout242748

open OMA.S_oeis_a242748

theorem prime_rank_step (a b c d : ℕ) (ha : Nat.count Nat.Prime a = c)
    (h : Nat.count (fun k : ℕ => Nat.Prime (a + k)) b = d) :
    Nat.count Nat.Prime (a+b) = c+d := by rw [Nat.count_add, ha, h]

theorem root_for_rank (k p : ℕ) (hp : p.Prime)
    (hrank : Nat.count Nat.Prime p = k-1)
    (hpow : (k : ZMod p)^(p-1) = 1)
    (hproper : ∀ q ∈ (p-1).primeFactors, (k : ZMod p)^((p-1)/q) ≠ 1) :
    orderOf (k : ZMod (Nat.nth Nat.Prime (k-1))) = Nat.nth Nat.Prime (k-1) - 1 := by
  have hidx : Nat.nth Nat.Prime (k-1) = p := by
    rw [← hrank]
    exact Nat.nth_count hp
  rw [hidx]
  have hpos : 0 < p-1 := by have := hp.two_le; omega
  apply orderOf_eq_of_pow_and_pow_div_prime hpos hpow
  intro q hq hdiv
  exact hproper q (Nat.mem_primeFactors.mpr ⟨hq, hdiv, by omega⟩)

def mpow (d m x e : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | t+1 => ((if e%2=0 then 1 else x) * mpow t m ((x*x)%m) (e/2))%m

theorem mpow_cast (d m x e : ℕ) (h : e < 2^d) :
    ((mpow d m x e : ℕ) : ZMod m) = (x : ZMod m)^e := by
  induction d generalizing x e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, mpow]
  | succ d ih =>
    have h' : e/2 < 2^d := by
      rw [pow_succ] at h
      omega
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, ih _ _ h', ZMod.natCast_mod, Nat.cast_mul]
    calc
      _ = (x : ZMod m)^(e%2) * ((x : ZMod m)^2)^(e/2) := by
        rcases Nat.mod_two_eq_zero_or_one e with hh | hh <;> simp [hh, pow_two]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ z ∈ L, z.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    exact (hq.ne_one hd).elim
  | cons a L ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun z hz => hp z (by simp [hz])) h))

theorem root_check (k p : ℕ) (L : List ℕ) (hp : p.Prime)
    (hrank : Nat.count Nat.Prime p = k - 1) (hsize : p - 1 < 2 ^ 14)
    (hlp : ∀ z ∈ L, z.Prime) (hl : L.prod = p - 1)
    (hfull : mpow 14 p k (p-1) = 1)
    (hpart : ∀ q ∈ L, (mpow 14 p k ((p-1)/q)) % p ≠ 1 % p) :
    orderOf (k : ZMod (Nat.nth Nat.Prime (k-1))) = Nat.nth Nat.Prime (k-1) - 1 := by
  apply root_for_rank k p hp hrank
  · rw [← mpow_cast 14 p k _ hsize, hfull, Nat.cast_one]
  · intro q hq
    obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
    have hm := prime_mem_factors hq' L hlp (hl ▸ hd)
    have hle : (p-1)/q < 2^14 := lt_of_le_of_lt (Nat.div_le_self ..) hsize
    rw [← mpow_cast 14 p k _ hle]
    intro hc
    have hc' : ((mpow 14 p k ((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [Nat.cast_one]; exact hc
    exact hpart q hm ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hc')

def primeB (n : ℕ) : Bool := decide (2 ≤ n) &&
  (List.range 128).all (fun j => decide (j < 2 ∨ n < j*j ∨ n%j ≠ 0))

theorem primeB_correct (n : ℕ) (hn : n < 16384) : primeB n = true ↔ n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h, htrial⟩
    refine ⟨h, fun q hq hsq hd => ?_⟩
    have h128 : n.sqrt < 128 := Nat.sqrt_lt.mpr hn
    have hh := htrial q (lt_of_le_of_lt hsq h128)
    have hm := Nat.le_sqrt.mp hsq
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  · rintro ⟨h, hp⟩
    refine ⟨h, fun q _ => ?_⟩
    by_cases hlo : q < 2
    · exact Or.inl hlo
    by_cases hhi : n < q*q
    · exact Or.inr (Or.inl hhi)
    exact Or.inr (Or.inr (fun hz => hp q (by omega) (Nat.le_sqrt.mpr (by omega))
      (Nat.dvd_of_mod_eq_zero hz)))

theorem countB (a b : ℕ) (hb : a+b ≤ 16384) :
    Nat.count (fun k => Nat.Prime (a+k)) b =
    Nat.count (fun k => primeB (a+k) = true) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    simp only [primeB_correct _ (show a+b < 16384 by omega)]

theorem pair_card_pos {n k m : ℕ} {R : ℕ → Prop} (hk : 0 < k) (hle : k ≤ m)
    (hs : k+m=n) (hkr : R k) (hmr : R m) :
    0 < Set.ncard {t : ℕ × ℕ | 0 < t.1 ∧ t.1 ≤ t.2 ∧ t.1+t.2=n ∧ R t.1 ∧ R t.2} := by
  have hfin : (Set.Iic n ×ˢ Set.Iic n : Set (ℕ × ℕ)).Finite :=
    (Set.finite_Iic n).prod (Set.finite_Iic n)
  apply (Set.ncard_pos (hfin.subset ?_)).mpr
  · exact ⟨(k,m), hk, hle, hs, hkr, hmr⟩
  · rintro ⟨i,j⟩ ⟨_, _, heq, _, _⟩
    show i ≤ n ∧ j ≤ n
    omega


private theorem rank_run (a b c d : ℕ) (h : Nat.count Nat.Prime a = c)
    (hb : a+b ≤ 16384) (hc : Nat.count (fun k => primeB (a+k) = true) b = d) :
    Nat.count Nat.Prime (a+b) = c+d :=
  prime_rank_step a b c d h ((countB a b hb).trans hc)

private abbrev Root (k : ℕ) := orderOf (k : ZMod (pr k)) = pr k-1

private theorem root_run (k p : ℕ) (L : List ℕ)
    (hn : p < 16384) (hp : primeB p = true)
    (hrank : Nat.count Nat.Prime p = k-1)
    (hsize : p-1 < 2^14) (hlp : ∀ z ∈ L, z < 16384 ∧ primeB z = true)
    (hl : L.prod = p-1) (hfull : mpow 14 p k (p-1) = 1)
    (hpart : ∀ q ∈ L, (mpow 14 p k ((p-1)/q)) % p ≠ 1 % p) : Root k :=
  root_check k p L ((primeB_correct p hn).mp hp) hrank hsize
    (fun z hz => (primeB_correct _ (hlp z hz).1).mp (hlp z hz).2) hl hfull hpart

private theorem assemble (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m)
    (h1 : Root k) (h2 : Root m) : 0 < a (k+m) :=
  pair_card_pos (R := Root) hk hkm rfl h1 h2


private theorem rank_1 : Nat.count Nat.Prime 2 = 0 :=
  rank_run 0 2 0 0 (by rfl) (by decide) (by decide)

private theorem good_1 : Root 1 :=
  root_run 1 2 [] (by decide) (by decide) rank_1 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_2 : Nat.count Nat.Prime 3 = 1 :=
  rank_run 2 1 0 1 rank_1 (by decide) (by decide)

private theorem good_2 : Root 2 :=
  root_run 2 3 [2] (by decide) (by decide) rank_2 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_3 : Nat.count Nat.Prime 5 = 2 :=
  rank_run 3 2 1 1 rank_2 (by decide) (by decide)

private theorem good_3 : Root 3 :=
  root_run 3 5 [2, 2] (by decide) (by decide) rank_3 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_6 : Nat.count Nat.Prime 13 = 5 :=
  rank_run 5 8 2 3 rank_3 (by decide) (by decide)

private theorem good_6 : Root 6 :=
  root_run 6 13 [2, 2, 3] (by decide) (by decide) rank_6 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_7 : Nat.count Nat.Prime 17 = 6 :=
  rank_run 13 4 5 1 rank_6 (by decide) (by decide)

private theorem good_7 : Root 7 :=
  root_run 7 17 [2, 2, 2, 2] (by decide) (by decide) rank_7 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_10 : Nat.count Nat.Prime 29 = 9 :=
  rank_run 17 12 6 3 rank_7 (by decide) (by decide)

private theorem good_10 : Root 10 :=
  root_run 10 29 [2, 2, 7] (by decide) (by decide) rank_10 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_11 : Nat.count Nat.Prime 31 = 10 :=
  rank_run 29 2 9 1 rank_10 (by decide) (by decide)

private theorem good_11 : Root 11 :=
  root_run 11 31 [2, 3, 5] (by decide) (by decide) rank_11 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_13 : Nat.count Nat.Prime 41 = 12 :=
  rank_run 31 10 10 2 rank_11 (by decide) (by decide)

private theorem good_13 : Root 13 :=
  root_run 13 41 [2, 2, 2, 5] (by decide) (by decide) rank_13 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_18 : Nat.count Nat.Prime 61 = 17 :=
  rank_run 41 20 12 5 rank_13 (by decide) (by decide)

private theorem good_18 : Root 18 :=
  root_run 18 61 [2, 2, 3, 5] (by decide) (by decide) rank_18 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_24 : Nat.count Nat.Prime 89 = 23 :=
  rank_run 61 28 17 6 rank_18 (by decide) (by decide)

private theorem good_24 : Root 24 :=
  root_run 24 89 [2, 2, 2, 11] (by decide) (by decide) rank_24 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_26 : Nat.count Nat.Prime 101 = 25 :=
  rank_run 89 12 23 2 rank_24 (by decide) (by decide)

private theorem good_26 : Root 26 :=
  root_run 26 101 [2, 2, 5, 5] (by decide) (by decide) rank_26 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_28 : Nat.count Nat.Prime 107 = 27 :=
  rank_run 101 6 25 2 rank_26 (by decide) (by decide)

private theorem good_28 : Root 28 :=
  root_run 28 107 [2, 53] (by decide) (by decide) rank_28 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_33 : Nat.count Nat.Prime 137 = 32 :=
  rank_run 107 30 27 5 rank_28 (by decide) (by decide)

private theorem good_33 : Root 33 :=
  root_run 33 137 [2, 2, 2, 17] (by decide) (by decide) rank_33 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_177 : Nat.count Nat.Prime 177 = 40 :=
  rank_run 137 40 32 8 rank_33 (by decide) (by decide)

private theorem rank_44 : Nat.count Nat.Prime 193 = 43 :=
  rank_run 177 16 40 3 auxrank_177 (by decide) (by decide)

private theorem good_44 : Root 44 :=
  root_run 44 193 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) rank_44 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_48 : Nat.count Nat.Prime 223 = 47 :=
  rank_run 193 30 43 4 rank_44 (by decide) (by decide)

private theorem good_48 : Root 48 :=
  root_run 48 223 [2, 3, 37] (by decide) (by decide) rank_48 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_50 : Nat.count Nat.Prime 229 = 49 :=
  rank_run 223 6 47 2 rank_48 (by decide) (by decide)

private theorem good_50 : Root 50 :=
  root_run 50 229 [2, 2, 3, 19] (by decide) (by decide) rank_50 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_54 : Nat.count Nat.Prime 251 = 53 :=
  rank_run 229 22 49 4 rank_50 (by decide) (by decide)

private theorem good_54 : Root 54 :=
  root_run 54 251 [2, 5, 5, 5] (by decide) (by decide) rank_54 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_55 : Nat.count Nat.Prime 257 = 54 :=
  rank_run 251 6 53 1 rank_54 (by decide) (by decide)

private theorem good_55 : Root 55 :=
  root_run 55 257 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide) rank_55 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_56 : Nat.count Nat.Prime 263 = 55 :=
  rank_run 257 6 54 1 rank_55 (by decide) (by decide)

private theorem good_56 : Root 56 :=
  root_run 56 263 [2, 131] (by decide) (by decide) rank_56 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_58 : Nat.count Nat.Prime 271 = 57 :=
  rank_run 263 8 55 2 rank_56 (by decide) (by decide)

private theorem good_58 : Root 58 :=
  root_run 58 271 [2, 3, 3, 3, 5] (by decide) (by decide) rank_58 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_311 : Nat.count Nat.Prime 311 = 63 :=
  rank_run 271 40 57 6 rank_58 (by decide) (by decide)

private theorem rank_68 : Nat.count Nat.Prime 337 = 67 :=
  rank_run 311 26 63 4 auxrank_311 (by decide) (by decide)

private theorem good_68 : Root 68 :=
  root_run 68 337 [2, 2, 2, 2, 3, 7] (by decide) (by decide) rank_68 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_71 : Nat.count Nat.Prime 353 = 70 :=
  rank_run 337 16 67 3 rank_68 (by decide) (by decide)

private theorem good_71 : Root 71 :=
  root_run 71 353 [2, 2, 2, 2, 2, 11] (by decide) (by decide) rank_71 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_393 : Nat.count Nat.Prime 393 = 77 :=
  rank_run 353 40 70 7 rank_71 (by decide) (by decide)

private theorem rank_79 : Nat.count Nat.Prime 401 = 78 :=
  rank_run 393 8 77 1 auxrank_393 (by decide) (by decide)

private theorem good_79 : Root 79 :=
  root_run 79 401 [2, 2, 2, 2, 5, 5] (by decide) (by decide) rank_79 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_83 : Nat.count Nat.Prime 431 = 82 :=
  rank_run 401 30 78 4 rank_79 (by decide) (by decide)

private theorem good_83 : Root 83 :=
  root_run 83 431 [2, 5, 43] (by decide) (by decide) rank_83 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_471 : Nat.count Nat.Prime 471 = 91 :=
  rank_run 431 40 82 9 rank_83 (by decide) (by decide)

private theorem rank_95 : Nat.count Nat.Prime 499 = 94 :=
  rank_run 471 28 91 3 auxrank_471 (by decide) (by decide)

private theorem good_95 : Root 95 :=
  root_run 95 499 [2, 3, 83] (by decide) (by decide) rank_95 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_539 : Nat.count Nat.Prime 539 = 99 :=
  rank_run 499 40 94 5 rank_95 (by decide) (by decide)

private theorem auxrank_579 : Nat.count Nat.Prime 579 = 106 :=
  rank_run 539 40 99 7 auxrank_539 (by decide) (by decide)

private theorem rank_110 : Nat.count Nat.Prime 601 = 109 :=
  rank_run 579 22 106 3 auxrank_579 (by decide) (by decide)

private theorem good_110 : Root 110 :=
  root_run 110 601 [2, 2, 2, 3, 5, 5] (by decide) (by decide) rank_110 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_641 : Nat.count Nat.Prime 641 = 115 :=
  rank_run 601 40 109 6 rank_110 (by decide) (by decide)

private theorem rank_117 : Nat.count Nat.Prime 643 = 116 :=
  rank_run 641 2 115 1 auxrank_641 (by decide) (by decide)

private theorem good_117 : Root 117 :=
  root_run 117 643 [2, 3, 107] (by decide) (by decide) rank_117 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_120 : Nat.count Nat.Prime 659 = 119 :=
  rank_run 643 16 116 3 rank_117 (by decide) (by decide)

private theorem good_120 : Root 120 :=
  root_run 120 659 [2, 7, 47] (by decide) (by decide) rank_120 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_699 : Nat.count Nat.Prime 699 = 125 :=
  rank_run 659 40 119 6 rank_120 (by decide) (by decide)

private theorem rank_131 : Nat.count Nat.Prime 739 = 130 :=
  rank_run 699 40 125 5 auxrank_699 (by decide) (by decide)

private theorem good_131 : Root 131 :=
  root_run 131 739 [2, 3, 3, 41] (by decide) (by decide) rank_131 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_779 : Nat.count Nat.Prime 779 = 137 :=
  rank_run 739 40 130 7 rank_131 (by decide) (by decide)

private theorem rank_139 : Nat.count Nat.Prime 797 = 138 :=
  rank_run 779 18 137 1 auxrank_779 (by decide) (by decide)

private theorem good_139 : Root 139 :=
  root_run 139 797 [2, 2, 199] (by decide) (by decide) rank_139 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_143 : Nat.count Nat.Prime 823 = 142 :=
  rank_run 797 26 138 4 rank_139 (by decide) (by decide)

private theorem good_143 : Root 143 :=
  root_run 143 823 [2, 3, 137] (by decide) (by decide) rank_143 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_863 : Nat.count Nat.Prime 863 = 149 :=
  rank_run 823 40 142 7 rank_143 (by decide) (by decide)

private theorem auxrank_903 : Nat.count Nat.Prime 903 = 154 :=
  rank_run 863 40 149 5 auxrank_863 (by decide) (by decide)

private theorem auxrank_943 : Nat.count Nat.Prime 943 = 160 :=
  rank_run 903 40 154 6 auxrank_903 (by decide) (by decide)

private theorem rank_164 : Nat.count Nat.Prime 971 = 163 :=
  rank_run 943 28 160 3 auxrank_943 (by decide) (by decide)

private theorem good_164 : Root 164 :=
  root_run 164 971 [2, 5, 97] (by decide) (by decide) rank_164 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1011 : Nat.count Nat.Prime 1011 = 169 :=
  rank_run 971 40 163 6 rank_164 (by decide) (by decide)

private theorem rank_170 : Nat.count Nat.Prime 1013 = 169 :=
  rank_run 1011 2 169 0 auxrank_1011 (by decide) (by decide)

private theorem good_170 : Root 170 :=
  root_run 170 1013 [2, 2, 11, 23] (by decide) (by decide) rank_170 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_173 : Nat.count Nat.Prime 1031 = 172 :=
  rank_run 1013 18 169 3 rank_170 (by decide) (by decide)

private theorem good_173 : Root 173 :=
  root_run 173 1031 [2, 5, 103] (by decide) (by decide) rank_173 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1071 : Nat.count Nat.Prime 1071 = 180 :=
  rank_run 1031 40 172 8 rank_173 (by decide) (by decide)

private theorem auxrank_1111 : Nat.count Nat.Prime 1111 = 186 :=
  rank_run 1071 40 180 6 auxrank_1071 (by decide) (by decide)

private theorem auxrank_1151 : Nat.count Nat.Prime 1151 = 189 :=
  rank_run 1111 40 186 3 auxrank_1111 (by decide) (by decide)

private theorem rank_191 : Nat.count Nat.Prime 1153 = 190 :=
  rank_run 1151 2 189 1 auxrank_1151 (by decide) (by decide)

private theorem good_191 : Root 191 :=
  root_run 191 1153 [2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide) rank_191 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_195 : Nat.count Nat.Prime 1187 = 194 :=
  rank_run 1153 34 190 4 rank_191 (by decide) (by decide)

private theorem good_195 : Root 195 :=
  root_run 195 1187 [2, 593] (by decide) (by decide) rank_195 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1227 : Nat.count Nat.Prime 1227 = 200 :=
  rank_run 1187 40 194 6 rank_195 (by decide) (by decide)

private theorem auxrank_1267 : Nat.count Nat.Prime 1267 = 205 :=
  rank_run 1227 40 200 5 auxrank_1227 (by decide) (by decide)

private theorem rank_209 : Nat.count Nat.Prime 1289 = 208 :=
  rank_run 1267 22 205 3 auxrank_1267 (by decide) (by decide)

private theorem good_209 : Root 209 :=
  root_run 209 1289 [2, 2, 2, 7, 23] (by decide) (by decide) rank_209 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1329 : Nat.count Nat.Prime 1329 = 217 :=
  rank_run 1289 40 208 9 rank_209 (by decide) (by decide)

private theorem auxrank_1369 : Nat.count Nat.Prime 1369 = 219 :=
  rank_run 1329 40 217 2 auxrank_1329 (by decide) (by decide)

private theorem auxrank_1409 : Nat.count Nat.Prime 1409 = 222 :=
  rank_run 1369 40 219 3 auxrank_1369 (by decide) (by decide)

private theorem auxrank_1449 : Nat.count Nat.Prime 1449 = 229 :=
  rank_run 1409 40 222 7 auxrank_1409 (by decide) (by decide)

private theorem rank_235 : Nat.count Nat.Prime 1483 = 234 :=
  rank_run 1449 34 229 5 auxrank_1449 (by decide) (by decide)

private theorem good_235 : Root 235 :=
  root_run 235 1483 [2, 3, 13, 19] (by decide) (by decide) rank_235 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1523 : Nat.count Nat.Prime 1523 = 240 :=
  rank_run 1483 40 234 6 rank_235 (by decide) (by decide)

private theorem auxrank_1563 : Nat.count Nat.Prime 1563 = 246 :=
  rank_run 1523 40 240 6 auxrank_1523 (by decide) (by decide)

private theorem rank_252 : Nat.count Nat.Prime 1601 = 251 :=
  rank_run 1563 38 246 5 auxrank_1563 (by decide) (by decide)

private theorem good_252 : Root 252 :=
  root_run 252 1601 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide) rank_252 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1641 : Nat.count Nat.Prime 1641 = 259 :=
  rank_run 1601 40 251 8 rank_252 (by decide) (by decide)

private theorem rank_261 : Nat.count Nat.Prime 1663 = 260 :=
  rank_run 1641 22 259 1 auxrank_1641 (by decide) (by decide)

private theorem good_261 : Root 261 :=
  root_run 261 1663 [2, 3, 277] (by decide) (by decide) rank_261 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_263 : Nat.count Nat.Prime 1669 = 262 :=
  rank_run 1663 6 260 2 rank_261 (by decide) (by decide)

private theorem good_263 : Root 263 :=
  root_run 263 1669 [2, 2, 3, 139] (by decide) (by decide) rank_263 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1709 : Nat.count Nat.Prime 1709 = 266 :=
  rank_run 1669 40 262 4 rank_263 (by decide) (by decide)

private theorem rank_268 : Nat.count Nat.Prime 1721 = 267 :=
  rank_run 1709 12 266 1 auxrank_1709 (by decide) (by decide)

private theorem good_268 : Root 268 :=
  root_run 268 1721 [2, 2, 2, 5, 43] (by decide) (by decide) rank_268 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1761 : Nat.count Nat.Prime 1761 = 274 :=
  rank_run 1721 40 267 7 rank_268 (by decide) (by decide)

private theorem rank_277 : Nat.count Nat.Prime 1787 = 276 :=
  rank_run 1761 26 274 2 auxrank_1761 (by decide) (by decide)

private theorem good_277 : Root 277 :=
  root_run 277 1787 [2, 19, 47] (by decide) (by decide) rank_277 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_280 : Nat.count Nat.Prime 1811 = 279 :=
  rank_run 1787 24 276 3 rank_277 (by decide) (by decide)

private theorem good_280 : Root 280 :=
  root_run 280 1811 [2, 5, 181] (by decide) (by decide) rank_280 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1851 : Nat.count Nat.Prime 1851 = 283 :=
  rank_run 1811 40 279 4 rank_280 (by decide) (by decide)

private theorem rank_287 : Nat.count Nat.Prime 1873 = 286 :=
  rank_run 1851 22 283 3 auxrank_1851 (by decide) (by decide)

private theorem good_287 : Root 287 :=
  root_run 287 1873 [2, 2, 2, 2, 3, 3, 13] (by decide) (by decide) rank_287 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_288 : Nat.count Nat.Prime 1877 = 287 :=
  rank_run 1873 4 286 1 rank_287 (by decide) (by decide)

private theorem good_288 : Root 288 :=
  root_run 288 1877 [2, 2, 7, 67] (by decide) (by decide) rank_288 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1917 : Nat.count Nat.Prime 1917 = 293 :=
  rank_run 1877 40 287 6 rank_288 (by decide) (by decide)

private theorem rank_294 : Nat.count Nat.Prime 1931 = 293 :=
  rank_run 1917 14 293 0 auxrank_1917 (by decide) (by decide)

private theorem good_294 : Root 294 :=
  root_run 294 1931 [2, 5, 193] (by decide) (by decide) rank_294 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_1971 : Nat.count Nat.Prime 1971 = 297 :=
  rank_run 1931 40 293 4 rank_294 (by decide) (by decide)

private theorem rank_299 : Nat.count Nat.Prime 1979 = 298 :=
  rank_run 1971 8 297 1 auxrank_1971 (by decide) (by decide)

private theorem good_299 : Root 299 :=
  root_run 299 1979 [2, 23, 43] (by decide) (by decide) rank_299 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_2019 : Nat.count Nat.Prime 2019 = 306 :=
  rank_run 1979 40 298 8 rank_299 (by decide) (by decide)

private theorem auxrank_2059 : Nat.count Nat.Prime 2059 = 310 :=
  rank_run 2019 40 306 4 auxrank_2019 (by decide) (by decide)

private theorem auxrank_2099 : Nat.count Nat.Prime 2099 = 316 :=
  rank_run 2059 40 310 6 auxrank_2059 (by decide) (by decide)

private theorem auxrank_2139 : Nat.count Nat.Prime 2139 = 322 :=
  rank_run 2099 40 316 6 auxrank_2099 (by decide) (by decide)

private theorem auxrank_2179 : Nat.count Nat.Prime 2179 = 326 :=
  rank_run 2139 40 322 4 auxrank_2139 (by decide) (by decide)

private theorem auxrank_2219 : Nat.count Nat.Prime 2219 = 330 :=
  rank_run 2179 40 326 4 auxrank_2179 (by decide) (by decide)

private theorem auxrank_2259 : Nat.count Nat.Prime 2259 = 335 :=
  rank_run 2219 40 330 5 auxrank_2219 (by decide) (by decide)

private theorem auxrank_2299 : Nat.count Nat.Prime 2299 = 342 :=
  rank_run 2259 40 335 7 auxrank_2259 (by decide) (by decide)

private theorem auxrank_2339 : Nat.count Nat.Prime 2339 = 345 :=
  rank_run 2299 40 342 3 auxrank_2299 (by decide) (by decide)

private theorem auxrank_2379 : Nat.count Nat.Prime 2379 = 352 :=
  rank_run 2339 40 345 7 auxrank_2339 (by decide) (by decide)

private theorem auxrank_2419 : Nat.count Nat.Prime 2419 = 359 :=
  rank_run 2379 40 352 7 auxrank_2379 (by decide) (by decide)

private theorem auxrank_2459 : Nat.count Nat.Prime 2459 = 363 :=
  rank_run 2419 40 359 4 auxrank_2419 (by decide) (by decide)

private theorem auxrank_2499 : Nat.count Nat.Prime 2499 = 367 :=
  rank_run 2459 40 363 4 auxrank_2459 (by decide) (by decide)

private theorem auxrank_2539 : Nat.count Nat.Prime 2539 = 370 :=
  rank_run 2499 40 367 3 auxrank_2499 (by decide) (by decide)

private theorem rank_372 : Nat.count Nat.Prime 2543 = 371 :=
  rank_run 2539 4 370 1 auxrank_2539 (by decide) (by decide)

private theorem good_372 : Root 372 :=
  root_run 372 2543 [2, 31, 41] (by decide) (by decide) rank_372 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_373 : Nat.count Nat.Prime 2549 = 372 :=
  rank_run 2543 6 371 1 rank_372 (by decide) (by decide)

private theorem good_373 : Root 373 :=
  root_run 373 2549 [2, 2, 7, 7, 13] (by decide) (by decide) rank_373 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_375 : Nat.count Nat.Prime 2557 = 374 :=
  rank_run 2549 8 372 2 rank_373 (by decide) (by decide)

private theorem good_375 : Root 375 :=
  root_run 375 2557 [2, 2, 3, 3, 71] (by decide) (by decide) rank_375 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_2597 : Nat.count Nat.Prime 2597 = 378 :=
  rank_run 2557 40 374 4 rank_375 (by decide) (by decide)

private theorem auxrank_2637 : Nat.count Nat.Prime 2637 = 382 :=
  rank_run 2597 40 378 4 auxrank_2597 (by decide) (by decide)

private theorem rank_386 : Nat.count Nat.Prime 2663 = 385 :=
  rank_run 2637 26 382 3 auxrank_2637 (by decide) (by decide)

private theorem good_386 : Root 386 :=
  root_run 386 2663 [2, 11, 11, 11] (by decide) (by decide) rank_386 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_388 : Nat.count Nat.Prime 2677 = 387 :=
  rank_run 2663 14 385 2 rank_386 (by decide) (by decide)

private theorem good_388 : Root 388 :=
  root_run 388 2677 [2, 2, 3, 223] (by decide) (by decide) rank_388 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_389 : Nat.count Nat.Prime 2683 = 388 :=
  rank_run 2677 6 387 1 rank_388 (by decide) (by decide)

private theorem good_389 : Root 389 :=
  root_run 389 2683 [2, 3, 3, 149] (by decide) (by decide) rank_389 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_2723 : Nat.count Nat.Prime 2723 = 397 :=
  rank_run 2683 40 388 9 rank_389 (by decide) (by decide)

private theorem auxrank_2763 : Nat.count Nat.Prime 2763 = 402 :=
  rank_run 2723 40 397 5 auxrank_2723 (by decide) (by decide)

private theorem auxrank_2803 : Nat.count Nat.Prime 2803 = 408 :=
  rank_run 2763 40 402 6 auxrank_2763 (by decide) (by decide)

private theorem rank_413 : Nat.count Nat.Prime 2843 = 412 :=
  rank_run 2803 40 408 4 auxrank_2803 (by decide) (by decide)

private theorem good_413 : Root 413 :=
  root_run 413 2843 [2, 7, 7, 29] (by decide) (by decide) rank_413 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_2883 : Nat.count Nat.Prime 2883 = 417 :=
  rank_run 2843 40 412 5 rank_413 (by decide) (by decide)

private theorem rank_420 : Nat.count Nat.Prime 2903 = 419 :=
  rank_run 2883 20 417 2 auxrank_2883 (by decide) (by decide)

private theorem good_420 : Root 420 :=
  root_run 420 2903 [2, 1451] (by decide) (by decide) rank_420 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_2943 : Nat.count Nat.Prime 2943 = 424 :=
  rank_run 2903 40 419 5 rank_420 (by decide) (by decide)

private theorem rank_428 : Nat.count Nat.Prime 2969 = 427 :=
  rank_run 2943 26 424 3 auxrank_2943 (by decide) (by decide)

private theorem good_428 : Root 428 :=
  root_run 428 2969 [2, 2, 2, 7, 53] (by decide) (by decide) rank_428 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_431 : Nat.count Nat.Prime 3001 = 430 :=
  rank_run 2969 32 427 3 rank_428 (by decide) (by decide)

private theorem good_431 : Root 431 :=
  root_run 431 3001 [2, 2, 2, 3, 5, 5, 5] (by decide) (by decide) rank_431 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_3041 : Nat.count Nat.Prime 3041 = 435 :=
  rank_run 3001 40 430 5 rank_431 (by decide) (by decide)

private theorem auxrank_3081 : Nat.count Nat.Prime 3081 = 440 :=
  rank_run 3041 40 435 5 auxrank_3041 (by decide) (by decide)

private theorem auxrank_3121 : Nat.count Nat.Prime 3121 = 444 :=
  rank_run 3081 40 440 4 auxrank_3081 (by decide) (by decide)

private theorem auxrank_3161 : Nat.count Nat.Prime 3161 = 446 :=
  rank_run 3121 40 444 2 auxrank_3121 (by decide) (by decide)

private theorem rank_452 : Nat.count Nat.Prime 3191 = 451 :=
  rank_run 3161 30 446 5 auxrank_3161 (by decide) (by decide)

private theorem good_452 : Root 452 :=
  root_run 452 3191 [2, 5, 11, 29] (by decide) (by decide) rank_452 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_453 : Nat.count Nat.Prime 3203 = 452 :=
  rank_run 3191 12 451 1 rank_452 (by decide) (by decide)

private theorem good_453 : Root 453 :=
  root_run 453 3203 [2, 1601] (by decide) (by decide) rank_453 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_3243 : Nat.count Nat.Prime 3243 = 457 :=
  rank_run 3203 40 452 5 rank_453 (by decide) (by decide)

private theorem auxrank_3283 : Nat.count Nat.Prime 3283 = 462 :=
  rank_run 3243 40 457 5 auxrank_3243 (by decide) (by decide)

private theorem rank_463 : Nat.count Nat.Prime 3299 = 462 :=
  rank_run 3283 16 462 0 auxrank_3283 (by decide) (by decide)

private theorem good_463 : Root 463 :=
  root_run 463 3299 [2, 17, 97] (by decide) (by decide) rank_463 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_3339 : Nat.count Nat.Prime 3339 = 470 :=
  rank_run 3299 40 462 8 rank_463 (by decide) (by decide)

private theorem auxrank_3379 : Nat.count Nat.Prime 3379 = 476 :=
  rank_run 3339 40 470 6 auxrank_3339 (by decide) (by decide)

private theorem auxrank_3419 : Nat.count Nat.Prime 3419 = 480 :=
  rank_run 3379 40 476 4 auxrank_3379 (by decide) (by decide)

private theorem auxrank_3459 : Nat.count Nat.Prime 3459 = 483 :=
  rank_run 3419 40 480 3 auxrank_3419 (by decide) (by decide)

private theorem auxrank_3499 : Nat.count Nat.Prime 3499 = 488 :=
  rank_run 3459 40 483 5 auxrank_3459 (by decide) (by decide)

private theorem auxrank_3539 : Nat.count Nat.Prime 3539 = 494 :=
  rank_run 3499 40 488 6 auxrank_3499 (by decide) (by decide)

private theorem auxrank_3579 : Nat.count Nat.Prime 3579 = 500 :=
  rank_run 3539 40 494 6 auxrank_3539 (by decide) (by decide)

private theorem auxrank_3619 : Nat.count Nat.Prime 3619 = 506 :=
  rank_run 3579 40 500 6 auxrank_3579 (by decide) (by decide)

private theorem auxrank_3659 : Nat.count Nat.Prime 3659 = 510 :=
  rank_run 3619 40 506 4 auxrank_3619 (by decide) (by decide)

private theorem auxrank_3699 : Nat.count Nat.Prime 3699 = 516 :=
  rank_run 3659 40 510 6 auxrank_3659 (by decide) (by decide)

private theorem auxrank_3739 : Nat.count Nat.Prime 3739 = 521 :=
  rank_run 3699 40 516 5 auxrank_3699 (by decide) (by decide)

private theorem auxrank_3779 : Nat.count Nat.Prime 3779 = 525 :=
  rank_run 3739 40 521 4 auxrank_3739 (by decide) (by decide)

private theorem auxrank_3819 : Nat.count Nat.Prime 3819 = 529 :=
  rank_run 3779 40 525 4 auxrank_3779 (by decide) (by decide)

private theorem auxrank_3859 : Nat.count Nat.Prime 3859 = 535 :=
  rank_run 3819 40 529 6 auxrank_3819 (by decide) (by decide)

private theorem auxrank_3899 : Nat.count Nat.Prime 3899 = 539 :=
  rank_run 3859 40 535 4 auxrank_3859 (by decide) (by decide)

private theorem auxrank_3939 : Nat.count Nat.Prime 3939 = 546 :=
  rank_run 3899 40 539 7 auxrank_3899 (by decide) (by decide)

private theorem rank_548 : Nat.count Nat.Prime 3947 = 547 :=
  rank_run 3939 8 546 1 auxrank_3939 (by decide) (by decide)

private theorem good_548 : Root 548 :=
  root_run 548 3947 [2, 1973] (by decide) (by decide) rank_548 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_3987 : Nat.count Nat.Prime 3987 = 549 :=
  rank_run 3947 40 547 2 rank_548 (by decide) (by decide)

private theorem auxrank_4027 : Nat.count Nat.Prime 4027 = 556 :=
  rank_run 3987 40 549 7 auxrank_3987 (by decide) (by decide)

private theorem auxrank_4067 : Nat.count Nat.Prime 4067 = 560 :=
  rank_run 4027 40 556 4 auxrank_4027 (by decide) (by decide)

private theorem auxrank_4107 : Nat.count Nat.Prime 4107 = 565 :=
  rank_run 4067 40 560 5 auxrank_4067 (by decide) (by decide)

private theorem rank_567 : Nat.count Nat.Prime 4127 = 566 :=
  rank_run 4107 20 565 1 auxrank_4107 (by decide) (by decide)

private theorem good_567 : Root 567 :=
  root_run 567 4127 [2, 2063] (by decide) (by decide) rank_567 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_4167 : Nat.count Nat.Prime 4167 = 573 :=
  rank_run 4127 40 566 7 rank_567 (by decide) (by decide)

private theorem rank_575 : Nat.count Nat.Prime 4201 = 574 :=
  rank_run 4167 34 573 1 auxrank_4167 (by decide) (by decide)

private theorem good_575 : Root 575 :=
  root_run 575 4201 [2, 2, 2, 3, 5, 5, 7] (by decide) (by decide) rank_575 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_577 : Nat.count Nat.Prime 4217 = 576 :=
  rank_run 4201 16 574 2 rank_575 (by decide) (by decide)

private theorem good_577 : Root 577 :=
  root_run 577 4217 [2, 2, 2, 17, 31] (by decide) (by decide) rank_577 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_583 : Nat.count Nat.Prime 4253 = 582 :=
  rank_run 4217 36 576 6 rank_577 (by decide) (by decide)

private theorem good_583 : Root 583 :=
  root_run 583 4253 [2, 2, 1063] (by decide) (by decide) rank_583 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_4293 : Nat.count Nat.Prime 4293 = 589 :=
  rank_run 4253 40 582 7 rank_583 (by decide) (by decide)

private theorem auxrank_4333 : Nat.count Nat.Prime 4333 = 591 :=
  rank_run 4293 40 589 2 auxrank_4293 (by decide) (by decide)

private theorem rank_592 : Nat.count Nat.Prime 4337 = 591 :=
  rank_run 4333 4 591 0 auxrank_4333 (by decide) (by decide)

private theorem good_592 : Root 592 :=
  root_run 592 4337 [2, 2, 2, 2, 271] (by decide) (by decide) rank_592 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_4377 : Nat.count Nat.Prime 4377 = 597 :=
  rank_run 4337 40 591 6 rank_592 (by decide) (by decide)

private theorem auxrank_4417 : Nat.count Nat.Prime 4417 = 600 :=
  rank_run 4377 40 597 3 auxrank_4377 (by decide) (by decide)

private theorem rank_604 : Nat.count Nat.Prime 4447 = 603 :=
  rank_run 4417 30 600 3 auxrank_4417 (by decide) (by decide)

private theorem good_604 : Root 604 :=
  root_run 604 4447 [2, 3, 3, 13, 19] (by decide) (by decide) rank_604 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_606 : Nat.count Nat.Prime 4457 = 605 :=
  rank_run 4447 10 603 2 rank_604 (by decide) (by decide)

private theorem good_606 : Root 606 :=
  root_run 606 4457 [2, 2, 2, 557] (by decide) (by decide) rank_606 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_4497 : Nat.count Nat.Prime 4497 = 610 :=
  rank_run 4457 40 605 5 rank_606 (by decide) (by decide)

private theorem auxrank_4537 : Nat.count Nat.Prime 4537 = 615 :=
  rank_run 4497 40 610 5 auxrank_4497 (by decide) (by decide)

private theorem auxrank_4577 : Nat.count Nat.Prime 4577 = 619 :=
  rank_run 4537 40 615 4 auxrank_4537 (by decide) (by decide)

private theorem rank_620 : Nat.count Nat.Prime 4583 = 619 :=
  rank_run 4577 6 619 0 auxrank_4577 (by decide) (by decide)

private theorem good_620 : Root 620 :=
  root_run 620 4583 [2, 29, 79] (by decide) (by decide) rank_620 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_4623 : Nat.count Nat.Prime 4623 = 624 :=
  rank_run 4583 40 619 5 rank_620 (by decide) (by decide)

private theorem auxrank_4663 : Nat.count Nat.Prime 4663 = 630 :=
  rank_run 4623 40 624 6 auxrank_4623 (by decide) (by decide)

private theorem auxrank_4703 : Nat.count Nat.Prime 4703 = 634 :=
  rank_run 4663 40 630 4 auxrank_4663 (by decide) (by decide)

private theorem auxrank_4743 : Nat.count Nat.Prime 4743 = 639 :=
  rank_run 4703 40 634 5 auxrank_4703 (by decide) (by decide)

private theorem auxrank_4783 : Nat.count Nat.Prime 4783 = 641 :=
  rank_run 4743 40 639 2 auxrank_4743 (by decide) (by decide)

private theorem auxrank_4823 : Nat.count Nat.Prime 4823 = 649 :=
  rank_run 4783 40 641 8 auxrank_4783 (by decide) (by decide)

private theorem rank_651 : Nat.count Nat.Prime 4861 = 650 :=
  rank_run 4823 38 649 1 auxrank_4823 (by decide) (by decide)

private theorem good_651 : Root 651 :=
  root_run 651 4861 [2, 2, 3, 3, 3, 3, 3, 5] (by decide) (by decide) rank_651 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_4901 : Nat.count Nat.Prime 4901 = 654 :=
  rank_run 4861 40 650 4 rank_651 (by decide) (by decide)

private theorem auxrank_4941 : Nat.count Nat.Prime 4941 = 660 :=
  rank_run 4901 40 654 6 auxrank_4901 (by decide) (by decide)

private theorem auxrank_4981 : Nat.count Nat.Prime 4981 = 666 :=
  rank_run 4941 40 660 6 auxrank_4941 (by decide) (by decide)

private theorem auxrank_5021 : Nat.count Nat.Prime 5021 = 672 :=
  rank_run 4981 40 666 6 auxrank_4981 (by decide) (by decide)

private theorem auxrank_5061 : Nat.count Nat.Prime 5061 = 677 :=
  rank_run 5021 40 672 5 auxrank_5021 (by decide) (by decide)

private theorem auxrank_5101 : Nat.count Nat.Prime 5101 = 681 :=
  rank_run 5061 40 677 4 auxrank_5061 (by decide) (by decide)

private theorem rank_684 : Nat.count Nat.Prime 5113 = 683 :=
  rank_run 5101 12 681 2 auxrank_5101 (by decide) (by decide)

private theorem good_684 : Root 684 :=
  root_run 684 5113 [2, 2, 2, 3, 3, 71] (by decide) (by decide) rank_684 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5153 : Nat.count Nat.Prime 5153 = 686 :=
  rank_run 5113 40 683 3 rank_684 (by decide) (by decide)

private theorem rank_689 : Nat.count Nat.Prime 5171 = 688 :=
  rank_run 5153 18 686 2 auxrank_5153 (by decide) (by decide)

private theorem good_689 : Root 689 :=
  root_run 689 5171 [2, 5, 11, 47] (by decide) (by decide) rank_689 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5211 : Nat.count Nat.Prime 5211 = 693 :=
  rank_run 5171 40 688 5 rank_689 (by decide) (by decide)

private theorem auxrank_5251 : Nat.count Nat.Prime 5251 = 697 :=
  rank_run 5211 40 693 4 auxrank_5211 (by decide) (by decide)

private theorem auxrank_5291 : Nat.count Nat.Prime 5291 = 701 :=
  rank_run 5251 40 697 4 auxrank_5251 (by decide) (by decide)

private theorem auxrank_5331 : Nat.count Nat.Prime 5331 = 705 :=
  rank_run 5291 40 701 4 auxrank_5291 (by decide) (by decide)

private theorem rank_706 : Nat.count Nat.Prime 5333 = 705 :=
  rank_run 5331 2 705 0 auxrank_5331 (by decide) (by decide)

private theorem good_706 : Root 706 :=
  root_run 706 5333 [2, 2, 31, 43] (by decide) (by decide) rank_706 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5373 : Nat.count Nat.Prime 5373 = 708 :=
  rank_run 5333 40 705 3 rank_706 (by decide) (by decide)

private theorem auxrank_5413 : Nat.count Nat.Prime 5413 = 713 :=
  rank_run 5373 40 708 5 auxrank_5373 (by decide) (by decide)

private theorem rank_716 : Nat.count Nat.Prime 5419 = 715 :=
  rank_run 5413 6 713 2 auxrank_5413 (by decide) (by decide)

private theorem good_716 : Root 716 :=
  root_run 716 5419 [2, 3, 3, 7, 43] (by decide) (by decide) rank_716 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_717 : Nat.count Nat.Prime 5431 = 716 :=
  rank_run 5419 12 715 1 rank_716 (by decide) (by decide)

private theorem good_717 : Root 717 :=
  root_run 717 5431 [2, 3, 5, 181] (by decide) (by decide) rank_717 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5471 : Nat.count Nat.Prime 5471 = 721 :=
  rank_run 5431 40 716 5 rank_717 (by decide) (by decide)

private theorem rank_725 : Nat.count Nat.Prime 5483 = 724 :=
  rank_run 5471 12 721 3 auxrank_5471 (by decide) (by decide)

private theorem good_725 : Root 725 :=
  root_run 725 5483 [2, 2741] (by decide) (by decide) rank_725 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5523 : Nat.count Nat.Prime 5523 = 730 :=
  rank_run 5483 40 724 6 rank_725 (by decide) (by decide)

private theorem auxrank_5563 : Nat.count Nat.Prime 5563 = 733 :=
  rank_run 5523 40 730 3 auxrank_5523 (by decide) (by decide)

private theorem auxrank_5603 : Nat.count Nat.Prime 5603 = 738 :=
  rank_run 5563 40 733 5 auxrank_5563 (by decide) (by decide)

private theorem auxrank_5643 : Nat.count Nat.Prime 5643 = 741 :=
  rank_run 5603 40 738 3 auxrank_5603 (by decide) (by decide)

private theorem auxrank_5683 : Nat.count Nat.Prime 5683 = 747 :=
  rank_run 5643 40 741 6 auxrank_5643 (by decide) (by decide)

private theorem auxrank_5723 : Nat.count Nat.Prime 5723 = 753 :=
  rank_run 5683 40 747 6 auxrank_5683 (by decide) (by decide)

private theorem auxrank_5763 : Nat.count Nat.Prime 5763 = 757 :=
  rank_run 5723 40 753 4 auxrank_5723 (by decide) (by decide)

private theorem auxrank_5803 : Nat.count Nat.Prime 5803 = 761 :=
  rank_run 5763 40 757 4 auxrank_5763 (by decide) (by decide)

private theorem rank_764 : Nat.count Nat.Prime 5821 = 763 :=
  rank_run 5803 18 761 2 auxrank_5803 (by decide) (by decide)

private theorem good_764 : Root 764 :=
  root_run 764 5821 [2, 2, 3, 5, 97] (by decide) (by decide) rank_764 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5861 : Nat.count Nat.Prime 5861 = 770 :=
  rank_run 5821 40 763 7 rank_764 (by decide) (by decide)

private theorem auxrank_5901 : Nat.count Nat.Prime 5901 = 776 :=
  rank_run 5861 40 770 6 auxrank_5861 (by decide) (by decide)

private theorem rank_780 : Nat.count Nat.Prime 5939 = 779 :=
  rank_run 5901 38 776 3 auxrank_5901 (by decide) (by decide)

private theorem good_780 : Root 780 :=
  root_run 780 5939 [2, 2969] (by decide) (by decide) rank_780 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_5979 : Nat.count Nat.Prime 5979 = 781 :=
  rank_run 5939 40 779 2 rank_780 (by decide) (by decide)

private theorem auxrank_6019 : Nat.count Nat.Prime 6019 = 785 :=
  rank_run 5979 40 781 4 auxrank_5979 (by decide) (by decide)

private theorem rank_787 : Nat.count Nat.Prime 6037 = 786 :=
  rank_run 6019 18 785 1 auxrank_6019 (by decide) (by decide)

private theorem good_787 : Root 787 :=
  root_run 787 6037 [2, 2, 3, 503] (by decide) (by decide) rank_787 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_6077 : Nat.count Nat.Prime 6077 = 792 :=
  rank_run 6037 40 786 6 rank_787 (by decide) (by decide)

private theorem auxrank_6117 : Nat.count Nat.Prime 6117 = 797 :=
  rank_run 6077 40 792 5 auxrank_6077 (by decide) (by decide)

private theorem auxrank_6157 : Nat.count Nat.Prime 6157 = 802 :=
  rank_run 6117 40 797 5 auxrank_6117 (by decide) (by decide)

private theorem rank_804 : Nat.count Nat.Prime 6173 = 803 :=
  rank_run 6157 16 802 1 auxrank_6157 (by decide) (by decide)

private theorem good_804 : Root 804 :=
  root_run 804 6173 [2, 2, 1543] (by decide) (by decide) rank_804 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_6213 : Nat.count Nat.Prime 6213 = 808 :=
  rank_run 6173 40 803 5 rank_804 (by decide) (by decide)

private theorem auxrank_6253 : Nat.count Nat.Prime 6253 = 812 :=
  rank_run 6213 40 808 4 auxrank_6213 (by decide) (by decide)

private theorem rank_817 : Nat.count Nat.Prime 6277 = 816 :=
  rank_run 6253 24 812 4 auxrank_6253 (by decide) (by decide)

private theorem good_817 : Root 817 :=
  root_run 817 6277 [2, 2, 3, 523] (by decide) (by decide) rank_817 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_6317 : Nat.count Nat.Prime 6317 = 821 :=
  rank_run 6277 40 816 5 rank_817 (by decide) (by decide)

private theorem rank_823 : Nat.count Nat.Prime 6323 = 822 :=
  rank_run 6317 6 821 1 auxrank_6317 (by decide) (by decide)

private theorem good_823 : Root 823 :=
  root_run 823 6323 [2, 29, 109] (by decide) (by decide) rank_823 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_6363 : Nat.count Nat.Prime 6363 = 829 :=
  rank_run 6323 40 822 7 rank_823 (by decide) (by decide)

private theorem auxrank_6403 : Nat.count Nat.Prime 6403 = 834 :=
  rank_run 6363 40 829 5 auxrank_6363 (by decide) (by decide)

private theorem auxrank_6443 : Nat.count Nat.Prime 6443 = 836 :=
  rank_run 6403 40 834 2 auxrank_6403 (by decide) (by decide)

private theorem rank_840 : Nat.count Nat.Prime 6473 = 839 :=
  rank_run 6443 30 836 3 auxrank_6443 (by decide) (by decide)

private theorem good_840 : Root 840 :=
  root_run 840 6473 [2, 2, 2, 809] (by decide) (by decide) rank_840 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_6513 : Nat.count Nat.Prime 6513 = 842 :=
  rank_run 6473 40 839 3 rank_840 (by decide) (by decide)

private theorem auxrank_6553 : Nat.count Nat.Prime 6553 = 846 :=
  rank_run 6513 40 842 4 auxrank_6513 (by decide) (by decide)

private theorem auxrank_6593 : Nat.count Nat.Prime 6593 = 852 :=
  rank_run 6553 40 846 6 auxrank_6553 (by decide) (by decide)

private theorem auxrank_6633 : Nat.count Nat.Prime 6633 = 855 :=
  rank_run 6593 40 852 3 auxrank_6593 (by decide) (by decide)

private theorem rank_857 : Nat.count Nat.Prime 6653 = 856 :=
  rank_run 6633 20 855 1 auxrank_6633 (by decide) (by decide)

private theorem good_857 : Root 857 :=
  root_run 857 6653 [2, 2, 1663] (by decide) (by decide) rank_857 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_6693 : Nat.count Nat.Prime 6693 = 863 :=
  rank_run 6653 40 856 7 rank_857 (by decide) (by decide)

private theorem auxrank_6733 : Nat.count Nat.Prime 6733 = 867 :=
  rank_run 6693 40 863 4 auxrank_6693 (by decide) (by decide)

private theorem auxrank_6773 : Nat.count Nat.Prime 6773 = 871 :=
  rank_run 6733 40 867 4 auxrank_6733 (by decide) (by decide)

private theorem auxrank_6813 : Nat.count Nat.Prime 6813 = 876 :=
  rank_run 6773 40 871 5 auxrank_6773 (by decide) (by decide)

private theorem auxrank_6853 : Nat.count Nat.Prime 6853 = 881 :=
  rank_run 6813 40 876 5 auxrank_6813 (by decide) (by decide)

private theorem auxrank_6893 : Nat.count Nat.Prime 6893 = 886 :=
  rank_run 6853 40 881 5 auxrank_6853 (by decide) (by decide)

private theorem auxrank_6933 : Nat.count Nat.Prime 6933 = 890 :=
  rank_run 6893 40 886 4 auxrank_6893 (by decide) (by decide)

private theorem auxrank_6973 : Nat.count Nat.Prime 6973 = 896 :=
  rank_run 6933 40 890 6 auxrank_6933 (by decide) (by decide)

private theorem rank_897 : Nat.count Nat.Prime 6977 = 896 :=
  rank_run 6973 4 896 0 auxrank_6973 (by decide) (by decide)

private theorem good_897 : Root 897 :=
  root_run 897 6977 [2, 2, 2, 2, 2, 2, 109] (by decide) (by decide) rank_897 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_898 : Nat.count Nat.Prime 6983 = 897 :=
  rank_run 6977 6 896 1 rank_897 (by decide) (by decide)

private theorem good_898 : Root 898 :=
  root_run 898 6983 [2, 3491] (by decide) (by decide) rank_898 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_903 : Nat.count Nat.Prime 7019 = 902 :=
  rank_run 6983 36 897 5 rank_898 (by decide) (by decide)

private theorem good_903 : Root 903 :=
  root_run 903 7019 [2, 11, 11, 29] (by decide) (by decide) rank_903 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_7059 : Nat.count Nat.Prime 7059 = 907 :=
  rank_run 7019 40 902 5 rank_903 (by decide) (by decide)

private theorem auxrank_7099 : Nat.count Nat.Prime 7099 = 909 :=
  rank_run 7059 40 907 2 auxrank_7059 (by decide) (by decide)

private theorem rank_914 : Nat.count Nat.Prime 7129 = 913 :=
  rank_run 7099 30 909 4 auxrank_7099 (by decide) (by decide)

private theorem good_914 : Root 914 :=
  root_run 914 7129 [2, 2, 2, 3, 3, 3, 3, 11] (by decide) (by decide) rank_914 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_7169 : Nat.count Nat.Prime 7169 = 916 :=
  rank_run 7129 40 913 3 rank_914 (by decide) (by decide)

private theorem auxrank_7209 : Nat.count Nat.Prime 7209 = 920 :=
  rank_run 7169 40 916 4 auxrank_7169 (by decide) (by decide)

private theorem auxrank_7249 : Nat.count Nat.Prime 7249 = 927 :=
  rank_run 7209 40 920 7 auxrank_7209 (by decide) (by decide)

private theorem auxrank_7289 : Nat.count Nat.Prime 7289 = 929 :=
  rank_run 7249 40 927 2 auxrank_7249 (by decide) (by decide)

private theorem auxrank_7329 : Nat.count Nat.Prime 7329 = 933 :=
  rank_run 7289 40 929 4 auxrank_7289 (by decide) (by decide)

private theorem rank_937 : Nat.count Nat.Prime 7351 = 936 :=
  rank_run 7329 22 933 3 auxrank_7329 (by decide) (by decide)

private theorem good_937 : Root 937 :=
  root_run 937 7351 [2, 3, 5, 5, 7, 7] (by decide) (by decide) rank_937 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_7391 : Nat.count Nat.Prime 7391 = 938 :=
  rank_run 7351 40 936 2 rank_937 (by decide) (by decide)

private theorem auxrank_7431 : Nat.count Nat.Prime 7431 = 941 :=
  rank_run 7391 40 938 3 auxrank_7391 (by decide) (by decide)

private theorem auxrank_7471 : Nat.count Nat.Prime 7471 = 945 :=
  rank_run 7431 40 941 4 auxrank_7431 (by decide) (by decide)

private theorem auxrank_7511 : Nat.count Nat.Prime 7511 = 951 :=
  rank_run 7471 40 945 6 auxrank_7471 (by decide) (by decide)

private theorem auxrank_7551 : Nat.count Nat.Prime 7551 = 958 :=
  rank_run 7511 40 951 7 auxrank_7511 (by decide) (by decide)

private theorem auxrank_7591 : Nat.count Nat.Prime 7591 = 964 :=
  rank_run 7551 40 958 6 auxrank_7551 (by decide) (by decide)

private theorem auxrank_7631 : Nat.count Nat.Prime 7631 = 968 :=
  rank_run 7591 40 964 4 auxrank_7591 (by decide) (by decide)

private theorem auxrank_7671 : Nat.count Nat.Prime 7671 = 972 :=
  rank_run 7631 40 968 4 auxrank_7631 (by decide) (by decide)

private theorem auxrank_7711 : Nat.count Nat.Prime 7711 = 978 :=
  rank_run 7671 40 972 6 auxrank_7671 (by decide) (by decide)

private theorem auxrank_7751 : Nat.count Nat.Prime 7751 = 982 :=
  rank_run 7711 40 978 4 auxrank_7711 (by decide) (by decide)

private theorem rank_986 : Nat.count Nat.Prime 7789 = 985 :=
  rank_run 7751 38 982 3 auxrank_7751 (by decide) (by decide)

private theorem good_986 : Root 986 :=
  root_run 986 7789 [2, 2, 3, 11, 59] (by decide) (by decide) rank_986 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_7829 : Nat.count Nat.Prime 7829 = 989 :=
  rank_run 7789 40 985 4 rank_986 (by decide) (by decide)

private theorem auxrank_7869 : Nat.count Nat.Prime 7869 = 993 :=
  rank_run 7829 40 989 4 auxrank_7829 (by decide) (by decide)

private theorem auxrank_7909 : Nat.count Nat.Prime 7909 = 999 :=
  rank_run 7869 40 993 6 auxrank_7869 (by decide) (by decide)

private theorem rank_1003 : Nat.count Nat.Prime 7937 = 1002 :=
  rank_run 7909 28 999 3 auxrank_7909 (by decide) (by decide)

private theorem good_1003 : Root 1003 :=
  root_run 1003 7937 [2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide) rank_1003 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1004 : Nat.count Nat.Prime 7949 = 1003 :=
  rank_run 7937 12 1002 1 rank_1003 (by decide) (by decide)

private theorem good_1004 : Root 1004 :=
  root_run 1004 7949 [2, 2, 1987] (by decide) (by decide) rank_1004 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_7989 : Nat.count Nat.Prime 7989 = 1006 :=
  rank_run 7949 40 1003 3 rank_1004 (by decide) (by decide)

private theorem auxrank_8029 : Nat.count Nat.Prime 8029 = 1010 :=
  rank_run 7989 40 1006 4 auxrank_7989 (by decide) (by decide)

private theorem auxrank_8069 : Nat.count Nat.Prime 8069 = 1013 :=
  rank_run 8029 40 1010 3 auxrank_8029 (by decide) (by decide)

private theorem auxrank_8109 : Nat.count Nat.Prime 8109 = 1019 :=
  rank_run 8069 40 1013 6 auxrank_8069 (by decide) (by decide)

private theorem auxrank_8149 : Nat.count Nat.Prime 8149 = 1023 :=
  rank_run 8109 40 1019 4 auxrank_8109 (by decide) (by decide)

private theorem auxrank_8189 : Nat.count Nat.Prime 8189 = 1027 :=
  rank_run 8149 40 1023 4 auxrank_8149 (by decide) (by decide)

private theorem auxrank_8229 : Nat.count Nat.Prime 8229 = 1031 :=
  rank_run 8189 40 1027 4 auxrank_8189 (by decide) (by decide)

private theorem auxrank_8269 : Nat.count Nat.Prime 8269 = 1036 :=
  rank_run 8229 40 1031 5 auxrank_8229 (by decide) (by decide)

private theorem rank_1042 : Nat.count Nat.Prime 8297 = 1041 :=
  rank_run 8269 28 1036 5 auxrank_8269 (by decide) (by decide)

private theorem good_1042 : Root 1042 :=
  root_run 1042 8297 [2, 2, 2, 17, 61] (by decide) (by decide) rank_1042 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_8337 : Nat.count Nat.Prime 8337 = 1045 :=
  rank_run 8297 40 1041 4 rank_1042 (by decide) (by decide)

private theorem auxrank_8377 : Nat.count Nat.Prime 8377 = 1048 :=
  rank_run 8337 40 1045 3 auxrank_8337 (by decide) (by decide)

private theorem auxrank_8417 : Nat.count Nat.Prime 8417 = 1051 :=
  rank_run 8377 40 1048 3 auxrank_8377 (by decide) (by decide)

private theorem rank_1052 : Nat.count Nat.Prime 8419 = 1051 :=
  rank_run 8417 2 1051 0 auxrank_8417 (by decide) (by decide)

private theorem good_1052 : Root 1052 :=
  root_run 1052 8419 [2, 3, 23, 61] (by decide) (by decide) rank_1052 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_8459 : Nat.count Nat.Prime 8459 = 1057 :=
  rank_run 8419 40 1051 6 rank_1052 (by decide) (by decide)

private theorem auxrank_8499 : Nat.count Nat.Prime 8499 = 1059 :=
  rank_run 8459 40 1057 2 auxrank_8459 (by decide) (by decide)

private theorem rank_1063 : Nat.count Nat.Prime 8527 = 1062 :=
  rank_run 8499 28 1059 3 auxrank_8499 (by decide) (by decide)

private theorem good_1063 : Root 1063 :=
  root_run 1063 8527 [2, 3, 7, 7, 29] (by decide) (by decide) rank_1063 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_8567 : Nat.count Nat.Prime 8567 = 1067 :=
  rank_run 8527 40 1062 5 rank_1063 (by decide) (by decide)

private theorem auxrank_8607 : Nat.count Nat.Prime 8607 = 1071 :=
  rank_run 8567 40 1067 4 auxrank_8567 (by decide) (by decide)

private theorem auxrank_8647 : Nat.count Nat.Prime 8647 = 1076 :=
  rank_run 8607 40 1071 5 auxrank_8607 (by decide) (by decide)

private theorem rank_1079 : Nat.count Nat.Prime 8669 = 1078 :=
  rank_run 8647 22 1076 2 auxrank_8647 (by decide) (by decide)

private theorem good_1079 : Root 1079 :=
  root_run 1079 8669 [2, 2, 11, 197] (by decide) (by decide) rank_1079 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1082 : Nat.count Nat.Prime 8689 = 1081 :=
  rank_run 8669 20 1078 3 rank_1079 (by decide) (by decide)

private theorem good_1082 : Root 1082 :=
  root_run 1082 8689 [2, 2, 2, 2, 3, 181] (by decide) (by decide) rank_1082 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_8729 : Nat.count Nat.Prime 8729 = 1087 :=
  rank_run 8689 40 1081 6 rank_1082 (by decide) (by decide)

private theorem rank_1090 : Nat.count Nat.Prime 8741 = 1089 :=
  rank_run 8729 12 1087 2 auxrank_8729 (by decide) (by decide)

private theorem good_1090 : Root 1090 :=
  root_run 1090 8741 [2, 2, 5, 19, 23] (by decide) (by decide) rank_1090 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1091 : Nat.count Nat.Prime 8747 = 1090 :=
  rank_run 8741 6 1089 1 rank_1090 (by decide) (by decide)

private theorem good_1091 : Root 1091 :=
  root_run 1091 8747 [2, 4373] (by decide) (by decide) rank_1091 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_8787 : Nat.count Nat.Prime 8787 = 1095 :=
  rank_run 8747 40 1090 5 rank_1091 (by decide) (by decide)

private theorem auxrank_8827 : Nat.count Nat.Prime 8827 = 1099 :=
  rank_run 8787 40 1095 4 auxrank_8787 (by decide) (by decide)

private theorem auxrank_8867 : Nat.count Nat.Prime 8867 = 1105 :=
  rank_run 8827 40 1099 6 auxrank_8827 (by decide) (by decide)

private theorem rank_1107 : Nat.count Nat.Prime 8887 = 1106 :=
  rank_run 8867 20 1105 1 auxrank_8867 (by decide) (by decide)

private theorem good_1107 : Root 1107 :=
  root_run 1107 8887 [2, 3, 1481] (by decide) (by decide) rank_1107 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_8927 : Nat.count Nat.Prime 8927 = 1109 :=
  rank_run 8887 40 1106 3 rank_1107 (by decide) (by decide)

private theorem auxrank_8967 : Nat.count Nat.Prime 8967 = 1114 :=
  rank_run 8927 40 1109 5 auxrank_8927 (by decide) (by decide)

private theorem rank_1119 : Nat.count Nat.Prime 9007 = 1118 :=
  rank_run 8967 40 1114 4 auxrank_8967 (by decide) (by decide)

private theorem good_1119 : Root 1119 :=
  root_run 1119 9007 [2, 3, 19, 79] (by decide) (by decide) rank_1119 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1123 : Nat.count Nat.Prime 9041 = 1122 :=
  rank_run 9007 34 1118 4 rank_1119 (by decide) (by decide)

private theorem good_1123 : Root 1123 :=
  root_run 1123 9041 [2, 2, 2, 2, 5, 113] (by decide) (by decide) rank_1123 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_9081 : Nat.count Nat.Prime 9081 = 1127 :=
  rank_run 9041 40 1122 5 rank_1123 (by decide) (by decide)

private theorem auxrank_9121 : Nat.count Nat.Prime 9121 = 1130 :=
  rank_run 9081 40 1127 3 auxrank_9081 (by decide) (by decide)

private theorem rank_1134 : Nat.count Nat.Prime 9151 = 1133 :=
  rank_run 9121 30 1130 3 auxrank_9121 (by decide) (by decide)

private theorem good_1134 : Root 1134 :=
  root_run 1134 9151 [2, 3, 5, 5, 61] (by decide) (by decide) rank_1134 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1137 : Nat.count Nat.Prime 9173 = 1136 :=
  rank_run 9151 22 1133 3 rank_1134 (by decide) (by decide)

private theorem good_1137 : Root 1137 :=
  root_run 1137 9173 [2, 2, 2293] (by decide) (by decide) rank_1137 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_9213 : Nat.count Nat.Prime 9213 = 1142 :=
  rank_run 9173 40 1136 6 rank_1137 (by decide) (by decide)

private theorem auxrank_9253 : Nat.count Nat.Prime 9253 = 1146 :=
  rank_run 9213 40 1142 4 auxrank_9213 (by decide) (by decide)

private theorem auxrank_9293 : Nat.count Nat.Prime 9293 = 1150 :=
  rank_run 9253 40 1146 4 auxrank_9253 (by decide) (by decide)

private theorem rank_1154 : Nat.count Nat.Prime 9323 = 1153 :=
  rank_run 9293 30 1150 3 auxrank_9293 (by decide) (by decide)

private theorem good_1154 : Root 1154 :=
  root_run 1154 9323 [2, 59, 79] (by decide) (by decide) rank_1154 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_9363 : Nat.count Nat.Prime 9363 = 1158 :=
  rank_run 9323 40 1153 5 rank_1154 (by decide) (by decide)

private theorem rank_1163 : Nat.count Nat.Prime 9403 = 1162 :=
  rank_run 9363 40 1158 4 auxrank_9363 (by decide) (by decide)

private theorem good_1163 : Root 1163 :=
  root_run 1163 9403 [2, 3, 1567] (by decide) (by decide) rank_1163 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_9443 : Nat.count Nat.Prime 9443 = 1170 :=
  rank_run 9403 40 1162 8 rank_1163 (by decide) (by decide)

private theorem auxrank_9483 : Nat.count Nat.Prime 9483 = 1175 :=
  rank_run 9443 40 1170 5 auxrank_9443 (by decide) (by decide)

private theorem auxrank_9523 : Nat.count Nat.Prime 9523 = 1179 :=
  rank_run 9483 40 1175 4 auxrank_9483 (by decide) (by decide)

private theorem auxrank_9563 : Nat.count Nat.Prime 9563 = 1183 :=
  rank_run 9523 40 1179 4 auxrank_9523 (by decide) (by decide)

private theorem auxrank_9603 : Nat.count Nat.Prime 9603 = 1185 :=
  rank_run 9563 40 1183 2 auxrank_9563 (by decide) (by decide)

private theorem rank_1187 : Nat.count Nat.Prime 9619 = 1186 :=
  rank_run 9603 16 1185 1 auxrank_9603 (by decide) (by decide)

private theorem good_1187 : Root 1187 :=
  root_run 1187 9619 [2, 3, 7, 229] (by decide) (by decide) rank_1187 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_9659 : Nat.count Nat.Prime 9659 = 1192 :=
  rank_run 9619 40 1186 6 rank_1187 (by decide) (by decide)

private theorem auxrank_9699 : Nat.count Nat.Prime 9699 = 1197 :=
  rank_run 9659 40 1192 5 auxrank_9659 (by decide) (by decide)

private theorem auxrank_9739 : Nat.count Nat.Prime 9739 = 1200 :=
  rank_run 9699 40 1197 3 auxrank_9699 (by decide) (by decide)

private theorem rank_1205 : Nat.count Nat.Prime 9769 = 1204 :=
  rank_run 9739 30 1200 4 auxrank_9739 (by decide) (by decide)

private theorem good_1205 : Root 1205 :=
  root_run 1205 9769 [2, 2, 2, 3, 11, 37] (by decide) (by decide) rank_1205 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_9809 : Nat.count Nat.Prime 9809 = 1209 :=
  rank_run 9769 40 1204 5 rank_1205 (by decide) (by decide)

private theorem auxrank_9849 : Nat.count Nat.Prime 9849 = 1214 :=
  rank_run 9809 40 1209 5 auxrank_9809 (by decide) (by decide)

private theorem auxrank_9889 : Nat.count Nat.Prime 9889 = 1220 :=
  rank_run 9849 40 1214 6 auxrank_9849 (by decide) (by decide)

private theorem auxrank_9929 : Nat.count Nat.Prime 9929 = 1223 :=
  rank_run 9889 40 1220 3 auxrank_9889 (by decide) (by decide)

private theorem auxrank_9969 : Nat.count Nat.Prime 9969 = 1228 :=
  rank_run 9929 40 1223 5 auxrank_9929 (by decide) (by decide)

private theorem auxrank_10009 : Nat.count Nat.Prime 10009 = 1230 :=
  rank_run 9969 40 1228 2 auxrank_9969 (by decide) (by decide)

private theorem auxrank_10049 : Nat.count Nat.Prime 10049 = 1233 :=
  rank_run 10009 40 1230 3 auxrank_10009 (by decide) (by decide)

private theorem rank_1235 : Nat.count Nat.Prime 10067 = 1234 :=
  rank_run 10049 18 1233 1 auxrank_10049 (by decide) (by decide)

private theorem good_1235 : Root 1235 :=
  root_run 1235 10067 [2, 7, 719] (by decide) (by decide) rank_1235 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1237 : Nat.count Nat.Prime 10079 = 1236 :=
  rank_run 10067 12 1234 2 rank_1235 (by decide) (by decide)

private theorem good_1237 : Root 1237 :=
  root_run 1237 10079 [2, 5039] (by decide) (by decide) rank_1237 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10119 : Nat.count Nat.Prime 10119 = 1242 :=
  rank_run 10079 40 1236 6 rank_1237 (by decide) (by decide)

private theorem auxrank_10159 : Nat.count Nat.Prime 10159 = 1246 :=
  rank_run 10119 40 1242 4 auxrank_10119 (by decide) (by decide)

private theorem rank_1248 : Nat.count Nat.Prime 10163 = 1247 :=
  rank_run 10159 4 1246 1 auxrank_10159 (by decide) (by decide)

private theorem good_1248 : Root 1248 :=
  root_run 1248 10163 [2, 5081] (by decide) (by decide) rank_1248 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1249 : Nat.count Nat.Prime 10169 = 1248 :=
  rank_run 10163 6 1247 1 rank_1248 (by decide) (by decide)

private theorem good_1249 : Root 1249 :=
  root_run 1249 10169 [2, 2, 2, 31, 41] (by decide) (by decide) rank_1249 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10209 : Nat.count Nat.Prime 10209 = 1252 :=
  rank_run 10169 40 1248 4 rank_1249 (by decide) (by decide)

private theorem auxrank_10249 : Nat.count Nat.Prime 10249 = 1256 :=
  rank_run 10209 40 1252 4 auxrank_10209 (by decide) (by decide)

private theorem rank_1258 : Nat.count Nat.Prime 10259 = 1257 :=
  rank_run 10249 10 1256 1 auxrank_10249 (by decide) (by decide)

private theorem good_1258 : Root 1258 :=
  root_run 1258 10259 [2, 23, 223] (by decide) (by decide) rank_1258 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10299 : Nat.count Nat.Prime 10299 = 1262 :=
  rank_run 10259 40 1257 5 rank_1258 (by decide) (by decide)

private theorem auxrank_10339 : Nat.count Nat.Prime 10339 = 1269 :=
  rank_run 10299 40 1262 7 auxrank_10299 (by decide) (by decide)

private theorem rank_1270 : Nat.count Nat.Prime 10343 = 1269 :=
  rank_run 10339 4 1269 0 auxrank_10339 (by decide) (by decide)

private theorem good_1270 : Root 1270 :=
  root_run 1270 10343 [2, 5171] (by decide) (by decide) rank_1270 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1271 : Nat.count Nat.Prime 10357 = 1270 :=
  rank_run 10343 14 1269 1 rank_1270 (by decide) (by decide)

private theorem good_1271 : Root 1271 :=
  root_run 1271 10357 [2, 2, 3, 863] (by decide) (by decide) rank_1271 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10397 : Nat.count Nat.Prime 10397 = 1273 :=
  rank_run 10357 40 1270 3 rank_1271 (by decide) (by decide)

private theorem auxrank_10437 : Nat.count Nat.Prime 10437 = 1277 :=
  rank_run 10397 40 1273 4 auxrank_10397 (by decide) (by decide)

private theorem auxrank_10477 : Nat.count Nat.Prime 10477 = 1281 :=
  rank_run 10437 40 1277 4 auxrank_10437 (by decide) (by decide)

private theorem rank_1284 : Nat.count Nat.Prime 10499 = 1283 :=
  rank_run 10477 22 1281 2 auxrank_10477 (by decide) (by decide)

private theorem good_1284 : Root 1284 :=
  root_run 1284 10499 [2, 29, 181] (by decide) (by decide) rank_1284 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10539 : Nat.count Nat.Prime 10539 = 1288 :=
  rank_run 10499 40 1283 5 rank_1284 (by decide) (by decide)

private theorem auxrank_10579 : Nat.count Nat.Prime 10579 = 1290 :=
  rank_run 10539 40 1288 2 auxrank_10539 (by decide) (by decide)

private theorem rank_1291 : Nat.count Nat.Prime 10589 = 1290 :=
  rank_run 10579 10 1290 0 auxrank_10579 (by decide) (by decide)

private theorem good_1291 : Root 1291 :=
  root_run 1291 10589 [2, 2, 2647] (by decide) (by decide) rank_1291 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10629 : Nat.count Nat.Prime 10629 = 1296 :=
  rank_run 10589 40 1290 6 rank_1291 (by decide) (by decide)

private theorem rank_1298 : Nat.count Nat.Prime 10639 = 1297 :=
  rank_run 10629 10 1296 1 auxrank_10629 (by decide) (by decide)

private theorem good_1298 : Root 1298 :=
  root_run 1298 10639 [2, 3, 3, 3, 197] (by decide) (by decide) rank_1298 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10679 : Nat.count Nat.Prime 10679 = 1302 :=
  rank_run 10639 40 1297 5 rank_1298 (by decide) (by decide)

private theorem auxrank_10719 : Nat.count Nat.Prime 10719 = 1306 :=
  rank_run 10679 40 1302 4 auxrank_10679 (by decide) (by decide)

private theorem auxrank_10759 : Nat.count Nat.Prime 10759 = 1311 :=
  rank_run 10719 40 1306 5 auxrank_10719 (by decide) (by decide)

private theorem auxrank_10799 : Nat.count Nat.Prime 10799 = 1314 :=
  rank_run 10759 40 1311 3 auxrank_10759 (by decide) (by decide)

private theorem auxrank_10839 : Nat.count Nat.Prime 10839 = 1317 :=
  rank_run 10799 40 1314 3 auxrank_10799 (by decide) (by decide)

private theorem rank_1322 : Nat.count Nat.Prime 10867 = 1321 :=
  rank_run 10839 28 1317 4 auxrank_10839 (by decide) (by decide)

private theorem good_1322 : Root 1322 :=
  root_run 1322 10867 [2, 3, 1811] (by decide) (by decide) rank_1322 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10907 : Nat.count Nat.Prime 10907 = 1326 :=
  rank_run 10867 40 1321 5 rank_1322 (by decide) (by decide)

private theorem rank_1327 : Nat.count Nat.Prime 10909 = 1326 :=
  rank_run 10907 2 1326 0 auxrank_10907 (by decide) (by decide)

private theorem good_1327 : Root 1327 :=
  root_run 1327 10909 [2, 2, 3, 3, 3, 101] (by decide) (by decide) rank_1327 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_10949 : Nat.count Nat.Prime 10949 = 1329 :=
  rank_run 10909 40 1326 3 rank_1327 (by decide) (by decide)

private theorem auxrank_10989 : Nat.count Nat.Prime 10989 = 1334 :=
  rank_run 10949 40 1329 5 auxrank_10949 (by decide) (by decide)

private theorem auxrank_11029 : Nat.count Nat.Prime 11029 = 1337 :=
  rank_run 10989 40 1334 3 auxrank_10989 (by decide) (by decide)

private theorem rank_1341 : Nat.count Nat.Prime 11069 = 1340 :=
  rank_run 11029 40 1337 3 auxrank_11029 (by decide) (by decide)

private theorem good_1341 : Root 1341 :=
  root_run 1341 11069 [2, 2, 2767] (by decide) (by decide) rank_1341 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1343 : Nat.count Nat.Prime 11083 = 1342 :=
  rank_run 11069 14 1340 2 rank_1341 (by decide) (by decide)

private theorem good_1343 : Root 1343 :=
  root_run 1343 11083 [2, 3, 1847] (by decide) (by decide) rank_1343 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11123 : Nat.count Nat.Prime 11123 = 1348 :=
  rank_run 11083 40 1342 6 rank_1343 (by decide) (by decide)

private theorem rank_1350 : Nat.count Nat.Prime 11149 = 1349 :=
  rank_run 11123 26 1348 1 auxrank_11123 (by decide) (by decide)

private theorem good_1350 : Root 1350 :=
  root_run 1350 11149 [2, 2, 3, 929] (by decide) (by decide) rank_1350 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11189 : Nat.count Nat.Prime 11189 = 1355 :=
  rank_run 11149 40 1349 6 rank_1350 (by decide) (by decide)

private theorem auxrank_11229 : Nat.count Nat.Prime 11229 = 1357 :=
  rank_run 11189 40 1355 2 auxrank_11189 (by decide) (by decide)

private theorem auxrank_11269 : Nat.count Nat.Prime 11269 = 1362 :=
  rank_run 11229 40 1357 5 auxrank_11229 (by decide) (by decide)

private theorem rank_1364 : Nat.count Nat.Prime 11279 = 1363 :=
  rank_run 11269 10 1362 1 auxrank_11269 (by decide) (by decide)

private theorem good_1364 : Root 1364 :=
  root_run 1364 11279 [2, 5639] (by decide) (by decide) rank_1364 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11319 : Nat.count Nat.Prime 11319 = 1368 :=
  rank_run 11279 40 1363 5 rank_1364 (by decide) (by decide)

private theorem auxrank_11359 : Nat.count Nat.Prime 11359 = 1372 :=
  rank_run 11319 40 1368 4 auxrank_11319 (by decide) (by decide)

private theorem auxrank_11399 : Nat.count Nat.Prime 11399 = 1375 :=
  rank_run 11359 40 1372 3 auxrank_11359 (by decide) (by decide)

private theorem auxrank_11439 : Nat.count Nat.Prime 11439 = 1379 :=
  rank_run 11399 40 1375 4 auxrank_11399 (by decide) (by decide)

private theorem rank_1380 : Nat.count Nat.Prime 11443 = 1379 :=
  rank_run 11439 4 1379 0 auxrank_11439 (by decide) (by decide)

private theorem good_1380 : Root 1380 :=
  root_run 1380 11443 [2, 3, 1907] (by decide) (by decide) rank_1380 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11483 : Nat.count Nat.Prime 11483 = 1383 :=
  rank_run 11443 40 1379 4 rank_1380 (by decide) (by decide)

private theorem rank_1388 : Nat.count Nat.Prime 11503 = 1387 :=
  rank_run 11483 20 1383 4 auxrank_11483 (by decide) (by decide)

private theorem good_1388 : Root 1388 :=
  root_run 1388 11503 [2, 3, 3, 3, 3, 71] (by decide) (by decide) rank_1388 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1389 : Nat.count Nat.Prime 11519 = 1388 :=
  rank_run 11503 16 1387 1 rank_1388 (by decide) (by decide)

private theorem good_1389 : Root 1389 :=
  root_run 1389 11519 [2, 13, 443] (by decide) (by decide) rank_1389 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11559 : Nat.count Nat.Prime 11559 = 1392 :=
  rank_run 11519 40 1388 4 rank_1389 (by decide) (by decide)

private theorem auxrank_11599 : Nat.count Nat.Prime 11599 = 1396 :=
  rank_run 11559 40 1392 4 auxrank_11559 (by decide) (by decide)

private theorem auxrank_11639 : Nat.count Nat.Prime 11639 = 1399 :=
  rank_run 11599 40 1396 3 auxrank_11599 (by decide) (by decide)

private theorem rank_1401 : Nat.count Nat.Prime 11677 = 1400 :=
  rank_run 11639 38 1399 1 auxrank_11639 (by decide) (by decide)

private theorem good_1401 : Root 1401 :=
  root_run 1401 11677 [2, 2, 3, 7, 139] (by decide) (by decide) rank_1401 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11717 : Nat.count Nat.Prime 11717 = 1405 :=
  rank_run 11677 40 1400 5 rank_1401 (by decide) (by decide)

private theorem rank_1409 : Nat.count Nat.Prime 11743 = 1408 :=
  rank_run 11717 26 1405 3 auxrank_11717 (by decide) (by decide)

private theorem good_1409 : Root 1409 :=
  root_run 1409 11743 [2, 3, 19, 103] (by decide) (by decide) rank_1409 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11783 : Nat.count Nat.Prime 11783 = 1411 :=
  rank_run 11743 40 1408 3 rank_1409 (by decide) (by decide)

private theorem rank_1416 : Nat.count Nat.Prime 11813 = 1415 :=
  rank_run 11783 30 1411 4 auxrank_11783 (by decide) (by decide)

private theorem good_1416 : Root 1416 :=
  root_run 1416 11813 [2, 2, 2953] (by decide) (by decide) rank_1416 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1419 : Nat.count Nat.Prime 11831 = 1418 :=
  rank_run 11813 18 1415 3 rank_1416 (by decide) (by decide)

private theorem good_1419 : Root 1419 :=
  root_run 1419 11831 [2, 5, 7, 13, 13] (by decide) (by decide) rank_1419 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1423 : Nat.count Nat.Prime 11867 = 1422 :=
  rank_run 11831 36 1418 4 rank_1419 (by decide) (by decide)

private theorem good_1423 : Root 1423 :=
  root_run 1423 11867 [2, 17, 349] (by decide) (by decide) rank_1423 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1426 : Nat.count Nat.Prime 11903 = 1425 :=
  rank_run 11867 36 1422 3 rank_1423 (by decide) (by decide)

private theorem good_1426 : Root 1426 :=
  root_run 1426 11903 [2, 11, 541] (by decide) (by decide) rank_1426 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1431 : Nat.count Nat.Prime 11939 = 1430 :=
  rank_run 11903 36 1425 5 rank_1426 (by decide) (by decide)

private theorem good_1431 : Root 1431 :=
  root_run 1431 11939 [2, 47, 127] (by decide) (by decide) rank_1431 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_11979 : Nat.count Nat.Prime 11979 = 1436 :=
  rank_run 11939 40 1430 6 rank_1431 (by decide) (by decide)

private theorem rank_1437 : Nat.count Nat.Prime 11981 = 1436 :=
  rank_run 11979 2 1436 0 auxrank_11979 (by decide) (by decide)

private theorem good_1437 : Root 1437 :=
  root_run 1437 11981 [2, 2, 5, 599] (by decide) (by decide) rank_1437 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_12021 : Nat.count Nat.Prime 12021 = 1440 :=
  rank_run 11981 40 1436 4 rank_1437 (by decide) (by decide)

private theorem auxrank_12061 : Nat.count Nat.Prime 12061 = 1444 :=
  rank_run 12021 40 1440 4 auxrank_12021 (by decide) (by decide)

private theorem auxrank_12101 : Nat.count Nat.Prime 12101 = 1447 :=
  rank_run 12061 40 1444 3 auxrank_12061 (by decide) (by decide)

private theorem auxrank_12141 : Nat.count Nat.Prime 12141 = 1452 :=
  rank_run 12101 40 1447 5 auxrank_12101 (by decide) (by decide)

private theorem rank_1453 : Nat.count Nat.Prime 12143 = 1452 :=
  rank_run 12141 2 1452 0 auxrank_12141 (by decide) (by decide)

private theorem good_1453 : Root 1453 :=
  root_run 1453 12143 [2, 13, 467] (by decide) (by decide) rank_1453 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_12183 : Nat.count Nat.Prime 12183 = 1457 :=
  rank_run 12143 40 1452 5 rank_1453 (by decide) (by decide)

private theorem rank_1458 : Nat.count Nat.Prime 12197 = 1457 :=
  rank_run 12183 14 1457 0 auxrank_12183 (by decide) (by decide)

private theorem good_1458 : Root 1458 :=
  root_run 1458 12197 [2, 2, 3049] (by decide) (by decide) rank_1458 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1460 : Nat.count Nat.Prime 12211 = 1459 :=
  rank_run 12197 14 1457 2 rank_1458 (by decide) (by decide)

private theorem good_1460 : Root 1460 :=
  root_run 1460 12211 [2, 3, 5, 11, 37] (by decide) (by decide) rank_1460 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1463 : Nat.count Nat.Prime 12241 = 1462 :=
  rank_run 12211 30 1459 3 rank_1460 (by decide) (by decide)

private theorem good_1463 : Root 1463 :=
  root_run 1463 12241 [2, 2, 2, 2, 3, 3, 5, 17] (by decide) (by decide) rank_1463 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1467 : Nat.count Nat.Prime 12269 = 1466 :=
  rank_run 12241 28 1462 4 rank_1463 (by decide) (by decide)

private theorem good_1467 : Root 1467 :=
  root_run 1467 12269 [2, 2, 3067] (by decide) (by decide) rank_1467 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_12309 : Nat.count Nat.Prime 12309 = 1471 :=
  rank_run 12269 40 1466 5 rank_1467 (by decide) (by decide)

private theorem auxrank_12349 : Nat.count Nat.Prime 12349 = 1475 :=
  rank_run 12309 40 1471 4 auxrank_12309 (by decide) (by decide)

private theorem rank_1478 : Nat.count Nat.Prime 12379 = 1477 :=
  rank_run 12349 30 1475 2 auxrank_12349 (by decide) (by decide)

private theorem good_1478 : Root 1478 :=
  root_run 1478 12379 [2, 3, 2063] (by decide) (by decide) rank_1478 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1482 : Nat.count Nat.Prime 12413 = 1481 :=
  rank_run 12379 34 1477 4 rank_1478 (by decide) (by decide)

private theorem good_1482 : Root 1482 :=
  root_run 1482 12413 [2, 2, 29, 107] (by decide) (by decide) rank_1482 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1483 : Nat.count Nat.Prime 12421 = 1482 :=
  rank_run 12413 8 1481 1 rank_1482 (by decide) (by decide)

private theorem good_1483 : Root 1483 :=
  root_run 1483 12421 [2, 2, 3, 3, 3, 5, 23] (by decide) (by decide) rank_1483 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1484 : Nat.count Nat.Prime 12433 = 1483 :=
  rank_run 12421 12 1482 1 rank_1483 (by decide) (by decide)

private theorem good_1484 : Root 1484 :=
  root_run 1484 12433 [2, 2, 2, 2, 3, 7, 37] (by decide) (by decide) rank_1484 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem auxrank_12473 : Nat.count Nat.Prime 12473 = 1487 :=
  rank_run 12433 40 1483 4 rank_1484 (by decide) (by decide)

private theorem rank_1489 : Nat.count Nat.Prime 12479 = 1488 :=
  rank_run 12473 6 1487 1 auxrank_12473 (by decide) (by decide)

private theorem good_1489 : Root 1489 :=
  root_run 1489 12479 [2, 17, 367] (by decide) (by decide) rank_1489 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1492 : Nat.count Nat.Prime 12497 = 1491 :=
  rank_run 12479 18 1488 3 rank_1489 (by decide) (by decide)

private theorem good_1492 : Root 1492 :=
  root_run 1492 12497 [2, 2, 2, 2, 11, 71] (by decide) (by decide) rank_1492 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1495 : Nat.count Nat.Prime 12517 = 1494 :=
  rank_run 12497 20 1491 3 rank_1492 (by decide) (by decide)

private theorem good_1495 : Root 1495 :=
  root_run 1495 12517 [2, 2, 3, 7, 149] (by decide) (by decide) rank_1495 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1496 : Nat.count Nat.Prime 12527 = 1495 :=
  rank_run 12517 10 1494 1 rank_1495 (by decide) (by decide)

private theorem good_1496 : Root 1496 :=
  root_run 1496 12527 [2, 6263] (by decide) (by decide) rank_1496 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1497 : Nat.count Nat.Prime 12539 = 1496 :=
  rank_run 12527 12 1495 1 rank_1496 (by decide) (by decide)

private theorem good_1497 : Root 1497 :=
  root_run 1497 12539 [2, 6269] (by decide) (by decide) rank_1497 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1500 : Nat.count Nat.Prime 12553 = 1499 :=
  rank_run 12539 14 1496 3 rank_1497 (by decide) (by decide)

private theorem good_1500 : Root 1500 :=
  root_run 1500 12553 [2, 2, 2, 3, 523] (by decide) (by decide) rank_1500 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1501 : Nat.count Nat.Prime 12569 = 1500 :=
  rank_run 12553 16 1499 1 rank_1500 (by decide) (by decide)

private theorem good_1501 : Root 1501 :=
  root_run 1501 12569 [2, 2, 2, 1571] (by decide) (by decide) rank_1501 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rank_1502 : Nat.count Nat.Prime 12577 = 1501 :=
  rank_run 12569 8 1500 1 rank_1501 (by decide) (by decide)

private theorem good_1502 : Root 1502 :=
  root_run 1502 12577 [2, 2, 2, 2, 2, 3, 131] (by decide) (by decide) rank_1502 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2_13 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 13) : 0 < a n := by
  interval_cases n
  · exact assemble 1 1 (by decide) (by decide) good_1 good_1
  · exact assemble 1 2 (by decide) (by decide) good_1 good_2
  · exact assemble 2 2 (by decide) (by decide) good_2 good_2
  · exact assemble 2 3 (by decide) (by decide) good_2 good_3
  · exact assemble 3 3 (by decide) (by decide) good_3 good_3
  · exact assemble 1 6 (by decide) (by decide) good_1 good_6
  · exact assemble 2 6 (by decide) (by decide) good_2 good_6
  · exact assemble 3 6 (by decide) (by decide) good_3 good_6
  · exact assemble 3 7 (by decide) (by decide) good_3 good_7
  · exact assemble 1 10 (by decide) (by decide) good_1 good_10
  · exact assemble 6 6 (by decide) (by decide) good_6 good_6
  · exact assemble 6 7 (by decide) (by decide) good_6 good_7

private theorem cover_14_25 (n : ℕ) (hl : 14 ≤ n) (hh : n ≤ 25) : 0 < a n := by
  interval_cases n
  · exact assemble 7 7 (by decide) (by decide) good_7 good_7
  · exact assemble 2 13 (by decide) (by decide) good_2 good_13
  · exact assemble 6 10 (by decide) (by decide) good_6 good_10
  · exact assemble 7 10 (by decide) (by decide) good_7 good_10
  · exact assemble 7 11 (by decide) (by decide) good_7 good_11
  · exact assemble 6 13 (by decide) (by decide) good_6 good_13
  · exact assemble 10 10 (by decide) (by decide) good_10 good_10
  · exact assemble 10 11 (by decide) (by decide) good_10 good_11
  · exact assemble 11 11 (by decide) (by decide) good_11 good_11
  · exact assemble 10 13 (by decide) (by decide) good_10 good_13
  · exact assemble 11 13 (by decide) (by decide) good_11 good_13
  · exact assemble 7 18 (by decide) (by decide) good_7 good_18

private theorem cover_2_25 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 25) : 0 < a n := by
  by_cases hn : n ≤ 13
  · exact cover_2_13 n hl hn
  · exact cover_14_25 n (by omega) hh

private theorem cover_26_37 (n : ℕ) (hl : 26 ≤ n) (hh : n ≤ 37) : 0 < a n := by
  interval_cases n
  · exact assemble 13 13 (by decide) (by decide) good_13 good_13
  · exact assemble 3 24 (by decide) (by decide) good_3 good_24
  · exact assemble 10 18 (by decide) (by decide) good_10 good_18
  · exact assemble 11 18 (by decide) (by decide) good_11 good_18
  · exact assemble 6 24 (by decide) (by decide) good_6 good_24
  · exact assemble 13 18 (by decide) (by decide) good_13 good_18
  · exact assemble 6 26 (by decide) (by decide) good_6 good_26
  · exact assemble 7 26 (by decide) (by decide) good_7 good_26
  · exact assemble 10 24 (by decide) (by decide) good_10 good_24
  · exact assemble 11 24 (by decide) (by decide) good_11 good_24
  · exact assemble 18 18 (by decide) (by decide) good_18 good_18
  · exact assemble 13 24 (by decide) (by decide) good_13 good_24

private theorem cover_38_48 (n : ℕ) (hl : 38 ≤ n) (hh : n ≤ 48) : 0 < a n := by
  interval_cases n
  · exact assemble 10 28 (by decide) (by decide) good_10 good_28
  · exact assemble 13 26 (by decide) (by decide) good_13 good_26
  · exact assemble 7 33 (by decide) (by decide) good_7 good_33
  · exact assemble 13 28 (by decide) (by decide) good_13 good_28
  · exact assemble 18 24 (by decide) (by decide) good_18 good_24
  · exact assemble 10 33 (by decide) (by decide) good_10 good_33
  · exact assemble 18 26 (by decide) (by decide) good_18 good_26
  · exact assemble 1 44 (by decide) (by decide) good_1 good_44
  · exact assemble 18 28 (by decide) (by decide) good_18 good_28
  · exact assemble 3 44 (by decide) (by decide) good_3 good_44
  · exact assemble 24 24 (by decide) (by decide) good_24 good_24

private theorem cover_26_48 (n : ℕ) (hl : 26 ≤ n) (hh : n ≤ 48) : 0 < a n := by
  by_cases hn : n ≤ 37
  · exact cover_26_37 n hl hn
  · exact cover_38_48 n (by omega) hh

private theorem cover_2_48 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 48) : 0 < a n := by
  by_cases hn : n ≤ 25
  · exact cover_2_25 n hl hn
  · exact cover_26_48 n (by omega) hh

private theorem cover_49_60 (n : ℕ) (hl : 49 ≤ n) (hh : n ≤ 60) : 0 < a n := by
  interval_cases n
  · exact assemble 1 48 (by decide) (by decide) good_1 good_48
  · exact assemble 24 26 (by decide) (by decide) good_24 good_26
  · exact assemble 18 33 (by decide) (by decide) good_18 good_33
  · exact assemble 26 26 (by decide) (by decide) good_26 good_26
  · exact assemble 3 50 (by decide) (by decide) good_3 good_50
  · exact assemble 26 28 (by decide) (by decide) good_26 good_28
  · exact assemble 11 44 (by decide) (by decide) good_11 good_44
  · exact assemble 28 28 (by decide) (by decide) good_28 good_28
  · exact assemble 24 33 (by decide) (by decide) good_24 good_33
  · exact assemble 10 48 (by decide) (by decide) good_10 good_48
  · exact assemble 26 33 (by decide) (by decide) good_26 good_33
  · exact assemble 10 50 (by decide) (by decide) good_10 good_50

private theorem cover_61_72 (n : ℕ) (hl : 61 ≤ n) (hh : n ≤ 72) : 0 < a n := by
  interval_cases n
  · exact assemble 28 33 (by decide) (by decide) good_28 good_33
  · exact assemble 18 44 (by decide) (by decide) good_18 good_44
  · exact assemble 13 50 (by decide) (by decide) good_13 good_50
  · exact assemble 10 54 (by decide) (by decide) good_10 good_54
  · exact assemble 11 54 (by decide) (by decide) good_11 good_54
  · exact assemble 33 33 (by decide) (by decide) good_33 good_33
  · exact assemble 13 54 (by decide) (by decide) good_13 good_54
  · exact assemble 24 44 (by decide) (by decide) good_24 good_44
  · exact assemble 13 56 (by decide) (by decide) good_13 good_56
  · exact assemble 26 44 (by decide) (by decide) good_26 good_44
  · exact assemble 13 58 (by decide) (by decide) good_13 good_58
  · exact assemble 28 44 (by decide) (by decide) good_28 good_44

private theorem cover_49_72 (n : ℕ) (hl : 49 ≤ n) (hh : n ≤ 72) : 0 < a n := by
  by_cases hn : n ≤ 60
  · exact cover_49_60 n hl hn
  · exact cover_61_72 n (by omega) hh

private theorem cover_73_84 (n : ℕ) (hl : 73 ≤ n) (hh : n ≤ 84) : 0 < a n := by
  interval_cases n
  · exact assemble 18 55 (by decide) (by decide) good_18 good_55
  · exact assemble 26 48 (by decide) (by decide) good_26 good_48
  · exact assemble 7 68 (by decide) (by decide) good_7 good_68
  · exact assemble 28 48 (by decide) (by decide) good_28 good_48
  · exact assemble 33 44 (by decide) (by decide) good_33 good_44
  · exact assemble 28 50 (by decide) (by decide) good_28 good_50
  · exact assemble 24 55 (by decide) (by decide) good_24 good_55
  · exact assemble 26 54 (by decide) (by decide) good_26 good_54
  · exact assemble 33 48 (by decide) (by decide) good_33 good_48
  · exact assemble 28 54 (by decide) (by decide) good_28 good_54
  · exact assemble 33 50 (by decide) (by decide) good_33 good_50
  · exact assemble 28 56 (by decide) (by decide) good_28 good_56

private theorem cover_85_95 (n : ℕ) (hl : 85 ≤ n) (hh : n ≤ 95) : 0 < a n := by
  interval_cases n
  · exact assemble 6 79 (by decide) (by decide) good_6 good_79
  · exact assemble 28 58 (by decide) (by decide) good_28 good_58
  · exact assemble 33 54 (by decide) (by decide) good_33 good_54
  · exact assemble 44 44 (by decide) (by decide) good_44 good_44
  · exact assemble 33 56 (by decide) (by decide) good_33 good_56
  · exact assemble 11 79 (by decide) (by decide) good_11 good_79
  · exact assemble 33 58 (by decide) (by decide) good_33 good_58
  · exact assemble 44 48 (by decide) (by decide) good_44 good_48
  · exact assemble 10 83 (by decide) (by decide) good_10 good_83
  · exact assemble 44 50 (by decide) (by decide) good_44 good_50
  · exact assemble 24 71 (by decide) (by decide) good_24 good_71

private theorem cover_73_95 (n : ℕ) (hl : 73 ≤ n) (hh : n ≤ 95) : 0 < a n := by
  by_cases hn : n ≤ 84
  · exact cover_73_84 n hl hn
  · exact cover_85_95 n (by omega) hh

private theorem cover_49_95 (n : ℕ) (hl : 49 ≤ n) (hh : n ≤ 95) : 0 < a n := by
  by_cases hn : n ≤ 72
  · exact cover_49_72 n hl hn
  · exact cover_73_95 n (by omega) hh

private theorem cover_2_95 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 95) : 0 < a n := by
  by_cases hn : n ≤ 48
  · exact cover_2_48 n hl hn
  · exact cover_49_95 n (by omega) hh

private theorem cover_96_107 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 107) : 0 < a n := by
  interval_cases n
  · exact assemble 48 48 (by decide) (by decide) good_48 good_48
  · exact assemble 26 71 (by decide) (by decide) good_26 good_71
  · exact assemble 48 50 (by decide) (by decide) good_48 good_50
  · exact assemble 44 55 (by decide) (by decide) good_44 good_55
  · exact assemble 50 50 (by decide) (by decide) good_50 good_50
  · exact assemble 33 68 (by decide) (by decide) good_33 good_68
  · exact assemble 48 54 (by decide) (by decide) good_48 good_54
  · exact assemble 48 55 (by decide) (by decide) good_48 good_55
  · exact assemble 50 54 (by decide) (by decide) good_50 good_54
  · exact assemble 50 55 (by decide) (by decide) good_50 good_55
  · exact assemble 50 56 (by decide) (by decide) good_50 good_56
  · exact assemble 28 79 (by decide) (by decide) good_28 good_79

private theorem cover_108_119 (n : ℕ) (hl : 108 ≤ n) (hh : n ≤ 119) : 0 < a n := by
  interval_cases n
  · exact assemble 54 54 (by decide) (by decide) good_54 good_54
  · exact assemble 54 55 (by decide) (by decide) good_54 good_55
  · exact assemble 55 55 (by decide) (by decide) good_55 good_55
  · exact assemble 55 56 (by decide) (by decide) good_55 good_56
  · exact assemble 56 56 (by decide) (by decide) good_56 good_56
  · exact assemble 55 58 (by decide) (by decide) good_55 good_58
  · exact assemble 56 58 (by decide) (by decide) good_56 good_58
  · exact assemble 44 71 (by decide) (by decide) good_44 good_71
  · exact assemble 58 58 (by decide) (by decide) good_58 good_58
  · exact assemble 7 110 (by decide) (by decide) good_7 good_110
  · exact assemble 50 68 (by decide) (by decide) good_50 good_68
  · exact assemble 48 71 (by decide) (by decide) good_48 good_71

private theorem cover_96_119 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 119) : 0 < a n := by
  by_cases hn : n ≤ 107
  · exact cover_96_107 n hl hn
  · exact cover_108_119 n (by omega) hh

private theorem cover_120_131 (n : ℕ) (hl : 120 ≤ n) (hh : n ≤ 131) : 0 < a n := by
  interval_cases n
  · exact assemble 10 110 (by decide) (by decide) good_10 good_110
  · exact assemble 50 71 (by decide) (by decide) good_50 good_71
  · exact assemble 54 68 (by decide) (by decide) good_54 good_68
  · exact assemble 55 68 (by decide) (by decide) good_55 good_68
  · exact assemble 56 68 (by decide) (by decide) good_56 good_68
  · exact assemble 54 71 (by decide) (by decide) good_54 good_71
  · exact assemble 58 68 (by decide) (by decide) good_58 good_68
  · exact assemble 56 71 (by decide) (by decide) good_56 good_71
  · exact assemble 33 95 (by decide) (by decide) good_33 good_95
  · exact assemble 58 71 (by decide) (by decide) good_58 good_71
  · exact assemble 13 117 (by decide) (by decide) good_13 good_117
  · exact assemble 48 83 (by decide) (by decide) good_48 good_83

private theorem cover_132_142 (n : ℕ) (hl : 132 ≤ n) (hh : n ≤ 142) : 0 < a n := by
  interval_cases n
  · exact assemble 1 131 (by decide) (by decide) good_1 good_131
  · exact assemble 54 79 (by decide) (by decide) good_54 good_79
  · exact assemble 55 79 (by decide) (by decide) good_55 good_79
  · exact assemble 56 79 (by decide) (by decide) good_56 good_79
  · exact assemble 68 68 (by decide) (by decide) good_68 good_68
  · exact assemble 58 79 (by decide) (by decide) good_58 good_79
  · exact assemble 55 83 (by decide) (by decide) good_55 good_83
  · exact assemble 68 71 (by decide) (by decide) good_68 good_71
  · exact assemble 1 139 (by decide) (by decide) good_1 good_139
  · exact assemble 58 83 (by decide) (by decide) good_58 good_83
  · exact assemble 71 71 (by decide) (by decide) good_71 good_71

private theorem cover_120_142 (n : ℕ) (hl : 120 ≤ n) (hh : n ≤ 142) : 0 < a n := by
  by_cases hn : n ≤ 131
  · exact cover_120_131 n hl hn
  · exact cover_132_142 n (by omega) hh

private theorem cover_96_142 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 142) : 0 < a n := by
  by_cases hn : n ≤ 119
  · exact cover_96_119 n hl hn
  · exact cover_120_142 n (by omega) hh

private theorem cover_143_154 (n : ℕ) (hl : 143 ≤ n) (hh : n ≤ 154) : 0 < a n := by
  interval_cases n
  · exact assemble 48 95 (by decide) (by decide) good_48 good_95
  · exact assemble 24 120 (by decide) (by decide) good_24 good_120
  · exact assemble 50 95 (by decide) (by decide) good_50 good_95
  · exact assemble 26 120 (by decide) (by decide) good_26 good_120
  · exact assemble 68 79 (by decide) (by decide) good_68 good_79
  · exact assemble 28 120 (by decide) (by decide) good_28 good_120
  · exact assemble 54 95 (by decide) (by decide) good_54 good_95
  · exact assemble 71 79 (by decide) (by decide) good_71 good_79
  · exact assemble 68 83 (by decide) (by decide) good_68 good_83
  · exact assemble 13 139 (by decide) (by decide) good_13 good_139
  · exact assemble 58 95 (by decide) (by decide) good_58 good_95
  · exact assemble 71 83 (by decide) (by decide) good_71 good_83

private theorem cover_155_166 (n : ℕ) (hl : 155 ≤ n) (hh : n ≤ 166) : 0 < a n := by
  interval_cases n
  · exact assemble 24 131 (by decide) (by decide) good_24 good_131
  · exact assemble 13 143 (by decide) (by decide) good_13 good_143
  · exact assemble 26 131 (by decide) (by decide) good_26 good_131
  · exact assemble 79 79 (by decide) (by decide) good_79 good_79
  · exact assemble 28 131 (by decide) (by decide) good_28 good_131
  · exact assemble 50 110 (by decide) (by decide) good_50 good_110
  · exact assemble 44 117 (by decide) (by decide) good_44 good_117
  · exact assemble 79 83 (by decide) (by decide) good_79 good_83
  · exact assemble 68 95 (by decide) (by decide) good_68 good_95
  · exact assemble 54 110 (by decide) (by decide) good_54 good_110
  · exact assemble 55 110 (by decide) (by decide) good_55 good_110
  · exact assemble 83 83 (by decide) (by decide) good_83 good_83

private theorem cover_143_166 (n : ℕ) (hl : 143 ≤ n) (hh : n ≤ 166) : 0 < a n := by
  by_cases hn : n ≤ 154
  · exact cover_143_154 n hl hn
  · exact cover_155_166 n (by omega) hh

private theorem cover_167_178 (n : ℕ) (hl : 167 ≤ n) (hh : n ≤ 178) : 0 < a n := by
  interval_cases n
  · exact assemble 50 117 (by decide) (by decide) good_50 good_117
  · exact assemble 58 110 (by decide) (by decide) good_58 good_110
  · exact assemble 26 143 (by decide) (by decide) good_26 good_143
  · exact assemble 50 120 (by decide) (by decide) good_50 good_120
  · exact assemble 54 117 (by decide) (by decide) good_54 good_117
  · exact assemble 55 117 (by decide) (by decide) good_55 good_117
  · exact assemble 56 117 (by decide) (by decide) good_56 good_117
  · exact assemble 79 95 (by decide) (by decide) good_79 good_95
  · exact assemble 58 117 (by decide) (by decide) good_58 good_117
  · exact assemble 56 120 (by decide) (by decide) good_56 good_120
  · exact assemble 13 164 (by decide) (by decide) good_13 good_164
  · exact assemble 83 95 (by decide) (by decide) good_83 good_95

private theorem cover_179_189 (n : ℕ) (hl : 179 ≤ n) (hh : n ≤ 189) : 0 < a n := by
  interval_cases n
  · exact assemble 48 131 (by decide) (by decide) good_48 good_131
  · exact assemble 10 170 (by decide) (by decide) good_10 good_170
  · exact assemble 71 110 (by decide) (by decide) good_71 good_110
  · exact assemble 18 164 (by decide) (by decide) good_18 good_164
  · exact assemble 44 139 (by decide) (by decide) good_44 good_139
  · exact assemble 11 173 (by decide) (by decide) good_11 good_173
  · exact assemble 68 117 (by decide) (by decide) good_68 good_117
  · exact assemble 55 131 (by decide) (by decide) good_55 good_131
  · exact assemble 56 131 (by decide) (by decide) good_56 good_131
  · exact assemble 71 117 (by decide) (by decide) good_71 good_117
  · exact assemble 79 110 (by decide) (by decide) good_79 good_110

private theorem cover_167_189 (n : ℕ) (hl : 167 ≤ n) (hh : n ≤ 189) : 0 < a n := by
  by_cases hn : n ≤ 178
  · exact cover_167_178 n hl hn
  · exact cover_179_189 n (by omega) hh

private theorem cover_143_189 (n : ℕ) (hl : 143 ≤ n) (hh : n ≤ 189) : 0 < a n := by
  by_cases hn : n ≤ 166
  · exact cover_143_166 n hl hn
  · exact cover_167_189 n (by omega) hh

private theorem cover_96_189 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 189) : 0 < a n := by
  by_cases hn : n ≤ 142
  · exact cover_96_142 n hl hn
  · exact cover_143_189 n (by omega) hh

private theorem cover_2_189 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 189) : 0 < a n := by
  by_cases hn : n ≤ 95
  · exact cover_2_95 n hl hn
  · exact cover_96_189 n (by omega) hh

private theorem cover_190_201 (n : ℕ) (hl : 190 ≤ n) (hh : n ≤ 201) : 0 < a n := by
  interval_cases n
  · exact assemble 95 95 (by decide) (by decide) good_95 good_95
  · exact assemble 71 120 (by decide) (by decide) good_71 good_120
  · exact assemble 28 164 (by decide) (by decide) good_28 good_164
  · exact assemble 83 110 (by decide) (by decide) good_83 good_110
  · exact assemble 55 139 (by decide) (by decide) good_55 good_139
  · exact assemble 56 139 (by decide) (by decide) good_56 good_139
  · exact assemble 79 117 (by decide) (by decide) good_79 good_117
  · exact assemble 58 139 (by decide) (by decide) good_58 good_139
  · exact assemble 55 143 (by decide) (by decide) good_55 good_143
  · exact assemble 79 120 (by decide) (by decide) good_79 good_120
  · exact assemble 83 117 (by decide) (by decide) good_83 good_117
  · exact assemble 58 143 (by decide) (by decide) good_58 good_143

private theorem cover_202_213 (n : ℕ) (hl : 202 ≤ n) (hh : n ≤ 213) : 0 < a n := by
  interval_cases n
  · exact assemble 71 131 (by decide) (by decide) good_71 good_131
  · exact assemble 83 120 (by decide) (by decide) good_83 good_120
  · exact assemble 13 191 (by decide) (by decide) good_13 good_191
  · exact assemble 95 110 (by decide) (by decide) good_95 good_110
  · exact assemble 33 173 (by decide) (by decide) good_33 good_173
  · exact assemble 68 139 (by decide) (by decide) good_68 good_139
  · exact assemble 44 164 (by decide) (by decide) good_44 good_164
  · exact assemble 18 191 (by decide) (by decide) good_18 good_191
  · exact assemble 79 131 (by decide) (by decide) good_79 good_131
  · exact assemble 68 143 (by decide) (by decide) good_68 good_143
  · exact assemble 95 117 (by decide) (by decide) good_95 good_117
  · exact assemble 18 195 (by decide) (by decide) good_18 good_195

private theorem cover_190_213 (n : ℕ) (hl : 190 ≤ n) (hh : n ≤ 213) : 0 < a n := by
  by_cases hn : n ≤ 201
  · exact cover_190_201 n hl hn
  · exact cover_202_213 n (by omega) hh

private theorem cover_214_225 (n : ℕ) (hl : 214 ≤ n) (hh : n ≤ 225) : 0 < a n := by
  interval_cases n
  · exact assemble 83 131 (by decide) (by decide) good_83 good_131
  · exact assemble 95 120 (by decide) (by decide) good_95 good_120
  · exact assemble 7 209 (by decide) (by decide) good_7 good_209
  · exact assemble 44 173 (by decide) (by decide) good_44 good_173
  · exact assemble 79 139 (by decide) (by decide) good_79 good_139
  · exact assemble 55 164 (by decide) (by decide) good_55 good_164
  · exact assemble 110 110 (by decide) (by decide) good_110 good_110
  · exact assemble 48 173 (by decide) (by decide) good_48 good_173
  · exact assemble 83 139 (by decide) (by decide) good_83 good_139
  · exact assemble 50 173 (by decide) (by decide) good_50 good_173
  · exact assemble 54 170 (by decide) (by decide) good_54 good_170
  · exact assemble 55 170 (by decide) (by decide) good_55 good_170

private theorem cover_226_236 (n : ℕ) (hl : 226 ≤ n) (hh : n ≤ 236) : 0 < a n := by
  interval_cases n
  · exact assemble 95 131 (by decide) (by decide) good_95 good_131
  · exact assemble 110 117 (by decide) (by decide) good_110 good_117
  · exact assemble 58 170 (by decide) (by decide) good_58 good_170
  · exact assemble 56 173 (by decide) (by decide) good_56 good_173
  · exact assemble 110 120 (by decide) (by decide) good_110 good_120
  · exact assemble 58 173 (by decide) (by decide) good_58 good_173
  · exact assemble 68 164 (by decide) (by decide) good_68 good_164
  · exact assemble 24 209 (by decide) (by decide) good_24 good_209
  · exact assemble 117 117 (by decide) (by decide) good_117 good_117
  · exact assemble 71 164 (by decide) (by decide) good_71 good_164
  · exact assemble 1 235 (by decide) (by decide) good_1 good_235

private theorem cover_214_236 (n : ℕ) (hl : 214 ≤ n) (hh : n ≤ 236) : 0 < a n := by
  by_cases hn : n ≤ 225
  · exact cover_214_225 n hl hn
  · exact cover_226_236 n (by omega) hh

private theorem cover_190_236 (n : ℕ) (hl : 190 ≤ n) (hh : n ≤ 236) : 0 < a n := by
  by_cases hn : n ≤ 213
  · exact cover_190_213 n hl hn
  · exact cover_214_236 n (by omega) hh

private theorem cover_237_248 (n : ℕ) (hl : 237 ≤ n) (hh : n ≤ 248) : 0 < a n := by
  interval_cases n
  · exact assemble 117 120 (by decide) (by decide) good_117 good_120
  · exact assemble 95 143 (by decide) (by decide) good_95 good_143
  · exact assemble 48 191 (by decide) (by decide) good_48 good_191
  · exact assemble 120 120 (by decide) (by decide) good_120 good_120
  · exact assemble 110 131 (by decide) (by decide) good_110 good_131
  · exact assemble 33 209 (by decide) (by decide) good_33 good_209
  · exact assemble 79 164 (by decide) (by decide) good_79 good_164
  · exact assemble 71 173 (by decide) (by decide) good_71 good_173
  · exact assemble 54 191 (by decide) (by decide) good_54 good_191
  · exact assemble 55 191 (by decide) (by decide) good_55 good_191
  · exact assemble 83 164 (by decide) (by decide) good_83 good_164
  · exact assemble 117 131 (by decide) (by decide) good_117 good_131

private theorem cover_249_260 (n : ℕ) (hl : 249 ≤ n) (hh : n ≤ 260) : 0 < a n := by
  interval_cases n
  · exact assemble 110 139 (by decide) (by decide) good_110 good_139
  · exact assemble 55 195 (by decide) (by decide) good_55 good_195
  · exact assemble 120 131 (by decide) (by decide) good_120 good_131
  · exact assemble 79 173 (by decide) (by decide) good_79 good_173
  · exact assemble 110 143 (by decide) (by decide) good_110 good_143
  · exact assemble 2 252 (by decide) (by decide) good_2 good_252
  · exact assemble 3 252 (by decide) (by decide) good_3 good_252
  · exact assemble 117 139 (by decide) (by decide) good_117 good_139
  · exact assemble 48 209 (by decide) (by decide) good_48 good_209
  · exact assemble 6 252 (by decide) (by decide) good_6 good_252
  · exact assemble 120 139 (by decide) (by decide) good_120 good_139
  · exact assemble 117 143 (by decide) (by decide) good_117 good_143

private theorem cover_237_260 (n : ℕ) (hl : 237 ≤ n) (hh : n ≤ 260) : 0 < a n := by
  by_cases hn : n ≤ 248
  · exact cover_237_248 n hl hn
  · exact cover_249_260 n (by omega) hh

private theorem cover_261_272 (n : ℕ) (hl : 261 ≤ n) (hh : n ≤ 272) : 0 < a n := by
  interval_cases n
  · exact assemble 26 235 (by decide) (by decide) good_26 good_235
  · exact assemble 131 131 (by decide) (by decide) good_131 good_131
  · exact assemble 120 143 (by decide) (by decide) good_120 good_143
  · exact assemble 55 209 (by decide) (by decide) good_55 good_209
  · exact assemble 95 170 (by decide) (by decide) good_95 good_170
  · exact assemble 71 195 (by decide) (by decide) good_71 good_195
  · exact assemble 58 209 (by decide) (by decide) good_58 good_209
  · exact assemble 95 173 (by decide) (by decide) good_95 good_173
  · exact assemble 6 263 (by decide) (by decide) good_6 good_263
  · exact assemble 131 139 (by decide) (by decide) good_131 good_139
  · exact assemble 10 261 (by decide) (by decide) good_10 good_261
  · exact assemble 11 261 (by decide) (by decide) good_11 good_261

private theorem cover_273_283 (n : ℕ) (hl : 273 ≤ n) (hh : n ≤ 283) : 0 < a n := by
  interval_cases n
  · exact assemble 10 263 (by decide) (by decide) good_10 good_263
  · exact assemble 131 143 (by decide) (by decide) good_131 good_143
  · exact assemble 7 268 (by decide) (by decide) good_7 good_268
  · exact assemble 24 252 (by decide) (by decide) good_24 good_252
  · exact assemble 68 209 (by decide) (by decide) good_68 good_209
  · exact assemble 139 139 (by decide) (by decide) good_139 good_139
  · exact assemble 44 235 (by decide) (by decide) good_44 good_235
  · exact assemble 110 170 (by decide) (by decide) good_110 good_170
  · exact assemble 117 164 (by decide) (by decide) good_117 good_164
  · exact assemble 139 143 (by decide) (by decide) good_139 good_143
  · exact assemble 110 173 (by decide) (by decide) good_110 good_173

private theorem cover_261_283 (n : ℕ) (hl : 261 ≤ n) (hh : n ≤ 283) : 0 < a n := by
  by_cases hn : n ≤ 272
  · exact cover_261_272 n hl hn
  · exact cover_273_283 n (by omega) hh

private theorem cover_237_283 (n : ℕ) (hl : 237 ≤ n) (hh : n ≤ 283) : 0 < a n := by
  by_cases hn : n ≤ 260
  · exact cover_237_260 n hl hn
  · exact cover_261_283 n (by omega) hh

private theorem cover_190_283 (n : ℕ) (hl : 190 ≤ n) (hh : n ≤ 283) : 0 < a n := by
  by_cases hn : n ≤ 236
  · exact cover_190_236 n hl hn
  · exact cover_237_283 n (by omega) hh

private theorem cover_284_295 (n : ℕ) (hl : 284 ≤ n) (hh : n ≤ 295) : 0 < a n := by
  interval_cases n
  · exact assemble 120 164 (by decide) (by decide) good_120 good_164
  · exact assemble 50 235 (by decide) (by decide) good_50 good_235
  · exact assemble 143 143 (by decide) (by decide) good_143 good_143
  · exact assemble 117 170 (by decide) (by decide) good_117 good_170
  · exact assemble 79 209 (by decide) (by decide) good_79 good_209
  · exact assemble 54 235 (by decide) (by decide) good_54 good_235
  · exact assemble 120 170 (by decide) (by decide) good_120 good_170
  · exact assemble 56 235 (by decide) (by decide) good_56 good_235
  · exact assemble 83 209 (by decide) (by decide) good_83 good_209
  · exact assemble 120 173 (by decide) (by decide) good_120 good_173
  · exact assemble 33 261 (by decide) (by decide) good_33 good_261
  · exact assemble 131 164 (by decide) (by decide) good_131 good_164

private theorem cover_296_307 (n : ℕ) (hl : 296 ≤ n) (hh : n ≤ 307) : 0 < a n := by
  interval_cases n
  · exact assemble 44 252 (by decide) (by decide) good_44 good_252
  · exact assemble 10 287 (by decide) (by decide) good_10 good_287
  · exact assemble 18 280 (by decide) (by decide) good_18 good_280
  · exact assemble 11 288 (by decide) (by decide) good_11 good_288
  · exact assemble 48 252 (by decide) (by decide) good_48 good_252
  · exact assemble 131 170 (by decide) (by decide) good_131 good_170
  · exact assemble 50 252 (by decide) (by decide) good_50 good_252
  · exact assemble 139 164 (by decide) (by decide) good_139 good_164
  · exact assemble 131 173 (by decide) (by decide) good_131 good_173
  · exact assemble 110 195 (by decide) (by decide) good_110 good_195
  · exact assemble 71 235 (by decide) (by decide) good_71 good_235
  · exact assemble 143 164 (by decide) (by decide) good_143 good_164

private theorem cover_284_307 (n : ℕ) (hl : 284 ≤ n) (hh : n ≤ 307) : 0 < a n := by
  by_cases hn : n ≤ 295
  · exact cover_284_295 n hl hn
  · exact cover_296_307 n (by omega) hh

private theorem cover_308_319 (n : ℕ) (hl : 308 ≤ n) (hh : n ≤ 319) : 0 < a n := by
  interval_cases n
  · exact assemble 117 191 (by decide) (by decide) good_117 good_191
  · exact assemble 139 170 (by decide) (by decide) good_139 good_170
  · exact assemble 58 252 (by decide) (by decide) good_58 good_252
  · exact assemble 120 191 (by decide) (by decide) good_120 good_191
  · exact assemble 139 173 (by decide) (by decide) good_139 good_173
  · exact assemble 143 170 (by decide) (by decide) good_143 good_170
  · exact assemble 79 235 (by decide) (by decide) good_79 good_235
  · exact assemble 120 195 (by decide) (by decide) good_120 good_195
  · exact assemble 143 173 (by decide) (by decide) good_143 good_173
  · exact assemble 56 261 (by decide) (by decide) good_56 good_261
  · exact assemble 83 235 (by decide) (by decide) good_83 good_235
  · exact assemble 110 209 (by decide) (by decide) good_110 good_209

private theorem cover_320_330 (n : ℕ) (hl : 320 ≤ n) (hh : n ≤ 330) : 0 < a n := by
  interval_cases n
  · exact assemble 68 252 (by decide) (by decide) good_68 good_252
  · exact assemble 58 263 (by decide) (by decide) good_58 good_263
  · exact assemble 131 191 (by decide) (by decide) good_131 good_191
  · exact assemble 71 252 (by decide) (by decide) good_71 good_252
  · exact assemble 56 268 (by decide) (by decide) good_56 good_268
  · exact assemble 48 277 (by decide) (by decide) good_48 good_277
  · exact assemble 131 195 (by decide) (by decide) good_131 good_195
  · exact assemble 50 277 (by decide) (by decide) good_50 good_277
  · exact assemble 164 164 (by decide) (by decide) good_164 good_164
  · exact assemble 120 209 (by decide) (by decide) good_120 good_209
  · exact assemble 139 191 (by decide) (by decide) good_139 good_191

private theorem cover_308_330 (n : ℕ) (hl : 308 ≤ n) (hh : n ≤ 330) : 0 < a n := by
  by_cases hn : n ≤ 319
  · exact cover_308_319 n hl hn
  · exact cover_320_330 n (by omega) hh

private theorem cover_284_330 (n : ℕ) (hl : 284 ≤ n) (hh : n ≤ 330) : 0 < a n := by
  by_cases hn : n ≤ 307
  · exact cover_284_307 n hl hn
  · exact cover_308_330 n (by omega) hh

private theorem cover_331_342 (n : ℕ) (hl : 331 ≤ n) (hh : n ≤ 342) : 0 < a n := by
  interval_cases n
  · exact assemble 79 252 (by decide) (by decide) good_79 good_252
  · exact assemble 71 261 (by decide) (by decide) good_71 good_261
  · exact assemble 56 277 (by decide) (by decide) good_56 good_277
  · exact assemble 164 170 (by decide) (by decide) good_164 good_170
  · exact assemble 83 252 (by decide) (by decide) good_83 good_252
  · exact assemble 68 268 (by decide) (by decide) good_68 good_268
  · exact assemble 164 173 (by decide) (by decide) good_164 good_173
  · exact assemble 143 195 (by decide) (by decide) good_143 good_195
  · exact assemble 71 268 (by decide) (by decide) good_71 good_268
  · exact assemble 170 170 (by decide) (by decide) good_170 good_170
  · exact assemble 54 287 (by decide) (by decide) good_54 good_287
  · exact assemble 79 263 (by decide) (by decide) good_79 good_263

private theorem cover_343_353 (n : ℕ) (hl : 343 ≤ n) (hh : n ≤ 353) : 0 < a n := by
  interval_cases n
  · exact assemble 170 173 (by decide) (by decide) good_170 good_173
  · exact assemble 83 261 (by decide) (by decide) good_83 good_261
  · exact assemble 110 235 (by decide) (by decide) good_110 good_235
  · exact assemble 173 173 (by decide) (by decide) good_173 good_173
  · exact assemble 95 252 (by decide) (by decide) good_95 good_252
  · exact assemble 139 209 (by decide) (by decide) good_139 good_209
  · exact assemble 55 294 (by decide) (by decide) good_55 good_294
  · exact assemble 56 294 (by decide) (by decide) good_56 good_294
  · exact assemble 83 268 (by decide) (by decide) good_83 good_268
  · exact assemble 143 209 (by decide) (by decide) good_143 good_209
  · exact assemble 54 299 (by decide) (by decide) good_54 good_299

private theorem cover_331_353 (n : ℕ) (hl : 331 ≤ n) (hh : n ≤ 353) : 0 < a n := by
  by_cases hn : n ≤ 342
  · exact cover_331_342 n hl hn
  · exact cover_343_353 n (by omega) hh

private theorem cover_354_365 (n : ℕ) (hl : 354 ≤ n) (hh : n ≤ 365) : 0 < a n := by
  interval_cases n
  · exact assemble 55 299 (by decide) (by decide) good_55 good_299
  · exact assemble 164 191 (by decide) (by decide) good_164 good_191
  · exact assemble 95 261 (by decide) (by decide) good_95 good_261
  · exact assemble 58 299 (by decide) (by decide) good_58 good_299
  · exact assemble 95 263 (by decide) (by decide) good_95 good_263
  · exact assemble 164 195 (by decide) (by decide) good_164 good_195
  · exact assemble 83 277 (by decide) (by decide) good_83 good_277
  · exact assemble 170 191 (by decide) (by decide) good_170 good_191
  · exact assemble 110 252 (by decide) (by decide) good_110 good_252
  · exact assemble 95 268 (by decide) (by decide) good_95 good_268
  · exact assemble 173 191 (by decide) (by decide) good_173 good_191
  · exact assemble 170 195 (by decide) (by decide) good_170 good_195

private theorem cover_366_376 (n : ℕ) (hl : 366 ≤ n) (hh : n ≤ 376) : 0 < a n := by
  interval_cases n
  · exact assemble 131 235 (by decide) (by decide) good_131 good_235
  · exact assemble 79 288 (by decide) (by decide) good_79 good_288
  · exact assemble 173 195 (by decide) (by decide) good_173 good_195
  · exact assemble 117 252 (by decide) (by decide) good_117 good_252
  · exact assemble 83 287 (by decide) (by decide) good_83 good_287
  · exact assemble 110 261 (by decide) (by decide) good_110 good_261
  · exact assemble 120 252 (by decide) (by decide) good_120 good_252
  · exact assemble 164 209 (by decide) (by decide) good_164 good_209
  · exact assemble 139 235 (by decide) (by decide) good_139 good_235
  · exact assemble 95 280 (by decide) (by decide) good_95 good_280
  · exact assemble 3 373 (by decide) (by decide) good_3 good_373

private theorem cover_354_376 (n : ℕ) (hl : 354 ≤ n) (hh : n ≤ 376) : 0 < a n := by
  by_cases hn : n ≤ 365
  · exact cover_354_365 n hl hn
  · exact cover_366_376 n (by omega) hh

private theorem cover_331_376 (n : ℕ) (hl : 331 ≤ n) (hh : n ≤ 376) : 0 < a n := by
  by_cases hn : n ≤ 353
  · exact cover_331_353 n hl hn
  · exact cover_354_376 n (by omega) hh

private theorem cover_284_376 (n : ℕ) (hl : 284 ≤ n) (hh : n ≤ 376) : 0 < a n := by
  by_cases hn : n ≤ 330
  · exact cover_284_330 n hl hn
  · exact cover_331_376 n (by omega) hh

private theorem cover_190_376 (n : ℕ) (hl : 190 ≤ n) (hh : n ≤ 376) : 0 < a n := by
  by_cases hn : n ≤ 283
  · exact cover_190_283 n hl hn
  · exact cover_284_376 n (by omega) hh

private theorem cover_2_376 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 376) : 0 < a n := by
  by_cases hn : n ≤ 189
  · exact cover_2_189 n hl hn
  · exact cover_190_376 n (by omega) hh

private theorem cover_377_388 (n : ℕ) (hl : 377 ≤ n) (hh : n ≤ 388) : 0 < a n := by
  interval_cases n
  · exact assemble 83 294 (by decide) (by decide) good_83 good_294
  · exact assemble 143 235 (by decide) (by decide) good_143 good_235
  · exact assemble 170 209 (by decide) (by decide) good_170 good_209
  · exact assemble 117 263 (by decide) (by decide) good_117 good_263
  · exact assemble 120 261 (by decide) (by decide) good_120 good_261
  · exact assemble 191 191 (by decide) (by decide) good_191 good_191
  · exact assemble 131 252 (by decide) (by decide) good_131 good_252
  · exact assemble 11 373 (by decide) (by decide) good_11 good_373
  · exact assemble 117 268 (by decide) (by decide) good_117 good_268
  · exact assemble 191 195 (by decide) (by decide) good_191 good_195
  · exact assemble 110 277 (by decide) (by decide) good_110 good_277
  · exact assemble 120 268 (by decide) (by decide) good_120 good_268

private theorem cover_389_400 (n : ℕ) (hl : 389 ≤ n) (hh : n ≤ 400) : 0 < a n := by
  interval_cases n
  · exact assemble 95 294 (by decide) (by decide) good_95 good_294
  · exact assemble 195 195 (by decide) (by decide) good_195 good_195
  · exact assemble 139 252 (by decide) (by decide) good_139 good_252
  · exact assemble 131 261 (by decide) (by decide) good_131 good_261
  · exact assemble 18 375 (by decide) (by decide) good_18 good_375
  · exact assemble 131 263 (by decide) (by decide) good_131 good_263
  · exact assemble 143 252 (by decide) (by decide) good_143 good_252
  · exact assemble 24 372 (by decide) (by decide) good_24 good_372
  · exact assemble 120 277 (by decide) (by decide) good_120 good_277
  · exact assemble 110 288 (by decide) (by decide) good_110 good_288
  · exact assemble 164 235 (by decide) (by decide) good_164 good_235
  · exact assemble 191 209 (by decide) (by decide) good_191 good_209

private theorem cover_377_400 (n : ℕ) (hl : 377 ≤ n) (hh : n ≤ 400) : 0 < a n := by
  by_cases hn : n ≤ 388
  · exact cover_377_388 n hl hn
  · exact cover_389_400 n (by omega) hh

private theorem cover_401_412 (n : ℕ) (hl : 401 ≤ n) (hh : n ≤ 412) : 0 < a n := by
  interval_cases n
  · exact assemble 28 373 (by decide) (by decide) good_28 good_373
  · exact assemble 139 263 (by decide) (by decide) good_139 good_263
  · exact assemble 28 375 (by decide) (by decide) good_28 good_375
  · exact assemble 195 209 (by decide) (by decide) good_195 good_209
  · exact assemble 170 235 (by decide) (by decide) good_170 good_235
  · exact assemble 143 263 (by decide) (by decide) good_143 good_263
  · exact assemble 139 268 (by decide) (by decide) good_139 good_268
  · exact assemble 173 235 (by decide) (by decide) good_173 good_235
  · exact assemble 110 299 (by decide) (by decide) good_110 good_299
  · exact assemble 24 386 (by decide) (by decide) good_24 good_386
  · exact assemble 143 268 (by decide) (by decide) good_143 good_268
  · exact assemble 26 386 (by decide) (by decide) good_26 good_386

private theorem cover_413_423 (n : ℕ) (hl : 413 ≤ n) (hh : n ≤ 423) : 0 < a n := by
  interval_cases n
  · exact assemble 24 389 (by decide) (by decide) good_24 good_389
  · exact assemble 120 294 (by decide) (by decide) good_120 good_294
  · exact assemble 26 389 (by decide) (by decide) good_26 good_389
  · exact assemble 164 252 (by decide) (by decide) good_164 good_252
  · exact assemble 44 373 (by decide) (by decide) good_44 good_373
  · exact assemble 209 209 (by decide) (by decide) good_209 good_209
  · exact assemble 139 280 (by decide) (by decide) good_139 good_280
  · exact assemble 143 277 (by decide) (by decide) good_143 good_277
  · exact assemble 48 373 (by decide) (by decide) good_48 good_373
  · exact assemble 170 252 (by decide) (by decide) good_170 good_252
  · exact assemble 143 280 (by decide) (by decide) good_143 good_280

private theorem cover_401_423 (n : ℕ) (hl : 401 ≤ n) (hh : n ≤ 423) : 0 < a n := by
  by_cases hn : n ≤ 412
  · exact cover_401_412 n hl hn
  · exact cover_413_423 n (by omega) hh

private theorem cover_377_423 (n : ℕ) (hl : 377 ≤ n) (hh : n ≤ 423) : 0 < a n := by
  by_cases hn : n ≤ 400
  · exact cover_377_400 n hl hn
  · exact cover_401_423 n (by omega) hh

private theorem cover_424_435 (n : ℕ) (hl : 424 ≤ n) (hh : n ≤ 435) : 0 < a n := by
  interval_cases n
  · exact assemble 11 413 (by decide) (by decide) good_11 good_413
  · exact assemble 173 252 (by decide) (by decide) good_173 good_252
  · exact assemble 191 235 (by decide) (by decide) good_191 good_235
  · exact assemble 164 263 (by decide) (by decide) good_164 good_263
  · exact assemble 56 372 (by decide) (by decide) good_56 good_372
  · exact assemble 56 373 (by decide) (by decide) good_56 good_373
  · exact assemble 195 235 (by decide) (by decide) good_195 good_235
  · exact assemble 170 261 (by decide) (by decide) good_170 good_261
  · exact assemble 164 268 (by decide) (by decide) good_164 good_268
  · exact assemble 170 263 (by decide) (by decide) good_170 good_263
  · exact assemble 173 261 (by decide) (by decide) good_173 good_261
  · exact assemble 7 428 (by decide) (by decide) good_7 good_428

private theorem cover_436_447 (n : ℕ) (hl : 436 ≤ n) (hh : n ≤ 447) : 0 < a n := by
  interval_cases n
  · exact assemble 173 263 (by decide) (by decide) good_173 good_263
  · exact assemble 143 294 (by decide) (by decide) good_143 good_294
  · exact assemble 170 268 (by decide) (by decide) good_170 good_268
  · exact assemble 50 389 (by decide) (by decide) good_50 good_389
  · exact assemble 68 372 (by decide) (by decide) good_68 good_372
  · exact assemble 173 268 (by decide) (by decide) good_173 good_268
  · exact assemble 143 299 (by decide) (by decide) good_143 good_299
  · exact assemble 191 252 (by decide) (by decide) good_191 good_252
  · exact assemble 209 235 (by decide) (by decide) good_209 good_235
  · exact assemble 56 389 (by decide) (by decide) good_56 good_389
  · exact assemble 71 375 (by decide) (by decide) good_71 good_375
  · exact assemble 195 252 (by decide) (by decide) good_195 good_252

private theorem cover_424_447 (n : ℕ) (hl : 424 ≤ n) (hh : n ≤ 447) : 0 < a n := by
  by_cases hn : n ≤ 435
  · exact cover_424_435 n hl hn
  · exact cover_436_447 n (by omega) hh

private theorem cover_448_459 (n : ℕ) (hl : 448 ≤ n) (hh : n ≤ 459) : 0 < a n := by
  interval_cases n
  · exact assemble 28 420 (by decide) (by decide) good_28 good_420
  · exact assemble 18 431 (by decide) (by decide) good_18 good_431
  · exact assemble 173 277 (by decide) (by decide) good_173 good_277
  · exact assemble 164 287 (by decide) (by decide) good_164 good_287
  · exact assemble 191 261 (by decide) (by decide) good_191 good_261
  · exact assemble 173 280 (by decide) (by decide) good_173 good_280
  · exact assemble 191 263 (by decide) (by decide) good_191 good_263
  · exact assemble 83 372 (by decide) (by decide) good_83 good_372
  · exact assemble 195 261 (by decide) (by decide) good_195 good_261
  · exact assemble 170 287 (by decide) (by decide) good_170 good_287
  · exact assemble 195 263 (by decide) (by decide) good_195 good_263
  · exact assemble 191 268 (by decide) (by decide) good_191 good_268

private theorem cover_460_470 (n : ℕ) (hl : 460 ≤ n) (hh : n ≤ 470) : 0 < a n := by
  interval_cases n
  · exact assemble 173 287 (by decide) (by decide) good_173 good_287
  · exact assemble 209 252 (by decide) (by decide) good_209 good_252
  · exact assemble 10 452 (by decide) (by decide) good_10 good_452
  · exact assemble 195 268 (by decide) (by decide) good_195 good_268
  · exact assemble 170 294 (by decide) (by decide) good_170 good_294
  · exact assemble 79 386 (by decide) (by decide) good_79 good_386
  · exact assemble 13 453 (by decide) (by decide) good_13 good_453
  · exact assemble 173 294 (by decide) (by decide) good_173 good_294
  · exact assemble 191 277 (by decide) (by decide) good_191 good_277
  · exact assemble 170 299 (by decide) (by decide) good_170 good_299
  · exact assemble 235 235 (by decide) (by decide) good_235 good_235

private theorem cover_448_470 (n : ℕ) (hl : 448 ≤ n) (hh : n ≤ 470) : 0 < a n := by
  by_cases hn : n ≤ 459
  · exact cover_448_459 n hl hn
  · exact cover_460_470 n (by omega) hh

private theorem cover_424_470 (n : ℕ) (hl : 424 ≤ n) (hh : n ≤ 470) : 0 < a n := by
  by_cases hn : n ≤ 447
  · exact cover_424_447 n hl hn
  · exact cover_448_470 n (by omega) hh

private theorem cover_377_470 (n : ℕ) (hl : 377 ≤ n) (hh : n ≤ 470) : 0 < a n := by
  by_cases hn : n ≤ 423
  · exact cover_377_423 n hl hn
  · exact cover_424_470 n (by omega) hh

private theorem cover_471_482 (n : ℕ) (hl : 471 ≤ n) (hh : n ≤ 482) : 0 < a n := by
  interval_cases n
  · exact assemble 191 280 (by decide) (by decide) good_191 good_280
  · exact assemble 209 263 (by decide) (by decide) good_209 good_263
  · exact assemble 10 463 (by decide) (by decide) good_10 good_463
  · exact assemble 54 420 (by decide) (by decide) good_54 good_420
  · exact assemble 195 280 (by decide) (by decide) good_195 good_280
  · exact assemble 56 420 (by decide) (by decide) good_56 good_420
  · exact assemble 209 268 (by decide) (by decide) good_209 good_268
  · exact assemble 191 287 (by decide) (by decide) good_191 good_287
  · exact assemble 191 288 (by decide) (by decide) good_191 good_288
  · exact assemble 28 452 (by decide) (by decide) good_28 good_452
  · exact assemble 95 386 (by decide) (by decide) good_95 good_386
  · exact assemble 195 287 (by decide) (by decide) good_195 good_287

private theorem cover_483_494 (n : ℕ) (hl : 483 ≤ n) (hh : n ≤ 494) : 0 < a n := by
  interval_cases n
  · exact assemble 195 288 (by decide) (by decide) good_195 good_288
  · exact assemble 95 389 (by decide) (by decide) good_95 good_389
  · exact assemble 191 294 (by decide) (by decide) good_191 good_294
  · exact assemble 209 277 (by decide) (by decide) good_209 good_277
  · exact assemble 235 252 (by decide) (by decide) good_235 good_252
  · exact assemble 68 420 (by decide) (by decide) good_68 good_420
  · exact assemble 209 280 (by decide) (by decide) good_209 good_280
  · exact assemble 191 299 (by decide) (by decide) good_191 good_299
  · exact assemble 71 420 (by decide) (by decide) good_71 good_420
  · exact assemble 120 372 (by decide) (by decide) good_120 good_372
  · exact assemble 120 373 (by decide) (by decide) good_120 good_373
  · exact assemble 195 299 (by decide) (by decide) good_195 good_299

private theorem cover_471_494 (n : ℕ) (hl : 471 ≤ n) (hh : n ≤ 494) : 0 < a n := by
  by_cases hn : n ≤ 482
  · exact cover_471_482 n hl hn
  · exact cover_483_494 n (by omega) hh

private theorem cover_495_506 (n : ℕ) (hl : 495 ≤ n) (hh : n ≤ 506) : 0 < a n := by
  interval_cases n
  · exact assemble 120 375 (by decide) (by decide) good_120 good_375
  · exact assemble 235 261 (by decide) (by decide) good_235 good_261
  · exact assemble 209 288 (by decide) (by decide) good_209 good_288
  · exact assemble 235 263 (by decide) (by decide) good_235 good_263
  · exact assemble 110 389 (by decide) (by decide) good_110 good_389
  · exact assemble 48 452 (by decide) (by decide) good_48 good_452
  · exact assemble 48 453 (by decide) (by decide) good_48 good_453
  · exact assemble 71 431 (by decide) (by decide) good_71 good_431
  · exact assemble 235 268 (by decide) (by decide) good_235 good_268
  · exact assemble 252 252 (by decide) (by decide) good_252 good_252
  · exact assemble 117 388 (by decide) (by decide) good_117 good_388
  · exact assemble 131 375 (by decide) (by decide) good_131 good_375

private theorem cover_507_517 (n : ℕ) (hl : 507 ≤ n) (hh : n ≤ 517) : 0 < a n := by
  interval_cases n
  · exact assemble 79 428 (by decide) (by decide) good_79 good_428
  · exact assemble 209 299 (by decide) (by decide) good_209 good_299
  · exact assemble 120 389 (by decide) (by decide) good_120 good_389
  · exact assemble 79 431 (by decide) (by decide) good_79 good_431
  · exact assemble 139 372 (by decide) (by decide) good_139 good_372
  · exact assemble 235 277 (by decide) (by decide) good_235 good_277
  · exact assemble 252 261 (by decide) (by decide) good_252 good_261
  · exact assemble 139 375 (by decide) (by decide) good_139 good_375
  · exact assemble 252 263 (by decide) (by decide) good_252 good_263
  · exact assemble 143 373 (by decide) (by decide) good_143 good_373
  · exact assemble 131 386 (by decide) (by decide) good_131 good_386

private theorem cover_495_517 (n : ℕ) (hl : 495 ≤ n) (hh : n ≤ 517) : 0 < a n := by
  by_cases hn : n ≤ 506
  · exact cover_495_506 n hl hn
  · exact cover_507_517 n (by omega) hh

private theorem cover_471_517 (n : ℕ) (hl : 471 ≤ n) (hh : n ≤ 517) : 0 < a n := by
  by_cases hn : n ≤ 494
  · exact cover_471_494 n hl hn
  · exact cover_495_517 n (by omega) hh

private theorem cover_518_529 (n : ℕ) (hl : 518 ≤ n) (hh : n ≤ 529) : 0 < a n := by
  interval_cases n
  · exact assemble 143 375 (by decide) (by decide) good_143 good_375
  · exact assemble 131 388 (by decide) (by decide) good_131 good_388
  · exact assemble 252 268 (by decide) (by decide) good_252 good_268
  · exact assemble 68 453 (by decide) (by decide) good_68 good_453
  · exact assemble 261 261 (by decide) (by decide) good_261 good_261
  · exact assemble 235 288 (by decide) (by decide) good_235 good_288
  · exact assemble 261 263 (by decide) (by decide) good_261 good_263
  · exact assemble 139 386 (by decide) (by decide) good_139 good_386
  · exact assemble 263 263 (by decide) (by decide) good_263 good_263
  · exact assemble 139 388 (by decide) (by decide) good_139 good_388
  · exact assemble 139 389 (by decide) (by decide) good_139 good_389
  · exact assemble 261 268 (by decide) (by decide) good_261 good_268

private theorem cover_530_541 (n : ℕ) (hl : 530 ≤ n) (hh : n ≤ 541) : 0 < a n := by
  interval_cases n
  · exact assemble 117 413 (by decide) (by decide) good_117 good_413
  · exact assemble 263 268 (by decide) (by decide) good_263 good_268
  · exact assemble 252 280 (by decide) (by decide) good_252 good_280
  · exact assemble 120 413 (by decide) (by decide) good_120 good_413
  · exact assemble 235 299 (by decide) (by decide) good_235 good_299
  · exact assemble 83 452 (by decide) (by decide) good_83 good_452
  · exact assemble 268 268 (by decide) (by decide) good_268 good_268
  · exact assemble 164 373 (by decide) (by decide) good_164 good_373
  · exact assemble 261 277 (by decide) (by decide) good_261 good_277
  · exact assemble 252 287 (by decide) (by decide) good_252 good_287
  · exact assemble 263 277 (by decide) (by decide) good_263 good_277
  · exact assemble 261 280 (by decide) (by decide) good_261 good_280

private theorem cover_518_541 (n : ℕ) (hl : 518 ≤ n) (hh : n ≤ 541) : 0 < a n := by
  by_cases hn : n ≤ 529
  · exact cover_518_529 n hl hn
  · exact cover_530_541 n (by omega) hh

private theorem cover_542_553 (n : ℕ) (hl : 542 ≤ n) (hh : n ≤ 553) : 0 < a n := by
  interval_cases n
  · exact assemble 170 372 (by decide) (by decide) good_170 good_372
  · exact assemble 263 280 (by decide) (by decide) good_263 good_280
  · exact assemble 131 413 (by decide) (by decide) good_131 good_413
  · exact assemble 268 277 (by decide) (by decide) good_268 good_277
  · exact assemble 252 294 (by decide) (by decide) good_252 good_294
  · exact assemble 95 452 (by decide) (by decide) good_95 good_452
  · exact assemble 268 280 (by decide) (by decide) good_268 good_280
  · exact assemble 261 288 (by decide) (by decide) good_261 good_288
  · exact assemble 263 287 (by decide) (by decide) good_263 good_287
  · exact assemble 263 288 (by decide) (by decide) good_263 good_288
  · exact assemble 164 388 (by decide) (by decide) good_164 good_388
  · exact assemble 164 389 (by decide) (by decide) good_164 good_389

private theorem cover_554_564 (n : ℕ) (hl : 554 ≤ n) (hh : n ≤ 564) : 0 < a n := by
  interval_cases n
  · exact assemble 277 277 (by decide) (by decide) good_277 good_277
  · exact assemble 268 287 (by decide) (by decide) good_268 good_287
  · exact assemble 268 288 (by decide) (by decide) good_268 good_288
  · exact assemble 277 280 (by decide) (by decide) good_277 good_280
  · exact assemble 170 388 (by decide) (by decide) good_170 good_388
  · exact assemble 173 386 (by decide) (by decide) good_173 good_386
  · exact assemble 280 280 (by decide) (by decide) good_280 good_280
  · exact assemble 173 388 (by decide) (by decide) good_173 good_388
  · exact assemble 268 294 (by decide) (by decide) good_268 good_294
  · exact assemble 191 372 (by decide) (by decide) good_191 good_372
  · exact assemble 277 287 (by decide) (by decide) good_277 good_287

private theorem cover_542_564 (n : ℕ) (hl : 542 ≤ n) (hh : n ≤ 564) : 0 < a n := by
  by_cases hn : n ≤ 553
  · exact cover_542_553 n hl hn
  · exact cover_554_564 n (by omega) hh

private theorem cover_518_564 (n : ℕ) (hl : 518 ≤ n) (hh : n ≤ 564) : 0 < a n := by
  by_cases hn : n ≤ 541
  · exact cover_518_541 n hl hn
  · exact cover_542_564 n (by omega) hh

private theorem cover_471_564 (n : ℕ) (hl : 471 ≤ n) (hh : n ≤ 564) : 0 < a n := by
  by_cases hn : n ≤ 517
  · exact cover_471_517 n hl hn
  · exact cover_518_564 n (by omega) hh

private theorem cover_377_564 (n : ℕ) (hl : 377 ≤ n) (hh : n ≤ 564) : 0 < a n := by
  by_cases hn : n ≤ 470
  · exact cover_377_470 n hl hn
  · exact cover_471_564 n (by omega) hh

private theorem cover_565_576 (n : ℕ) (hl : 565 ≤ n) (hh : n ≤ 576) : 0 < a n := by
  interval_cases n
  · exact assemble 277 288 (by decide) (by decide) good_277 good_288
  · exact assemble 191 375 (by decide) (by decide) good_191 good_375
  · exact assemble 280 287 (by decide) (by decide) good_280 good_287
  · exact assemble 280 288 (by decide) (by decide) good_280 good_288
  · exact assemble 117 452 (by decide) (by decide) good_117 good_452
  · exact assemble 195 375 (by decide) (by decide) good_195 good_375
  · exact assemble 277 294 (by decide) (by decide) good_277 good_294
  · exact assemble 120 452 (by decide) (by decide) good_120 good_452
  · exact assemble 120 453 (by decide) (by decide) good_120 good_453
  · exact assemble 287 287 (by decide) (by decide) good_287 good_287
  · exact assemble 287 288 (by decide) (by decide) good_287 good_288
  · exact assemble 288 288 (by decide) (by decide) good_288 good_288

private theorem cover_577_588 (n : ℕ) (hl : 577 ≤ n) (hh : n ≤ 588) : 0 < a n := by
  interval_cases n
  · exact assemble 191 386 (by decide) (by decide) good_191 good_386
  · exact assemble 11 567 (by decide) (by decide) good_11 good_567
  · exact assemble 280 299 (by decide) (by decide) good_280 good_299
  · exact assemble 191 389 (by decide) (by decide) good_191 good_389
  · exact assemble 287 294 (by decide) (by decide) good_287 good_294
  · exact assemble 288 294 (by decide) (by decide) good_288 good_294
  · exact assemble 195 388 (by decide) (by decide) good_195 good_388
  · exact assemble 209 375 (by decide) (by decide) good_209 good_375
  · exact assemble 18 567 (by decide) (by decide) good_18 good_567
  · exact assemble 287 299 (by decide) (by decide) good_287 good_299
  · exact assemble 288 299 (by decide) (by decide) good_288 good_299
  · exact assemble 294 294 (by decide) (by decide) good_294 good_294

private theorem cover_565_588 (n : ℕ) (hl : 565 ≤ n) (hh : n ≤ 588) : 0 < a n := by
  by_cases hn : n ≤ 576
  · exact cover_565_576 n hl hn
  · exact cover_577_588 n (by omega) hh

private theorem cover_589_600 (n : ℕ) (hl : 589 ≤ n) (hh : n ≤ 600) : 0 < a n := by
  interval_cases n
  · exact assemble 6 583 (by decide) (by decide) good_6 good_583
  · exact assemble 170 420 (by decide) (by decide) good_170 good_420
  · exact assemble 139 452 (by decide) (by decide) good_139 good_452
  · exact assemble 164 428 (by decide) (by decide) good_164 good_428
  · exact assemble 294 299 (by decide) (by decide) good_294 good_299
  · exact assemble 131 463 (by decide) (by decide) good_131 good_463
  · exact assemble 209 386 (by decide) (by decide) good_209 good_386
  · exact assemble 143 453 (by decide) (by decide) good_143 good_453
  · exact assemble 209 388 (by decide) (by decide) good_209 good_388
  · exact assemble 299 299 (by decide) (by decide) good_299 good_299
  · exact assemble 24 575 (by decide) (by decide) good_24 good_575
  · exact assemble 33 567 (by decide) (by decide) good_33 good_567

private theorem cover_601_611 (n : ℕ) (hl : 601 ≤ n) (hh : n ≤ 611) : 0 < a n := by
  interval_cases n
  · exact assemble 173 428 (by decide) (by decide) good_173 good_428
  · exact assemble 139 463 (by decide) (by decide) good_139 good_463
  · exact assemble 55 548 (by decide) (by decide) good_55 good_548
  · exact assemble 191 413 (by decide) (by decide) good_191 good_413
  · exact assemble 28 577 (by decide) (by decide) good_28 good_577
  · exact assemble 143 463 (by decide) (by decide) good_143 good_463
  · exact assemble 235 372 (by decide) (by decide) good_235 good_372
  · exact assemble 235 373 (by decide) (by decide) good_235 good_373
  · exact assemble 26 583 (by decide) (by decide) good_26 good_583
  · exact assemble 235 375 (by decide) (by decide) good_235 good_375
  · exact assemble 191 420 (by decide) (by decide) good_191 good_420

private theorem cover_589_611 (n : ℕ) (hl : 589 ≤ n) (hh : n ≤ 611) : 0 < a n := by
  by_cases hn : n ≤ 600
  · exact cover_589_600 n hl hn
  · exact cover_601_611 n (by omega) hh

private theorem cover_565_611 (n : ℕ) (hl : 565 ≤ n) (hh : n ≤ 611) : 0 < a n := by
  by_cases hn : n ≤ 588
  · exact cover_565_588 n hl hn
  · exact cover_589_611 n (by omega) hh

private theorem cover_612_623 (n : ℕ) (hl : 612 ≤ n) (hh : n ≤ 623) : 0 < a n := by
  interval_cases n
  · exact assemble 6 606 (by decide) (by decide) good_6 good_606
  · exact assemble 7 606 (by decide) (by decide) good_7 good_606
  · exact assemble 10 604 (by decide) (by decide) good_10 good_604
  · exact assemble 195 420 (by decide) (by decide) good_195 good_420
  · exact assemble 164 452 (by decide) (by decide) good_164 good_452
  · exact assemble 164 453 (by decide) (by decide) good_164 good_453
  · exact assemble 26 592 (by decide) (by decide) good_26 good_592
  · exact assemble 191 428 (by decide) (by decide) good_191 good_428
  · exact assemble 28 592 (by decide) (by decide) good_28 good_592
  · exact assemble 235 386 (by decide) (by decide) good_235 good_386
  · exact assemble 209 413 (by decide) (by decide) good_209 good_413
  · exact assemble 235 388 (by decide) (by decide) good_235 good_388

private theorem cover_624_635 (n : ℕ) (hl : 624 ≤ n) (hh : n ≤ 635) : 0 < a n := by
  interval_cases n
  · exact assemble 252 372 (by decide) (by decide) good_252 good_372
  · exact assemble 252 373 (by decide) (by decide) good_252 good_373
  · exact assemble 195 431 (by decide) (by decide) good_195 good_431
  · exact assemble 252 375 (by decide) (by decide) good_252 good_375
  · exact assemble 24 604 (by decide) (by decide) good_24 good_604
  · exact assemble 209 420 (by decide) (by decide) good_209 good_420
  · exact assemble 55 575 (by decide) (by decide) good_55 good_575
  · exact assemble 83 548 (by decide) (by decide) good_83 good_548
  · exact assemble 55 577 (by decide) (by decide) good_55 good_577
  · exact assemble 261 372 (by decide) (by decide) good_261 good_372
  · exact assemble 261 373 (by decide) (by decide) good_261 good_373
  · exact assemble 263 372 (by decide) (by decide) good_263 good_372

private theorem cover_612_635 (n : ℕ) (hl : 612 ≤ n) (hh : n ≤ 635) : 0 < a n := by
  by_cases hn : n ≤ 623
  · exact cover_612_623 n hl hn
  · exact cover_624_635 n (by omega) hh

private theorem cover_636_647 (n : ℕ) (hl : 636 ≤ n) (hh : n ≤ 647) : 0 < a n := by
  interval_cases n
  · exact assemble 263 373 (by decide) (by decide) good_263 good_373
  · exact assemble 209 428 (by decide) (by decide) good_209 good_428
  · exact assemble 263 375 (by decide) (by decide) good_263 good_375
  · exact assemble 56 583 (by decide) (by decide) good_56 good_583
  · exact assemble 268 372 (by decide) (by decide) good_268 good_372
  · exact assemble 268 373 (by decide) (by decide) good_268 good_373
  · exact assemble 50 592 (by decide) (by decide) good_50 good_592
  · exact assemble 268 375 (by decide) (by decide) good_268 good_375
  · exact assemble 191 453 (by decide) (by decide) good_191 good_453
  · exact assemble 68 577 (by decide) (by decide) good_68 good_577
  · exact assemble 79 567 (by decide) (by decide) good_79 good_567
  · exact assemble 261 386 (by decide) (by decide) good_261 good_386

private theorem cover_648_658 (n : ℕ) (hl : 648 ≤ n) (hh : n ≤ 658) : 0 < a n := by
  interval_cases n
  · exact assemble 235 413 (by decide) (by decide) good_235 good_413
  · exact assemble 277 372 (by decide) (by decide) good_277 good_372
  · exact assemble 277 373 (by decide) (by decide) good_277 good_373
  · exact assemble 263 388 (by decide) (by decide) good_263 good_388
  · exact assemble 280 372 (by decide) (by decide) good_280 good_372
  · exact assemble 280 373 (by decide) (by decide) good_280 good_373
  · exact assemble 268 386 (by decide) (by decide) good_268 good_386
  · exact assemble 280 375 (by decide) (by decide) good_280 good_375
  · exact assemble 268 388 (by decide) (by decide) good_268 good_388
  · exact assemble 268 389 (by decide) (by decide) good_268 good_389
  · exact assemble 195 463 (by decide) (by decide) good_195 good_463

private theorem cover_636_658 (n : ℕ) (hl : 636 ≤ n) (hh : n ≤ 658) : 0 < a n := by
  by_cases hn : n ≤ 647
  · exact cover_636_647 n hl hn
  · exact cover_648_658 n (by omega) hh

private theorem cover_612_658 (n : ℕ) (hl : 612 ≤ n) (hh : n ≤ 658) : 0 < a n := by
  by_cases hn : n ≤ 635
  · exact cover_612_635 n hl hn
  · exact cover_636_658 n (by omega) hh

private theorem cover_565_658 (n : ℕ) (hl : 565 ≤ n) (hh : n ≤ 658) : 0 < a n := by
  by_cases hn : n ≤ 611
  · exact cover_565_611 n hl hn
  · exact cover_612_658 n (by omega) hh

private theorem cover_659_670 (n : ℕ) (hl : 659 ≤ n) (hh : n ≤ 670) : 0 < a n := by
  interval_cases n
  · exact assemble 287 372 (by decide) (by decide) good_287 good_372
  · exact assemble 288 372 (by decide) (by decide) good_288 good_372
  · exact assemble 288 373 (by decide) (by decide) good_288 good_373
  · exact assemble 287 375 (by decide) (by decide) good_287 good_375
  · exact assemble 288 375 (by decide) (by decide) good_288 good_375
  · exact assemble 58 606 (by decide) (by decide) good_58 good_606
  · exact assemble 277 388 (by decide) (by decide) good_277 good_388
  · exact assemble 294 372 (by decide) (by decide) good_294 good_372
  · exact assemble 294 373 (by decide) (by decide) good_294 good_373
  · exact assemble 280 388 (by decide) (by decide) good_280 good_388
  · exact assemble 294 375 (by decide) (by decide) good_294 good_375
  · exact assemble 95 575 (by decide) (by decide) good_95 good_575

private theorem cover_671_682 (n : ℕ) (hl : 671 ≤ n) (hh : n ≤ 682) : 0 < a n := by
  interval_cases n
  · exact assemble 299 372 (by decide) (by decide) good_299 good_372
  · exact assemble 299 373 (by decide) (by decide) good_299 good_373
  · exact assemble 287 386 (by decide) (by decide) good_287 good_386
  · exact assemble 299 375 (by decide) (by decide) good_299 good_375
  · exact assemble 287 388 (by decide) (by decide) good_287 good_388
  · exact assemble 288 388 (by decide) (by decide) good_288 good_388
  · exact assemble 288 389 (by decide) (by decide) good_288 good_389
  · exact assemble 95 583 (by decide) (by decide) good_95 good_583
  · exact assemble 131 548 (by decide) (by decide) good_131 good_548
  · exact assemble 294 386 (by decide) (by decide) good_294 good_386
  · exact assemble 268 413 (by decide) (by decide) good_268 good_413
  · exact assemble 294 388 (by decide) (by decide) good_294 good_388

private theorem cover_659_682 (n : ℕ) (hl : 659 ≤ n) (hh : n ≤ 682) : 0 < a n := by
  by_cases hn : n ≤ 670
  · exact cover_659_670 n hl hn
  · exact cover_671_682 n (by omega) hh

private theorem cover_683_694 (n : ℕ) (hl : 683 ≤ n) (hh : n ≤ 694) : 0 < a n := by
  interval_cases n
  · exact assemble 294 389 (by decide) (by decide) good_294 good_389
  · exact assemble 117 567 (by decide) (by decide) good_117 good_567
  · exact assemble 299 386 (by decide) (by decide) good_299 good_386
  · exact assemble 2 684 (by decide) (by decide) good_2 good_684
  · exact assemble 299 388 (by decide) (by decide) good_299 good_388
  · exact assemble 299 389 (by decide) (by decide) good_299 good_389
  · exact assemble 261 428 (by decide) (by decide) good_261 good_428
  · exact assemble 277 413 (by decide) (by decide) good_277 good_413
  · exact assemble 263 428 (by decide) (by decide) good_263 good_428
  · exact assemble 261 431 (by decide) (by decide) good_261 good_431
  · exact assemble 280 413 (by decide) (by decide) good_280 good_413
  · exact assemble 263 431 (by decide) (by decide) good_263 good_431

private theorem cover_695_705 (n : ℕ) (hl : 695 ≤ n) (hh : n ≤ 705) : 0 < a n := by
  interval_cases n
  · exact assemble 120 575 (by decide) (by decide) good_120 good_575
  · exact assemble 268 428 (by decide) (by decide) good_268 good_428
  · exact assemble 277 420 (by decide) (by decide) good_277 good_420
  · exact assemble 235 463 (by decide) (by decide) good_235 good_463
  · exact assemble 268 431 (by decide) (by decide) good_268 good_431
  · exact assemble 287 413 (by decide) (by decide) good_287 good_413
  · exact assemble 288 413 (by decide) (by decide) good_288 good_413
  · exact assemble 110 592 (by decide) (by decide) good_110 good_592
  · exact assemble 120 583 (by decide) (by decide) good_120 good_583
  · exact assemble 252 452 (by decide) (by decide) good_252 good_452
  · exact assemble 277 428 (by decide) (by decide) good_277 good_428

private theorem cover_683_705 (n : ℕ) (hl : 683 ≤ n) (hh : n ≤ 705) : 0 < a n := by
  by_cases hn : n ≤ 694
  · exact cover_683_694 n hl hn
  · exact cover_695_705 n (by omega) hh

private theorem cover_659_705 (n : ℕ) (hl : 659 ≤ n) (hh : n ≤ 705) : 0 < a n := by
  by_cases hn : n ≤ 682
  · exact cover_659_682 n hl hn
  · exact cover_683_705 n (by omega) hh

private theorem cover_706_717 (n : ℕ) (hl : 706 ≤ n) (hh : n ≤ 717) : 0 < a n := by
  interval_cases n
  · exact assemble 139 567 (by decide) (by decide) good_139 good_567
  · exact assemble 294 413 (by decide) (by decide) good_294 good_413
  · exact assemble 288 420 (by decide) (by decide) good_288 good_420
  · exact assemble 117 592 (by decide) (by decide) good_117 good_592
  · exact assemble 143 567 (by decide) (by decide) good_143 good_567
  · exact assemble 280 431 (by decide) (by decide) good_280 good_431
  · exact assemble 299 413 (by decide) (by decide) good_299 good_413
  · exact assemble 261 452 (by decide) (by decide) good_261 good_452
  · exact assemble 294 420 (by decide) (by decide) good_294 good_420
  · exact assemble 287 428 (by decide) (by decide) good_287 good_428
  · exact assemble 288 428 (by decide) (by decide) good_288 good_428
  · exact assemble 33 684 (by decide) (by decide) good_33 good_684

private theorem cover_718_728 (n : ℕ) (hl : 718 ≤ n) (hh : n ≤ 728) : 0 < a n := by
  interval_cases n
  · exact assemble 287 431 (by decide) (by decide) good_287 good_431
  · exact assemble 299 420 (by decide) (by decide) good_299 good_420
  · exact assemble 268 452 (by decide) (by decide) good_268 good_452
  · exact assemble 268 453 (by decide) (by decide) good_268 good_453
  · exact assemble 294 428 (by decide) (by decide) good_294 good_428
  · exact assemble 131 592 (by decide) (by decide) good_131 good_592
  · exact assemble 261 463 (by decide) (by decide) good_261 good_463
  · exact assemble 294 431 (by decide) (by decide) good_294 good_431
  · exact assemble 263 463 (by decide) (by decide) good_263 good_463
  · exact assemble 299 428 (by decide) (by decide) good_299 good_428
  · exact assemble 44 684 (by decide) (by decide) good_44 good_684

private theorem cover_706_728 (n : ℕ) (hl : 706 ≤ n) (hh : n ≤ 728) : 0 < a n := by
  by_cases hn : n ≤ 717
  · exact cover_706_717 n hl hn
  · exact cover_718_728 n (by omega) hh

private theorem cover_729_740 (n : ℕ) (hl : 729 ≤ n) (hh : n ≤ 740) : 0 < a n := by
  interval_cases n
  · exact assemble 277 452 (by decide) (by decide) good_277 good_452
  · exact assemble 299 431 (by decide) (by decide) good_299 good_431
  · exact assemble 268 463 (by decide) (by decide) good_268 good_463
  · exact assemble 280 452 (by decide) (by decide) good_280 good_452
  · exact assemble 280 453 (by decide) (by decide) good_280 good_453
  · exact assemble 83 651 (by decide) (by decide) good_83 good_651
  · exact assemble 143 592 (by decide) (by decide) good_143 good_592
  · exact assemble 11 725 (by decide) (by decide) good_11 good_725
  · exact assemble 170 567 (by decide) (by decide) good_170 good_567
  · exact assemble 54 684 (by decide) (by decide) good_54 good_684
  · exact assemble 287 452 (by decide) (by decide) good_287 good_452
  · exact assemble 288 452 (by decide) (by decide) good_288 good_452

private theorem cover_741_751 (n : ℕ) (hl : 741 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  interval_cases n
  · exact assemble 288 453 (by decide) (by decide) good_288 good_453
  · exact assemble 58 684 (by decide) (by decide) good_58 good_684
  · exact assemble 280 463 (by decide) (by decide) good_280 good_463
  · exact assemble 372 372 (by decide) (by decide) good_372 good_372
  · exact assemble 372 373 (by decide) (by decide) good_372 good_373
  · exact assemble 373 373 (by decide) (by decide) good_373 good_373
  · exact assemble 372 375 (by decide) (by decide) good_372 good_375
  · exact assemble 373 375 (by decide) (by decide) good_373 good_375
  · exact assemble 143 606 (by decide) (by decide) good_143 good_606
  · exact assemble 375 375 (by decide) (by decide) good_375 good_375
  · exact assemble 299 452 (by decide) (by decide) good_299 good_452

private theorem cover_729_751 (n : ℕ) (hl : 729 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  by_cases hn : n ≤ 740
  · exact cover_729_740 n hl hn
  · exact cover_741_751 n (by omega) hh

private theorem cover_706_751 (n : ℕ) (hl : 706 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  by_cases hn : n ≤ 728
  · exact cover_706_728 n hl hn
  · exact cover_729_751 n (by omega) hh

private theorem cover_659_751 (n : ℕ) (hl : 659 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  by_cases hn : n ≤ 705
  · exact cover_659_705 n hl hn
  · exact cover_706_751 n (by omega) hh

private theorem cover_565_751 (n : ℕ) (hl : 565 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  by_cases hn : n ≤ 658
  · exact cover_565_658 n hl hn
  · exact cover_659_751 n (by omega) hh

private theorem cover_377_751 (n : ℕ) (hl : 377 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  by_cases hn : n ≤ 564
  · exact cover_377_564 n hl hn
  · exact cover_565_751 n (by omega) hh

private theorem cover_2_751 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 751) : 0 < a n := by
  by_cases hn : n ≤ 376
  · exact cover_2_376 n hl hn
  · exact cover_377_751 n (by omega) hh

private theorem cover_752_763 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 763) : 0 < a n := by
  interval_cases n
  · exact assemble 299 453 (by decide) (by decide) good_299 good_453
  · exact assemble 170 583 (by decide) (by decide) good_170 good_583
  · exact assemble 48 706 (by decide) (by decide) good_48 good_706
  · exact assemble 71 684 (by decide) (by decide) good_71 good_684
  · exact assemble 173 583 (by decide) (by decide) good_173 good_583
  · exact assemble 294 463 (by decide) (by decide) good_294 good_463
  · exact assemble 372 386 (by decide) (by decide) good_372 good_386
  · exact assemble 373 386 (by decide) (by decide) good_373 good_386
  · exact assemble 372 388 (by decide) (by decide) good_372 good_388
  · exact assemble 375 386 (by decide) (by decide) good_375 good_386
  · exact assemble 373 389 (by decide) (by decide) good_373 good_389
  · exact assemble 375 388 (by decide) (by decide) good_375 good_388

private theorem cover_764_775 (n : ℕ) (hl : 764 ≤ n) (hh : n ≤ 775) : 0 < a n := by
  interval_cases n
  · exact assemble 375 389 (by decide) (by decide) good_375 good_389
  · exact assemble 173 592 (by decide) (by decide) good_173 good_592
  · exact assemble 191 575 (by decide) (by decide) good_191 good_575
  · exact assemble 83 684 (by decide) (by decide) good_83 good_684
  · exact assemble 191 577 (by decide) (by decide) good_191 good_577
  · exact assemble 44 725 (by decide) (by decide) good_44 good_725
  · exact assemble 195 575 (by decide) (by decide) good_195 good_575
  · exact assemble 120 651 (by decide) (by decide) good_120 good_651
  · exact assemble 386 386 (by decide) (by decide) good_386 good_386
  · exact assemble 56 717 (by decide) (by decide) good_56 good_717
  · exact assemble 386 388 (by decide) (by decide) good_386 good_388
  · exact assemble 386 389 (by decide) (by decide) good_386 good_389

private theorem cover_752_775 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 775) : 0 < a n := by
  by_cases hn : n ≤ 763
  · exact cover_752_763 n hl hn
  · exact cover_764_775 n (by omega) hh

private theorem cover_776_787 (n : ℕ) (hl : 776 ≤ n) (hh : n ≤ 787) : 0 < a n := by
  interval_cases n
  · exact assemble 388 388 (by decide) (by decide) good_388 good_388
  · exact assemble 388 389 (by decide) (by decide) good_388 good_389
  · exact assemble 389 389 (by decide) (by decide) good_389 good_389
  · exact assemble 173 606 (by decide) (by decide) good_173 good_606
  · exact assemble 55 725 (by decide) (by decide) good_55 good_725
  · exact assemble 56 725 (by decide) (by decide) good_56 good_725
  · exact assemble 131 651 (by decide) (by decide) good_131 good_651
  · exact assemble 235 548 (by decide) (by decide) good_235 good_548
  · exact assemble 209 575 (by decide) (by decide) good_209 good_575
  · exact assemble 372 413 (by decide) (by decide) good_372 good_413
  · exact assemble 373 413 (by decide) (by decide) good_373 good_413
  · exact assemble 195 592 (by decide) (by decide) good_195 good_592

private theorem cover_788_798 (n : ℕ) (hl : 788 ≤ n) (hh : n ≤ 798) : 0 < a n := by
  interval_cases n
  · exact assemble 375 413 (by decide) (by decide) good_375 good_413
  · exact assemble 83 706 (by decide) (by decide) good_83 good_706
  · exact assemble 170 620 (by decide) (by decide) good_170 good_620
  · exact assemble 11 780 (by decide) (by decide) good_11 good_780
  · exact assemble 372 420 (by decide) (by decide) good_372 good_420
  · exact assemble 373 420 (by decide) (by decide) good_373 good_420
  · exact assemble 143 651 (by decide) (by decide) good_143 good_651
  · exact assemble 375 420 (by decide) (by decide) good_375 good_420
  · exact assemble 79 717 (by decide) (by decide) good_79 good_717
  · exact assemble 191 606 (by decide) (by decide) good_191 good_606
  · exact assemble 18 780 (by decide) (by decide) good_18 good_780

private theorem cover_776_798 (n : ℕ) (hl : 776 ≤ n) (hh : n ≤ 798) : 0 < a n := by
  by_cases hn : n ≤ 787
  · exact cover_776_787 n hl hn
  · exact cover_788_798 n (by omega) hh

private theorem cover_752_798 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 798) : 0 < a n := by
  by_cases hn : n ≤ 775
  · exact cover_752_775 n hl hn
  · exact cover_776_798 n (by omega) hh

private theorem cover_799_810 (n : ℕ) (hl : 799 ≤ n) (hh : n ≤ 810) : 0 < a n := by
  interval_cases n
  · exact assemble 386 413 (by decide) (by decide) good_386 good_413
  · exact assemble 372 428 (by decide) (by decide) good_372 good_428
  · exact assemble 388 413 (by decide) (by decide) good_388 good_413
  · exact assemble 389 413 (by decide) (by decide) good_389 good_413
  · exact assemble 375 428 (by decide) (by decide) good_375 good_428
  · exact assemble 373 431 (by decide) (by decide) good_373 good_431
  · exact assemble 18 787 (by decide) (by decide) good_18 good_787
  · exact assemble 386 420 (by decide) (by decide) good_386 good_420
  · exact assemble 3 804 (by decide) (by decide) good_3 good_804
  · exact assemble 388 420 (by decide) (by decide) good_388 good_420
  · exact assemble 389 420 (by decide) (by decide) good_389 good_420
  · exact assemble 235 575 (by decide) (by decide) good_235 good_575

private theorem cover_811_822 (n : ℕ) (hl : 811 ≤ n) (hh : n ≤ 822) : 0 < a n := by
  interval_cases n
  · exact assemble 263 548 (by decide) (by decide) good_263 good_548
  · exact assemble 235 577 (by decide) (by decide) good_235 good_577
  · exact assemble 209 604 (by decide) (by decide) good_209 good_604
  · exact assemble 386 428 (by decide) (by decide) good_386 good_428
  · exact assemble 209 606 (by decide) (by decide) good_209 good_606
  · exact assemble 388 428 (by decide) (by decide) good_388 good_428
  · exact assemble 389 428 (by decide) (by decide) good_389 good_428
  · exact assemble 235 583 (by decide) (by decide) good_235 good_583
  · exact assemble 388 431 (by decide) (by decide) good_388 good_431
  · exact assemble 389 431 (by decide) (by decide) good_389 good_431
  · exact assemble 170 651 (by decide) (by decide) good_170 good_651
  · exact assemble 58 764 (by decide) (by decide) good_58 good_764

private theorem cover_799_822 (n : ℕ) (hl : 799 ≤ n) (hh : n ≤ 822) : 0 < a n := by
  by_cases hn : n ≤ 810
  · exact cover_799_810 n hl hn
  · exact cover_811_822 n (by omega) hh

private theorem cover_823_834 (n : ℕ) (hl : 823 ≤ n) (hh : n ≤ 834) : 0 < a n := by
  interval_cases n
  · exact assemble 139 684 (by decide) (by decide) good_139 good_684
  · exact assemble 372 452 (by decide) (by decide) good_372 good_452
  · exact assemble 373 452 (by decide) (by decide) good_373 good_452
  · exact assemble 413 413 (by decide) (by decide) good_413 good_413
  · exact assemble 375 452 (by decide) (by decide) good_375 good_452
  · exact assemble 375 453 (by decide) (by decide) good_375 good_453
  · exact assemble 252 577 (by decide) (by decide) good_252 good_577
  · exact assemble 263 567 (by decide) (by decide) good_263 good_567
  · exact assemble 44 787 (by decide) (by decide) good_44 good_787
  · exact assemble 143 689 (by decide) (by decide) good_143 good_689
  · exact assemble 413 420 (by decide) (by decide) good_413 good_420
  · exact assemble 117 717 (by decide) (by decide) good_117 good_717

private theorem cover_835_845 (n : ℕ) (hl : 835 ≤ n) (hh : n ≤ 845) : 0 < a n := by
  interval_cases n
  · exact assemble 372 463 (by decide) (by decide) good_372 good_463
  · exact assemble 373 463 (by decide) (by decide) good_373 good_463
  · exact assemble 131 706 (by decide) (by decide) good_131 good_706
  · exact assemble 386 452 (by decide) (by decide) good_386 good_452
  · exact assemble 386 453 (by decide) (by decide) good_386 good_453
  · exact assemble 420 420 (by decide) (by decide) good_420 good_420
  · exact assemble 413 428 (by decide) (by decide) good_413 good_428
  · exact assemble 389 453 (by decide) (by decide) good_389 good_453
  · exact assemble 268 575 (by decide) (by decide) good_268 good_575
  · exact assemble 413 431 (by decide) (by decide) good_413 good_431
  · exact assemble 268 577 (by decide) (by decide) good_268 good_577

private theorem cover_823_845 (n : ℕ) (hl : 823 ≤ n) (hh : n ≤ 845) : 0 < a n := by
  by_cases hn : n ≤ 834
  · exact cover_823_834 n hl hn
  · exact cover_835_845 n (by omega) hh

private theorem cover_799_845 (n : ℕ) (hl : 799 ≤ n) (hh : n ≤ 845) : 0 < a n := by
  by_cases hn : n ≤ 822
  · exact cover_799_822 n hl hn
  · exact cover_823_845 n (by omega) hh

private theorem cover_752_845 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 845) : 0 < a n := by
  by_cases hn : n ≤ 798
  · exact cover_752_798 n hl hn
  · exact cover_799_845 n (by omega) hh

private theorem cover_846_857 (n : ℕ) (hl : 846 ≤ n) (hh : n ≤ 857) : 0 < a n := by
  interval_cases n
  · exact assemble 263 583 (by decide) (by decide) good_263 good_583
  · exact assemble 299 548 (by decide) (by decide) good_299 good_548
  · exact assemble 420 428 (by decide) (by decide) good_420 good_428
  · exact assemble 386 463 (by decide) (by decide) good_386 good_463
  · exact assemble 33 817 (by decide) (by decide) good_33 good_817
  · exact assemble 420 431 (by decide) (by decide) good_420 good_431
  · exact assemble 389 463 (by decide) (by decide) good_389 good_463
  · exact assemble 261 592 (by decide) (by decide) good_261 good_592
  · exact assemble 287 567 (by decide) (by decide) good_287 good_567
  · exact assemble 288 567 (by decide) (by decide) good_288 good_567
  · exact assemble 428 428 (by decide) (by decide) good_428 good_428
  · exact assemble 280 577 (by decide) (by decide) good_280 good_577

private theorem cover_858_869 (n : ℕ) (hl : 858 ≤ n) (hh : n ≤ 869) : 0 < a n := by
  interval_cases n
  · exact assemble 252 606 (by decide) (by decide) good_252 good_606
  · exact assemble 428 431 (by decide) (by decide) good_428 good_431
  · exact assemble 277 583 (by decide) (by decide) good_277 good_583
  · exact assemble 294 567 (by decide) (by decide) good_294 good_567
  · exact assemble 431 431 (by decide) (by decide) good_431 good_431
  · exact assemble 288 575 (by decide) (by decide) good_288 good_575
  · exact assemble 287 577 (by decide) (by decide) good_287 good_577
  · exact assemble 413 452 (by decide) (by decide) good_413 good_452
  · exact assemble 413 453 (by decide) (by decide) good_413 good_453
  · exact assemble 263 604 (by decide) (by decide) good_263 good_604
  · exact assemble 143 725 (by decide) (by decide) good_143 good_725
  · exact assemble 294 575 (by decide) (by decide) good_294 good_575

private theorem cover_846_869 (n : ℕ) (hl : 846 ≤ n) (hh : n ≤ 869) : 0 < a n := by
  by_cases hn : n ≤ 857
  · exact cover_846_857 n hl hn
  · exact cover_858_869 n (by omega) hh

private theorem cover_870_881 (n : ℕ) (hl : 870 ≤ n) (hh : n ≤ 881) : 0 < a n := by
  interval_cases n
  · exact assemble 287 583 (by decide) (by decide) good_287 good_583
  · exact assemble 294 577 (by decide) (by decide) good_294 good_577
  · exact assemble 420 452 (by decide) (by decide) good_420 good_452
  · exact assemble 420 453 (by decide) (by decide) good_420 good_453
  · exact assemble 299 575 (by decide) (by decide) good_299 good_575
  · exact assemble 191 684 (by decide) (by decide) good_191 good_684
  · exact assemble 413 463 (by decide) (by decide) good_413 good_463
  · exact assemble 294 583 (by decide) (by decide) good_294 good_583
  · exact assemble 55 823 (by decide) (by decide) good_55 good_823
  · exact assemble 287 592 (by decide) (by decide) good_287 good_592
  · exact assemble 428 452 (by decide) (by decide) good_428 good_452
  · exact assemble 428 453 (by decide) (by decide) good_428 good_453

private theorem cover_882_892 (n : ℕ) (hl : 882 ≤ n) (hh : n ≤ 892) : 0 < a n := by
  interval_cases n
  · exact assemble 299 583 (by decide) (by decide) good_299 good_583
  · exact assemble 431 452 (by decide) (by decide) good_431 good_452
  · exact assemble 431 453 (by decide) (by decide) good_431 good_453
  · exact assemble 68 817 (by decide) (by decide) good_68 good_817
  · exact assemble 294 592 (by decide) (by decide) good_294 good_592
  · exact assemble 170 717 (by decide) (by decide) good_170 good_717
  · exact assemble 268 620 (by decide) (by decide) good_268 good_620
  · exact assemble 173 716 (by decide) (by decide) good_173 good_716
  · exact assemble 173 717 (by decide) (by decide) good_173 good_717
  · exact assemble 428 463 (by decide) (by decide) good_428 good_463
  · exact assemble 288 604 (by decide) (by decide) good_288 good_604

private theorem cover_870_892 (n : ℕ) (hl : 870 ≤ n) (hh : n ≤ 892) : 0 < a n := by
  by_cases hn : n ≤ 881
  · exact cover_870_881 n hl hn
  · exact cover_882_892 n (by omega) hh

private theorem cover_846_892 (n : ℕ) (hl : 846 ≤ n) (hh : n ≤ 892) : 0 < a n := by
  by_cases hn : n ≤ 869
  · exact cover_846_869 n hl hn
  · exact cover_870_892 n (by omega) hh

private theorem cover_893_904 (n : ℕ) (hl : 893 ≤ n) (hh : n ≤ 904) : 0 < a n := by
  interval_cases n
  · exact assemble 287 606 (by decide) (by decide) good_287 good_606
  · exact assemble 431 463 (by decide) (by decide) good_431 good_463
  · exact assemble 170 725 (by decide) (by decide) good_170 good_725
  · exact assemble 79 817 (by decide) (by decide) good_79 good_817
  · exact assemble 277 620 (by decide) (by decide) good_277 good_620
  · exact assemble 294 604 (by decide) (by decide) good_294 good_604
  · exact assemble 95 804 (by decide) (by decide) good_95 good_804
  · exact assemble 294 606 (by decide) (by decide) good_294 good_606
  · exact assemble 195 706 (by decide) (by decide) good_195 good_706
  · exact assemble 79 823 (by decide) (by decide) good_79 good_823
  · exact assemble 299 604 (by decide) (by decide) good_299 good_604
  · exact assemble 452 452 (by decide) (by decide) good_452 good_452

private theorem cover_905_916 (n : ℕ) (hl : 905 ≤ n) (hh : n ≤ 916) : 0 < a n := by
  interval_cases n
  · exact assemble 452 453 (by decide) (by decide) good_452 good_453
  · exact assemble 453 453 (by decide) (by decide) good_453 good_453
  · exact assemble 287 620 (by decide) (by decide) good_287 good_620
  · exact assemble 288 620 (by decide) (by decide) good_288 good_620
  · exact assemble 11 898 (by decide) (by decide) good_11 good_898
  · exact assemble 13 897 (by decide) (by decide) good_13 good_897
  · exact assemble 195 716 (by decide) (by decide) good_195 good_716
  · exact assemble 261 651 (by decide) (by decide) good_261 good_651
  · exact assemble 56 857 (by decide) (by decide) good_56 good_857
  · exact assemble 294 620 (by decide) (by decide) good_294 good_620
  · exact assemble 452 463 (by decide) (by decide) good_452 good_463
  · exact assemble 453 463 (by decide) (by decide) good_453 good_463

private theorem cover_893_916 (n : ℕ) (hl : 893 ≤ n) (hh : n ≤ 916) : 0 < a n := by
  by_cases hn : n ≤ 904
  · exact cover_893_904 n hl hn
  · exact cover_905_916 n (by omega) hh

private theorem cover_917_928 (n : ℕ) (hl : 917 ≤ n) (hh : n ≤ 928) : 0 < a n := by
  interval_cases n
  · exact assemble 3 914 (by decide) (by decide) good_3 good_914
  · exact assemble 131 787 (by decide) (by decide) good_131 good_787
  · exact assemble 299 620 (by decide) (by decide) good_299 good_620
  · exact assemble 372 548 (by decide) (by decide) good_372 good_548
  · exact assemble 373 548 (by decide) (by decide) good_373 good_548
  · exact assemble 24 898 (by decide) (by decide) good_24 good_898
  · exact assemble 375 548 (by decide) (by decide) good_375 good_548
  · exact assemble 235 689 (by decide) (by decide) good_235 good_689
  · exact assemble 209 716 (by decide) (by decide) good_209 good_716
  · exact assemble 463 463 (by decide) (by decide) good_463 good_463
  · exact assemble 110 817 (by decide) (by decide) good_110 good_817
  · exact assemble 277 651 (by decide) (by decide) good_277 good_651

private theorem cover_929_939 (n : ℕ) (hl : 929 ≤ n) (hh : n ≤ 939) : 0 < a n := by
  interval_cases n
  · exact assemble 26 903 (by decide) (by decide) good_26 good_903
  · exact assemble 143 787 (by decide) (by decide) good_143 good_787
  · exact assemble 280 651 (by decide) (by decide) good_280 good_651
  · exact assemble 18 914 (by decide) (by decide) good_18 good_914
  · exact assemble 110 823 (by decide) (by decide) good_110 good_823
  · exact assemble 386 548 (by decide) (by decide) good_386 good_548
  · exact assemble 131 804 (by decide) (by decide) good_131 good_804
  · exact assemble 388 548 (by decide) (by decide) good_388 good_548
  · exact assemble 389 548 (by decide) (by decide) good_389 good_548
  · exact assemble 287 651 (by decide) (by decide) good_287 good_651
  · exact assemble 372 567 (by decide) (by decide) good_372 good_567

private theorem cover_917_939 (n : ℕ) (hl : 917 ≤ n) (hh : n ≤ 939) : 0 < a n := by
  by_cases hn : n ≤ 928
  · exact cover_917_928 n hl hn
  · exact cover_929_939 n (by omega) hh

private theorem cover_893_939 (n : ℕ) (hl : 893 ≤ n) (hh : n ≤ 939) : 0 < a n := by
  by_cases hn : n ≤ 916
  · exact cover_893_916 n hl hn
  · exact cover_917_939 n (by omega) hh

private theorem cover_846_939 (n : ℕ) (hl : 846 ≤ n) (hh : n ≤ 939) : 0 < a n := by
  by_cases hn : n ≤ 892
  · exact cover_846_892 n hl hn
  · exact cover_893_939 n (by omega) hh

private theorem cover_752_939 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 939) : 0 < a n := by
  by_cases hn : n ≤ 845
  · exact cover_752_845 n hl hn
  · exact cover_846_939 n (by omega) hh

private theorem cover_940_951 (n : ℕ) (hl : 940 ≤ n) (hh : n ≤ 951) : 0 < a n := by
  interval_cases n
  · exact assemble 373 567 (by decide) (by decide) good_373 good_567
  · exact assemble 252 689 (by decide) (by decide) good_252 good_689
  · exact assemble 375 567 (by decide) (by decide) good_375 good_567
  · exact assemble 139 804 (by decide) (by decide) good_139 good_804
  · exact assemble 164 780 (by decide) (by decide) good_164 good_780
  · exact assemble 294 651 (by decide) (by decide) good_294 good_651
  · exact assemble 48 898 (by decide) (by decide) good_48 good_898
  · exact assemble 372 575 (by decide) (by decide) good_372 good_575
  · exact assemble 373 575 (by decide) (by decide) good_373 good_575
  · exact assemble 372 577 (by decide) (by decide) good_372 good_577
  · exact assemble 375 575 (by decide) (by decide) good_375 good_575
  · exact assemble 235 716 (by decide) (by decide) good_235 good_716

private theorem cover_952_963 (n : ℕ) (hl : 952 ≤ n) (hh : n ≤ 963) : 0 < a n := by
  interval_cases n
  · exact assemble 375 577 (by decide) (by decide) good_375 good_577
  · exact assemble 386 567 (by decide) (by decide) good_386 good_567
  · exact assemble 131 823 (by decide) (by decide) good_131 good_823
  · exact assemble 388 567 (by decide) (by decide) good_388 good_567
  · exact assemble 389 567 (by decide) (by decide) good_389 good_567
  · exact assemble 268 689 (by decide) (by decide) good_268 good_689
  · exact assemble 375 583 (by decide) (by decide) good_375 good_583
  · exact assemble 195 764 (by decide) (by decide) good_195 good_764
  · exact assemble 235 725 (by decide) (by decide) good_235 good_725
  · exact assemble 413 548 (by decide) (by decide) good_413 good_548
  · exact assemble 139 823 (by decide) (by decide) good_139 good_823
  · exact assemble 388 575 (by decide) (by decide) good_388 good_575

private theorem cover_940_963 (n : ℕ) (hl : 940 ≤ n) (hh : n ≤ 963) : 0 < a n := by
  by_cases hn : n ≤ 951
  · exact cover_940_951 n hl hn
  · exact cover_952_963 n (by omega) hh

private theorem cover_964_975 (n : ℕ) (hl : 964 ≤ n) (hh : n ≤ 975) : 0 < a n := by
  interval_cases n
  · exact assemble 389 575 (by decide) (by decide) good_389 good_575
  · exact assemble 388 577 (by decide) (by decide) good_388 good_577
  · exact assemble 389 577 (by decide) (by decide) good_389 good_577
  · exact assemble 375 592 (by decide) (by decide) good_375 good_592
  · exact assemble 420 548 (by decide) (by decide) good_420 good_548
  · exact assemble 386 583 (by decide) (by decide) good_386 good_583
  · exact assemble 56 914 (by decide) (by decide) good_56 good_914
  · exact assemble 388 583 (by decide) (by decide) good_388 good_583
  · exact assemble 389 583 (by decide) (by decide) good_389 good_583
  · exact assemble 209 764 (by decide) (by decide) good_209 good_764
  · exact assemble 268 706 (by decide) (by decide) good_268 good_706
  · exact assemble 195 780 (by decide) (by decide) good_195 good_780

private theorem cover_976_986 (n : ℕ) (hl : 976 ≤ n) (hh : n ≤ 986) : 0 < a n := by
  interval_cases n
  · exact assemble 428 548 (by decide) (by decide) good_428 good_548
  · exact assemble 373 604 (by decide) (by decide) good_373 good_604
  · exact assemble 386 592 (by decide) (by decide) good_386 good_592
  · exact assemble 431 548 (by decide) (by decide) good_431 good_548
  · exact assemble 413 567 (by decide) (by decide) good_413 good_567
  · exact assemble 389 592 (by decide) (by decide) good_389 good_592
  · exact assemble 195 787 (by decide) (by decide) good_195 good_787
  · exact assemble 299 684 (by decide) (by decide) good_299 good_684
  · exact assemble 268 716 (by decide) (by decide) good_268 good_716
  · exact assemble 268 717 (by decide) (by decide) good_268 good_717
  · exact assemble 280 706 (by decide) (by decide) good_280 good_706

private theorem cover_964_986 (n : ℕ) (hl : 964 ≤ n) (hh : n ≤ 986) : 0 < a n := by
  by_cases hn : n ≤ 975
  · exact cover_964_975 n hl hn
  · exact cover_976_986 n (by omega) hh

private theorem cover_940_986 (n : ℕ) (hl : 940 ≤ n) (hh : n ≤ 986) : 0 < a n := by
  by_cases hn : n ≤ 963
  · exact cover_940_963 n hl hn
  · exact cover_964_986 n (by omega) hh

private theorem cover_987_998 (n : ℕ) (hl : 987 ≤ n) (hh : n ≤ 998) : 0 < a n := by
  interval_cases n
  · exact assemble 420 567 (by decide) (by decide) good_420 good_567
  · exact assemble 413 575 (by decide) (by decide) good_413 good_575
  · exact assemble 209 780 (by decide) (by decide) good_209 good_780
  · exact assemble 413 577 (by decide) (by decide) good_413 good_577
  · exact assemble 54 937 (by decide) (by decide) good_54 good_937
  · exact assemble 388 604 (by decide) (by decide) good_388 good_604
  · exact assemble 389 604 (by decide) (by decide) good_389 good_604
  · exact assemble 388 606 (by decide) (by decide) good_388 good_606
  · exact assemble 428 567 (by decide) (by decide) good_428 good_567
  · exact assemble 413 583 (by decide) (by decide) good_413 good_583
  · exact assemble 420 577 (by decide) (by decide) good_420 good_577
  · exact assemble 431 567 (by decide) (by decide) good_431 good_567

private theorem cover_999_1010 (n : ℕ) (hl : 999 ≤ n) (hh : n ≤ 1010) : 0 < a n := by
  interval_cases n
  · exact assemble 235 764 (by decide) (by decide) good_235 good_764
  · exact assemble 452 548 (by decide) (by decide) good_452 good_548
  · exact assemble 453 548 (by decide) (by decide) good_453 good_548
  · exact assemble 277 725 (by decide) (by decide) good_277 good_725
  · exact assemble 428 575 (by decide) (by decide) good_428 good_575
  · exact assemble 288 716 (by decide) (by decide) good_288 good_716
  · exact assemble 428 577 (by decide) (by decide) good_428 good_577
  · exact assemble 431 575 (by decide) (by decide) good_431 good_575
  · exact assemble 110 897 (by decide) (by decide) good_110 good_897
  · exact assemble 431 577 (by decide) (by decide) good_431 good_577
  · exact assemble 389 620 (by decide) (by decide) good_389 good_620
  · exact assemble 294 716 (by decide) (by decide) good_294 good_716

private theorem cover_987_1010 (n : ℕ) (hl : 987 ≤ n) (hh : n ≤ 1010) : 0 < a n := by
  by_cases hn : n ≤ 998
  · exact cover_987_998 n hl hn
  · exact cover_999_1010 n (by omega) hh

private theorem cover_1011_1022 (n : ℕ) (hl : 1011 ≤ n) (hh : n ≤ 1022) : 0 < a n := by
  interval_cases n
  · exact assemble 463 548 (by decide) (by decide) good_463 good_548
  · exact assemble 420 592 (by decide) (by decide) good_420 good_592
  · exact assemble 288 725 (by decide) (by decide) good_288 good_725
  · exact assemble 431 583 (by decide) (by decide) good_431 good_583
  · exact assemble 299 716 (by decide) (by decide) good_299 good_716
  · exact assemble 299 717 (by decide) (by decide) good_299 good_717
  · exact assemble 413 604 (by decide) (by decide) good_413 good_604
  · exact assemble 195 823 (by decide) (by decide) good_195 good_823
  · exact assemble 452 567 (by decide) (by decide) good_452 good_567
  · exact assemble 453 567 (by decide) (by decide) good_453 good_567
  · exact assemble 164 857 (by decide) (by decide) good_164 good_857
  · exact assemble 235 787 (by decide) (by decide) good_235 good_787

private theorem cover_1023_1033 (n : ℕ) (hl : 1023 ≤ n) (hh : n ≤ 1033) : 0 < a n := by
  interval_cases n
  · exact assemble 431 592 (by decide) (by decide) good_431 good_592
  · exact assemble 420 604 (by decide) (by decide) good_420 good_604
  · exact assemble 261 764 (by decide) (by decide) good_261 good_764
  · exact assemble 420 606 (by decide) (by decide) good_420 good_606
  · exact assemble 452 575 (by decide) (by decide) good_452 good_575
  · exact assemble 453 575 (by decide) (by decide) good_453 good_575
  · exact assemble 452 577 (by decide) (by decide) good_452 good_577
  · exact assemble 463 567 (by decide) (by decide) good_463 good_567
  · exact assemble 191 840 (by decide) (by decide) good_191 good_840
  · exact assemble 428 604 (by decide) (by decide) good_428 good_604
  · exact assemble 413 620 (by decide) (by decide) good_413 good_620

private theorem cover_1011_1033 (n : ℕ) (hl : 1011 ≤ n) (hh : n ≤ 1033) : 0 < a n := by
  by_cases hn : n ≤ 1022
  · exact cover_1011_1022 n hl hn
  · exact cover_1023_1033 n (by omega) hh

private theorem cover_987_1033 (n : ℕ) (hl : 987 ≤ n) (hh : n ≤ 1033) : 0 < a n := by
  by_cases hn : n ≤ 1010
  · exact cover_987_1010 n hl hn
  · exact cover_1011_1033 n (by omega) hh

private theorem cover_940_1033 (n : ℕ) (hl : 940 ≤ n) (hh : n ≤ 1033) : 0 < a n := by
  by_cases hn : n ≤ 986
  · exact cover_940_986 n hl hn
  · exact cover_987_1033 n (by omega) hh

private theorem cover_1034_1045 (n : ℕ) (hl : 1034 ≤ n) (hh : n ≤ 1045) : 0 < a n := by
  interval_cases n
  · exact assemble 428 606 (by decide) (by decide) good_428 good_606
  · exact assemble 452 583 (by decide) (by decide) good_452 good_583
  · exact assemble 453 583 (by decide) (by decide) good_453 good_583
  · exact assemble 431 606 (by decide) (by decide) good_431 good_606
  · exact assemble 463 575 (by decide) (by decide) good_463 good_575
  · exact assemble 388 651 (by decide) (by decide) good_388 good_651
  · exact assemble 463 577 (by decide) (by decide) good_463 good_577
  · exact assemble 277 764 (by decide) (by decide) good_277 good_764
  · exact assemble 139 903 (by decide) (by decide) good_139 good_903
  · exact assemble 263 780 (by decide) (by decide) good_263 good_780
  · exact assemble 452 592 (by decide) (by decide) good_452 good_592
  · exact assemble 453 592 (by decide) (by decide) good_453 good_592

private theorem cover_1046_1057 (n : ℕ) (hl : 1046 ≤ n) (hh : n ≤ 1057) : 0 < a n := by
  interval_cases n
  · exact assemble 463 583 (by decide) (by decide) good_463 good_583
  · exact assemble 110 937 (by decide) (by decide) good_110 good_937
  · exact assemble 428 620 (by decide) (by decide) good_428 good_620
  · exact assemble 209 840 (by decide) (by decide) good_209 good_840
  · exact assemble 263 787 (by decide) (by decide) good_263 good_787
  · exact assemble 431 620 (by decide) (by decide) good_431 good_620
  · exact assemble 288 764 (by decide) (by decide) good_288 good_764
  · exact assemble 139 914 (by decide) (by decide) good_139 good_914
  · exact assemble 117 937 (by decide) (by decide) good_117 good_937
  · exact assemble 463 592 (by decide) (by decide) good_463 good_592
  · exact assemble 452 604 (by decide) (by decide) good_452 good_604
  · exact assemble 453 604 (by decide) (by decide) good_453 good_604

private theorem cover_1034_1057 (n : ℕ) (hl : 1034 ≤ n) (hh : n ≤ 1057) : 0 < a n := by
  by_cases hn : n ≤ 1045
  · exact cover_1034_1045 n hl hn
  · exact cover_1046_1057 n (by omega) hh

private theorem cover_1058_1069 (n : ℕ) (hl : 1058 ≤ n) (hh : n ≤ 1069) : 0 < a n := by
  interval_cases n
  · exact assemble 452 606 (by decide) (by decide) good_452 good_606
  · exact assemble 453 606 (by decide) (by decide) good_453 good_606
  · exact assemble 280 780 (by decide) (by decide) good_280 good_780
  · exact assemble 372 689 (by decide) (by decide) good_372 good_689
  · exact assemble 373 689 (by decide) (by decide) good_373 good_689
  · exact assemble 299 764 (by decide) (by decide) good_299 good_764
  · exact assemble 413 651 (by decide) (by decide) good_413 good_651
  · exact assemble 261 804 (by decide) (by decide) good_261 good_804
  · exact assemble 209 857 (by decide) (by decide) good_209 good_857
  · exact assemble 463 604 (by decide) (by decide) good_463 good_604
  · exact assemble 288 780 (by decide) (by decide) good_288 good_780
  · exact assemble 463 606 (by decide) (by decide) good_463 good_606

private theorem cover_1070_1080 (n : ℕ) (hl : 1070 ≤ n) (hh : n ≤ 1080) : 0 < a n := by
  interval_cases n
  · exact assemble 386 684 (by decide) (by decide) good_386 good_684
  · exact assemble 420 651 (by decide) (by decide) good_420 good_651
  · exact assemble 452 620 (by decide) (by decide) good_452 good_620
  · exact assemble 453 620 (by decide) (by decide) good_453 good_620
  · exact assemble 294 780 (by decide) (by decide) good_294 good_780
  · exact assemble 386 689 (by decide) (by decide) good_386 good_689
  · exact assemble 173 903 (by decide) (by decide) good_173 good_903
  · exact assemble 388 689 (by decide) (by decide) good_388 good_689
  · exact assemble 389 689 (by decide) (by decide) good_389 good_689
  · exact assemble 428 651 (by decide) (by decide) good_428 good_651
  · exact assemble 263 817 (by decide) (by decide) good_263 good_817

private theorem cover_1058_1080 (n : ℕ) (hl : 1058 ≤ n) (hh : n ≤ 1080) : 0 < a n := by
  by_cases hn : n ≤ 1069
  · exact cover_1058_1069 n hl hn
  · exact cover_1070_1080 n (by omega) hh

private theorem cover_1034_1080 (n : ℕ) (hl : 1034 ≤ n) (hh : n ≤ 1080) : 0 < a n := by
  by_cases hn : n ≤ 1057
  · exact cover_1034_1057 n hl hn
  · exact cover_1058_1080 n (by omega) hh

private theorem cover_1081_1092 (n : ℕ) (hl : 1081 ≤ n) (hh : n ≤ 1092) : 0 < a n := by
  interval_cases n
  · exact assemble 375 706 (by decide) (by decide) good_375 good_706
  · exact assemble 431 651 (by decide) (by decide) good_431 good_651
  · exact assemble 463 620 (by decide) (by decide) good_463 good_620
  · exact assemble 280 804 (by decide) (by decide) good_280 good_804
  · exact assemble 268 817 (by decide) (by decide) good_268 good_817
  · exact assemble 299 787 (by decide) (by decide) good_299 good_787
  · exact assemble 173 914 (by decide) (by decide) good_173 good_914
  · exact assemble 372 716 (by decide) (by decide) good_372 good_716
  · exact assemble 373 716 (by decide) (by decide) good_373 good_716
  · exact assemble 373 717 (by decide) (by decide) good_373 good_717
  · exact assemble 375 716 (by decide) (by decide) good_375 good_716
  · exact assemble 386 706 (by decide) (by decide) good_386 good_706

private theorem cover_1093_1103 (n : ℕ) (hl : 1093 ≤ n) (hh : n ≤ 1103) : 0 < a n := by
  interval_cases n
  · exact assemble 195 898 (by decide) (by decide) good_195 good_898
  · exact assemble 388 706 (by decide) (by decide) good_388 good_706
  · exact assemble 389 706 (by decide) (by decide) good_389 good_706
  · exact assemble 548 548 (by decide) (by decide) good_548 good_548
  · exact assemble 413 684 (by decide) (by decide) good_413 good_684
  · exact assemble 373 725 (by decide) (by decide) good_373 good_725
  · exact assemble 95 1004 (by decide) (by decide) good_95 good_1004
  · exact assemble 375 725 (by decide) (by decide) good_375 good_725
  · exact assemble 261 840 (by decide) (by decide) good_261 good_840
  · exact assemble 413 689 (by decide) (by decide) good_413 good_689
  · exact assemble 452 651 (by decide) (by decide) good_452 good_651

private theorem cover_1081_1103 (n : ℕ) (hl : 1081 ≤ n) (hh : n ≤ 1103) : 0 < a n := by
  by_cases hn : n ≤ 1092
  · exact cover_1081_1092 n hl hn
  · exact cover_1093_1103 n (by omega) hh

private theorem cover_1104_1115 (n : ℕ) (hl : 1104 ≤ n) (hh : n ≤ 1115) : 0 < a n := by
  interval_cases n
  · exact assemble 453 651 (by decide) (by decide) good_453 good_651
  · exact assemble 389 716 (by decide) (by decide) good_389 good_716
  · exact assemble 389 717 (by decide) (by decide) good_389 good_717
  · exact assemble 209 898 (by decide) (by decide) good_209 good_898
  · exact assemble 268 840 (by decide) (by decide) good_268 good_840
  · exact assemble 420 689 (by decide) (by decide) good_420 good_689
  · exact assemble 287 823 (by decide) (by decide) good_287 good_823
  · exact assemble 386 725 (by decide) (by decide) good_386 good_725
  · exact assemble 428 684 (by decide) (by decide) good_428 good_684
  · exact assemble 388 725 (by decide) (by decide) good_388 good_725
  · exact assemble 463 651 (by decide) (by decide) good_463 good_651
  · exact assemble 548 567 (by decide) (by decide) good_548 good_567

private theorem cover_1116_1126 (n : ℕ) (hl : 1116 ≤ n) (hh : n ≤ 1126) : 0 < a n := by
  interval_cases n
  · exact assemble 299 817 (by decide) (by decide) good_299 good_817
  · exact assemble 428 689 (by decide) (by decide) good_428 good_689
  · exact assemble 261 857 (by decide) (by decide) good_261 good_857
  · exact assemble 413 706 (by decide) (by decide) good_413 good_706
  · exact assemble 431 689 (by decide) (by decide) good_431 good_689
  · exact assemble 117 1004 (by decide) (by decide) good_117 good_1004
  · exact assemble 299 823 (by decide) (by decide) good_299 good_823
  · exact assemble 548 575 (by decide) (by decide) good_548 good_575
  · exact assemble 120 1004 (by decide) (by decide) good_120 good_1004
  · exact assemble 548 577 (by decide) (by decide) good_548 good_577
  · exact assemble 420 706 (by decide) (by decide) good_420 good_706

private theorem cover_1104_1126 (n : ℕ) (hl : 1104 ≤ n) (hh : n ≤ 1126) : 0 < a n := by
  by_cases hn : n ≤ 1115
  · exact cover_1104_1115 n hl hn
  · exact cover_1116_1126 n (by omega) hh

private theorem cover_1081_1126 (n : ℕ) (hl : 1081 ≤ n) (hh : n ≤ 1126) : 0 < a n := by
  by_cases hn : n ≤ 1103
  · exact cover_1081_1103 n hl hn
  · exact cover_1104_1126 n (by omega) hh

private theorem cover_1034_1126 (n : ℕ) (hl : 1034 ≤ n) (hh : n ≤ 1126) : 0 < a n := by
  by_cases hn : n ≤ 1080
  · exact cover_1034_1080 n hl hn
  · exact cover_1081_1126 n (by omega) hh

private theorem cover_940_1126 (n : ℕ) (hl : 940 ≤ n) (hh : n ≤ 1126) : 0 < a n := by
  by_cases hn : n ≤ 1033
  · exact cover_940_1033 n hl hn
  · exact cover_1034_1126 n (by omega) hh

private theorem cover_752_1126 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 1126) : 0 < a n := by
  by_cases hn : n ≤ 939
  · exact cover_752_939 n hl hn
  · exact cover_940_1126 n (by omega) hh

private theorem cover_1127_1138 (n : ℕ) (hl : 1127 ≤ n) (hh : n ≤ 1138) : 0 < a n := by
  interval_cases n
  · exact assemble 287 840 (by decide) (by decide) good_287 good_840
  · exact assemble 288 840 (by decide) (by decide) good_288 good_840
  · exact assemble 413 716 (by decide) (by decide) good_413 good_716
  · exact assemble 413 717 (by decide) (by decide) good_413 good_717
  · exact assemble 548 583 (by decide) (by decide) good_548 good_583
  · exact assemble 235 897 (by decide) (by decide) good_235 good_897
  · exact assemble 235 898 (by decide) (by decide) good_235 good_898
  · exact assemble 567 567 (by decide) (by decide) good_567 good_567
  · exact assemble 131 1004 (by decide) (by decide) good_131 good_1004
  · exact assemble 452 684 (by decide) (by decide) good_452 good_684
  · exact assemble 453 684 (by decide) (by decide) good_453 good_684
  · exact assemble 413 725 (by decide) (by decide) good_413 good_725

private theorem cover_1139_1150 (n : ℕ) (hl : 1139 ≤ n) (hh : n ≤ 1150) : 0 < a n := by
  interval_cases n
  · exact assemble 375 764 (by decide) (by decide) good_375 good_764
  · exact assemble 548 592 (by decide) (by decide) good_548 good_592
  · exact assemble 452 689 (by decide) (by decide) good_452 good_689
  · exact assemble 567 575 (by decide) (by decide) good_567 good_575
  · exact assemble 139 1004 (by decide) (by decide) good_139 good_1004
  · exact assemble 567 577 (by decide) (by decide) good_567 good_577
  · exact assemble 428 717 (by decide) (by decide) good_428 good_717
  · exact assemble 209 937 (by decide) (by decide) good_209 good_937
  · exact assemble 463 684 (by decide) (by decide) good_463 good_684
  · exact assemble 431 717 (by decide) (by decide) good_431 good_717
  · exact assemble 252 897 (by decide) (by decide) good_252 good_897
  · exact assemble 575 575 (by decide) (by decide) good_575 good_575

private theorem cover_1127_1150 (n : ℕ) (hl : 1127 ≤ n) (hh : n ≤ 1150) : 0 < a n := by
  by_cases hn : n ≤ 1138
  · exact cover_1127_1138 n hl hn
  · exact cover_1139_1150 n (by omega) hh

private theorem cover_1151_1162 (n : ℕ) (hl : 1151 ≤ n) (hh : n ≤ 1162) : 0 < a n := by
  interval_cases n
  · exact assemble 294 857 (by decide) (by decide) good_294 good_857
  · exact assemble 575 577 (by decide) (by decide) good_575 good_577
  · exact assemble 428 725 (by decide) (by decide) good_428 good_725
  · exact assemble 577 577 (by decide) (by decide) good_577 good_577
  · exact assemble 375 780 (by decide) (by decide) good_375 good_780
  · exact assemble 431 725 (by decide) (by decide) good_431 good_725
  · exact assemble 50 1107 (by decide) (by decide) good_50 good_1107
  · exact assemble 575 583 (by decide) (by decide) good_575 good_583
  · exact assemble 567 592 (by decide) (by decide) good_567 good_592
  · exact assemble 577 583 (by decide) (by decide) good_577 good_583
  · exact assemble 263 898 (by decide) (by decide) good_263 good_898
  · exact assemble 375 787 (by decide) (by decide) good_375 good_787

private theorem cover_1163_1173 (n : ℕ) (hl : 1163 ≤ n) (hh : n ≤ 1173) : 0 < a n := by
  interval_cases n
  · exact assemble 56 1107 (by decide) (by decide) good_56 good_1107
  · exact assemble 261 903 (by decide) (by decide) good_261 good_903
  · exact assemble 268 897 (by decide) (by decide) good_268 good_897
  · exact assemble 583 583 (by decide) (by decide) good_583 good_583
  · exact assemble 575 592 (by decide) (by decide) good_575 good_592
  · exact assemble 548 620 (by decide) (by decide) good_548 good_620
  · exact assemble 577 592 (by decide) (by decide) good_577 good_592
  · exact assemble 453 717 (by decide) (by decide) good_453 good_717
  · exact assemble 567 604 (by decide) (by decide) good_567 good_604
  · exact assemble 235 937 (by decide) (by decide) good_235 good_937
  · exact assemble 567 606 (by decide) (by decide) good_567 good_606

private theorem cover_1151_1173 (n : ℕ) (hl : 1151 ≤ n) (hh : n ≤ 1173) : 0 < a n := by
  by_cases hn : n ≤ 1162
  · exact cover_1151_1162 n hl hn
  · exact cover_1163_1173 n (by omega) hh

private theorem cover_1127_1173 (n : ℕ) (hl : 1127 ≤ n) (hh : n ≤ 1173) : 0 < a n := by
  by_cases hn : n ≤ 1150
  · exact cover_1127_1150 n hl hn
  · exact cover_1151_1173 n (by omega) hh

private theorem cover_1174_1185 (n : ℕ) (hl : 1174 ≤ n) (hh : n ≤ 1185) : 0 < a n := by
  interval_cases n
  · exact assemble 277 897 (by decide) (by decide) good_277 good_897
  · exact assemble 583 592 (by decide) (by decide) good_583 good_592
  · exact assemble 389 787 (by decide) (by decide) good_389 good_787
  · exact assemble 452 725 (by decide) (by decide) good_452 good_725
  · exact assemble 453 725 (by decide) (by decide) good_453 good_725
  · exact assemble 575 604 (by decide) (by decide) good_575 good_604
  · exact assemble 463 717 (by decide) (by decide) good_463 good_717
  · exact assemble 577 604 (by decide) (by decide) good_577 good_604
  · exact assemble 268 914 (by decide) (by decide) good_268 good_914
  · exact assemble 577 606 (by decide) (by decide) good_577 good_606
  · exact assemble 592 592 (by decide) (by decide) good_592 good_592
  · exact assemble 288 897 (by decide) (by decide) good_288 good_897

private theorem cover_1186_1197 (n : ℕ) (hl : 1186 ≤ n) (hh : n ≤ 1197) : 0 < a n := by
  interval_cases n
  · exact assemble 288 898 (by decide) (by decide) good_288 good_898
  · exact assemble 583 604 (by decide) (by decide) good_583 good_604
  · exact assemble 463 725 (by decide) (by decide) good_463 good_725
  · exact assemble 583 606 (by decide) (by decide) good_583 good_606
  · exact assemble 386 804 (by decide) (by decide) good_386 good_804
  · exact assemble 294 897 (by decide) (by decide) good_294 good_897
  · exact assemble 428 764 (by decide) (by decide) good_428 good_764
  · exact assemble 413 780 (by decide) (by decide) good_413 good_780
  · exact assemble 280 914 (by decide) (by decide) good_280 good_914
  · exact assemble 575 620 (by decide) (by decide) good_575 good_620
  · exact assemble 592 604 (by decide) (by decide) good_592 good_604
  · exact assemble 577 620 (by decide) (by decide) good_577 good_620

private theorem cover_1174_1197 (n : ℕ) (hl : 1174 ≤ n) (hh : n ≤ 1197) : 0 < a n := by
  by_cases hn : n ≤ 1185
  · exact cover_1174_1185 n hl hn
  · exact cover_1186_1197 n (by omega) hh

private theorem cover_1198_1209 (n : ℕ) (hl : 1198 ≤ n) (hh : n ≤ 1209) : 0 < a n := by
  interval_cases n
  · exact assemble 592 606 (by decide) (by decide) good_592 good_606
  · exact assemble 548 651 (by decide) (by decide) good_548 good_651
  · exact assemble 420 780 (by decide) (by decide) good_420 good_780
  · exact assemble 287 914 (by decide) (by decide) good_287 good_914
  · exact assemble 299 903 (by decide) (by decide) good_299 good_903
  · exact assemble 583 620 (by decide) (by decide) good_583 good_620
  · exact assemble 50 1154 (by decide) (by decide) good_50 good_1154
  · exact assemble 388 817 (by decide) (by decide) good_388 good_817
  · exact assemble 389 817 (by decide) (by decide) good_389 good_817
  · exact assemble 420 787 (by decide) (by decide) good_420 good_787
  · exact assemble 604 604 (by decide) (by decide) good_604 good_604
  · exact assemble 386 823 (by decide) (by decide) good_386 good_823

private theorem cover_1210_1220 (n : ℕ) (hl : 1210 ≤ n) (hh : n ≤ 1220) : 0 < a n := by
  interval_cases n
  · exact assemble 604 606 (by decide) (by decide) good_604 good_606
  · exact assemble 431 780 (by decide) (by decide) good_431 good_780
  · exact assemble 606 606 (by decide) (by decide) good_606 good_606
  · exact assemble 373 840 (by decide) (by decide) good_373 good_840
  · exact assemble 277 937 (by decide) (by decide) good_277 good_937
  · exact assemble 428 787 (by decide) (by decide) good_428 good_787
  · exact assemble 452 764 (by decide) (by decide) good_452 good_764
  · exact assemble 453 764 (by decide) (by decide) good_453 good_764
  · exact assemble 567 651 (by decide) (by decide) good_567 good_651
  · exact assemble 56 1163 (by decide) (by decide) good_56 good_1163
  · exact assemble 83 1137 (by decide) (by decide) good_83 good_1137

private theorem cover_1198_1220 (n : ℕ) (hl : 1198 ≤ n) (hh : n ≤ 1220) : 0 < a n := by
  by_cases hn : n ≤ 1209
  · exact cover_1198_1209 n hl hn
  · exact cover_1210_1220 n (by omega) hh

private theorem cover_1174_1220 (n : ℕ) (hl : 1174 ≤ n) (hh : n ≤ 1220) : 0 < a n := by
  by_cases hn : n ≤ 1197
  · exact cover_1174_1197 n hl hn
  · exact cover_1198_1220 n (by omega) hh

private theorem cover_1127_1220 (n : ℕ) (hl : 1127 ≤ n) (hh : n ≤ 1220) : 0 < a n := by
  by_cases hn : n ≤ 1173
  · exact cover_1127_1173 n hl hn
  · exact cover_1174_1220 n (by omega) hh

private theorem cover_1221_1232 (n : ℕ) (hl : 1221 ≤ n) (hh : n ≤ 1232) : 0 < a n := by
  interval_cases n
  · exact assemble 235 986 (by decide) (by decide) good_235 good_986
  · exact assemble 170 1052 (by decide) (by decide) good_170 good_1052
  · exact assemble 18 1205 (by decide) (by decide) good_18 good_1205
  · exact assemble 604 620 (by decide) (by decide) good_604 good_620
  · exact assemble 288 937 (by decide) (by decide) good_288 good_937
  · exact assemble 606 620 (by decide) (by decide) good_606 good_620
  · exact assemble 463 764 (by decide) (by decide) good_463 good_764
  · exact assemble 577 651 (by decide) (by decide) good_577 good_651
  · exact assemble 389 840 (by decide) (by decide) good_389 good_840
  · exact assemble 413 817 (by decide) (by decide) good_413 good_817
  · exact assemble 294 937 (by decide) (by decide) good_294 good_937
  · exact assemble 548 684 (by decide) (by decide) good_548 good_684

private theorem cover_1233_1244 (n : ℕ) (hl : 1233 ≤ n) (hh : n ≤ 1244) : 0 < a n := by
  interval_cases n
  · exact assemble 453 780 (by decide) (by decide) good_453 good_780
  · exact assemble 583 651 (by decide) (by decide) good_583 good_651
  · exact assemble 431 804 (by decide) (by decide) good_431 good_804
  · exact assemble 413 823 (by decide) (by decide) good_413 good_823
  · exact assemble 548 689 (by decide) (by decide) good_548 good_689
  · exact assemble 252 986 (by decide) (by decide) good_252 good_986
  · exact assemble 452 787 (by decide) (by decide) good_452 good_787
  · exact assemble 620 620 (by decide) (by decide) good_620 good_620
  · exact assemble 54 1187 (by decide) (by decide) good_54 good_1187
  · exact assemble 79 1163 (by decide) (by decide) good_79 good_1163
  · exact assemble 592 651 (by decide) (by decide) good_592 good_651
  · exact assemble 110 1134 (by decide) (by decide) good_110 good_1134

private theorem cover_1221_1244 (n : ℕ) (hl : 1221 ≤ n) (hh : n ≤ 1244) : 0 < a n := by
  by_cases hn : n ≤ 1232
  · exact cover_1221_1232 n hl hn
  · exact cover_1233_1244 n (by omega) hh

private theorem cover_1245_1256 (n : ℕ) (hl : 1245 ≤ n) (hh : n ≤ 1256) : 0 < a n := by
  interval_cases n
  · exact assemble 428 817 (by decide) (by decide) good_428 good_817
  · exact assemble 389 857 (by decide) (by decide) good_389 good_857
  · exact assemble 261 986 (by decide) (by decide) good_261 good_986
  · exact assemble 431 817 (by decide) (by decide) good_431 good_817
  · exact assemble 263 986 (by decide) (by decide) good_263 good_986
  · exact assemble 463 787 (by decide) (by decide) good_463 good_787
  · exact assemble 567 684 (by decide) (by decide) good_567 good_684
  · exact assemble 173 1079 (by decide) (by decide) good_173 good_1079
  · exact assemble 413 840 (by decide) (by decide) good_413 good_840
  · exact assemble 548 706 (by decide) (by decide) good_548 good_706
  · exact assemble 604 651 (by decide) (by decide) good_604 good_651
  · exact assemble 567 689 (by decide) (by decide) good_567 good_689

private theorem cover_1257_1267 (n : ℕ) (hl : 1257 ≤ n) (hh : n ≤ 1267) : 0 < a n := by
  interval_cases n
  · exact assemble 606 651 (by decide) (by decide) good_606 good_651
  · exact assemble 195 1063 (by decide) (by decide) good_195 good_1063
  · exact assemble 575 684 (by decide) (by decide) good_575 good_684
  · exact assemble 420 840 (by decide) (by decide) good_420 good_840
  · exact assemble 577 684 (by decide) (by decide) good_577 good_684
  · exact assemble 143 1119 (by decide) (by decide) good_143 good_1119
  · exact assemble 277 986 (by decide) (by decide) good_277 good_986
  · exact assemble 575 689 (by decide) (by decide) good_575 good_689
  · exact assemble 548 717 (by decide) (by decide) good_548 good_717
  · exact assemble 577 689 (by decide) (by decide) good_577 good_689
  · exact assemble 583 684 (by decide) (by decide) good_583 good_684

private theorem cover_1245_1267 (n : ℕ) (hl : 1245 ≤ n) (hh : n ≤ 1267) : 0 < a n := by
  by_cases hn : n ≤ 1256
  · exact cover_1245_1256 n hl hn
  · exact cover_1257_1267 n (by omega) hh

private theorem cover_1221_1267 (n : ℕ) (hl : 1221 ≤ n) (hh : n ≤ 1267) : 0 < a n := by
  by_cases hn : n ≤ 1244
  · exact cover_1221_1244 n hl hn
  · exact cover_1245_1267 n (by omega) hh

private theorem cover_1268_1279 (n : ℕ) (hl : 1268 ≤ n) (hh : n ≤ 1279) : 0 < a n := by
  interval_cases n
  · exact assemble 428 840 (by decide) (by decide) good_428 good_840
  · exact assemble 452 817 (by decide) (by decide) good_452 good_817
  · exact assemble 453 817 (by decide) (by decide) good_453 good_817
  · exact assemble 620 651 (by decide) (by decide) good_620 good_651
  · exact assemble 583 689 (by decide) (by decide) good_583 good_689
  · exact assemble 567 706 (by decide) (by decide) good_567 good_706
  · exact assemble 288 986 (by decide) (by decide) good_288 good_986
  · exact assemble 452 823 (by decide) (by decide) good_452 good_823
  · exact assemble 592 684 (by decide) (by decide) good_592 good_684
  · exact assemble 420 857 (by decide) (by decide) good_420 good_857
  · exact assemble 375 903 (by decide) (by decide) good_375 good_903
  · exact assemble 44 1235 (by decide) (by decide) good_44 good_1235

private theorem cover_1280_1291 (n : ℕ) (hl : 1280 ≤ n) (hh : n ≤ 1291) : 0 < a n := by
  interval_cases n
  · exact assemble 463 817 (by decide) (by decide) good_463 good_817
  · exact assemble 592 689 (by decide) (by decide) good_592 good_689
  · exact assemble 191 1091 (by decide) (by decide) good_191 good_1091
  · exact assemble 577 706 (by decide) (by decide) good_577 good_706
  · exact assemble 567 717 (by decide) (by decide) good_567 good_717
  · exact assemble 428 857 (by decide) (by decide) good_428 good_857
  · exact assemble 463 823 (by decide) (by decide) good_463 good_823
  · exact assemble 389 898 (by decide) (by decide) good_389 good_898
  · exact assemble 604 684 (by decide) (by decide) good_604 good_684
  · exact assemble 583 706 (by decide) (by decide) good_583 good_706
  · exact assemble 606 684 (by decide) (by decide) good_606 good_684
  · exact assemble 575 716 (by decide) (by decide) good_575 good_716

private theorem cover_1268_1291 (n : ℕ) (hl : 1268 ≤ n) (hh : n ≤ 1291) : 0 < a n := by
  by_cases hn : n ≤ 1279
  · exact cover_1268_1279 n hl hn
  · exact cover_1280_1291 n (by omega) hh

private theorem cover_1292_1303 (n : ℕ) (hl : 1292 ≤ n) (hh : n ≤ 1303) : 0 < a n := by
  interval_cases n
  · exact assemble 575 717 (by decide) (by decide) good_575 good_717
  · exact assemble 604 689 (by decide) (by decide) good_604 good_689
  · exact assemble 577 717 (by decide) (by decide) good_577 good_717
  · exact assemble 606 689 (by decide) (by decide) good_606 good_689
  · exact assemble 173 1123 (by decide) (by decide) good_173 good_1123
  · exact assemble 294 1003 (by decide) (by decide) good_294 good_1003
  · exact assemble 592 706 (by decide) (by decide) good_592 good_706
  · exact assemble 583 716 (by decide) (by decide) good_583 good_716
  · exact assemble 583 717 (by decide) (by decide) good_583 good_717
  · exact assemble 164 1137 (by decide) (by decide) good_164 good_1137
  · exact assemble 651 651 (by decide) (by decide) good_651 good_651
  · exact assemble 463 840 (by decide) (by decide) good_463 good_840

private theorem cover_1304_1314 (n : ℕ) (hl : 1304 ≤ n) (hh : n ≤ 1314) : 0 < a n := by
  interval_cases n
  · exact assemble 620 684 (by decide) (by decide) good_620 good_684
  · exact assemble 263 1042 (by decide) (by decide) good_263 good_1042
  · exact assemble 143 1163 (by decide) (by decide) good_143 good_1163
  · exact assemble 173 1134 (by decide) (by decide) good_173 good_1134
  · exact assemble 592 716 (by decide) (by decide) good_592 good_716
  · exact assemble 620 689 (by decide) (by decide) good_620 good_689
  · exact assemble 604 706 (by decide) (by decide) good_604 good_706
  · exact assemble 413 898 (by decide) (by decide) good_413 good_898
  · exact assemble 606 706 (by decide) (by decide) good_606 good_706
  · exact assemble 261 1052 (by decide) (by decide) good_261 good_1052
  · exact assemble 235 1079 (by decide) (by decide) good_235 good_1079

private theorem cover_1292_1314 (n : ℕ) (hl : 1292 ≤ n) (hh : n ≤ 1314) : 0 < a n := by
  by_cases hn : n ≤ 1303
  · exact cover_1292_1303 n hl hn
  · exact cover_1304_1314 n (by omega) hh

private theorem cover_1268_1314 (n : ℕ) (hl : 1268 ≤ n) (hh : n ≤ 1314) : 0 < a n := by
  by_cases hn : n ≤ 1291
  · exact cover_1268_1291 n hl hn
  · exact cover_1292_1314 n (by omega) hh

private theorem cover_1221_1314 (n : ℕ) (hl : 1221 ≤ n) (hh : n ≤ 1314) : 0 < a n := by
  by_cases hn : n ≤ 1267
  · exact cover_1221_1267 n hl hn
  · exact cover_1268_1314 n (by omega) hh

private theorem cover_1127_1314 (n : ℕ) (hl : 1127 ≤ n) (hh : n ≤ 1314) : 0 < a n := by
  by_cases hn : n ≤ 1220
  · exact cover_1127_1220 n hl hn
  · exact cover_1221_1314 n (by omega) hh

private theorem cover_1315_1326 (n : ℕ) (hl : 1315 ≤ n) (hh : n ≤ 1326) : 0 < a n := by
  interval_cases n
  · exact assemble 263 1052 (by decide) (by decide) good_263 good_1052
  · exact assemble 413 903 (by decide) (by decide) good_413 good_903
  · exact assemble 592 725 (by decide) (by decide) good_592 good_725
  · exact assemble 420 898 (by decide) (by decide) good_420 good_898
  · exact assemble 277 1042 (by decide) (by decide) good_277 good_1042
  · exact assemble 604 716 (by decide) (by decide) good_604 good_716
  · exact assemble 604 717 (by decide) (by decide) good_604 good_717
  · exact assemble 606 716 (by decide) (by decide) good_606 good_716
  · exact assemble 606 717 (by decide) (by decide) good_606 good_717
  · exact assemble 261 1063 (by decide) (by decide) good_261 good_1063
  · exact assemble 428 897 (by decide) (by decide) good_428 good_897
  · exact assemble 620 706 (by decide) (by decide) good_620 good_706

private theorem cover_1327_1338 (n : ℕ) (hl : 1327 ≤ n) (hh : n ≤ 1338) : 0 < a n := by
  interval_cases n
  · exact assemble 413 914 (by decide) (by decide) good_413 good_914
  · exact assemble 548 780 (by decide) (by decide) good_548 good_780
  · exact assemble 604 725 (by decide) (by decide) good_604 good_725
  · exact assemble 288 1042 (by decide) (by decide) good_288 good_1042
  · exact assemble 606 725 (by decide) (by decide) good_606 good_725
  · exact assemble 280 1052 (by decide) (by decide) good_280 good_1052
  · exact assemble 170 1163 (by decide) (by decide) good_170 good_1163
  · exact assemble 431 903 (by decide) (by decide) good_431 good_903
  · exact assemble 651 684 (by decide) (by decide) good_651 good_684
  · exact assemble 620 716 (by decide) (by decide) good_620 good_716
  · exact assemble 620 717 (by decide) (by decide) good_620 good_717
  · exact assemble 68 1270 (by decide) (by decide) good_68 good_1270

private theorem cover_1315_1338 (n : ℕ) (hl : 1315 ≤ n) (hh : n ≤ 1338) : 0 < a n := by
  by_cases hn : n ≤ 1326
  · exact cover_1315_1326 n hl hn
  · exact cover_1327_1338 n (by omega) hh

private theorem cover_1339_1350 (n : ℕ) (hl : 1339 ≤ n) (hh : n ≤ 1350) : 0 < a n := by
  interval_cases n
  · exact assemble 575 764 (by decide) (by decide) good_575 good_764
  · exact assemble 651 689 (by decide) (by decide) good_651 good_689
  · exact assemble 577 764 (by decide) (by decide) good_577 good_764
  · exact assemble 428 914 (by decide) (by decide) good_428 good_914
  · exact assemble 280 1063 (by decide) (by decide) good_280 good_1063
  · exact assemble 139 1205 (by decide) (by decide) good_139 good_1205
  · exact assemble 620 725 (by decide) (by decide) good_620 good_725
  · exact assemble 294 1052 (by decide) (by decide) good_294 good_1052
  · exact assemble 583 764 (by decide) (by decide) good_583 good_764
  · exact assemble 143 1205 (by decide) (by decide) good_143 good_1205
  · exact assemble 452 897 (by decide) (by decide) good_452 good_897
  · exact assemble 453 897 (by decide) (by decide) good_453 good_897

private theorem cover_1351_1361 (n : ℕ) (hl : 1351 ≤ n) (hh : n ≤ 1361) : 0 < a n := by
  interval_cases n
  · exact assemble 453 898 (by decide) (by decide) good_453 good_898
  · exact assemble 548 804 (by decide) (by decide) good_548 good_804
  · exact assemble 263 1090 (by decide) (by decide) good_263 good_1090
  · exact assemble 567 787 (by decide) (by decide) good_567 good_787
  · exact assemble 575 780 (by decide) (by decide) good_575 good_780
  · exact assemble 592 764 (by decide) (by decide) good_592 good_764
  · exact assemble 651 706 (by decide) (by decide) good_651 good_706
  · exact assemble 372 986 (by decide) (by decide) good_372 good_986
  · exact assemble 373 986 (by decide) (by decide) good_373 good_986
  · exact assemble 463 897 (by decide) (by decide) good_463 good_897
  · exact assemble 463 898 (by decide) (by decide) good_463 good_898

private theorem cover_1339_1361 (n : ℕ) (hl : 1339 ≤ n) (hh : n ≤ 1361) : 0 < a n := by
  by_cases hn : n ≤ 1350
  · exact cover_1339_1350 n hl hn
  · exact cover_1351_1361 n (by omega) hh

private theorem cover_1315_1361 (n : ℕ) (hl : 1315 ≤ n) (hh : n ≤ 1361) : 0 < a n := by
  by_cases hn : n ≤ 1338
  · exact cover_1315_1338 n hl hn
  · exact cover_1339_1361 n (by omega) hh

private theorem cover_1362_1373 (n : ℕ) (hl : 1362 ≤ n) (hh : n ≤ 1373) : 0 < a n := by
  interval_cases n
  · exact assemble 575 787 (by decide) (by decide) good_575 good_787
  · exact assemble 583 780 (by decide) (by decide) good_583 good_780
  · exact assemble 577 787 (by decide) (by decide) good_577 good_787
  · exact assemble 548 817 (by decide) (by decide) good_548 good_817
  · exact assemble 463 903 (by decide) (by decide) good_463 good_903
  · exact assemble 651 716 (by decide) (by decide) good_651 good_716
  · exact assemble 684 684 (by decide) (by decide) good_684 good_684
  · exact assemble 287 1082 (by decide) (by decide) good_287 good_1082
  · exact assemble 606 764 (by decide) (by decide) good_606 good_764
  · exact assemble 567 804 (by decide) (by decide) good_567 good_804
  · exact assemble 592 780 (by decide) (by decide) good_592 good_780
  · exact assemble 684 689 (by decide) (by decide) good_684 good_689

private theorem cover_1374_1385 (n : ℕ) (hl : 1374 ≤ n) (hh : n ≤ 1385) : 0 < a n := by
  interval_cases n
  · exact assemble 388 986 (by decide) (by decide) good_388 good_986
  · exact assemble 389 986 (by decide) (by decide) good_389 good_986
  · exact assemble 651 725 (by decide) (by decide) good_651 good_725
  · exact assemble 463 914 (by decide) (by decide) good_463 good_914
  · exact assemble 689 689 (by decide) (by decide) good_689 good_689
  · exact assemble 592 787 (by decide) (by decide) good_592 good_787
  · exact assemble 261 1119 (by decide) (by decide) good_261 good_1119
  · exact assemble 577 804 (by decide) (by decide) good_577 good_804
  · exact assemble 263 1119 (by decide) (by decide) good_263 good_1119
  · exact assemble 56 1327 (by decide) (by decide) good_56 good_1327
  · exact assemble 620 764 (by decide) (by decide) good_620 good_764
  · exact assemble 294 1091 (by decide) (by decide) good_294 good_1091

private theorem cover_1362_1385 (n : ℕ) (hl : 1362 ≤ n) (hh : n ≤ 1385) : 0 < a n := by
  by_cases hn : n ≤ 1373
  · exact cover_1362_1373 n hl hn
  · exact cover_1374_1385 n (by omega) hh

private theorem cover_1386_1397 (n : ℕ) (hl : 1386 ≤ n) (hh : n ≤ 1397) : 0 < a n := by
  interval_cases n
  · exact assemble 606 780 (by decide) (by decide) good_606 good_780
  · exact assemble 583 804 (by decide) (by decide) good_583 good_804
  · exact assemble 548 840 (by decide) (by decide) good_548 good_840
  · exact assemble 452 937 (by decide) (by decide) good_452 good_937
  · exact assemble 684 706 (by decide) (by decide) good_684 good_706
  · exact assemble 604 787 (by decide) (by decide) good_604 good_787
  · exact assemble 575 817 (by decide) (by decide) good_575 good_817
  · exact assemble 606 787 (by decide) (by decide) good_606 good_787
  · exact assemble 577 817 (by decide) (by decide) good_577 good_817
  · exact assemble 689 706 (by decide) (by decide) good_689 good_706
  · exact assemble 592 804 (by decide) (by decide) good_592 good_804
  · exact assemble 263 1134 (by decide) (by decide) good_263 good_1134

private theorem cover_1398_1408 (n : ℕ) (hl : 1398 ≤ n) (hh : n ≤ 1408) : 0 < a n := by
  interval_cases n
  · exact assemble 575 823 (by decide) (by decide) good_575 good_823
  · exact assemble 413 986 (by decide) (by decide) good_413 good_986
  · exact assemble 684 716 (by decide) (by decide) good_684 good_716
  · exact assemble 684 717 (by decide) (by decide) good_684 good_717
  · exact assemble 268 1134 (by decide) (by decide) good_268 good_1134
  · exact assemble 280 1123 (by decide) (by decide) good_280 good_1123
  · exact assemble 120 1284 (by decide) (by decide) good_120 good_1284
  · exact assemble 689 716 (by decide) (by decide) good_689 good_716
  · exact assemble 689 717 (by decide) (by decide) good_689 good_717
  · exact assemble 620 787 (by decide) (by decide) good_620 good_787
  · exact assemble 604 804 (by decide) (by decide) good_604 good_804

private theorem cover_1386_1408 (n : ℕ) (hl : 1386 ≤ n) (hh : n ≤ 1408) : 0 < a n := by
  by_cases hn : n ≤ 1397
  · exact cover_1386_1397 n hl hn
  · exact cover_1398_1408 n (by omega) hh

private theorem cover_1362_1408 (n : ℕ) (hl : 1362 ≤ n) (hh : n ≤ 1408) : 0 < a n := by
  by_cases hn : n ≤ 1385
  · exact cover_1362_1385 n hl hn
  · exact cover_1386_1408 n (by omega) hh

private theorem cover_1315_1408 (n : ℕ) (hl : 1315 ≤ n) (hh : n ≤ 1408) : 0 < a n := by
  by_cases hn : n ≤ 1361
  · exact cover_1315_1361 n hl hn
  · exact cover_1362_1408 n (by omega) hh

private theorem cover_1409_1420 (n : ℕ) (hl : 1409 ≤ n) (hh : n ≤ 1420) : 0 < a n := by
  interval_cases n
  · exact assemble 684 725 (by decide) (by decide) good_684 good_725
  · exact assemble 606 804 (by decide) (by decide) good_606 good_804
  · exact assemble 288 1123 (by decide) (by decide) good_288 good_1123
  · exact assemble 706 706 (by decide) (by decide) good_706 good_706
  · exact assemble 294 1119 (by decide) (by decide) good_294 good_1119
  · exact assemble 689 725 (by decide) (by decide) good_689 good_725
  · exact assemble 651 764 (by decide) (by decide) good_651 good_764
  · exact assemble 413 1003 (by decide) (by decide) good_413 good_1003
  · exact assemble 577 840 (by decide) (by decide) good_577 good_840
  · exact assemble 299 1119 (by decide) (by decide) good_299 good_1119
  · exact assemble 170 1249 (by decide) (by decide) good_170 good_1249
  · exact assemble 79 1341 (by decide) (by decide) good_79 good_1341

private theorem cover_1421_1432 (n : ℕ) (hl : 1421 ≤ n) (hh : n ≤ 1432) : 0 < a n := by
  interval_cases n
  · exact assemble 604 817 (by decide) (by decide) good_604 good_817
  · exact assemble 706 716 (by decide) (by decide) good_706 good_716
  · exact assemble 706 717 (by decide) (by decide) good_706 good_717
  · exact assemble 620 804 (by decide) (by decide) good_620 good_804
  · exact assemble 373 1052 (by decide) (by decide) good_373 good_1052
  · exact assemble 263 1163 (by decide) (by decide) good_263 good_1163
  · exact assemble 604 823 (by decide) (by decide) good_604 good_823
  · exact assemble 386 1042 (by decide) (by decide) good_386 good_1042
  · exact assemble 606 823 (by decide) (by decide) good_606 good_823
  · exact assemble 388 1042 (by decide) (by decide) good_388 good_1042
  · exact assemble 706 725 (by decide) (by decide) good_706 good_725
  · exact assemble 716 716 (by decide) (by decide) good_716 good_716

private theorem cover_1409_1432 (n : ℕ) (hl : 1409 ≤ n) (hh : n ≤ 1432) : 0 < a n := by
  by_cases hn : n ≤ 1420
  · exact cover_1409_1420 n hl hn
  · exact cover_1421_1432 n (by omega) hh

private theorem cover_1433_1444 (n : ℕ) (hl : 1433 ≤ n) (hh : n ≤ 1444) : 0 < a n := by
  interval_cases n
  · exact assemble 716 717 (by decide) (by decide) good_716 good_717
  · exact assemble 717 717 (by decide) (by decide) good_717 good_717
  · exact assemble 431 1004 (by decide) (by decide) good_431 good_1004
  · exact assemble 373 1063 (by decide) (by decide) good_373 good_1063
  · exact assemble 620 817 (by decide) (by decide) good_620 good_817
  · exact assemble 651 787 (by decide) (by decide) good_651 good_787
  · exact assemble 453 986 (by decide) (by decide) good_453 good_986
  · exact assemble 583 857 (by decide) (by decide) good_583 good_857
  · exact assemble 716 725 (by decide) (by decide) good_716 good_725
  · exact assemble 717 725 (by decide) (by decide) good_717 good_725
  · exact assemble 620 823 (by decide) (by decide) good_620 good_823
  · exact assemble 604 840 (by decide) (by decide) good_604 good_840

private theorem cover_1445_1455 (n : ℕ) (hl : 1445 ≤ n) (hh : n ≤ 1455) : 0 < a n := by
  interval_cases n
  · exact assemble 548 897 (by decide) (by decide) good_548 good_897
  · exact assemble 606 840 (by decide) (by decide) good_606 good_840
  · exact assemble 120 1327 (by decide) (by decide) good_120 good_1327
  · exact assemble 684 764 (by decide) (by decide) good_684 good_764
  · exact assemble 592 857 (by decide) (by decide) good_592 good_857
  · exact assemble 725 725 (by decide) (by decide) good_725 good_725
  · exact assemble 548 903 (by decide) (by decide) good_548 good_903
  · exact assemble 389 1063 (by decide) (by decide) good_389 good_1063
  · exact assemble 689 764 (by decide) (by decide) good_689 good_764
  · exact assemble 375 1079 (by decide) (by decide) good_375 good_1079
  · exact assemble 651 804 (by decide) (by decide) good_651 good_804

private theorem cover_1433_1455 (n : ℕ) (hl : 1433 ≤ n) (hh : n ≤ 1455) : 0 < a n := by
  by_cases hn : n ≤ 1444
  · exact cover_1433_1444 n hl hn
  · exact cover_1445_1455 n (by omega) hh

private theorem cover_1409_1455 (n : ℕ) (hl : 1409 ≤ n) (hh : n ≤ 1455) : 0 < a n := by
  by_cases hn : n ≤ 1432
  · exact cover_1409_1432 n hl hn
  · exact cover_1433_1455 n (by omega) hh

private theorem cover_1456_1467 (n : ℕ) (hl : 1456 ≤ n) (hh : n ≤ 1467) : 0 < a n := by
  interval_cases n
  · exact assemble 453 1003 (by decide) (by decide) good_453 good_1003
  · exact assemble 453 1004 (by decide) (by decide) good_453 good_1004
  · exact assemble 209 1249 (by decide) (by decide) good_209 good_1249
  · exact assemble 95 1364 (by decide) (by decide) good_95 good_1364
  · exact assemble 620 840 (by decide) (by decide) good_620 good_840
  · exact assemble 604 857 (by decide) (by decide) good_604 good_857
  · exact assemble 548 914 (by decide) (by decide) good_548 good_914
  · exact assemble 606 857 (by decide) (by decide) good_606 good_857
  · exact assemble 684 780 (by decide) (by decide) good_684 good_780
  · exact assemble 567 898 (by decide) (by decide) good_567 good_898
  · exact assemble 463 1003 (by decide) (by decide) good_463 good_1003
  · exact assemble 463 1004 (by decide) (by decide) good_463 good_1004

private theorem cover_1468_1478 (n : ℕ) (hl : 1468 ≤ n) (hh : n ≤ 1478) : 0 < a n := by
  interval_cases n
  · exact assemble 651 817 (by decide) (by decide) good_651 good_817
  · exact assemble 689 780 (by decide) (by decide) good_689 good_780
  · exact assemble 706 764 (by decide) (by decide) good_706 good_764
  · exact assemble 684 787 (by decide) (by decide) good_684 good_787
  · exact assemble 575 897 (by decide) (by decide) good_575 good_897
  · exact assemble 575 898 (by decide) (by decide) good_575 good_898
  · exact assemble 651 823 (by decide) (by decide) good_651 good_823
  · exact assemble 577 898 (by decide) (by decide) good_577 good_898
  · exact assemble 689 787 (by decide) (by decide) good_689 good_787
  · exact assemble 620 857 (by decide) (by decide) good_620 good_857
  · exact assemble 575 903 (by decide) (by decide) good_575 good_903

private theorem cover_1456_1478 (n : ℕ) (hl : 1456 ≤ n) (hh : n ≤ 1478) : 0 < a n := by
  by_cases hn : n ≤ 1467
  · exact cover_1456_1467 n hl hn
  · exact cover_1468_1478 n (by omega) hh

private theorem cover_1479_1490 (n : ℕ) (hl : 1479 ≤ n) (hh : n ≤ 1490) : 0 < a n := by
  interval_cases n
  · exact assemble 389 1090 (by decide) (by decide) good_389 good_1090
  · exact assemble 716 764 (by decide) (by decide) good_716 good_764
  · exact assemble 717 764 (by decide) (by decide) good_717 good_764
  · exact assemble 375 1107 (by decide) (by decide) good_375 good_1107
  · exact assemble 431 1052 (by decide) (by decide) good_431 good_1052
  · exact assemble 235 1249 (by decide) (by decide) good_235 good_1249
  · exact assemble 548 937 (by decide) (by decide) good_548 good_937
  · exact assemble 706 780 (by decide) (by decide) good_706 good_780
  · exact assemble 252 1235 (by decide) (by decide) good_252 good_1235
  · exact assemble 684 804 (by decide) (by decide) good_684 good_804
  · exact assemble 725 764 (by decide) (by decide) good_725 good_764
  · exact assemble 592 898 (by decide) (by decide) good_592 good_898

private theorem cover_1491_1501 (n : ℕ) (hl : 1491 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  interval_cases n
  · exact assemble 651 840 (by decide) (by decide) good_651 good_840
  · exact assemble 413 1079 (by decide) (by decide) good_413 good_1079
  · exact assemble 706 787 (by decide) (by decide) good_706 good_787
  · exact assemble 452 1042 (by decide) (by decide) good_452 good_1042
  · exact assemble 592 903 (by decide) (by decide) good_592 good_903
  · exact assemble 716 780 (by decide) (by decide) good_716 good_780
  · exact assemble 717 780 (by decide) (by decide) good_717 good_780
  · exact assemble 375 1123 (by decide) (by decide) good_375 good_1123
  · exact assemble 420 1079 (by decide) (by decide) good_420 good_1079
  · exact assemble 263 1237 (by decide) (by decide) good_263 good_1237
  · exact assemble 684 817 (by decide) (by decide) good_684 good_817

private theorem cover_1479_1501 (n : ℕ) (hl : 1479 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 1490
  · exact cover_1479_1490 n hl hn
  · exact cover_1491_1501 n (by omega) hh

private theorem cover_1456_1501 (n : ℕ) (hl : 1456 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 1478
  · exact cover_1456_1478 n hl hn
  · exact cover_1479_1501 n (by omega) hh

private theorem cover_1409_1501 (n : ℕ) (hl : 1409 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 1455
  · exact cover_1409_1455 n hl hn
  · exact cover_1456_1501 n (by omega) hh

private theorem cover_1315_1501 (n : ℕ) (hl : 1315 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 1408
  · exact cover_1315_1408 n hl hn
  · exact cover_1409_1501 n (by omega) hh

private theorem cover_1127_1501 (n : ℕ) (hl : 1127 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 1314
  · exact cover_1127_1314 n hl hn
  · exact cover_1315_1501 n (by omega) hh

private theorem cover_752_1501 (n : ℕ) (hl : 752 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 1126
  · exact cover_752_1126 n hl hn
  · exact cover_1127_1501 n (by omega) hh

private theorem cover_2_1501 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 1501) : 0 < a n := by
  by_cases hn : n ≤ 751
  · exact cover_2_751 n hl hn
  · exact cover_752_1501 n (by omega) hh

private theorem cover_1502_1513 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 1513) : 0 < a n := by
  interval_cases n
  · exact assemble 604 898 (by decide) (by decide) good_604 good_898
  · exact assemble 716 787 (by decide) (by decide) good_716 good_787
  · exact assemble 717 787 (by decide) (by decide) good_717 good_787
  · exact assemble 725 780 (by decide) (by decide) good_725 good_780
  · exact assemble 689 817 (by decide) (by decide) good_689 good_817
  · exact assemble 684 823 (by decide) (by decide) good_684 good_823
  · exact assemble 651 857 (by decide) (by decide) good_651 good_857
  · exact assemble 606 903 (by decide) (by decide) good_606 good_903
  · exact assemble 706 804 (by decide) (by decide) good_706 good_804
  · exact assemble 420 1091 (by decide) (by decide) good_420 good_1091
  · exact assemble 725 787 (by decide) (by decide) good_725 good_787
  · exact assemble 431 1082 (by decide) (by decide) good_431 good_1082

private theorem cover_1514_1525 (n : ℕ) (hl : 1514 ≤ n) (hh : n ≤ 1525) : 0 < a n := by
  interval_cases n
  · exact assemble 577 937 (by decide) (by decide) good_577 good_937
  · exact assemble 463 1052 (by decide) (by decide) good_463 good_1052
  · exact assemble 453 1063 (by decide) (by decide) good_453 good_1063
  · exact assemble 620 897 (by decide) (by decide) good_620 good_897
  · exact assemble 620 898 (by decide) (by decide) good_620 good_898
  · exact assemble 428 1091 (by decide) (by decide) good_428 good_1091
  · exact assemble 716 804 (by decide) (by decide) good_716 good_804
  · exact assemble 717 804 (by decide) (by decide) good_717 good_804
  · exact assemble 431 1091 (by decide) (by decide) good_431 good_1091
  · exact assemble 706 817 (by decide) (by decide) good_706 good_817
  · exact assemble 684 840 (by decide) (by decide) good_684 good_840
  · exact assemble 388 1137 (by decide) (by decide) good_388 good_1137

private theorem cover_1502_1525 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 1525) : 0 < a n := by
  by_cases hn : n ≤ 1513
  · exact cover_1502_1513 n hl hn
  · exact cover_1514_1525 n (by omega) hh

private theorem cover_1526_1537 (n : ℕ) (hl : 1526 ≤ n) (hh : n ≤ 1537) : 0 < a n := by
  interval_cases n
  · exact assemble 463 1063 (by decide) (by decide) good_463 good_1063
  · exact assemble 420 1107 (by decide) (by decide) good_420 good_1107
  · exact assemble 764 764 (by decide) (by decide) good_764 good_764
  · exact assemble 725 804 (by decide) (by decide) good_725 good_804
  · exact assemble 48 1482 (by decide) (by decide) good_48 good_1482
  · exact assemble 452 1079 (by decide) (by decide) good_452 good_1079
  · exact assemble 453 1079 (by decide) (by decide) good_453 good_1079
  · exact assemble 716 817 (by decide) (by decide) good_716 good_817
  · exact assemble 717 817 (by decide) (by decide) good_717 good_817
  · exact assemble 453 1082 (by decide) (by decide) good_453 good_1082
  · exact assemble 413 1123 (by decide) (by decide) good_413 good_1123
  · exact assemble 288 1249 (by decide) (by decide) good_288 good_1249

private theorem cover_1538_1548 (n : ℕ) (hl : 1538 ≤ n) (hh : n ≤ 1548) : 0 < a n := by
  interval_cases n
  · exact assemble 431 1107 (by decide) (by decide) good_431 good_1107
  · exact assemble 716 823 (by decide) (by decide) good_716 good_823
  · exact assemble 717 823 (by decide) (by decide) good_717 good_823
  · exact assemble 684 857 (by decide) (by decide) good_684 good_857
  · exact assemble 725 817 (by decide) (by decide) good_725 good_817
  · exact assemble 606 937 (by decide) (by decide) good_606 good_937
  · exact assemble 764 780 (by decide) (by decide) good_764 good_780
  · exact assemble 463 1082 (by decide) (by decide) good_463 good_1082
  · exact assemble 706 840 (by decide) (by decide) good_706 good_840
  · exact assemble 428 1119 (by decide) (by decide) good_428 good_1119
  · exact assemble 725 823 (by decide) (by decide) good_725 good_823

private theorem cover_1526_1548 (n : ℕ) (hl : 1526 ≤ n) (hh : n ≤ 1548) : 0 < a n := by
  by_cases hn : n ≤ 1537
  · exact cover_1526_1537 n hl hn
  · exact cover_1538_1548 n (by omega) hh

private theorem cover_1502_1548 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 1548) : 0 < a n := by
  by_cases hn : n ≤ 1525
  · exact cover_1502_1525 n hl hn
  · exact cover_1526_1548 n (by omega) hh

private theorem cover_1549_1560 (n : ℕ) (hl : 1549 ≤ n) (hh : n ≤ 1560) : 0 < a n := by
  interval_cases n
  · exact assemble 651 898 (by decide) (by decide) good_651 good_898
  · exact assemble 431 1119 (by decide) (by decide) good_431 good_1119
  · exact assemble 764 787 (by decide) (by decide) good_764 good_787
  · exact assemble 548 1004 (by decide) (by decide) good_548 good_1004
  · exact assemble 567 986 (by decide) (by decide) good_567 good_986
  · exact assemble 651 903 (by decide) (by decide) good_651 good_903
  · exact assemble 191 1364 (by decide) (by decide) good_191 good_1364
  · exact assemble 716 840 (by decide) (by decide) good_716 good_840
  · exact assemble 717 840 (by decide) (by decide) good_717 good_840
  · exact assemble 288 1270 (by decide) (by decide) good_288 good_1270
  · exact assemble 452 1107 (by decide) (by decide) good_452 good_1107
  · exact assemble 780 780 (by decide) (by decide) good_780 good_780

private theorem cover_1561_1572 (n : ℕ) (hl : 1561 ≤ n) (hh : n ≤ 1572) : 0 < a n := by
  interval_cases n
  · exact assemble 575 986 (by decide) (by decide) good_575 good_986
  · exact assemble 428 1134 (by decide) (by decide) good_428 good_1134
  · exact assemble 706 857 (by decide) (by decide) good_706 good_857
  · exact assemble 294 1270 (by decide) (by decide) good_294 good_1270
  · exact assemble 725 840 (by decide) (by decide) good_725 good_840
  · exact assemble 268 1298 (by decide) (by decide) good_268 good_1298
  · exact assemble 780 787 (by decide) (by decide) good_780 good_787
  · exact assemble 764 804 (by decide) (by decide) good_764 good_804
  · exact assemble 583 986 (by decide) (by decide) good_583 good_986
  · exact assemble 567 1003 (by decide) (by decide) good_567 good_1003
  · exact assemble 567 1004 (by decide) (by decide) good_567 good_1004
  · exact assemble 453 1119 (by decide) (by decide) good_453 good_1119

private theorem cover_1549_1572 (n : ℕ) (hl : 1549 ≤ n) (hh : n ≤ 1572) : 0 < a n := by
  by_cases hn : n ≤ 1560
  · exact cover_1549_1560 n hl hn
  · exact cover_1561_1572 n (by omega) hh

private theorem cover_1573_1584 (n : ℕ) (hl : 1573 ≤ n) (hh : n ≤ 1584) : 0 < a n := by
  interval_cases n
  · exact assemble 716 857 (by decide) (by decide) good_716 good_857
  · exact assemble 787 787 (by decide) (by decide) good_787 good_787
  · exact assemble 452 1123 (by decide) (by decide) good_452 good_1123
  · exact assemble 453 1123 (by decide) (by decide) good_453 good_1123
  · exact assemble 372 1205 (by decide) (by decide) good_372 good_1205
  · exact assemble 592 986 (by decide) (by decide) good_592 good_986
  · exact assemble 575 1004 (by decide) (by decide) good_575 good_1004
  · exact assemble 577 1003 (by decide) (by decide) good_577 good_1003
  · exact assemble 764 817 (by decide) (by decide) good_764 good_817
  · exact assemble 725 857 (by decide) (by decide) good_725 good_857
  · exact assemble 420 1163 (by decide) (by decide) good_420 good_1163
  · exact assemble 780 804 (by decide) (by decide) good_780 good_804

private theorem cover_1585_1595 (n : ℕ) (hl : 1585 ≤ n) (hh : n ≤ 1595) : 0 < a n := by
  interval_cases n
  · exact assemble 431 1154 (by decide) (by decide) good_431 good_1154
  · exact assemble 689 897 (by decide) (by decide) good_689 good_897
  · exact assemble 764 823 (by decide) (by decide) good_764 good_823
  · exact assemble 651 937 (by decide) (by decide) good_651 good_937
  · exact assemble 452 1137 (by decide) (by decide) good_452 good_1137
  · exact assemble 604 986 (by decide) (by decide) good_604 good_986
  · exact assemble 787 804 (by decide) (by decide) good_787 good_804
  · exact assemble 689 903 (by decide) (by decide) good_689 good_903
  · exact assemble 388 1205 (by decide) (by decide) good_388 good_1205
  · exact assemble 431 1163 (by decide) (by decide) good_431 good_1163
  · exact assemble 592 1003 (by decide) (by decide) good_592 good_1003

private theorem cover_1573_1595 (n : ℕ) (hl : 1573 ≤ n) (hh : n ≤ 1595) : 0 < a n := by
  by_cases hn : n ≤ 1584
  · exact cover_1573_1584 n hl hn
  · exact cover_1585_1595 n (by omega) hh

private theorem cover_1549_1595 (n : ℕ) (hl : 1549 ≤ n) (hh : n ≤ 1595) : 0 < a n := by
  by_cases hn : n ≤ 1572
  · exact cover_1549_1572 n hl hn
  · exact cover_1573_1595 n (by omega) hh

private theorem cover_1502_1595 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 1595) : 0 < a n := by
  by_cases hn : n ≤ 1548
  · exact cover_1502_1548 n hl hn
  · exact cover_1549_1595 n (by omega) hh

private theorem cover_1596_1607 (n : ℕ) (hl : 1596 ≤ n) (hh : n ≤ 1607) : 0 < a n := by
  interval_cases n
  · exact assemble 592 1004 (by decide) (by decide) good_592 good_1004
  · exact assemble 780 817 (by decide) (by decide) good_780 good_817
  · exact assemble 684 914 (by decide) (by decide) good_684 good_914
  · exact assemble 277 1322 (by decide) (by decide) good_277 good_1322
  · exact assemble 548 1052 (by decide) (by decide) good_548 good_1052
  · exact assemble 170 1431 (by decide) (by decide) good_170 good_1431
  · exact assemble 280 1322 (by decide) (by decide) good_280 good_1322
  · exact assemble 780 823 (by decide) (by decide) good_780 good_823
  · exact assemble 787 817 (by decide) (by decide) good_787 good_817
  · exact assemble 110 1495 (by decide) (by decide) good_110 good_1495
  · exact assemble 620 986 (by decide) (by decide) good_620 good_986
  · exact assemble 604 1003 (by decide) (by decide) good_604 good_1003

private theorem cover_1608_1619 (n : ℕ) (hl : 1608 ≤ n) (hh : n ≤ 1619) : 0 < a n := by
  interval_cases n
  · exact assemble 804 804 (by decide) (by decide) good_804 good_804
  · exact assemble 706 903 (by decide) (by decide) good_706 good_903
  · exact assemble 787 823 (by decide) (by decide) good_787 good_823
  · exact assemble 548 1063 (by decide) (by decide) good_548 good_1063
  · exact assemble 375 1237 (by decide) (by decide) good_375 good_1237
  · exact assemble 716 897 (by decide) (by decide) good_716 good_897
  · exact assemble 717 897 (by decide) (by decide) good_717 good_897
  · exact assemble 717 898 (by decide) (by decide) good_717 good_898
  · exact assemble 453 1163 (by decide) (by decide) good_453 good_1163
  · exact assemble 575 1042 (by decide) (by decide) good_575 good_1042
  · exact assemble 431 1187 (by decide) (by decide) good_431 good_1187
  · exact assemble 716 903 (by decide) (by decide) good_716 good_903

private theorem cover_1596_1619 (n : ℕ) (hl : 1596 ≤ n) (hh : n ≤ 1619) : 0 < a n := by
  by_cases hn : n ≤ 1607
  · exact cover_1596_1607 n hl hn
  · exact cover_1608_1619 n (by omega) hh

private theorem cover_1620_1631 (n : ℕ) (hl : 1620 ≤ n) (hh : n ≤ 1631) : 0 < a n := by
  interval_cases n
  · exact assemble 780 840 (by decide) (by decide) good_780 good_840
  · exact assemble 804 817 (by decide) (by decide) good_804 good_817
  · exact assemble 725 897 (by decide) (by decide) good_725 good_897
  · exact assemble 725 898 (by decide) (by decide) good_725 good_898
  · exact assemble 620 1004 (by decide) (by decide) good_620 good_1004
  · exact assemble 583 1042 (by decide) (by decide) good_583 good_1042
  · exact assemble 689 937 (by decide) (by decide) good_689 good_937
  · exact assemble 804 823 (by decide) (by decide) good_804 good_823
  · exact assemble 725 903 (by decide) (by decide) good_725 good_903
  · exact assemble 577 1052 (by decide) (by decide) good_577 good_1052
  · exact assemble 716 914 (by decide) (by decide) good_716 good_914
  · exact assemble 717 914 (by decide) (by decide) good_717 good_914

private theorem cover_1632_1642 (n : ℕ) (hl : 1632 ≤ n) (hh : n ≤ 1642) : 0 < a n := by
  interval_cases n
  · exact assemble 268 1364 (by decide) (by decide) good_268 good_1364
  · exact assemble 428 1205 (by decide) (by decide) good_428 good_1205
  · exact assemble 817 817 (by decide) (by decide) good_817 good_817
  · exact assemble 583 1052 (by decide) (by decide) good_583 good_1052
  · exact assemble 431 1205 (by decide) (by decide) good_431 good_1205
  · exact assemble 780 857 (by decide) (by decide) good_780 good_857
  · exact assemble 575 1063 (by decide) (by decide) good_575 good_1063
  · exact assemble 725 914 (by decide) (by decide) good_725 good_914
  · exact assemble 817 823 (by decide) (by decide) good_817 good_823
  · exact assemble 277 1364 (by decide) (by decide) good_277 good_1364
  · exact assemble 372 1270 (by decide) (by decide) good_372 good_1270

private theorem cover_1620_1642 (n : ℕ) (hl : 1620 ≤ n) (hh : n ≤ 1642) : 0 < a n := by
  by_cases hn : n ≤ 1631
  · exact cover_1620_1631 n hl hn
  · exact cover_1632_1642 n (by omega) hh

private theorem cover_1596_1642 (n : ℕ) (hl : 1596 ≤ n) (hh : n ≤ 1642) : 0 < a n := by
  by_cases hn : n ≤ 1619
  · exact cover_1596_1619 n hl hn
  · exact cover_1620_1642 n (by omega) hh

private theorem cover_1643_1654 (n : ℕ) (hl : 1643 ≤ n) (hh : n ≤ 1654) : 0 < a n := by
  interval_cases n
  · exact assemble 706 937 (by decide) (by decide) good_706 good_937
  · exact assemble 804 840 (by decide) (by decide) good_804 good_840
  · exact assemble 375 1270 (by decide) (by decide) good_375 good_1270
  · exact assemble 823 823 (by decide) (by decide) good_823 good_823
  · exact assemble 389 1258 (by decide) (by decide) good_389 good_1258
  · exact assemble 606 1042 (by decide) (by decide) good_606 good_1042
  · exact assemble 567 1082 (by decide) (by decide) good_567 good_1082
  · exact assemble 463 1187 (by decide) (by decide) good_463 good_1187
  · exact assemble 287 1364 (by decide) (by decide) good_287 good_1364
  · exact assemble 288 1364 (by decide) (by decide) good_288 good_1364
  · exact assemble 716 937 (by decide) (by decide) good_716 good_937
  · exact assemble 717 937 (by decide) (by decide) good_717 good_937

private theorem cover_1655_1666 (n : ℕ) (hl : 1655 ≤ n) (hh : n ≤ 1666) : 0 < a n := by
  interval_cases n
  · exact assemble 651 1004 (by decide) (by decide) good_651 good_1004
  · exact assemble 604 1052 (by decide) (by decide) good_604 good_1052
  · exact assemble 817 840 (by decide) (by decide) good_817 good_840
  · exact assemble 606 1052 (by decide) (by decide) good_606 good_1052
  · exact assemble 577 1082 (by decide) (by decide) good_577 good_1082
  · exact assemble 389 1271 (by decide) (by decide) good_389 good_1271
  · exact assemble 804 857 (by decide) (by decide) good_804 good_857
  · exact assemble 764 898 (by decide) (by decide) good_764 good_898
  · exact assemble 823 840 (by decide) (by decide) good_823 good_840
  · exact assemble 373 1291 (by decide) (by decide) good_373 good_1291
  · exact assemble 583 1082 (by decide) (by decide) good_583 good_1082
  · exact assemble 575 1091 (by decide) (by decide) good_575 good_1091

private theorem cover_1643_1666 (n : ℕ) (hl : 1643 ≤ n) (hh : n ≤ 1666) : 0 < a n := by
  by_cases hn : n ≤ 1654
  · exact cover_1643_1654 n hl hn
  · exact cover_1655_1666 n (by omega) hh

private theorem cover_1667_1678 (n : ℕ) (hl : 1667 ≤ n) (hh : n ≤ 1678) : 0 < a n := by
  interval_cases n
  · exact assemble 764 903 (by decide) (by decide) good_764 good_903
  · exact assemble 577 1091 (by decide) (by decide) good_577 good_1091
  · exact assemble 606 1063 (by decide) (by decide) good_606 good_1063
  · exact assemble 684 986 (by decide) (by decide) good_684 good_986
  · exact assemble 592 1079 (by decide) (by decide) good_592 good_1079
  · exact assemble 620 1052 (by decide) (by decide) good_620 good_1052
  · exact assemble 583 1090 (by decide) (by decide) good_583 good_1090
  · exact assemble 817 857 (by decide) (by decide) good_817 good_857
  · exact assemble 689 986 (by decide) (by decide) good_689 good_986
  · exact assemble 428 1248 (by decide) (by decide) good_428 good_1248
  · exact assemble 780 897 (by decide) (by decide) good_780 good_897
  · exact assemble 780 898 (by decide) (by decide) good_780 good_898

private theorem cover_1679_1689 (n : ℕ) (hl : 1679 ≤ n) (hh : n ≤ 1689) : 0 < a n := by
  interval_cases n
  · exact assemble 431 1248 (by decide) (by decide) good_431 good_1248
  · exact assemble 840 840 (by decide) (by decide) good_840 good_840
  · exact assemble 280 1401 (by decide) (by decide) good_280 good_1401
  · exact assemble 592 1090 (by decide) (by decide) good_592 good_1090
  · exact assemble 780 903 (by decide) (by decide) good_780 good_903
  · exact assemble 787 897 (by decide) (by decide) good_787 good_897
  · exact assemble 787 898 (by decide) (by decide) good_787 good_898
  · exact assemble 604 1082 (by decide) (by decide) good_604 good_1082
  · exact assemble 684 1003 (by decide) (by decide) good_684 good_1003
  · exact assemble 684 1004 (by decide) (by decide) good_684 good_1004
  · exact assemble 452 1237 (by decide) (by decide) good_452 good_1237

private theorem cover_1667_1689 (n : ℕ) (hl : 1667 ≤ n) (hh : n ≤ 1689) : 0 < a n := by
  by_cases hn : n ≤ 1678
  · exact cover_1667_1678 n hl hn
  · exact cover_1679_1689 n (by omega) hh

private theorem cover_1643_1689 (n : ℕ) (hl : 1643 ≤ n) (hh : n ≤ 1689) : 0 < a n := by
  by_cases hn : n ≤ 1666
  · exact cover_1643_1666 n hl hn
  · exact cover_1667_1689 n (by omega) hh

private theorem cover_1596_1689 (n : ℕ) (hl : 1596 ≤ n) (hh : n ≤ 1689) : 0 < a n := by
  by_cases hn : n ≤ 1642
  · exact cover_1596_1642 n hl hn
  · exact cover_1643_1689 n (by omega) hh

private theorem cover_1502_1689 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 1689) : 0 < a n := by
  by_cases hn : n ≤ 1595
  · exact cover_1502_1595 n hl hn
  · exact cover_1596_1689 n (by omega) hh

private theorem cover_1690_1701 (n : ℕ) (hl : 1690 ≤ n) (hh : n ≤ 1701) : 0 < a n := by
  interval_cases n
  · exact assemble 787 903 (by decide) (by decide) good_787 good_903
  · exact assemble 420 1271 (by decide) (by decide) good_420 good_1271
  · exact assemble 706 986 (by decide) (by decide) good_706 good_986
  · exact assemble 689 1004 (by decide) (by decide) good_689 good_1004
  · exact assemble 780 914 (by decide) (by decide) good_780 good_914
  · exact assemble 604 1091 (by decide) (by decide) good_604 good_1091
  · exact assemble 606 1090 (by decide) (by decide) good_606 good_1090
  · exact assemble 840 857 (by decide) (by decide) good_840 good_857
  · exact assemble 575 1123 (by decide) (by decide) good_575 good_1123
  · exact assemble 620 1079 (by decide) (by decide) good_620 good_1079
  · exact assemble 577 1123 (by decide) (by decide) good_577 good_1123
  · exact assemble 804 897 (by decide) (by decide) good_804 good_897

private theorem cover_1702_1713 (n : ℕ) (hl : 1702 ≤ n) (hh : n ≤ 1713) : 0 < a n := by
  interval_cases n
  · exact assemble 804 898 (by decide) (by decide) good_804 good_898
  · exact assemble 717 986 (by decide) (by decide) good_717 good_986
  · exact assemble 567 1137 (by decide) (by decide) good_567 good_1137
  · exact assemble 268 1437 (by decide) (by decide) good_268 good_1437
  · exact assemble 583 1123 (by decide) (by decide) good_583 good_1123
  · exact assemble 804 903 (by decide) (by decide) good_804 good_903
  · exact assemble 386 1322 (by decide) (by decide) good_386 good_1322
  · exact assemble 706 1003 (by decide) (by decide) good_706 good_1003
  · exact assemble 706 1004 (by decide) (by decide) good_706 good_1004
  · exact assemble 725 986 (by decide) (by decide) good_725 good_986
  · exact assemble 575 1137 (by decide) (by decide) good_575 good_1137
  · exact assemble 606 1107 (by decide) (by decide) good_606 good_1107

private theorem cover_1690_1713 (n : ℕ) (hl : 1690 ≤ n) (hh : n ≤ 1713) : 0 < a n := by
  by_cases hn : n ≤ 1701
  · exact cover_1690_1701 n hl hn
  · exact cover_1702_1713 n (by omega) hh

private theorem cover_1714_1725 (n : ℕ) (hl : 1714 ≤ n) (hh : n ≤ 1725) : 0 < a n := by
  interval_cases n
  · exact assemble 857 857 (by decide) (by decide) good_857 good_857
  · exact assemble 817 898 (by decide) (by decide) good_817 good_898
  · exact assemble 389 1327 (by decide) (by decide) good_389 good_1327
  · exact assemble 780 937 (by decide) (by decide) good_780 good_937
  · exact assemble 804 914 (by decide) (by decide) good_804 good_914
  · exact assemble 716 1003 (by decide) (by decide) good_716 good_1003
  · exact assemble 823 897 (by decide) (by decide) good_823 good_897
  · exact assemble 823 898 (by decide) (by decide) good_823 good_898
  · exact assemble 452 1270 (by decide) (by decide) good_452 good_1270
  · exact assemble 604 1119 (by decide) (by decide) good_604 good_1119
  · exact assemble 787 937 (by decide) (by decide) good_787 good_937
  · exact assemble 606 1119 (by decide) (by decide) good_606 good_1119

private theorem cover_1726_1736 (n : ℕ) (hl : 1726 ≤ n) (hh : n ≤ 1736) : 0 < a n := by
  interval_cases n
  · exact assemble 823 903 (by decide) (by decide) good_823 good_903
  · exact assemble 620 1107 (by decide) (by decide) good_620 good_1107
  · exact assemble 725 1003 (by decide) (by decide) good_725 good_1003
  · exact assemble 725 1004 (by decide) (by decide) good_725 good_1004
  · exact assemble 651 1079 (by decide) (by decide) good_651 good_1079
  · exact assemble 817 914 (by decide) (by decide) good_817 good_914
  · exact assemble 389 1343 (by decide) (by decide) good_389 good_1343
  · exact assemble 651 1082 (by decide) (by decide) good_651 good_1082
  · exact assemble 463 1271 (by decide) (by decide) good_463 good_1271
  · exact assemble 548 1187 (by decide) (by decide) good_548 good_1187
  · exact assemble 684 1052 (by decide) (by decide) good_684 good_1052

private theorem cover_1714_1736 (n : ℕ) (hl : 1714 ≤ n) (hh : n ≤ 1736) : 0 < a n := by
  by_cases hn : n ≤ 1725
  · exact cover_1714_1725 n hl hn
  · exact cover_1726_1736 n (by omega) hh

private theorem cover_1690_1736 (n : ℕ) (hl : 1690 ≤ n) (hh : n ≤ 1736) : 0 < a n := by
  by_cases hn : n ≤ 1713
  · exact cover_1690_1713 n hl hn
  · exact cover_1714_1736 n (by omega) hh

private theorem cover_1737_1748 (n : ℕ) (hl : 1737 ≤ n) (hh : n ≤ 1748) : 0 < a n := by
  interval_cases n
  · exact assemble 840 897 (by decide) (by decide) good_840 good_897
  · exact assemble 840 898 (by decide) (by decide) good_840 good_898
  · exact assemble 620 1119 (by decide) (by decide) good_620 good_1119
  · exact assemble 606 1134 (by decide) (by decide) good_606 good_1134
  · exact assemble 804 937 (by decide) (by decide) good_804 good_937
  · exact assemble 651 1091 (by decide) (by decide) good_651 good_1091
  · exact assemble 840 903 (by decide) (by decide) good_840 good_903
  · exact assemble 453 1291 (by decide) (by decide) good_453 good_1291
  · exact assemble 287 1458 (by decide) (by decide) good_287 good_1458
  · exact assemble 592 1154 (by decide) (by decide) good_592 good_1154
  · exact assemble 684 1063 (by decide) (by decide) good_684 good_1063
  · exact assemble 706 1042 (by decide) (by decide) good_706 good_1042

private theorem cover_1749_1760 (n : ℕ) (hl : 1749 ≤ n) (hh : n ≤ 1760) : 0 < a n := by
  interval_cases n
  · exact assemble 252 1497 (by decide) (by decide) good_252 good_1497
  · exact assemble 764 986 (by decide) (by decide) good_764 good_986
  · exact assemble 453 1298 (by decide) (by decide) good_453 good_1298
  · exact assemble 689 1063 (by decide) (by decide) good_689 good_1063
  · exact assemble 548 1205 (by decide) (by decide) good_548 good_1205
  · exact assemble 857 897 (by decide) (by decide) good_857 good_897
  · exact assemble 857 898 (by decide) (by decide) good_857 good_898
  · exact assemble 413 1343 (by decide) (by decide) good_413 good_1343
  · exact assemble 620 1137 (by decide) (by decide) good_620 good_1137
  · exact assemble 716 1042 (by decide) (by decide) good_716 good_1042
  · exact assemble 717 1042 (by decide) (by decide) good_717 good_1042
  · exact assemble 857 903 (by decide) (by decide) good_857 good_903

private theorem cover_1737_1760 (n : ℕ) (hl : 1737 ≤ n) (hh : n ≤ 1760) : 0 < a n := by
  by_cases hn : n ≤ 1748
  · exact cover_1737_1748 n hl hn
  · exact cover_1749_1760 n (by omega) hh

private theorem cover_1761_1772 (n : ℕ) (hl : 1761 ≤ n) (hh : n ≤ 1772) : 0 < a n := by
  interval_cases n
  · exact assemble 463 1298 (by decide) (by decide) good_463 good_1298
  · exact assemble 575 1187 (by decide) (by decide) good_575 good_1187
  · exact assemble 684 1079 (by decide) (by decide) good_684 good_1079
  · exact assemble 577 1187 (by decide) (by decide) good_577 good_1187
  · exact assemble 287 1478 (by decide) (by decide) good_287 good_1478
  · exact assemble 780 986 (by decide) (by decide) good_780 good_986
  · exact assemble 764 1003 (by decide) (by decide) good_764 good_1003
  · exact assemble 764 1004 (by decide) (by decide) good_764 good_1004
  · exact assemble 717 1052 (by decide) (by decide) good_717 good_1052
  · exact assemble 651 1119 (by decide) (by decide) good_651 good_1119
  · exact assemble 857 914 (by decide) (by decide) good_857 good_914
  · exact assemble 567 1205 (by decide) (by decide) good_567 good_1205

private theorem cover_1773_1783 (n : ℕ) (hl : 1773 ≤ n) (hh : n ≤ 1783) : 0 < a n := by
  interval_cases n
  · exact assemble 787 986 (by decide) (by decide) good_787 good_986
  · exact assemble 684 1090 (by decide) (by decide) good_684 good_1090
  · exact assemble 684 1091 (by decide) (by decide) good_684 good_1091
  · exact assemble 388 1388 (by decide) (by decide) good_388 good_1388
  · exact assemble 840 937 (by decide) (by decide) good_840 good_937
  · exact assemble 428 1350 (by decide) (by decide) good_428 good_1350
  · exact assemble 716 1063 (by decide) (by decide) good_716 good_1063
  · exact assemble 717 1063 (by decide) (by decide) good_717 good_1063
  · exact assemble 431 1350 (by decide) (by decide) good_431 good_1350
  · exact assemble 577 1205 (by decide) (by decide) good_577 good_1205
  · exact assemble 780 1003 (by decide) (by decide) good_780 good_1003

private theorem cover_1761_1783 (n : ℕ) (hl : 1761 ≤ n) (hh : n ≤ 1783) : 0 < a n := by
  by_cases hn : n ≤ 1772
  · exact cover_1761_1772 n hl hn
  · exact cover_1773_1783 n (by omega) hh

private theorem cover_1737_1783 (n : ℕ) (hl : 1737 ≤ n) (hh : n ≤ 1783) : 0 < a n := by
  by_cases hn : n ≤ 1760
  · exact cover_1737_1760 n hl hn
  · exact cover_1761_1783 n (by omega) hh

private theorem cover_1690_1783 (n : ℕ) (hl : 1690 ≤ n) (hh : n ≤ 1783) : 0 < a n := by
  by_cases hn : n ≤ 1736
  · exact cover_1690_1736 n hl hn
  · exact cover_1737_1783 n (by omega) hh

private theorem cover_1784_1795 (n : ℕ) (hl : 1784 ≤ n) (hh : n ≤ 1795) : 0 < a n := by
  interval_cases n
  · exact assemble 780 1004 (by decide) (by decide) good_780 good_1004
  · exact assemble 706 1079 (by decide) (by decide) good_706 good_1079
  · exact assemble 294 1492 (by decide) (by decide) good_294 good_1492
  · exact assemble 386 1401 (by decide) (by decide) good_386 good_1401
  · exact assemble 725 1063 (by decide) (by decide) good_725 good_1063
  · exact assemble 388 1401 (by decide) (by decide) good_388 good_1401
  · exact assemble 804 986 (by decide) (by decide) good_804 good_986
  · exact assemble 787 1004 (by decide) (by decide) good_787 good_1004
  · exact assemble 428 1364 (by decide) (by decide) good_428 good_1364
  · exact assemble 606 1187 (by decide) (by decide) good_606 good_1187
  · exact assemble 897 897 (by decide) (by decide) good_897 good_897
  · exact assemble 897 898 (by decide) (by decide) good_897 good_898

private theorem cover_1796_1807 (n : ℕ) (hl : 1796 ≤ n) (hh : n ≤ 1807) : 0 < a n := by
  interval_cases n
  · exact assemble 898 898 (by decide) (by decide) good_898 good_898
  · exact assemble 706 1091 (by decide) (by decide) good_706 good_1091
  · exact assemble 716 1082 (by decide) (by decide) good_716 good_1082
  · exact assemble 717 1082 (by decide) (by decide) good_717 good_1082
  · exact assemble 897 903 (by decide) (by decide) good_897 good_903
  · exact assemble 898 903 (by decide) (by decide) good_898 good_903
  · exact assemble 567 1235 (by decide) (by decide) good_567 good_1235
  · exact assemble 817 986 (by decide) (by decide) good_817 good_986
  · exact assemble 725 1079 (by decide) (by decide) good_725 good_1079
  · exact assemble 651 1154 (by decide) (by decide) good_651 good_1154
  · exact assemble 903 903 (by decide) (by decide) good_903 good_903
  · exact assemble 804 1003 (by decide) (by decide) good_804 good_1003

private theorem cover_1784_1807 (n : ℕ) (hl : 1784 ≤ n) (hh : n ≤ 1807) : 0 < a n := by
  by_cases hn : n ≤ 1795
  · exact cover_1784_1795 n hl hn
  · exact cover_1796_1807 n (by omega) hh

private theorem cover_1808_1819 (n : ℕ) (hl : 1808 ≤ n) (hh : n ≤ 1819) : 0 < a n := by
  interval_cases n
  · exact assemble 804 1004 (by decide) (by decide) good_804 good_1004
  · exact assemble 823 986 (by decide) (by decide) good_823 good_986
  · exact assemble 575 1235 (by decide) (by decide) good_575 good_1235
  · exact assemble 897 914 (by decide) (by decide) good_897 good_914
  · exact assemble 898 914 (by decide) (by decide) good_898 good_914
  · exact assemble 706 1107 (by decide) (by decide) good_706 good_1107
  · exact assemble 651 1163 (by decide) (by decide) good_651 good_1163
  · exact assemble 725 1090 (by decide) (by decide) good_725 good_1090
  · exact assemble 764 1052 (by decide) (by decide) good_764 good_1052
  · exact assemble 903 914 (by decide) (by decide) good_903 good_914
  · exact assemble 684 1134 (by decide) (by decide) good_684 good_1134
  · exact assemble 548 1271 (by decide) (by decide) good_548 good_1271

private theorem cover_1820_1830 (n : ℕ) (hl : 1820 ≤ n) (hh : n ≤ 1830) : 0 < a n := by
  interval_cases n
  · exact assemble 817 1003 (by decide) (by decide) good_817 good_1003
  · exact assemble 817 1004 (by decide) (by decide) good_817 good_1004
  · exact assemble 780 1042 (by decide) (by decide) good_780 good_1042
  · exact assemble 716 1107 (by decide) (by decide) good_716 good_1107
  · exact assemble 717 1107 (by decide) (by decide) good_717 good_1107
  · exact assemble 706 1119 (by decide) (by decide) good_706 good_1119
  · exact assemble 840 986 (by decide) (by decide) good_840 good_986
  · exact assemble 823 1004 (by decide) (by decide) good_823 good_1004
  · exact assemble 914 914 (by decide) (by decide) good_914 good_914
  · exact assemble 787 1042 (by decide) (by decide) good_787 good_1042
  · exact assemble 372 1458 (by decide) (by decide) good_372 good_1458

private theorem cover_1808_1830 (n : ℕ) (hl : 1808 ≤ n) (hh : n ≤ 1830) : 0 < a n := by
  by_cases hn : n ≤ 1819
  · exact cover_1808_1819 n hl hn
  · exact cover_1820_1830 n (by omega) hh

private theorem cover_1784_1830 (n : ℕ) (hl : 1784 ≤ n) (hh : n ≤ 1830) : 0 < a n := by
  by_cases hn : n ≤ 1807
  · exact cover_1784_1807 n hl hn
  · exact cover_1808_1830 n (by omega) hh

private theorem cover_1831_1842 (n : ℕ) (hl : 1831 ≤ n) (hh : n ≤ 1842) : 0 < a n := by
  interval_cases n
  · exact assemble 583 1248 (by decide) (by decide) good_583 good_1248
  · exact assemble 780 1052 (by decide) (by decide) good_780 good_1052
  · exact assemble 575 1258 (by decide) (by decide) good_575 good_1258
  · exact assemble 897 937 (by decide) (by decide) good_897 good_937
  · exact assemble 898 937 (by decide) (by decide) good_898 good_937
  · exact assemble 717 1119 (by decide) (by decide) good_717 good_1119
  · exact assemble 567 1270 (by decide) (by decide) good_567 good_1270
  · exact assemble 684 1154 (by decide) (by decide) good_684 good_1154
  · exact assemble 787 1052 (by decide) (by decide) good_787 good_1052
  · exact assemble 903 937 (by decide) (by decide) good_903 good_937
  · exact assemble 606 1235 (by decide) (by decide) good_606 good_1235
  · exact assemble 453 1389 (by decide) (by decide) good_453 good_1389

private theorem cover_1843_1853 (n : ℕ) (hl : 1843 ≤ n) (hh : n ≤ 1853) : 0 < a n := by
  interval_cases n
  · exact assemble 857 986 (by decide) (by decide) good_857 good_986
  · exact assemble 840 1004 (by decide) (by decide) good_840 good_1004
  · exact assemble 575 1270 (by decide) (by decide) good_575 good_1270
  · exact assemble 804 1042 (by decide) (by decide) good_804 good_1042
  · exact assemble 684 1163 (by decide) (by decide) good_684 good_1163
  · exact assemble 725 1123 (by decide) (by decide) good_725 good_1123
  · exact assemble 389 1460 (by decide) (by decide) good_389 good_1460
  · exact assemble 787 1063 (by decide) (by decide) good_787 good_1063
  · exact assemble 914 937 (by decide) (by decide) good_914 good_937
  · exact assemble 689 1163 (by decide) (by decide) good_689 good_1163
  · exact assemble 716 1137 (by decide) (by decide) good_716 good_1137

private theorem cover_1831_1853 (n : ℕ) (hl : 1831 ≤ n) (hh : n ≤ 1853) : 0 < a n := by
  by_cases hn : n ≤ 1842
  · exact cover_1831_1842 n hl hn
  · exact cover_1843_1853 n (by omega) hh

private theorem cover_1854_1865 (n : ℕ) (hl : 1854 ≤ n) (hh : n ≤ 1865) : 0 < a n := by
  interval_cases n
  · exact assemble 764 1090 (by decide) (by decide) good_764 good_1090
  · exact assemble 764 1091 (by decide) (by decide) good_764 good_1091
  · exact assemble 804 1052 (by decide) (by decide) good_804 good_1052
  · exact assemble 620 1237 (by decide) (by decide) good_620 good_1237
  · exact assemble 567 1291 (by decide) (by decide) good_567 good_1291
  · exact assemble 817 1042 (by decide) (by decide) good_817 good_1042
  · exact assemble 857 1003 (by decide) (by decide) good_857 good_1003
  · exact assemble 857 1004 (by decide) (by decide) good_857 good_1004
  · exact assemble 780 1082 (by decide) (by decide) good_780 good_1082
  · exact assemble 592 1271 (by decide) (by decide) good_592 good_1271
  · exact assemble 606 1258 (by decide) (by decide) good_606 good_1258
  · exact assemble 823 1042 (by decide) (by decide) good_823 good_1042

private theorem cover_1866_1876 (n : ℕ) (hl : 1866 ≤ n) (hh : n ≤ 1876) : 0 < a n := by
  interval_cases n
  · exact assemble 787 1079 (by decide) (by decide) good_787 good_1079
  · exact assemble 804 1063 (by decide) (by decide) good_804 good_1063
  · exact assemble 620 1248 (by decide) (by decide) good_620 good_1248
  · exact assemble 817 1052 (by decide) (by decide) good_817 good_1052
  · exact assemble 780 1090 (by decide) (by decide) good_780 good_1090
  · exact assemble 780 1091 (by decide) (by decide) good_780 good_1091
  · exact assemble 463 1409 (by decide) (by decide) good_463 good_1409
  · exact assemble 575 1298 (by decide) (by decide) good_575 good_1298
  · exact assemble 937 937 (by decide) (by decide) good_937 good_937
  · exact assemble 823 1052 (by decide) (by decide) good_823 good_1052
  · exact assemble 689 1187 (by decide) (by decide) good_689 good_1187

private theorem cover_1854_1876 (n : ℕ) (hl : 1854 ≤ n) (hh : n ≤ 1876) : 0 < a n := by
  by_cases hn : n ≤ 1865
  · exact cover_1854_1865 n hl hn
  · exact cover_1866_1876 n (by omega) hh

private theorem cover_1831_1876 (n : ℕ) (hl : 1831 ≤ n) (hh : n ≤ 1876) : 0 < a n := by
  by_cases hn : n ≤ 1853
  · exact cover_1831_1853 n hl hn
  · exact cover_1854_1876 n (by omega) hh

private theorem cover_1784_1876 (n : ℕ) (hl : 1784 ≤ n) (hh : n ≤ 1876) : 0 < a n := by
  by_cases hn : n ≤ 1830
  · exact cover_1784_1830 n hl hn
  · exact cover_1831_1876 n (by omega) hh

private theorem cover_1690_1876 (n : ℕ) (hl : 1690 ≤ n) (hh : n ≤ 1876) : 0 < a n := by
  by_cases hn : n ≤ 1783
  · exact cover_1690_1783 n hl hn
  · exact cover_1784_1876 n (by omega) hh

private theorem cover_1502_1876 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 1876) : 0 < a n := by
  by_cases hn : n ≤ 1689
  · exact cover_1502_1689 n hl hn
  · exact cover_1690_1876 n (by omega) hh

private theorem cover_1877_1888 (n : ℕ) (hl : 1877 ≤ n) (hh : n ≤ 1888) : 0 < a n := by
  interval_cases n
  · exact assemble 787 1090 (by decide) (by decide) good_787 good_1090
  · exact assemble 787 1091 (by decide) (by decide) good_787 good_1091
  · exact assemble 725 1154 (by decide) (by decide) good_725 good_1154
  · exact assemble 817 1063 (by decide) (by decide) good_817 good_1063
  · exact assemble 583 1298 (by decide) (by decide) good_583 good_1298
  · exact assemble 840 1042 (by decide) (by decide) good_840 good_1042
  · exact assemble 897 986 (by decide) (by decide) good_897 good_986
  · exact assemble 898 986 (by decide) (by decide) good_898 good_986
  · exact assemble 389 1496 (by decide) (by decide) good_389 good_1496
  · exact assemble 823 1063 (by decide) (by decide) good_823 good_1063
  · exact assemble 780 1107 (by decide) (by decide) good_780 good_1107
  · exact assemble 725 1163 (by decide) (by decide) good_725 good_1163

private theorem cover_1889_1900 (n : ℕ) (hl : 1889 ≤ n) (hh : n ≤ 1900) : 0 < a n := by
  interval_cases n
  · exact assemble 903 986 (by decide) (by decide) good_903 good_986
  · exact assemble 620 1270 (by decide) (by decide) good_620 good_1270
  · exact assemble 620 1271 (by decide) (by decide) good_620 good_1271
  · exact assemble 840 1052 (by decide) (by decide) good_840 good_1052
  · exact assemble 706 1187 (by decide) (by decide) good_706 good_1187
  · exact assemble 804 1090 (by decide) (by decide) good_804 good_1090
  · exact assemble 804 1091 (by decide) (by decide) good_804 good_1091
  · exact assemble 817 1079 (by decide) (by decide) good_817 good_1079
  · exact assemble 606 1291 (by decide) (by decide) good_606 good_1291
  · exact assemble 764 1134 (by decide) (by decide) good_764 good_1134
  · exact assemble 857 1042 (by decide) (by decide) good_857 good_1042
  · exact assemble 914 986 (by decide) (by decide) good_914 good_986

private theorem cover_1877_1900 (n : ℕ) (hl : 1877 ≤ n) (hh : n ≤ 1900) : 0 < a n := by
  by_cases hn : n ≤ 1888
  · exact cover_1877_1888 n hl hn
  · exact cover_1889_1900 n (by omega) hh

private theorem cover_1901_1912 (n : ℕ) (hl : 1901 ≤ n) (hh : n ≤ 1912) : 0 < a n := by
  interval_cases n
  · exact assemble 898 1003 (by decide) (by decide) good_898 good_1003
  · exact assemble 898 1004 (by decide) (by decide) good_898 good_1004
  · exact assemble 840 1063 (by decide) (by decide) good_840 good_1063
  · exact assemble 717 1187 (by decide) (by decide) good_717 good_1187
  · exact assemble 823 1082 (by decide) (by decide) good_823 good_1082
  · exact assemble 903 1003 (by decide) (by decide) good_903 good_1003
  · exact assemble 903 1004 (by decide) (by decide) good_903 good_1004
  · exact assemble 817 1091 (by decide) (by decide) good_817 good_1091
  · exact assemble 857 1052 (by decide) (by decide) good_857 good_1052
  · exact assemble 787 1123 (by decide) (by decide) good_787 good_1123
  · exact assemble 804 1107 (by decide) (by decide) good_804 good_1107
  · exact assemble 725 1187 (by decide) (by decide) good_725 good_1187

private theorem cover_1913_1923 (n : ℕ) (hl : 1913 ≤ n) (hh : n ≤ 1923) : 0 < a n := by
  interval_cases n
  · exact assemble 823 1090 (by decide) (by decide) good_823 good_1090
  · exact assemble 823 1091 (by decide) (by decide) good_823 good_1091
  · exact assemble 452 1463 (by decide) (by decide) good_452 good_1463
  · exact assemble 575 1341 (by decide) (by decide) good_575 good_1341
  · exact assemble 914 1003 (by decide) (by decide) good_914 good_1003
  · exact assemble 914 1004 (by decide) (by decide) good_914 good_1004
  · exact assemble 840 1079 (by decide) (by decide) good_840 good_1079
  · exact assemble 857 1063 (by decide) (by decide) good_857 good_1063
  · exact assemble 787 1134 (by decide) (by decide) good_787 good_1134
  · exact assemble 840 1082 (by decide) (by decide) good_840 good_1082
  · exact assemble 937 986 (by decide) (by decide) good_937 good_986

private theorem cover_1901_1923 (n : ℕ) (hl : 1901 ≤ n) (hh : n ≤ 1923) : 0 < a n := by
  by_cases hn : n ≤ 1912
  · exact cover_1901_1912 n hl hn
  · exact cover_1913_1923 n (by omega) hh

private theorem cover_1877_1923 (n : ℕ) (hl : 1877 ≤ n) (hh : n ≤ 1923) : 0 < a n := by
  by_cases hn : n ≤ 1900
  · exact cover_1877_1900 n hl hn
  · exact cover_1901_1923 n (by omega) hh

private theorem cover_1924_1935 (n : ℕ) (hl : 1924 ≤ n) (hh : n ≤ 1935) : 0 < a n := by
  interval_cases n
  · exact assemble 817 1107 (by decide) (by decide) good_817 good_1107
  · exact assemble 575 1350 (by decide) (by decide) good_575 good_1350
  · exact assemble 689 1237 (by decide) (by decide) good_689 good_1237
  · exact assemble 804 1123 (by decide) (by decide) good_804 good_1123
  · exact assemble 606 1322 (by decide) (by decide) good_606 good_1322
  · exact assemble 428 1501 (by decide) (by decide) good_428 good_1501
  · exact assemble 840 1090 (by decide) (by decide) good_840 good_1090
  · exact assemble 840 1091 (by decide) (by decide) good_840 good_1091
  · exact assemble 684 1248 (by decide) (by decide) good_684 good_1248
  · exact assemble 684 1249 (by decide) (by decide) good_684 good_1249
  · exact assemble 780 1154 (by decide) (by decide) good_780 good_1154
  · exact assemble 651 1284 (by decide) (by decide) good_651 good_1284

private theorem cover_1936_1947 (n : ℕ) (hl : 1936 ≤ n) (hh : n ≤ 1947) : 0 < a n := by
  interval_cases n
  · exact assemble 857 1079 (by decide) (by decide) good_857 good_1079
  · exact assemble 689 1248 (by decide) (by decide) good_689 good_1248
  · exact assemble 804 1134 (by decide) (by decide) good_804 good_1134
  · exact assemble 897 1042 (by decide) (by decide) good_897 good_1042
  · exact assemble 937 1003 (by decide) (by decide) good_937 good_1003
  · exact assemble 937 1004 (by decide) (by decide) good_937 good_1004
  · exact assemble 823 1119 (by decide) (by decide) good_823 good_1119
  · exact assemble 780 1163 (by decide) (by decide) good_780 good_1163
  · exact assemble 452 1492 (by decide) (by decide) good_452 good_1492
  · exact assemble 903 1042 (by decide) (by decide) good_903 good_1042
  · exact assemble 823 1123 (by decide) (by decide) good_823 good_1123
  · exact assemble 857 1090 (by decide) (by decide) good_857 good_1090

private theorem cover_1924_1947 (n : ℕ) (hl : 1924 ≤ n) (hh : n ≤ 1947) : 0 < a n := by
  by_cases hn : n ≤ 1935
  · exact cover_1924_1935 n hl hn
  · exact cover_1936_1947 n (by omega) hh

private theorem cover_1948_1959 (n : ℕ) (hl : 1948 ≤ n) (hh : n ≤ 1959) : 0 < a n := by
  interval_cases n
  · exact assemble 857 1091 (by decide) (by decide) good_857 good_1091
  · exact assemble 897 1052 (by decide) (by decide) good_897 good_1052
  · exact assemble 898 1052 (by decide) (by decide) good_898 good_1052
  · exact assemble 817 1134 (by decide) (by decide) good_817 good_1134
  · exact assemble 717 1235 (by decide) (by decide) good_717 good_1235
  · exact assemble 716 1237 (by decide) (by decide) good_716 good_1237
  · exact assemble 817 1137 (by decide) (by decide) good_817 good_1137
  · exact assemble 903 1052 (by decide) (by decide) good_903 good_1052
  · exact assemble 914 1042 (by decide) (by decide) good_914 good_1042
  · exact assemble 823 1134 (by decide) (by decide) good_823 good_1134
  · exact assemble 804 1154 (by decide) (by decide) good_804 good_1154
  · exact assemble 840 1119 (by decide) (by decide) good_840 good_1119

private theorem cover_1960_1970 (n : ℕ) (hl : 1960 ≤ n) (hh : n ≤ 1970) : 0 < a n := by
  interval_cases n
  · exact assemble 897 1063 (by decide) (by decide) good_897 good_1063
  · exact assemble 898 1063 (by decide) (by decide) good_898 good_1063
  · exact assemble 725 1237 (by decide) (by decide) good_725 good_1237
  · exact assemble 840 1123 (by decide) (by decide) good_840 good_1123
  · exact assemble 857 1107 (by decide) (by decide) good_857 good_1107
  · exact assemble 717 1248 (by decide) (by decide) good_717 good_1248
  · exact assemble 914 1052 (by decide) (by decide) good_914 good_1052
  · exact assemble 804 1163 (by decide) (by decide) good_804 good_1163
  · exact assemble 684 1284 (by decide) (by decide) good_684 good_1284
  · exact assemble 764 1205 (by decide) (by decide) good_764 good_1205
  · exact assemble 620 1350 (by decide) (by decide) good_620 good_1350

private theorem cover_1948_1970 (n : ℕ) (hl : 1948 ≤ n) (hh : n ≤ 1970) : 0 < a n := by
  by_cases hn : n ≤ 1959
  · exact cover_1948_1959 n hl hn
  · exact cover_1960_1970 n (by omega) hh

private theorem cover_1924_1970 (n : ℕ) (hl : 1924 ≤ n) (hh : n ≤ 1970) : 0 < a n := by
  by_cases hn : n ≤ 1947
  · exact cover_1924_1947 n hl hn
  · exact cover_1948_1970 n (by omega) hh

private theorem cover_1877_1970 (n : ℕ) (hl : 1877 ≤ n) (hh : n ≤ 1970) : 0 < a n := by
  by_cases hn : n ≤ 1923
  · exact cover_1877_1923 n hl hn
  · exact cover_1924_1970 n (by omega) hh

private theorem cover_1971_1982 (n : ℕ) (hl : 1971 ≤ n) (hh : n ≤ 1982) : 0 < a n := by
  interval_cases n
  · exact assemble 817 1154 (by decide) (by decide) good_817 good_1154
  · exact assemble 986 986 (by decide) (by decide) good_986 good_986
  · exact assemble 725 1248 (by decide) (by decide) good_725 good_1248
  · exact assemble 840 1134 (by decide) (by decide) good_840 good_1134
  · exact assemble 717 1258 (by decide) (by decide) good_717 good_1258
  · exact assemble 897 1079 (by decide) (by decide) good_897 good_1079
  · exact assemble 914 1063 (by decide) (by decide) good_914 good_1063
  · exact assemble 651 1327 (by decide) (by decide) good_651 good_1327
  · exact assemble 937 1042 (by decide) (by decide) good_937 good_1042
  · exact assemble 898 1082 (by decide) (by decide) good_898 good_1082
  · exact assemble 592 1389 (by decide) (by decide) good_592 good_1389
  · exact assemble 903 1079 (by decide) (by decide) good_903 good_1079

private theorem cover_1983_1994 (n : ℕ) (hl : 1983 ≤ n) (hh : n ≤ 1994) : 0 < a n := by
  interval_cases n
  · exact assemble 725 1258 (by decide) (by decide) good_725 good_1258
  · exact assemble 620 1364 (by decide) (by decide) good_620 good_1364
  · exact assemble 903 1082 (by decide) (by decide) good_903 good_1082
  · exact assemble 823 1163 (by decide) (by decide) good_823 good_1163
  · exact assemble 897 1090 (by decide) (by decide) good_897 good_1090
  · exact assemble 898 1090 (by decide) (by decide) good_898 good_1090
  · exact assemble 986 1003 (by decide) (by decide) good_986 good_1003
  · exact assemble 986 1004 (by decide) (by decide) good_986 good_1004
  · exact assemble 857 1134 (by decide) (by decide) good_857 good_1134
  · exact assemble 787 1205 (by decide) (by decide) good_787 good_1205
  · exact assemble 914 1079 (by decide) (by decide) good_914 good_1079
  · exact assemble 903 1091 (by decide) (by decide) good_903 good_1091

private theorem cover_1971_1994 (n : ℕ) (hl : 1971 ≤ n) (hh : n ≤ 1994) : 0 < a n := by
  by_cases hn : n ≤ 1982
  · exact cover_1971_1982 n hl hn
  · exact cover_1983_1994 n (by omega) hh

private theorem cover_1995_2006 (n : ℕ) (hl : 1995 ≤ n) (hh : n ≤ 2006) : 0 < a n := by
  interval_cases n
  · exact assemble 725 1270 (by decide) (by decide) good_725 good_1270
  · exact assemble 914 1082 (by decide) (by decide) good_914 good_1082
  · exact assemble 706 1291 (by decide) (by decide) good_706 good_1291
  · exact assemble 575 1423 (by decide) (by decide) good_575 good_1423
  · exact assemble 764 1235 (by decide) (by decide) good_764 good_1235
  · exact assemble 937 1063 (by decide) (by decide) good_937 good_1063
  · exact assemble 764 1237 (by decide) (by decide) good_764 good_1237
  · exact assemble 583 1419 (by decide) (by decide) good_583 good_1419
  · exact assemble 840 1163 (by decide) (by decide) good_840 good_1163
  · exact assemble 914 1090 (by decide) (by decide) good_914 good_1090
  · exact assemble 914 1091 (by decide) (by decide) good_914 good_1091
  · exact assemble 1003 1003 (by decide) (by decide) good_1003 good_1003

private theorem cover_2007_2017 (n : ℕ) (hl : 2007 ≤ n) (hh : n ≤ 2017) : 0 < a n := by
  interval_cases n
  · exact assemble 1003 1004 (by decide) (by decide) good_1003 good_1004
  · exact assemble 1004 1004 (by decide) (by decide) good_1004 good_1004
  · exact assemble 804 1205 (by decide) (by decide) good_804 good_1205
  · exact assemble 903 1107 (by decide) (by decide) good_903 good_1107
  · exact assemble 857 1154 (by decide) (by decide) good_857 good_1154
  · exact assemble 764 1248 (by decide) (by decide) good_764 good_1248
  · exact assemble 764 1249 (by decide) (by decide) good_764 good_1249
  · exact assemble 716 1298 (by decide) (by decide) good_716 good_1298
  · exact assemble 780 1235 (by decide) (by decide) good_780 good_1235
  · exact assemble 937 1079 (by decide) (by decide) good_937 good_1079
  · exact assemble 898 1119 (by decide) (by decide) good_898 good_1119

private theorem cover_1995_2017 (n : ℕ) (hl : 1995 ≤ n) (hh : n ≤ 2017) : 0 < a n := by
  by_cases hn : n ≤ 2006
  · exact cover_1995_2006 n hl hn
  · exact cover_2007_2017 n (by omega) hh

private theorem cover_1971_2017 (n : ℕ) (hl : 1971 ≤ n) (hh : n ≤ 2017) : 0 < a n := by
  by_cases hn : n ≤ 1994
  · exact cover_1971_1994 n hl hn
  · exact cover_1995_2017 n (by omega) hh

private theorem cover_2018_2029 (n : ℕ) (hl : 2018 ≤ n) (hh : n ≤ 2029) : 0 < a n := by
  interval_cases n
  · exact assemble 592 1426 (by decide) (by decide) good_592 good_1426
  · exact assemble 937 1082 (by decide) (by decide) good_937 good_1082
  · exact assemble 897 1123 (by decide) (by decide) good_897 good_1123
  · exact assemble 914 1107 (by decide) (by decide) good_914 good_1107
  · exact assemble 903 1119 (by decide) (by decide) good_903 good_1119
  · exact assemble 725 1298 (by decide) (by decide) good_725 good_1298
  · exact assemble 787 1237 (by decide) (by decide) good_787 good_1237
  · exact assemble 684 1341 (by decide) (by decide) good_684 good_1341
  · exact assemble 903 1123 (by decide) (by decide) good_903 good_1123
  · exact assemble 937 1090 (by decide) (by decide) good_937 good_1090
  · exact assemble 986 1042 (by decide) (by decide) good_986 good_1042
  · exact assemble 780 1249 (by decide) (by decide) good_780 good_1249

private theorem cover_2030_2041 (n : ℕ) (hl : 2030 ≤ n) (hh : n ≤ 2041) : 0 < a n := by
  interval_cases n
  · exact assemble 689 1341 (by decide) (by decide) good_689 good_1341
  · exact assemble 897 1134 (by decide) (by decide) good_897 good_1134
  · exact assemble 898 1134 (by decide) (by decide) good_898 good_1134
  · exact assemble 914 1119 (by decide) (by decide) good_914 good_1119
  · exact assemble 897 1137 (by decide) (by decide) good_897 good_1137
  · exact assemble 898 1137 (by decide) (by decide) good_898 good_1137
  · exact assemble 787 1249 (by decide) (by decide) good_787 good_1249
  · exact assemble 914 1123 (by decide) (by decide) good_914 good_1123
  · exact assemble 986 1052 (by decide) (by decide) good_986 good_1052
  · exact assemble 804 1235 (by decide) (by decide) good_804 good_1235
  · exact assemble 903 1137 (by decide) (by decide) good_903 good_1137
  · exact assemble 804 1237 (by decide) (by decide) good_804 good_1237

private theorem cover_2018_2041 (n : ℕ) (hl : 2018 ≤ n) (hh : n ≤ 2041) : 0 < a n := by
  by_cases hn : n ≤ 2029
  · exact cover_2018_2029 n hl hn
  · exact cover_2030_2041 n (by omega) hh

private theorem cover_2042_2053 (n : ℕ) (hl : 2042 ≤ n) (hh : n ≤ 2053) : 0 < a n := by
  interval_cases n
  · exact assemble 575 1467 (by decide) (by decide) good_575 good_1467
  · exact assemble 716 1327 (by decide) (by decide) good_716 good_1327
  · exact assemble 937 1107 (by decide) (by decide) good_937 good_1107
  · exact assemble 1003 1042 (by decide) (by decide) good_1003 good_1042
  · exact assemble 1004 1042 (by decide) (by decide) good_1004 good_1042
  · exact assemble 725 1322 (by decide) (by decide) good_725 good_1322
  · exact assemble 914 1134 (by decide) (by decide) good_914 good_1134
  · exact assemble 986 1063 (by decide) (by decide) good_986 good_1063
  · exact assemble 780 1270 (by decide) (by decide) good_780 good_1270
  · exact assemble 914 1137 (by decide) (by decide) good_914 good_1137
  · exact assemble 898 1154 (by decide) (by decide) good_898 good_1154
  · exact assemble 804 1249 (by decide) (by decide) good_804 good_1249

private theorem cover_2054_2064 (n : ℕ) (hl : 2054 ≤ n) (hh : n ≤ 2064) : 0 < a n := by
  interval_cases n
  · exact assemble 817 1237 (by decide) (by decide) good_817 good_1237
  · exact assemble 1003 1052 (by decide) (by decide) good_1003 good_1052
  · exact assemble 1004 1052 (by decide) (by decide) good_1004 good_1052
  · exact assemble 903 1154 (by decide) (by decide) good_903 good_1154
  · exact assemble 823 1235 (by decide) (by decide) good_823 good_1235
  · exact assemble 716 1343 (by decide) (by decide) good_716 good_1343
  · exact assemble 937 1123 (by decide) (by decide) good_937 good_1123
  · exact assemble 898 1163 (by decide) (by decide) good_898 good_1163
  · exact assemble 857 1205 (by decide) (by decide) good_857 good_1205
  · exact assemble 567 1496 (by decide) (by decide) good_567 good_1496
  · exact assemble 780 1284 (by decide) (by decide) good_780 good_1284

private theorem cover_2042_2064 (n : ℕ) (hl : 2042 ≤ n) (hh : n ≤ 2064) : 0 < a n := by
  by_cases hn : n ≤ 2053
  · exact cover_2042_2053 n hl hn
  · exact cover_2054_2064 n (by omega) hh

private theorem cover_2018_2064 (n : ℕ) (hl : 2018 ≤ n) (hh : n ≤ 2064) : 0 < a n := by
  by_cases hn : n ≤ 2041
  · exact cover_2018_2041 n hl hn
  · exact cover_2042_2064 n (by omega) hh

private theorem cover_1971_2064 (n : ℕ) (hl : 1971 ≤ n) (hh : n ≤ 2064) : 0 < a n := by
  by_cases hn : n ≤ 2017
  · exact cover_1971_2017 n hl hn
  · exact cover_2018_2064 n (by omega) hh

private theorem cover_1877_2064 (n : ℕ) (hl : 1877 ≤ n) (hh : n ≤ 2064) : 0 < a n := by
  by_cases hn : n ≤ 1970
  · exact cover_1877_1970 n hl hn
  · exact cover_1971_2064 n (by omega) hh

private theorem cover_2065_2076 (n : ℕ) (hl : 2065 ≤ n) (hh : n ≤ 2076) : 0 < a n := by
  interval_cases n
  · exact assemble 986 1079 (by decide) (by decide) good_986 good_1079
  · exact assemble 1003 1063 (by decide) (by decide) good_1003 good_1063
  · exact assemble 1004 1063 (by decide) (by decide) good_1004 good_1063
  · exact assemble 986 1082 (by decide) (by decide) good_986 good_1082
  · exact assemble 689 1380 (by decide) (by decide) good_689 good_1380
  · exact assemble 706 1364 (by decide) (by decide) good_706 good_1364
  · exact assemble 937 1134 (by decide) (by decide) good_937 good_1134
  · exact assemble 823 1249 (by decide) (by decide) good_823 good_1249
  · exact assemble 684 1389 (by decide) (by decide) good_684 good_1389
  · exact assemble 937 1137 (by decide) (by decide) good_937 good_1137
  · exact assemble 840 1235 (by decide) (by decide) good_840 good_1235
  · exact assemble 986 1090 (by decide) (by decide) good_986 good_1090

private theorem cover_2077_2088 (n : ℕ) (hl : 2077 ≤ n) (hh : n ≤ 2088) : 0 < a n := by
  interval_cases n
  · exact assemble 986 1091 (by decide) (by decide) good_986 good_1091
  · exact assemble 787 1291 (by decide) (by decide) good_787 good_1291
  · exact assemble 583 1496 (by decide) (by decide) good_583 good_1496
  · exact assemble 716 1364 (by decide) (by decide) good_716 good_1364
  · exact assemble 823 1258 (by decide) (by decide) good_823 good_1258
  · exact assemble 1003 1079 (by decide) (by decide) good_1003 good_1079
  · exact assemble 1004 1079 (by decide) (by decide) good_1004 good_1079
  · exact assemble 1042 1042 (by decide) (by decide) good_1042 good_1042
  · exact assemble 1003 1082 (by decide) (by decide) good_1003 good_1082
  · exact assemble 1004 1082 (by decide) (by decide) good_1004 good_1082
  · exact assemble 817 1270 (by decide) (by decide) good_817 good_1270
  · exact assemble 840 1248 (by decide) (by decide) good_840 good_1248

private theorem cover_2065_2088 (n : ℕ) (hl : 2065 ≤ n) (hh : n ≤ 2088) : 0 < a n := by
  by_cases hn : n ≤ 2076
  · exact cover_2065_2076 n hl hn
  · exact cover_2077_2088 n (by omega) hh

private theorem cover_2089_2100 (n : ℕ) (hl : 2089 ≤ n) (hh : n ≤ 2100) : 0 < a n := by
  interval_cases n
  · exact assemble 840 1249 (by decide) (by decide) good_840 good_1249
  · exact assemble 903 1187 (by decide) (by decide) good_903 good_1187
  · exact assemble 937 1154 (by decide) (by decide) good_937 good_1154
  · exact assemble 857 1235 (by decide) (by decide) good_857 good_1235
  · exact assemble 1003 1090 (by decide) (by decide) good_1003 good_1090
  · exact assemble 1042 1052 (by decide) (by decide) good_1042 good_1052
  · exact assemble 1004 1091 (by decide) (by decide) good_1004 good_1091
  · exact assemble 716 1380 (by decide) (by decide) good_716 good_1380
  · exact assemble 717 1380 (by decide) (by decide) good_717 good_1380
  · exact assemble 840 1258 (by decide) (by decide) good_840 good_1258
  · exact assemble 604 1495 (by decide) (by decide) good_604 good_1495
  · exact assemble 937 1163 (by decide) (by decide) good_937 good_1163

private theorem cover_2101_2111 (n : ℕ) (hl : 2101 ≤ n) (hh : n ≤ 2111) : 0 < a n := by
  interval_cases n
  · exact assemble 914 1187 (by decide) (by decide) good_914 good_1187
  · exact assemble 897 1205 (by decide) (by decide) good_897 good_1205
  · exact assemble 898 1205 (by decide) (by decide) good_898 good_1205
  · exact assemble 1052 1052 (by decide) (by decide) good_1052 good_1052
  · exact assemble 1042 1063 (by decide) (by decide) good_1042 good_1063
  · exact assemble 857 1249 (by decide) (by decide) good_857 good_1249
  · exact assemble 823 1284 (by decide) (by decide) good_823 good_1284
  · exact assemble 903 1205 (by decide) (by decide) good_903 good_1205
  · exact assemble 986 1123 (by decide) (by decide) good_986 good_1123
  · exact assemble 1003 1107 (by decide) (by decide) good_1003 good_1107
  · exact assemble 1004 1107 (by decide) (by decide) good_1004 good_1107

private theorem cover_2089_2111 (n : ℕ) (hl : 2089 ≤ n) (hh : n ≤ 2111) : 0 < a n := by
  by_cases hn : n ≤ 2100
  · exact cover_2089_2100 n hl hn
  · exact cover_2101_2111 n (by omega) hh

private theorem cover_2065_2111 (n : ℕ) (hl : 2065 ≤ n) (hh : n ≤ 2111) : 0 < a n := by
  by_cases hn : n ≤ 2088
  · exact cover_2065_2088 n hl hn
  · exact cover_2089_2111 n (by omega) hh

private theorem cover_2112_2123 (n : ℕ) (hl : 2112 ≤ n) (hh : n ≤ 2123) : 0 < a n := by
  interval_cases n
  · exact assemble 689 1423 (by decide) (by decide) good_689 good_1423
  · exact assemble 725 1388 (by decide) (by decide) good_725 good_1388
  · exact assemble 823 1291 (by decide) (by decide) good_823 good_1291
  · exact assemble 1052 1063 (by decide) (by decide) good_1052 good_1063
  · exact assemble 620 1496 (by decide) (by decide) good_620 good_1496
  · exact assemble 716 1401 (by decide) (by decide) good_716 good_1401
  · exact assemble 717 1401 (by decide) (by decide) good_717 good_1401
  · exact assemble 914 1205 (by decide) (by decide) good_914 good_1205
  · exact assemble 986 1134 (by decide) (by decide) good_986 good_1134
  · exact assemble 1042 1079 (by decide) (by decide) good_1042 good_1079
  · exact assemble 1003 1119 (by decide) (by decide) good_1003 good_1119
  · exact assemble 1004 1119 (by decide) (by decide) good_1004 good_1119

private theorem cover_2124_2135 (n : ℕ) (hl : 2124 ≤ n) (hh : n ≤ 2135) : 0 < a n := by
  interval_cases n
  · exact assemble 1042 1082 (by decide) (by decide) good_1042 good_1082
  · exact assemble 716 1409 (by decide) (by decide) good_716 good_1409
  · exact assemble 1063 1063 (by decide) (by decide) good_1063 good_1063
  · exact assemble 1004 1123 (by decide) (by decide) good_1004 good_1123
  · exact assemble 857 1271 (by decide) (by decide) good_857 good_1271
  · exact assemble 706 1423 (by decide) (by decide) good_706 good_1423
  · exact assemble 787 1343 (by decide) (by decide) good_787 good_1343
  · exact assemble 1052 1079 (by decide) (by decide) good_1052 good_1079
  · exact assemble 1042 1090 (by decide) (by decide) good_1042 good_1090
  · exact assemble 1042 1091 (by decide) (by decide) good_1042 good_1091
  · exact assemble 1052 1082 (by decide) (by decide) good_1052 good_1082
  · exact assemble 898 1237 (by decide) (by decide) good_898 good_1237

private theorem cover_2112_2135 (n : ℕ) (hl : 2112 ≤ n) (hh : n ≤ 2135) : 0 < a n := by
  by_cases hn : n ≤ 2123
  · exact cover_2112_2123 n hl hn
  · exact cover_2124_2135 n (by omega) hh

private theorem cover_2136_2147 (n : ℕ) (hl : 2136 ≤ n) (hh : n ≤ 2147) : 0 < a n := by
  interval_cases n
  · exact assemble 717 1419 (by decide) (by decide) good_717 good_1419
  · exact assemble 1003 1134 (by decide) (by decide) good_1003 good_1134
  · exact assemble 1004 1134 (by decide) (by decide) good_1004 good_1134
  · exact assemble 817 1322 (by decide) (by decide) good_817 good_1322
  · exact assemble 1003 1137 (by decide) (by decide) good_1003 good_1137
  · exact assemble 1004 1137 (by decide) (by decide) good_1004 good_1137
  · exact assemble 1063 1079 (by decide) (by decide) good_1063 good_1079
  · exact assemble 1052 1091 (by decide) (by decide) good_1052 good_1091
  · exact assemble 817 1327 (by decide) (by decide) good_817 good_1327
  · exact assemble 1063 1082 (by decide) (by decide) good_1063 good_1082
  · exact assemble 898 1248 (by decide) (by decide) good_898 good_1248
  · exact assemble 898 1249 (by decide) (by decide) good_898 good_1249

private theorem cover_2148_2158 (n : ℕ) (hl : 2148 ≤ n) (hh : n ≤ 2158) : 0 < a n := by
  interval_cases n
  · exact assemble 857 1291 (by decide) (by decide) good_857 good_1291
  · exact assemble 1042 1107 (by decide) (by decide) good_1042 good_1107
  · exact assemble 823 1327 (by decide) (by decide) good_823 good_1327
  · exact assemble 914 1237 (by decide) (by decide) good_914 good_1237
  · exact assemble 903 1249 (by decide) (by decide) good_903 good_1249
  · exact assemble 1063 1090 (by decide) (by decide) good_1063 good_1090
  · exact assemble 1063 1091 (by decide) (by decide) good_1063 good_1091
  · exact assemble 897 1258 (by decide) (by decide) good_897 good_1258
  · exact assemble 898 1258 (by decide) (by decide) good_898 good_1258
  · exact assemble 1003 1154 (by decide) (by decide) good_1003 good_1154
  · exact assemble 1079 1079 (by decide) (by decide) good_1079 good_1079

private theorem cover_2136_2158 (n : ℕ) (hl : 2136 ≤ n) (hh : n ≤ 2158) : 0 < a n := by
  by_cases hn : n ≤ 2147
  · exact cover_2136_2147 n hl hn
  · exact cover_2148_2158 n (by omega) hh

private theorem cover_2112_2158 (n : ℕ) (hl : 2112 ≤ n) (hh : n ≤ 2158) : 0 < a n := by
  by_cases hn : n ≤ 2135
  · exact cover_2112_2135 n hl hn
  · exact cover_2136_2158 n (by omega) hh

private theorem cover_2065_2158 (n : ℕ) (hl : 2065 ≤ n) (hh : n ≤ 2158) : 0 < a n := by
  by_cases hn : n ≤ 2111
  · exact cover_2065_2111 n hl hn
  · exact cover_2112_2158 n (by omega) hh

private theorem cover_2159_2170 (n : ℕ) (hl : 2159 ≤ n) (hh : n ≤ 2170) : 0 < a n := by
  interval_cases n
  · exact assemble 1052 1107 (by decide) (by decide) good_1052 good_1107
  · exact assemble 817 1343 (by decide) (by decide) good_817 good_1343
  · exact assemble 1079 1082 (by decide) (by decide) good_1079 good_1082
  · exact assemble 914 1248 (by decide) (by decide) good_914 good_1248
  · exact assemble 914 1249 (by decide) (by decide) good_914 good_1249
  · exact assemble 1082 1082 (by decide) (by decide) good_1082 good_1082
  · exact assemble 1042 1123 (by decide) (by decide) good_1042 good_1123
  · exact assemble 1003 1163 (by decide) (by decide) good_1003 good_1163
  · exact assemble 1004 1163 (by decide) (by decide) good_1004 good_1163
  · exact assemble 898 1270 (by decide) (by decide) good_898 good_1270
  · exact assemble 1079 1090 (by decide) (by decide) good_1079 good_1090
  · exact assemble 1079 1091 (by decide) (by decide) good_1079 good_1091

private theorem cover_2171_2182 (n : ℕ) (hl : 2171 ≤ n) (hh : n ≤ 2182) : 0 < a n := by
  interval_cases n
  · exact assemble 1052 1119 (by decide) (by decide) good_1052 good_1119
  · exact assemble 1082 1090 (by decide) (by decide) good_1082 good_1090
  · exact assemble 1082 1091 (by decide) (by decide) good_1082 good_1091
  · exact assemble 937 1237 (by decide) (by decide) good_937 good_1237
  · exact assemble 1052 1123 (by decide) (by decide) good_1052 good_1123
  · exact assemble 1042 1134 (by decide) (by decide) good_1042 good_1134
  · exact assemble 717 1460 (by decide) (by decide) good_717 good_1460
  · exact assemble 725 1453 (by decide) (by decide) good_725 good_1453
  · exact assemble 1042 1137 (by decide) (by decide) good_1042 good_1137
  · exact assemble 1090 1090 (by decide) (by decide) good_1090 good_1090
  · exact assemble 1090 1091 (by decide) (by decide) good_1090 good_1091
  · exact assemble 1091 1091 (by decide) (by decide) good_1091 good_1091

private theorem cover_2159_2182 (n : ℕ) (hl : 2159 ≤ n) (hh : n ≤ 2182) : 0 < a n := by
  by_cases hn : n ≤ 2170
  · exact cover_2159_2170 n hl hn
  · exact cover_2171_2182 n (by omega) hh

private theorem cover_2183_2194 (n : ℕ) (hl : 2183 ≤ n) (hh : n ≤ 2194) : 0 < a n := by
  interval_cases n
  · exact assemble 840 1343 (by decide) (by decide) good_840 good_1343
  · exact assemble 914 1270 (by decide) (by decide) good_914 good_1270
  · exact assemble 937 1248 (by decide) (by decide) good_937 good_1248
  · exact assemble 1079 1107 (by decide) (by decide) good_1079 good_1107
  · exact assemble 903 1284 (by decide) (by decide) good_903 good_1284
  · exact assemble 897 1291 (by decide) (by decide) good_897 good_1291
  · exact assemble 1082 1107 (by decide) (by decide) good_1082 good_1107
  · exact assemble 1003 1187 (by decide) (by decide) good_1003 good_1187
  · exact assemble 1004 1187 (by decide) (by decide) good_1004 good_1187
  · exact assemble 804 1388 (by decide) (by decide) good_804 good_1388
  · exact assemble 804 1389 (by decide) (by decide) good_804 good_1389
  · exact assemble 903 1291 (by decide) (by decide) good_903 good_1291

private theorem cover_2195_2205 (n : ℕ) (hl : 2195 ≤ n) (hh : n ≤ 2205) : 0 < a n := by
  interval_cases n
  · exact assemble 937 1258 (by decide) (by decide) good_937 good_1258
  · exact assemble 1042 1154 (by decide) (by decide) good_1042 good_1154
  · exact assemble 1090 1107 (by decide) (by decide) good_1090 good_1107
  · exact assemble 1091 1107 (by decide) (by decide) good_1091 good_1107
  · exact assemble 780 1419 (by decide) (by decide) good_780 good_1419
  · exact assemble 1063 1137 (by decide) (by decide) good_1063 good_1137
  · exact assemble 1082 1119 (by decide) (by decide) good_1082 good_1119
  · exact assemble 1079 1123 (by decide) (by decide) good_1079 good_1123
  · exact assemble 823 1380 (by decide) (by decide) good_823 good_1380
  · exact assemble 840 1364 (by decide) (by decide) good_840 good_1364
  · exact assemble 1082 1123 (by decide) (by decide) good_1082 good_1123

private theorem cover_2183_2205 (n : ℕ) (hl : 2183 ≤ n) (hh : n ≤ 2205) : 0 < a n := by
  by_cases hn : n ≤ 2194
  · exact cover_2183_2194 n hl hn
  · exact cover_2195_2205 n (by omega) hh

private theorem cover_2159_2205 (n : ℕ) (hl : 2159 ≤ n) (hh : n ≤ 2205) : 0 < a n := by
  by_cases hn : n ≤ 2182
  · exact cover_2159_2182 n hl hn
  · exact cover_2183_2205 n (by omega) hh

private theorem cover_2206_2217 (n : ℕ) (hl : 2206 ≤ n) (hh : n ≤ 2217) : 0 < a n := by
  interval_cases n
  · exact assemble 1052 1154 (by decide) (by decide) good_1052 good_1154
  · exact assemble 937 1270 (by decide) (by decide) good_937 good_1270
  · exact assemble 1003 1205 (by decide) (by decide) good_1003 good_1205
  · exact assemble 1090 1119 (by decide) (by decide) good_1090 good_1119
  · exact assemble 1091 1119 (by decide) (by decide) good_1091 good_1119
  · exact assemble 823 1388 (by decide) (by decide) good_823 good_1388
  · exact assemble 914 1298 (by decide) (by decide) good_914 good_1298
  · exact assemble 1090 1123 (by decide) (by decide) good_1090 good_1123
  · exact assemble 1107 1107 (by decide) (by decide) good_1107 good_1107
  · exact assemble 1052 1163 (by decide) (by decide) good_1052 good_1163
  · exact assemble 1082 1134 (by decide) (by decide) good_1082 good_1134
  · exact assemble 1063 1154 (by decide) (by decide) good_1063 good_1154

private theorem cover_2218_2228 (n : ℕ) (hl : 2218 ≤ n) (hh : n ≤ 2228) : 0 < a n := by
  interval_cases n
  · exact assemble 817 1401 (by decide) (by decide) good_817 good_1401
  · exact assemble 1082 1137 (by decide) (by decide) good_1082 good_1137
  · exact assemble 898 1322 (by decide) (by decide) good_898 good_1322
  · exact assemble 986 1235 (by decide) (by decide) good_986 good_1235
  · exact assemble 764 1458 (by decide) (by decide) good_764 good_1458
  · exact assemble 986 1237 (by decide) (by decide) good_986 good_1237
  · exact assemble 1090 1134 (by decide) (by decide) good_1090 good_1134
  · exact assemble 1091 1134 (by decide) (by decide) good_1091 good_1134
  · exact assemble 1107 1119 (by decide) (by decide) good_1107 good_1119
  · exact assemble 1090 1137 (by decide) (by decide) good_1090 good_1137
  · exact assemble 1091 1137 (by decide) (by decide) good_1091 good_1137

private theorem cover_2206_2228 (n : ℕ) (hl : 2206 ≤ n) (hh : n ≤ 2228) : 0 < a n := by
  by_cases hn : n ≤ 2217
  · exact cover_2206_2217 n hl hn
  · exact cover_2218_2228 n (by omega) hh

private theorem cover_2229_2240 (n : ℕ) (hl : 2229 ≤ n) (hh : n ≤ 2240) : 0 < a n := by
  interval_cases n
  · exact assemble 1042 1187 (by decide) (by decide) good_1042 good_1187
  · exact assemble 1107 1123 (by decide) (by decide) good_1107 good_1123
  · exact assemble 764 1467 (by decide) (by decide) good_764 good_1467
  · exact assemble 823 1409 (by decide) (by decide) good_823 good_1409
  · exact assemble 1079 1154 (by decide) (by decide) good_1079 good_1154
  · exact assemble 986 1248 (by decide) (by decide) good_986 good_1248
  · exact assemble 986 1249 (by decide) (by decide) good_986 good_1249
  · exact assemble 1082 1154 (by decide) (by decide) good_1082 good_1154
  · exact assemble 857 1380 (by decide) (by decide) good_857 good_1380
  · exact assemble 1119 1119 (by decide) (by decide) good_1119 good_1119
  · exact assemble 1052 1187 (by decide) (by decide) good_1052 good_1187
  · exact assemble 1003 1237 (by decide) (by decide) good_1003 good_1237

private theorem cover_2241_2251 (n : ℕ) (hl : 2241 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  interval_cases n
  · exact assemble 1107 1134 (by decide) (by decide) good_1107 good_1134
  · exact assemble 1119 1123 (by decide) (by decide) good_1119 good_1123
  · exact assemble 817 1426 (by decide) (by decide) good_817 good_1426
  · exact assemble 1107 1137 (by decide) (by decide) good_1107 good_1137
  · exact assemble 1091 1154 (by decide) (by decide) good_1091 good_1154
  · exact assemble 1123 1123 (by decide) (by decide) good_1123 good_1123
  · exact assemble 1042 1205 (by decide) (by decide) good_1042 good_1205
  · exact assemble 898 1350 (by decide) (by decide) good_898 good_1350
  · exact assemble 840 1409 (by decide) (by decide) good_840 good_1409
  · exact assemble 1063 1187 (by decide) (by decide) good_1063 good_1187
  · exact assemble 1003 1248 (by decide) (by decide) good_1003 good_1248

private theorem cover_2229_2251 (n : ℕ) (hl : 2229 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  by_cases hn : n ≤ 2240
  · exact cover_2229_2240 n hl hn
  · exact cover_2241_2251 n (by omega) hh

private theorem cover_2206_2251 (n : ℕ) (hl : 2206 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  by_cases hn : n ≤ 2228
  · exact cover_2206_2228 n hl hn
  · exact cover_2229_2251 n (by omega) hh

private theorem cover_2159_2251 (n : ℕ) (hl : 2159 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  by_cases hn : n ≤ 2205
  · exact cover_2159_2205 n hl hn
  · exact cover_2206_2251 n (by omega) hh

private theorem cover_2065_2251 (n : ℕ) (hl : 2065 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  by_cases hn : n ≤ 2158
  · exact cover_2065_2158 n hl hn
  · exact cover_2159_2251 n (by omega) hh

private theorem cover_1877_2251 (n : ℕ) (hl : 1877 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  by_cases hn : n ≤ 2064
  · exact cover_1877_2064 n hl hn
  · exact cover_2065_2251 n (by omega) hh

private theorem cover_1502_2251 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 2251) : 0 < a n := by
  by_cases hn : n ≤ 1876
  · exact cover_1502_1876 n hl hn
  · exact cover_1877_2251 n (by omega) hh

private theorem cover_2252_2263 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 2263) : 0 < a n := by
  interval_cases n
  · exact assemble 1004 1248 (by decide) (by decide) good_1004 good_1248
  · exact assemble 1119 1134 (by decide) (by decide) good_1119 good_1134
  · exact assemble 1091 1163 (by decide) (by decide) good_1091 good_1163
  · exact assemble 914 1341 (by decide) (by decide) good_914 good_1341
  · exact assemble 1119 1137 (by decide) (by decide) good_1119 good_1137
  · exact assemble 1123 1134 (by decide) (by decide) good_1123 good_1134
  · exact assemble 857 1401 (by decide) (by decide) good_857 good_1401
  · exact assemble 937 1322 (by decide) (by decide) good_937 good_1322
  · exact assemble 1123 1137 (by decide) (by decide) good_1123 good_1137
  · exact assemble 1107 1154 (by decide) (by decide) good_1107 good_1154
  · exact assemble 1004 1258 (by decide) (by decide) good_1004 good_1258
  · exact assemble 840 1423 (by decide) (by decide) good_840 good_1423

private theorem cover_2264_2275 (n : ℕ) (hl : 2264 ≤ n) (hh : n ≤ 2275) : 0 < a n := by
  interval_cases n
  · exact assemble 937 1327 (by decide) (by decide) good_937 good_1327
  · exact assemble 787 1478 (by decide) (by decide) good_787 good_1478
  · exact assemble 1079 1187 (by decide) (by decide) good_1079 good_1187
  · exact assemble 903 1364 (by decide) (by decide) good_903 good_1364
  · exact assemble 1134 1134 (by decide) (by decide) good_1134 good_1134
  · exact assemble 1082 1187 (by decide) (by decide) good_1082 good_1187
  · exact assemble 1107 1163 (by decide) (by decide) good_1107 good_1163
  · exact assemble 1134 1137 (by decide) (by decide) good_1134 good_1137
  · exact assemble 780 1492 (by decide) (by decide) good_780 good_1492
  · exact assemble 1119 1154 (by decide) (by decide) good_1119 good_1154
  · exact assemble 1137 1137 (by decide) (by decide) good_1137 good_1137
  · exact assemble 1004 1271 (by decide) (by decide) good_1004 good_1271

private theorem cover_2252_2275 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 2275) : 0 < a n := by
  by_cases hn : n ≤ 2263
  · exact cover_2252_2263 n hl hn
  · exact cover_2264_2275 n (by omega) hh

private theorem cover_2276_2287 (n : ℕ) (hl : 2276 ≤ n) (hh : n ≤ 2287) : 0 < a n := by
  interval_cases n
  · exact assemble 857 1419 (by decide) (by decide) good_857 good_1419
  · exact assemble 1123 1154 (by decide) (by decide) good_1123 good_1154
  · exact assemble 1091 1187 (by decide) (by decide) good_1091 good_1187
  · exact assemble 1042 1237 (by decide) (by decide) good_1042 good_1237
  · exact assemble 937 1343 (by decide) (by decide) good_937 good_1343
  · exact assemble 823 1458 (by decide) (by decide) good_823 good_1458
  · exact assemble 1119 1163 (by decide) (by decide) good_1119 good_1163
  · exact assemble 903 1380 (by decide) (by decide) good_903 good_1380
  · exact assemble 1079 1205 (by decide) (by decide) good_1079 good_1205
  · exact assemble 897 1388 (by decide) (by decide) good_897 good_1388
  · exact assemble 1123 1163 (by decide) (by decide) good_1123 good_1163
  · exact assemble 1082 1205 (by decide) (by decide) good_1082 good_1205

private theorem cover_2288_2298 (n : ℕ) (hl : 2288 ≤ n) (hh : n ≤ 2298) : 0 < a n := by
  interval_cases n
  · exact assemble 1134 1154 (by decide) (by decide) good_1134 good_1154
  · exact assemble 1052 1237 (by decide) (by decide) good_1052 good_1237
  · exact assemble 1042 1248 (by decide) (by decide) good_1042 good_1248
  · exact assemble 1137 1154 (by decide) (by decide) good_1137 good_1154
  · exact assemble 903 1389 (by decide) (by decide) good_903 good_1389
  · exact assemble 840 1453 (by decide) (by decide) good_840 good_1453
  · exact assemble 1107 1187 (by decide) (by decide) good_1107 good_1187
  · exact assemble 1090 1205 (by decide) (by decide) good_1090 good_1205
  · exact assemble 1091 1205 (by decide) (by decide) good_1091 good_1205
  · exact assemble 1134 1163 (by decide) (by decide) good_1134 good_1163
  · exact assemble 1063 1235 (by decide) (by decide) good_1063 good_1235

private theorem cover_2276_2298 (n : ℕ) (hl : 2276 ≤ n) (hh : n ≤ 2298) : 0 < a n := by
  by_cases hn : n ≤ 2287
  · exact cover_2276_2287 n hl hn
  · exact cover_2288_2298 n (by omega) hh

private theorem cover_2252_2298 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 2298) : 0 < a n := by
  by_cases hn : n ≤ 2275
  · exact cover_2252_2275 n hl hn
  · exact cover_2276_2298 n (by omega) hh

private theorem cover_2299_2310 (n : ℕ) (hl : 2299 ≤ n) (hh : n ≤ 2310) : 0 < a n := by
  interval_cases n
  · exact assemble 898 1401 (by decide) (by decide) good_898 good_1401
  · exact assemble 1137 1163 (by decide) (by decide) good_1137 good_1163
  · exact assemble 1052 1249 (by decide) (by decide) good_1052 good_1249
  · exact assemble 1004 1298 (by decide) (by decide) good_1004 good_1298
  · exact assemble 914 1389 (by decide) (by decide) good_914 good_1389
  · exact assemble 903 1401 (by decide) (by decide) good_903 good_1401
  · exact assemble 823 1482 (by decide) (by decide) good_823 good_1482
  · exact assemble 1119 1187 (by decide) (by decide) good_1119 good_1187
  · exact assemble 898 1409 (by decide) (by decide) good_898 good_1409
  · exact assemble 1154 1154 (by decide) (by decide) good_1154 good_1154
  · exact assemble 817 1492 (by decide) (by decide) good_817 good_1492
  · exact assemble 1123 1187 (by decide) (by decide) good_1123 good_1187

private theorem cover_2311_2322 (n : ℕ) (hl : 2311 ≤ n) (hh : n ≤ 2322) : 0 < a n := by
  interval_cases n
  · exact assemble 1063 1248 (by decide) (by decide) good_1063 good_1248
  · exact assemble 1107 1205 (by decide) (by decide) good_1107 good_1205
  · exact assemble 1042 1271 (by decide) (by decide) good_1042 good_1271
  · exact assemble 1079 1235 (by decide) (by decide) good_1079 good_1235
  · exact assemble 914 1401 (by decide) (by decide) good_914 good_1401
  · exact assemble 1079 1237 (by decide) (by decide) good_1079 good_1237
  · exact assemble 1154 1163 (by decide) (by decide) good_1154 good_1163
  · exact assemble 840 1478 (by decide) (by decide) good_840 good_1478
  · exact assemble 1082 1237 (by decide) (by decide) good_1082 good_1237
  · exact assemble 897 1423 (by decide) (by decide) good_897 good_1423
  · exact assemble 1134 1187 (by decide) (by decide) good_1134 good_1187
  · exact assemble 1052 1270 (by decide) (by decide) good_1052 good_1270

private theorem cover_2299_2322 (n : ℕ) (hl : 2299 ≤ n) (hh : n ≤ 2322) : 0 < a n := by
  by_cases hn : n ≤ 2310
  · exact cover_2299_2310 n hl hn
  · exact cover_2311_2322 n (by omega) hh

private theorem cover_2323_2334 (n : ℕ) (hl : 2323 ≤ n) (hh : n ≤ 2334) : 0 < a n := by
  interval_cases n
  · exact assemble 1052 1271 (by decide) (by decide) good_1052 good_1271
  · exact assemble 1137 1187 (by decide) (by decide) good_1137 good_1187
  · exact assemble 1090 1235 (by decide) (by decide) good_1090 good_1235
  · exact assemble 1163 1163 (by decide) (by decide) good_1163 good_1163
  · exact assemble 1090 1237 (by decide) (by decide) good_1090 good_1237
  · exact assemble 1123 1205 (by decide) (by decide) good_1123 good_1205
  · exact assemble 986 1343 (by decide) (by decide) good_986 good_1343
  · exact assemble 1082 1248 (by decide) (by decide) good_1082 good_1248
  · exact assemble 1082 1249 (by decide) (by decide) good_1082 good_1249
  · exact assemble 840 1492 (by decide) (by decide) good_840 good_1492
  · exact assemble 1063 1270 (by decide) (by decide) good_1063 good_1270
  · exact assemble 1063 1271 (by decide) (by decide) good_1063 good_1271

private theorem cover_2335_2345 (n : ℕ) (hl : 2335 ≤ n) (hh : n ≤ 2345) : 0 < a n := by
  interval_cases n
  · exact assemble 898 1437 (by decide) (by decide) good_898 good_1437
  · exact assemble 1052 1284 (by decide) (by decide) good_1052 good_1284
  · exact assemble 1079 1258 (by decide) (by decide) good_1079 good_1258
  · exact assemble 1090 1248 (by decide) (by decide) good_1090 good_1248
  · exact assemble 1134 1205 (by decide) (by decide) good_1134 good_1205
  · exact assemble 1091 1249 (by decide) (by decide) good_1091 good_1249
  · exact assemble 1154 1187 (by decide) (by decide) good_1154 good_1187
  · exact assemble 1137 1205 (by decide) (by decide) good_1137 good_1205
  · exact assemble 1052 1291 (by decide) (by decide) good_1052 good_1291
  · exact assemble 1107 1237 (by decide) (by decide) good_1107 good_1237
  · exact assemble 1004 1341 (by decide) (by decide) good_1004 good_1341

private theorem cover_2323_2345 (n : ℕ) (hl : 2323 ≤ n) (hh : n ≤ 2345) : 0 < a n := by
  by_cases hn : n ≤ 2334
  · exact cover_2323_2334 n hl hn
  · exact cover_2335_2345 n (by omega) hh

private theorem cover_2299_2345 (n : ℕ) (hl : 2299 ≤ n) (hh : n ≤ 2345) : 0 < a n := by
  by_cases hn : n ≤ 2322
  · exact cover_2299_2322 n hl hn
  · exact cover_2323_2345 n (by omega) hh

private theorem cover_2252_2345 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 2345) : 0 < a n := by
  by_cases hn : n ≤ 2298
  · exact cover_2252_2298 n hl hn
  · exact cover_2299_2345 n (by omega) hh

private theorem cover_2346_2357 (n : ℕ) (hl : 2346 ≤ n) (hh : n ≤ 2357) : 0 < a n := by
  interval_cases n
  · exact assemble 1003 1343 (by decide) (by decide) good_1003 good_1343
  · exact assemble 1063 1284 (by decide) (by decide) good_1063 good_1284
  · exact assemble 1090 1258 (by decide) (by decide) good_1090 good_1258
  · exact assemble 1091 1258 (by decide) (by decide) good_1091 good_1258
  · exact assemble 1163 1187 (by decide) (by decide) good_1163 good_1187
  · exact assemble 914 1437 (by decide) (by decide) good_914 good_1437
  · exact assemble 1082 1270 (by decide) (by decide) good_1082 good_1270
  · exact assemble 1082 1271 (by decide) (by decide) good_1082 good_1271
  · exact assemble 1119 1235 (by decide) (by decide) good_1119 good_1235
  · exact assemble 1107 1248 (by decide) (by decide) good_1107 good_1248
  · exact assemble 1119 1237 (by decide) (by decide) good_1119 good_1237
  · exact assemble 897 1460 (by decide) (by decide) good_897 good_1460

private theorem cover_2358_2369 (n : ℕ) (hl : 2358 ≤ n) (hh : n ≤ 2369) : 0 < a n := by
  interval_cases n
  · exact assemble 1123 1235 (by decide) (by decide) good_1123 good_1235
  · exact assemble 1154 1205 (by decide) (by decide) good_1154 good_1205
  · exact assemble 1123 1237 (by decide) (by decide) good_1123 good_1237
  · exact assemble 1091 1270 (by decide) (by decide) good_1091 good_1270
  · exact assemble 1091 1271 (by decide) (by decide) good_1091 good_1271
  · exact assemble 1079 1284 (by decide) (by decide) good_1079 good_1284
  · exact assemble 1042 1322 (by decide) (by decide) good_1042 good_1322
  · exact assemble 1107 1258 (by decide) (by decide) good_1107 good_1258
  · exact assemble 1082 1284 (by decide) (by decide) good_1082 good_1284
  · exact assemble 1119 1248 (by decide) (by decide) good_1119 good_1248
  · exact assemble 1163 1205 (by decide) (by decide) good_1163 good_1205
  · exact assemble 1134 1235 (by decide) (by decide) good_1134 good_1235

private theorem cover_2346_2369 (n : ℕ) (hl : 2346 ≤ n) (hh : n ≤ 2369) : 0 < a n := by
  by_cases hn : n ≤ 2357
  · exact cover_2346_2357 n hl hn
  · exact cover_2358_2369 n (by omega) hh

private theorem cover_2370_2381 (n : ℕ) (hl : 2370 ≤ n) (hh : n ≤ 2381) : 0 < a n := by
  interval_cases n
  · exact assemble 1079 1291 (by decide) (by decide) good_1079 good_1291
  · exact assemble 1134 1237 (by decide) (by decide) good_1134 good_1237
  · exact assemble 1137 1235 (by decide) (by decide) good_1137 good_1235
  · exact assemble 1082 1291 (by decide) (by decide) good_1082 good_1291
  · exact assemble 1187 1187 (by decide) (by decide) good_1187 good_1187
  · exact assemble 1091 1284 (by decide) (by decide) good_1091 good_1284
  · exact assemble 898 1478 (by decide) (by decide) good_898 good_1478
  · exact assemble 1119 1258 (by decide) (by decide) good_1119 good_1258
  · exact assemble 1107 1271 (by decide) (by decide) good_1107 good_1271
  · exact assemble 1052 1327 (by decide) (by decide) good_1052 good_1327
  · exact assemble 1082 1298 (by decide) (by decide) good_1082 good_1298
  · exact assemble 1123 1258 (by decide) (by decide) good_1123 good_1258

private theorem cover_2382_2392 (n : ℕ) (hl : 2382 ≤ n) (hh : n ≤ 2392) : 0 < a n := by
  interval_cases n
  · exact assemble 1134 1248 (by decide) (by decide) good_1134 good_1248
  · exact assemble 1134 1249 (by decide) (by decide) good_1134 good_1249
  · exact assemble 1004 1380 (by decide) (by decide) good_1004 good_1380
  · exact assemble 1137 1248 (by decide) (by decide) good_1137 good_1248
  · exact assemble 1137 1249 (by decide) (by decide) good_1137 good_1249
  · exact assemble 986 1401 (by decide) (by decide) good_986 good_1401
  · exact assemble 1090 1298 (by decide) (by decide) good_1090 good_1298
  · exact assemble 1154 1235 (by decide) (by decide) good_1154 good_1235
  · exact assemble 1119 1271 (by decide) (by decide) good_1119 good_1271
  · exact assemble 1154 1237 (by decide) (by decide) good_1154 good_1237
  · exact assemble 1187 1205 (by decide) (by decide) good_1187 good_1205

private theorem cover_2370_2392 (n : ℕ) (hl : 2370 ≤ n) (hh : n ≤ 2392) : 0 < a n := by
  by_cases hn : n ≤ 2381
  · exact cover_2370_2381 n hl hn
  · exact cover_2382_2392 n (by omega) hh

private theorem cover_2346_2392 (n : ℕ) (hl : 2346 ≤ n) (hh : n ≤ 2392) : 0 < a n := by
  by_cases hn : n ≤ 2369
  · exact cover_2346_2369 n hl hn
  · exact cover_2370_2392 n (by omega) hh

private theorem cover_2393_2404 (n : ℕ) (hl : 2393 ≤ n) (hh : n ≤ 2404) : 0 < a n := by
  interval_cases n
  · exact assemble 1123 1270 (by decide) (by decide) good_1123 good_1270
  · exact assemble 1123 1271 (by decide) (by decide) good_1123 good_1271
  · exact assemble 1137 1258 (by decide) (by decide) good_1137 good_1258
  · exact assemble 914 1482 (by decide) (by decide) good_914 good_1482
  · exact assemble 937 1460 (by decide) (by decide) good_937 good_1460
  · exact assemble 1163 1235 (by decide) (by decide) good_1163 good_1235
  · exact assemble 903 1496 (by decide) (by decide) good_903 good_1496
  · exact assemble 1163 1237 (by decide) (by decide) good_1163 good_1237
  · exact assemble 1079 1322 (by decide) (by decide) good_1079 good_1322
  · exact assemble 1154 1248 (by decide) (by decide) good_1154 good_1248
  · exact assemble 1154 1249 (by decide) (by decide) good_1154 good_1249
  · exact assemble 1134 1270 (by decide) (by decide) good_1134 good_1270

private theorem cover_2405_2416 (n : ℕ) (hl : 2405 ≤ n) (hh : n ≤ 2416) : 0 < a n := by
  interval_cases n
  · exact assemble 1134 1271 (by decide) (by decide) good_1134 good_1271
  · exact assemble 1079 1327 (by decide) (by decide) good_1079 good_1327
  · exact assemble 1137 1270 (by decide) (by decide) good_1137 good_1270
  · exact assemble 1137 1271 (by decide) (by decide) good_1137 good_1271
  · exact assemble 1082 1327 (by decide) (by decide) good_1082 good_1327
  · exact assemble 1205 1205 (by decide) (by decide) good_1205 good_1205
  · exact assemble 1163 1248 (by decide) (by decide) good_1163 good_1248
  · exact assemble 1163 1249 (by decide) (by decide) good_1163 good_1249
  · exact assemble 1091 1322 (by decide) (by decide) good_1091 good_1322
  · exact assemble 1123 1291 (by decide) (by decide) good_1123 good_1291
  · exact assemble 937 1478 (by decide) (by decide) good_937 good_1478
  · exact assemble 1052 1364 (by decide) (by decide) good_1052 good_1364

private theorem cover_2393_2416 (n : ℕ) (hl : 2393 ≤ n) (hh : n ≤ 2416) : 0 < a n := by
  by_cases hn : n ≤ 2404
  · exact cover_2393_2404 n hl hn
  · exact cover_2405_2416 n (by omega) hh

private theorem cover_2417_2428 (n : ℕ) (hl : 2417 ≤ n) (hh : n ≤ 2428) : 0 < a n := by
  interval_cases n
  · exact assemble 1119 1298 (by decide) (by decide) good_1119 good_1298
  · exact assemble 1134 1284 (by decide) (by decide) good_1134 good_1284
  · exact assemble 1003 1416 (by decide) (by decide) good_1003 good_1416
  · exact assemble 1079 1341 (by decide) (by decide) good_1079 good_1341
  · exact assemble 1163 1258 (by decide) (by decide) good_1163 good_1258
  · exact assemble 1187 1235 (by decide) (by decide) good_1187 good_1235
  · exact assemble 1082 1341 (by decide) (by decide) good_1082 good_1341
  · exact assemble 1187 1237 (by decide) (by decide) good_1187 good_1237
  · exact assemble 1154 1271 (by decide) (by decide) good_1154 good_1271
  · exact assemble 1003 1423 (by decide) (by decide) good_1003 good_1423
  · exact assemble 1063 1364 (by decide) (by decide) good_1063 good_1364
  · exact assemble 1137 1291 (by decide) (by decide) good_1137 good_1291

private theorem cover_2429_2439 (n : ℕ) (hl : 2429 ≤ n) (hh : n ≤ 2439) : 0 < a n := by
  interval_cases n
  · exact assemble 1107 1322 (by decide) (by decide) good_1107 good_1322
  · exact assemble 1042 1388 (by decide) (by decide) good_1042 good_1388
  · exact assemble 1090 1341 (by decide) (by decide) good_1090 good_1341
  · exact assemble 1134 1298 (by decide) (by decide) good_1134 good_1298
  · exact assemble 1163 1270 (by decide) (by decide) good_1163 good_1270
  · exact assemble 1163 1271 (by decide) (by decide) good_1163 good_1271
  · exact assemble 1187 1248 (by decide) (by decide) good_1187 good_1248
  · exact assemble 1187 1249 (by decide) (by decide) good_1187 good_1249
  · exact assemble 937 1500 (by decide) (by decide) good_937 good_1500
  · exact assemble 1154 1284 (by decide) (by decide) good_1154 good_1284
  · exact assemble 986 1453 (by decide) (by decide) good_986 good_1453

private theorem cover_2417_2439 (n : ℕ) (hl : 2417 ≤ n) (hh : n ≤ 2439) : 0 < a n := by
  by_cases hn : n ≤ 2428
  · exact cover_2417_2428 n hl hn
  · exact cover_2429_2439 n (by omega) hh

private theorem cover_2393_2439 (n : ℕ) (hl : 2393 ≤ n) (hh : n ≤ 2439) : 0 < a n := by
  by_cases hn : n ≤ 2416
  · exact cover_2393_2416 n hl hn
  · exact cover_2417_2439 n (by omega) hh

private theorem cover_2346_2439 (n : ℕ) (hl : 2346 ≤ n) (hh : n ≤ 2439) : 0 < a n := by
  by_cases hn : n ≤ 2392
  · exact cover_2346_2392 n hl hn
  · exact cover_2393_2439 n (by omega) hh

private theorem cover_2252_2439 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 2439) : 0 < a n := by
  by_cases hn : n ≤ 2345
  · exact cover_2252_2345 n hl hn
  · exact cover_2346_2439 n (by omega) hh

private theorem cover_2440_2451 (n : ℕ) (hl : 2440 ≤ n) (hh : n ≤ 2451) : 0 < a n := by
  interval_cases n
  · exact assemble 1205 1235 (by decide) (by decide) good_1205 good_1235
  · exact assemble 1119 1322 (by decide) (by decide) good_1119 good_1322
  · exact assemble 1205 1237 (by decide) (by decide) good_1205 good_1237
  · exact assemble 1079 1364 (by decide) (by decide) good_1079 good_1364
  · exact assemble 986 1458 (by decide) (by decide) good_986 good_1458
  · exact assemble 1187 1258 (by decide) (by decide) good_1187 good_1258
  · exact assemble 1119 1327 (by decide) (by decide) good_1119 good_1327
  · exact assemble 1163 1284 (by decide) (by decide) good_1163 good_1284
  · exact assemble 1107 1341 (by decide) (by decide) good_1107 good_1341
  · exact assemble 986 1463 (by decide) (by decide) good_986 good_1463
  · exact assemble 1123 1327 (by decide) (by decide) good_1123 good_1327
  · exact assemble 1063 1388 (by decide) (by decide) good_1063 good_1388

private theorem cover_2452_2463 (n : ℕ) (hl : 2452 ≤ n) (hh : n ≤ 2463) : 0 < a n := by
  interval_cases n
  · exact assemble 1154 1298 (by decide) (by decide) good_1154 good_1298
  · exact assemble 1205 1248 (by decide) (by decide) good_1205 good_1248
  · exact assemble 1205 1249 (by decide) (by decide) good_1205 good_1249
  · exact assemble 1091 1364 (by decide) (by decide) good_1091 good_1364
  · exact assemble 1134 1322 (by decide) (by decide) good_1134 good_1322
  · exact assemble 1187 1270 (by decide) (by decide) good_1187 good_1270
  · exact assemble 1187 1271 (by decide) (by decide) good_1187 good_1271
  · exact assemble 1137 1322 (by decide) (by decide) good_1137 good_1322
  · exact assemble 1119 1341 (by decide) (by decide) good_1119 good_1341
  · exact assemble 1163 1298 (by decide) (by decide) good_1163 good_1298
  · exact assemble 1119 1343 (by decide) (by decide) good_1119 good_1343
  · exact assemble 1205 1258 (by decide) (by decide) good_1205 good_1258

private theorem cover_2440_2463 (n : ℕ) (hl : 2440 ≤ n) (hh : n ≤ 2463) : 0 < a n := by
  by_cases hn : n ≤ 2451
  · exact cover_2440_2451 n hl hn
  · exact cover_2452_2463 n (by omega) hh

private theorem cover_2464_2475 (n : ℕ) (hl : 2464 ≤ n) (hh : n ≤ 2475) : 0 < a n := by
  interval_cases n
  · exact assemble 1137 1327 (by decide) (by decide) good_1137 good_1327
  · exact assemble 1042 1423 (by decide) (by decide) good_1042 good_1423
  · exact assemble 1123 1343 (by decide) (by decide) good_1123 good_1343
  · exact assemble 1079 1388 (by decide) (by decide) good_1079 good_1388
  · exact assemble 1079 1389 (by decide) (by decide) good_1079 good_1389
  · exact assemble 1119 1350 (by decide) (by decide) good_1119 good_1350
  · exact assemble 1235 1235 (by decide) (by decide) good_1235 good_1235
  · exact assemble 1187 1284 (by decide) (by decide) good_1187 good_1284
  · exact assemble 1235 1237 (by decide) (by decide) good_1235 good_1237
  · exact assemble 1123 1350 (by decide) (by decide) good_1123 good_1350
  · exact assemble 1237 1237 (by decide) (by decide) good_1237 good_1237
  · exact assemble 1205 1270 (by decide) (by decide) good_1205 good_1270

private theorem cover_2476_2486 (n : ℕ) (hl : 2476 ≤ n) (hh : n ≤ 2486) : 0 < a n := by
  interval_cases n
  · exact assemble 1205 1271 (by decide) (by decide) good_1205 good_1271
  · exact assemble 1134 1343 (by decide) (by decide) good_1134 good_1343
  · exact assemble 1187 1291 (by decide) (by decide) good_1187 good_1291
  · exact assemble 1091 1388 (by decide) (by decide) good_1091 good_1388
  · exact assemble 1137 1343 (by decide) (by decide) good_1137 good_1343
  · exact assemble 1154 1327 (by decide) (by decide) good_1154 good_1327
  · exact assemble 1063 1419 (by decide) (by decide) good_1063 good_1419
  · exact assemble 1235 1248 (by decide) (by decide) good_1235 good_1248
  · exact assemble 1235 1249 (by decide) (by decide) good_1235 good_1249
  · exact assemble 1237 1248 (by decide) (by decide) good_1237 good_1248
  · exact assemble 1237 1249 (by decide) (by decide) good_1237 good_1249

private theorem cover_2464_2486 (n : ℕ) (hl : 2464 ≤ n) (hh : n ≤ 2486) : 0 < a n := by
  by_cases hn : n ≤ 2475
  · exact cover_2464_2475 n hl hn
  · exact cover_2476_2486 n (by omega) hh

private theorem cover_2440_2486 (n : ℕ) (hl : 2440 ≤ n) (hh : n ≤ 2486) : 0 < a n := by
  by_cases hn : n ≤ 2463
  · exact cover_2440_2463 n hl hn
  · exact cover_2464_2486 n (by omega) hh

private theorem cover_2487_2498 (n : ℕ) (hl : 2487 ≤ n) (hh : n ≤ 2498) : 0 < a n := by
  interval_cases n
  · exact assemble 1137 1350 (by decide) (by decide) good_1137 good_1350
  · exact assemble 1079 1409 (by decide) (by decide) good_1079 good_1409
  · exact assemble 1205 1284 (by decide) (by decide) good_1205 good_1284
  · exact assemble 1163 1327 (by decide) (by decide) good_1163 good_1327
  · exact assemble 1090 1401 (by decide) (by decide) good_1090 good_1401
  · exact assemble 1091 1401 (by decide) (by decide) good_1091 good_1401
  · exact assemble 1235 1258 (by decide) (by decide) good_1235 good_1258
  · exact assemble 1063 1431 (by decide) (by decide) good_1063 good_1431
  · exact assemble 1237 1258 (by decide) (by decide) good_1237 good_1258
  · exact assemble 1248 1248 (by decide) (by decide) good_1248 good_1248
  · exact assemble 1248 1249 (by decide) (by decide) good_1248 good_1249
  · exact assemble 1249 1249 (by decide) (by decide) good_1249 good_1249

private theorem cover_2499_2510 (n : ℕ) (hl : 2499 ≤ n) (hh : n ≤ 2510) : 0 < a n := by
  interval_cases n
  · exact assemble 1119 1380 (by decide) (by decide) good_1119 good_1380
  · exact assemble 1091 1409 (by decide) (by decide) good_1091 good_1409
  · exact assemble 1137 1364 (by decide) (by decide) good_1137 good_1364
  · exact assemble 1079 1423 (by decide) (by decide) good_1079 good_1423
  · exact assemble 1205 1298 (by decide) (by decide) good_1205 good_1298
  · exact assemble 1163 1341 (by decide) (by decide) good_1163 good_1341
  · exact assemble 1235 1270 (by decide) (by decide) good_1235 good_1270
  · exact assemble 1248 1258 (by decide) (by decide) good_1248 good_1258
  · exact assemble 1249 1258 (by decide) (by decide) good_1249 good_1258
  · exact assemble 1237 1271 (by decide) (by decide) good_1237 good_1271
  · exact assemble 1187 1322 (by decide) (by decide) good_1187 good_1322
  · exact assemble 1091 1419 (by decide) (by decide) good_1091 good_1419

private theorem cover_2487_2510 (n : ℕ) (hl : 2487 ≤ n) (hh : n ≤ 2510) : 0 < a n := by
  by_cases hn : n ≤ 2498
  · exact cover_2487_2498 n hl hn
  · exact cover_2499_2510 n (by omega) hh

private theorem cover_2511_2522 (n : ℕ) (hl : 2511 ≤ n) (hh : n ≤ 2522) : 0 < a n := by
  interval_cases n
  · exact assemble 1123 1388 (by decide) (by decide) good_1123 good_1388
  · exact assemble 1123 1389 (by decide) (by decide) good_1123 good_1389
  · exact assemble 1163 1350 (by decide) (by decide) good_1163 good_1350
  · exact assemble 1187 1327 (by decide) (by decide) good_1187 good_1327
  · exact assemble 1052 1463 (by decide) (by decide) good_1052 good_1463
  · exact assemble 1258 1258 (by decide) (by decide) good_1258 good_1258
  · exact assemble 1137 1380 (by decide) (by decide) good_1137 good_1380
  · exact assemble 1248 1270 (by decide) (by decide) good_1248 good_1270
  · exact assemble 1249 1270 (by decide) (by decide) good_1249 good_1270
  · exact assemble 1249 1271 (by decide) (by decide) good_1249 good_1271
  · exact assemble 1237 1284 (by decide) (by decide) good_1237 good_1284
  · exact assemble 1134 1388 (by decide) (by decide) good_1134 good_1388

private theorem cover_2523_2533 (n : ℕ) (hl : 2523 ≤ n) (hh : n ≤ 2533) : 0 < a n := by
  interval_cases n
  · exact assemble 1134 1389 (by decide) (by decide) good_1134 good_1389
  · exact assemble 1123 1401 (by decide) (by decide) good_1123 good_1401
  · exact assemble 1137 1388 (by decide) (by decide) good_1137 good_1388
  · exact assemble 1235 1291 (by decide) (by decide) good_1235 good_1291
  · exact assemble 1205 1322 (by decide) (by decide) good_1205 good_1322
  · exact assemble 1258 1270 (by decide) (by decide) good_1258 good_1270
  · exact assemble 1258 1271 (by decide) (by decide) good_1258 good_1271
  · exact assemble 1187 1343 (by decide) (by decide) good_1187 good_1343
  · exact assemble 1042 1489 (by decide) (by decide) good_1042 good_1489
  · exact assemble 1248 1284 (by decide) (by decide) good_1248 good_1284
  · exact assemble 1249 1284 (by decide) (by decide) good_1249 good_1284

private theorem cover_2511_2533 (n : ℕ) (hl : 2511 ≤ n) (hh : n ≤ 2533) : 0 < a n := by
  by_cases hn : n ≤ 2522
  · exact cover_2511_2522 n hl hn
  · exact cover_2523_2533 n (by omega) hh

private theorem cover_2487_2533 (n : ℕ) (hl : 2487 ≤ n) (hh : n ≤ 2533) : 0 < a n := by
  by_cases hn : n ≤ 2510
  · exact cover_2487_2510 n hl hn
  · exact cover_2511_2533 n (by omega) hh

private theorem cover_2440_2533 (n : ℕ) (hl : 2440 ≤ n) (hh : n ≤ 2533) : 0 < a n := by
  by_cases hn : n ≤ 2486
  · exact cover_2440_2486 n hl hn
  · exact cover_2487_2533 n (by omega) hh

private theorem cover_2534_2545 (n : ℕ) (hl : 2534 ≤ n) (hh : n ≤ 2545) : 0 < a n := by
  interval_cases n
  · exact assemble 1154 1380 (by decide) (by decide) good_1154 good_1380
  · exact assemble 1237 1298 (by decide) (by decide) good_1237 good_1298
  · exact assemble 1052 1484 (by decide) (by decide) good_1052 good_1484
  · exact assemble 1187 1350 (by decide) (by decide) good_1187 good_1350
  · exact assemble 1137 1401 (by decide) (by decide) good_1137 good_1401
  · exact assemble 1248 1291 (by decide) (by decide) good_1248 good_1291
  · exact assemble 1270 1270 (by decide) (by decide) good_1270 good_1270
  · exact assemble 1270 1271 (by decide) (by decide) good_1270 good_1271
  · exact assemble 1271 1271 (by decide) (by decide) good_1271 good_1271
  · exact assemble 1163 1380 (by decide) (by decide) good_1163 good_1380
  · exact assemble 1107 1437 (by decide) (by decide) good_1107 good_1437
  · exact assemble 1119 1426 (by decide) (by decide) good_1119 good_1426

private theorem cover_2546_2557 (n : ℕ) (hl : 2546 ≤ n) (hh : n ≤ 2557) : 0 < a n := by
  interval_cases n
  · exact assemble 1248 1298 (by decide) (by decide) good_1248 good_1298
  · exact assemble 1249 1298 (by decide) (by decide) good_1249 good_1298
  · exact assemble 1205 1343 (by decide) (by decide) good_1205 good_1343
  · exact assemble 1258 1291 (by decide) (by decide) good_1258 good_1291
  · exact assemble 1134 1416 (by decide) (by decide) good_1134 good_1416
  · exact assemble 1187 1364 (by decide) (by decide) good_1187 good_1364
  · exact assemble 1163 1389 (by decide) (by decide) good_1163 good_1389
  · exact assemble 1137 1416 (by decide) (by decide) good_1137 good_1416
  · exact assemble 1270 1284 (by decide) (by decide) good_1270 good_1284
  · exact assemble 1271 1284 (by decide) (by decide) good_1271 good_1284
  · exact assemble 1258 1298 (by decide) (by decide) good_1258 good_1298
  · exact assemble 1235 1322 (by decide) (by decide) good_1235 good_1322

private theorem cover_2534_2557 (n : ℕ) (hl : 2534 ≤ n) (hh : n ≤ 2557) : 0 < a n := by
  by_cases hn : n ≤ 2545
  · exact cover_2534_2545 n hl hn
  · exact cover_2546_2557 n (by omega) hh

private theorem cover_2558_2569 (n : ℕ) (hl : 2558 ≤ n) (hh : n ≤ 2569) : 0 < a n := by
  interval_cases n
  · exact assemble 1091 1467 (by decide) (by decide) good_1091 good_1467
  · exact assemble 1237 1322 (by decide) (by decide) good_1237 good_1322
  · exact assemble 1137 1423 (by decide) (by decide) good_1137 good_1423
  · exact assemble 1270 1291 (by decide) (by decide) good_1270 good_1291
  · exact assemble 1271 1291 (by decide) (by decide) good_1271 good_1291
  · exact assemble 1154 1409 (by decide) (by decide) good_1154 good_1409
  · exact assemble 1237 1327 (by decide) (by decide) good_1237 good_1327
  · exact assemble 1134 1431 (by decide) (by decide) good_1134 good_1431
  · exact assemble 1082 1484 (by decide) (by decide) good_1082 good_1484
  · exact assemble 1187 1380 (by decide) (by decide) good_1187 good_1380
  · exact assemble 1284 1284 (by decide) (by decide) good_1284 good_1284
  · exact assemble 1271 1298 (by decide) (by decide) good_1271 good_1298

private theorem cover_2570_2580 (n : ℕ) (hl : 2570 ≤ n) (hh : n ≤ 2580) : 0 < a n := by
  interval_cases n
  · exact assemble 1248 1322 (by decide) (by decide) good_1248 good_1322
  · exact assemble 1249 1322 (by decide) (by decide) good_1249 good_1322
  · exact assemble 1163 1409 (by decide) (by decide) good_1163 good_1409
  · exact assemble 1154 1419 (by decide) (by decide) good_1154 good_1419
  · exact assemble 1137 1437 (by decide) (by decide) good_1137 good_1437
  · exact assemble 1284 1291 (by decide) (by decide) good_1284 good_1291
  · exact assemble 1249 1327 (by decide) (by decide) good_1249 good_1327
  · exact assemble 1154 1423 (by decide) (by decide) good_1154 good_1423
  · exact assemble 1237 1341 (by decide) (by decide) good_1237 good_1341
  · exact assemble 1163 1416 (by decide) (by decide) good_1163 good_1416
  · exact assemble 1258 1322 (by decide) (by decide) good_1258 good_1322

private theorem cover_2558_2580 (n : ℕ) (hl : 2558 ≤ n) (hh : n ≤ 2580) : 0 < a n := by
  by_cases hn : n ≤ 2569
  · exact cover_2558_2569 n hl hn
  · exact cover_2570_2580 n (by omega) hh

private theorem cover_2534_2580 (n : ℕ) (hl : 2534 ≤ n) (hh : n ≤ 2580) : 0 < a n := by
  by_cases hn : n ≤ 2557
  · exact cover_2534_2557 n hl hn
  · exact cover_2558_2580 n (by omega) hh

private theorem cover_2581_2592 (n : ℕ) (hl : 2581 ≤ n) (hh : n ≤ 2592) : 0 < a n := by
  interval_cases n
  · exact assemble 1123 1458 (by decide) (by decide) good_1123 good_1458
  · exact assemble 1291 1291 (by decide) (by decide) good_1291 good_1291
  · exact assemble 1123 1460 (by decide) (by decide) good_1123 good_1460
  · exact assemble 1082 1502 (by decide) (by decide) good_1082 good_1502
  · exact assemble 1258 1327 (by decide) (by decide) good_1258 good_1327
  · exact assemble 1163 1423 (by decide) (by decide) good_1163 good_1423
  · exact assemble 1237 1350 (by decide) (by decide) good_1237 good_1350
  · exact assemble 1187 1401 (by decide) (by decide) good_1187 good_1401
  · exact assemble 1291 1298 (by decide) (by decide) good_1291 good_1298
  · exact assemble 1249 1341 (by decide) (by decide) good_1249 good_1341
  · exact assemble 1248 1343 (by decide) (by decide) good_1248 good_1343
  · exact assemble 1270 1322 (by decide) (by decide) good_1270 good_1322

private theorem cover_2593_2603 (n : ℕ) (hl : 2593 ≤ n) (hh : n ≤ 2603) : 0 < a n := by
  interval_cases n
  · exact assemble 1271 1322 (by decide) (by decide) good_1271 good_1322
  · exact assemble 1205 1389 (by decide) (by decide) good_1205 good_1389
  · exact assemble 1137 1458 (by decide) (by decide) good_1137 good_1458
  · exact assemble 1298 1298 (by decide) (by decide) good_1298 good_1298
  · exact assemble 1270 1327 (by decide) (by decide) good_1270 good_1327
  · exact assemble 1271 1327 (by decide) (by decide) good_1271 good_1327
  · exact assemble 1258 1341 (by decide) (by decide) good_1258 good_1341
  · exact assemble 1163 1437 (by decide) (by decide) good_1163 good_1437
  · exact assemble 1258 1343 (by decide) (by decide) good_1258 good_1343
  · exact assemble 1119 1483 (by decide) (by decide) good_1119 good_1483
  · exact assemble 1187 1416 (by decide) (by decide) good_1187 good_1416

private theorem cover_2581_2603 (n : ℕ) (hl : 2581 ≤ n) (hh : n ≤ 2603) : 0 < a n := by
  by_cases hn : n ≤ 2592
  · exact cover_2581_2592 n hl hn
  · exact cover_2593_2603 n (by omega) hh

private theorem cover_2604_2615 (n : ℕ) (hl : 2604 ≤ n) (hh : n ≤ 2615) : 0 < a n := by
  interval_cases n
  · exact assemble 1137 1467 (by decide) (by decide) good_1137 good_1467
  · exact assemble 1123 1482 (by decide) (by decide) good_1123 good_1482
  · exact assemble 1284 1322 (by decide) (by decide) good_1284 good_1322
  · exact assemble 1154 1453 (by decide) (by decide) good_1154 good_1453
  · exact assemble 1258 1350 (by decide) (by decide) good_1258 good_1350
  · exact assemble 1107 1502 (by decide) (by decide) good_1107 good_1502
  · exact assemble 1187 1423 (by decide) (by decide) good_1187 good_1423
  · exact assemble 1284 1327 (by decide) (by decide) good_1284 good_1327
  · exact assemble 1271 1341 (by decide) (by decide) good_1271 good_1341
  · exact assemble 1291 1322 (by decide) (by decide) good_1291 good_1322
  · exact assemble 1271 1343 (by decide) (by decide) good_1271 good_1343
  · exact assemble 1235 1380 (by decide) (by decide) good_1235 good_1380

private theorem cover_2616_2626 (n : ℕ) (hl : 2616 ≤ n) (hh : n ≤ 2626) : 0 < a n := by
  interval_cases n
  · exact assemble 1163 1453 (by decide) (by decide) good_1163 good_1453
  · exact assemble 1237 1380 (by decide) (by decide) good_1237 good_1380
  · exact assemble 1291 1327 (by decide) (by decide) good_1291 good_1327
  · exact assemble 1137 1482 (by decide) (by decide) good_1137 good_1482
  · exact assemble 1298 1322 (by decide) (by decide) good_1298 good_1322
  · exact assemble 1271 1350 (by decide) (by decide) good_1271 good_1350
  · exact assemble 1258 1364 (by decide) (by decide) good_1258 good_1364
  · exact assemble 1235 1388 (by decide) (by decide) good_1235 good_1388
  · exact assemble 1235 1389 (by decide) (by decide) good_1235 good_1389
  · exact assemble 1298 1327 (by decide) (by decide) good_1298 good_1327
  · exact assemble 1237 1389 (by decide) (by decide) good_1237 good_1389

private theorem cover_2604_2626 (n : ℕ) (hl : 2604 ≤ n) (hh : n ≤ 2626) : 0 < a n := by
  by_cases hn : n ≤ 2615
  · exact cover_2604_2615 n hl hn
  · exact cover_2616_2626 n (by omega) hh

private theorem cover_2581_2626 (n : ℕ) (hl : 2581 ≤ n) (hh : n ≤ 2626) : 0 < a n := by
  by_cases hn : n ≤ 2603
  · exact cover_2581_2603 n hl hn
  · exact cover_2604_2626 n (by omega) hh

private theorem cover_2534_2626 (n : ℕ) (hl : 2534 ≤ n) (hh : n ≤ 2626) : 0 < a n := by
  by_cases hn : n ≤ 2580
  · exact cover_2534_2580 n hl hn
  · exact cover_2581_2626 n (by omega) hh

private theorem cover_2440_2626 (n : ℕ) (hl : 2440 ≤ n) (hh : n ≤ 2626) : 0 < a n := by
  by_cases hn : n ≤ 2533
  · exact cover_2440_2533 n hl hn
  · exact cover_2534_2626 n (by omega) hh

private theorem cover_2252_2626 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 2626) : 0 < a n := by
  by_cases hn : n ≤ 2439
  · exact cover_2252_2439 n hl hn
  · exact cover_2440_2626 n (by omega) hh

private theorem cover_2627_2638 (n : ℕ) (hl : 2627 ≤ n) (hh : n ≤ 2638) : 0 < a n := by
  interval_cases n
  · exact assemble 1284 1343 (by decide) (by decide) good_1284 good_1343
  · exact assemble 1248 1380 (by decide) (by decide) good_1248 good_1380
  · exact assemble 1249 1380 (by decide) (by decide) good_1249 good_1380
  · exact assemble 1163 1467 (by decide) (by decide) good_1163 good_1467
  · exact assemble 1205 1426 (by decide) (by decide) good_1205 good_1426
  · exact assemble 1291 1341 (by decide) (by decide) good_1291 good_1341
  · exact assemble 1137 1496 (by decide) (by decide) good_1137 good_1496
  · exact assemble 1291 1343 (by decide) (by decide) good_1291 good_1343
  · exact assemble 1271 1364 (by decide) (by decide) good_1271 good_1364
  · exact assemble 1248 1388 (by decide) (by decide) good_1248 good_1388
  · exact assemble 1249 1388 (by decide) (by decide) good_1249 good_1388
  · exact assemble 1258 1380 (by decide) (by decide) good_1258 good_1380

private theorem cover_2639_2650 (n : ℕ) (hl : 2639 ≤ n) (hh : n ≤ 2650) : 0 < a n := by
  interval_cases n
  · exact assemble 1298 1341 (by decide) (by decide) good_1298 good_1341
  · exact assemble 1187 1453 (by decide) (by decide) good_1187 good_1453
  · exact assemble 1298 1343 (by decide) (by decide) good_1298 good_1343
  · exact assemble 1205 1437 (by decide) (by decide) good_1205 good_1437
  · exact assemble 1154 1489 (by decide) (by decide) good_1154 good_1489
  · exact assemble 1322 1322 (by decide) (by decide) good_1322 good_1322
  · exact assemble 1187 1458 (by decide) (by decide) good_1187 good_1458
  · exact assemble 1258 1388 (by decide) (by decide) good_1258 good_1388
  · exact assemble 1258 1389 (by decide) (by decide) good_1258 good_1389
  · exact assemble 1298 1350 (by decide) (by decide) good_1298 good_1350
  · exact assemble 1322 1327 (by decide) (by decide) good_1322 good_1327
  · exact assemble 1270 1380 (by decide) (by decide) good_1270 good_1380

private theorem cover_2627_2650 (n : ℕ) (hl : 2627 ≤ n) (hh : n ≤ 2650) : 0 < a n := by
  by_cases hn : n ≤ 2638
  · exact cover_2627_2638 n hl hn
  · exact cover_2639_2650 n (by omega) hh

private theorem cover_2651_2662 (n : ℕ) (hl : 2651 ≤ n) (hh : n ≤ 2662) : 0 < a n := by
  interval_cases n
  · exact assemble 1271 1380 (by decide) (by decide) good_1271 good_1380
  · exact assemble 1163 1489 (by decide) (by decide) good_1163 good_1489
  · exact assemble 1237 1416 (by decide) (by decide) good_1237 good_1416
  · exact assemble 1327 1327 (by decide) (by decide) good_1327 good_1327
  · exact assemble 1291 1364 (by decide) (by decide) good_1291 good_1364
  · exact assemble 1237 1419 (by decide) (by decide) good_1237 good_1419
  · exact assemble 1248 1409 (by decide) (by decide) good_1248 good_1409
  · exact assemble 1270 1388 (by decide) (by decide) good_1270 good_1388
  · exact assemble 1271 1388 (by decide) (by decide) good_1271 good_1388
  · exact assemble 1271 1389 (by decide) (by decide) good_1271 good_1389
  · exact assemble 1235 1426 (by decide) (by decide) good_1235 good_1426
  · exact assemble 1298 1364 (by decide) (by decide) good_1298 good_1364

private theorem cover_2663_2673 (n : ℕ) (hl : 2663 ≤ n) (hh : n ≤ 2673) : 0 < a n := by
  interval_cases n
  · exact assemble 1322 1341 (by decide) (by decide) good_1322 good_1341
  · exact assemble 1284 1380 (by decide) (by decide) good_1284 good_1380
  · exact assemble 1322 1343 (by decide) (by decide) good_1322 good_1343
  · exact assemble 1235 1431 (by decide) (by decide) good_1235 good_1431
  · exact assemble 1258 1409 (by decide) (by decide) good_1258 good_1409
  · exact assemble 1327 1341 (by decide) (by decide) good_1327 good_1341
  · exact assemble 1187 1482 (by decide) (by decide) good_1187 good_1482
  · exact assemble 1327 1343 (by decide) (by decide) good_1327 good_1343
  · exact assemble 1291 1380 (by decide) (by decide) good_1291 good_1380
  · exact assemble 1322 1350 (by decide) (by decide) good_1322 good_1350
  · exact assemble 1284 1389 (by decide) (by decide) good_1284 good_1389

private theorem cover_2651_2673 (n : ℕ) (hl : 2651 ≤ n) (hh : n ≤ 2673) : 0 < a n := by
  by_cases hn : n ≤ 2662
  · exact cover_2651_2662 n hl hn
  · exact cover_2663_2673 n (by omega) hh

private theorem cover_2627_2673 (n : ℕ) (hl : 2627 ≤ n) (hh : n ≤ 2673) : 0 < a n := by
  by_cases hn : n ≤ 2650
  · exact cover_2627_2650 n hl hn
  · exact cover_2651_2673 n (by omega) hh

private theorem cover_2674_2685 (n : ℕ) (hl : 2674 ≤ n) (hh : n ≤ 2685) : 0 < a n := by
  interval_cases n
  · exact assemble 1258 1416 (by decide) (by decide) good_1258 good_1416
  · exact assemble 1249 1426 (by decide) (by decide) good_1249 good_1426
  · exact assemble 1187 1489 (by decide) (by decide) good_1187 good_1489
  · exact assemble 1327 1350 (by decide) (by decide) good_1327 good_1350
  · exact assemble 1298 1380 (by decide) (by decide) good_1298 good_1380
  · exact assemble 1291 1388 (by decide) (by decide) good_1291 good_1388
  · exact assemble 1291 1389 (by decide) (by decide) good_1291 good_1389
  · exact assemble 1258 1423 (by decide) (by decide) good_1258 good_1423
  · exact assemble 1341 1341 (by decide) (by decide) good_1341 good_1341
  · exact assemble 1205 1478 (by decide) (by decide) good_1205 good_1478
  · exact assemble 1341 1343 (by decide) (by decide) good_1341 good_1343
  · exact assemble 1284 1401 (by decide) (by decide) good_1284 good_1401

private theorem cover_2686_2697 (n : ℕ) (hl : 2686 ≤ n) (hh : n ≤ 2697) : 0 < a n := by
  interval_cases n
  · exact assemble 1343 1343 (by decide) (by decide) good_1343 good_1343
  · exact assemble 1298 1389 (by decide) (by decide) good_1298 good_1389
  · exact assemble 1235 1453 (by decide) (by decide) good_1235 good_1453
  · exact assemble 1270 1419 (by decide) (by decide) good_1270 good_1419
  · exact assemble 1271 1419 (by decide) (by decide) good_1271 good_1419
  · exact assemble 1341 1350 (by decide) (by decide) good_1341 good_1350
  · exact assemble 1291 1401 (by decide) (by decide) good_1291 good_1401
  · exact assemble 1343 1350 (by decide) (by decide) good_1343 good_1350
  · exact assemble 1271 1423 (by decide) (by decide) good_1271 good_1423
  · exact assemble 1258 1437 (by decide) (by decide) good_1258 good_1437
  · exact assemble 1270 1426 (by decide) (by decide) good_1270 good_1426
  · exact assemble 1271 1426 (by decide) (by decide) good_1271 good_1426

private theorem cover_2674_2697 (n : ℕ) (hl : 2674 ≤ n) (hh : n ≤ 2697) : 0 < a n := by
  by_cases hn : n ≤ 2685
  · exact cover_2674_2685 n hl hn
  · exact cover_2686_2697 n (by omega) hh

private theorem cover_2698_2709 (n : ℕ) (hl : 2698 ≤ n) (hh : n ≤ 2709) : 0 < a n := by
  interval_cases n
  · exact assemble 1235 1463 (by decide) (by decide) good_1235 good_1463
  · exact assemble 1298 1401 (by decide) (by decide) good_1298 good_1401
  · exact assemble 1350 1350 (by decide) (by decide) good_1350 good_1350
  · exact assemble 1270 1431 (by decide) (by decide) good_1270 good_1431
  · exact assemble 1322 1380 (by decide) (by decide) good_1322 good_1380
  · exact assemble 1284 1419 (by decide) (by decide) good_1284 good_1419
  · exact assemble 1237 1467 (by decide) (by decide) good_1237 good_1467
  · exact assemble 1341 1364 (by decide) (by decide) good_1341 good_1364
  · exact assemble 1248 1458 (by decide) (by decide) good_1248 good_1458
  · exact assemble 1343 1364 (by decide) (by decide) good_1343 good_1364
  · exact assemble 1271 1437 (by decide) (by decide) good_1271 good_1437
  · exact assemble 1249 1460 (by decide) (by decide) good_1249 good_1460

private theorem cover_2710_2720 (n : ℕ) (hl : 2710 ≤ n) (hh : n ≤ 2720) : 0 < a n := by
  interval_cases n
  · exact assemble 1322 1388 (by decide) (by decide) good_1322 good_1388
  · exact assemble 1322 1389 (by decide) (by decide) good_1322 good_1389
  · exact assemble 1249 1463 (by decide) (by decide) good_1249 good_1463
  · exact assemble 1235 1478 (by decide) (by decide) good_1235 good_1478
  · exact assemble 1350 1364 (by decide) (by decide) good_1350 good_1364
  · exact assemble 1327 1388 (by decide) (by decide) good_1327 good_1388
  · exact assemble 1327 1389 (by decide) (by decide) good_1327 good_1389
  · exact assemble 1298 1419 (by decide) (by decide) good_1298 good_1419
  · exact assemble 1258 1460 (by decide) (by decide) good_1258 good_1460
  · exact assemble 1237 1482 (by decide) (by decide) good_1237 good_1482
  · exact assemble 1237 1483 (by decide) (by decide) good_1237 good_1483

private theorem cover_2698_2720 (n : ℕ) (hl : 2698 ≤ n) (hh : n ≤ 2720) : 0 < a n := by
  by_cases hn : n ≤ 2709
  · exact cover_2698_2709 n hl hn
  · exact cover_2710_2720 n (by omega) hh

private theorem cover_2674_2720 (n : ℕ) (hl : 2674 ≤ n) (hh : n ≤ 2720) : 0 < a n := by
  by_cases hn : n ≤ 2697
  · exact cover_2674_2697 n hl hn
  · exact cover_2698_2720 n (by omega) hh

private theorem cover_2627_2720 (n : ℕ) (hl : 2627 ≤ n) (hh : n ≤ 2720) : 0 < a n := by
  by_cases hn : n ≤ 2673
  · exact cover_2627_2673 n hl hn
  · exact cover_2674_2720 n (by omega) hh

private theorem cover_2721_2732 (n : ℕ) (hl : 2721 ≤ n) (hh : n ≤ 2732) : 0 < a n := by
  interval_cases n
  · exact assemble 1341 1380 (by decide) (by decide) good_1341 good_1380
  · exact assemble 1291 1431 (by decide) (by decide) good_1291 good_1431
  · exact assemble 1343 1380 (by decide) (by decide) good_1343 good_1380
  · exact assemble 1298 1426 (by decide) (by decide) good_1298 good_1426
  · exact assemble 1258 1467 (by decide) (by decide) good_1258 good_1467
  · exact assemble 1248 1478 (by decide) (by decide) good_1248 good_1478
  · exact assemble 1249 1478 (by decide) (by decide) good_1249 good_1478
  · exact assemble 1364 1364 (by decide) (by decide) good_1364 good_1364
  · exact assemble 1341 1388 (by decide) (by decide) good_1341 good_1388
  · exact assemble 1350 1380 (by decide) (by decide) good_1350 good_1380
  · exact assemble 1343 1388 (by decide) (by decide) good_1343 good_1388
  · exact assemble 1343 1389 (by decide) (by decide) good_1343 good_1389

private theorem cover_2733_2744 (n : ℕ) (hl : 2733 ≤ n) (hh : n ≤ 2744) : 0 < a n := by
  interval_cases n
  · exact assemble 1270 1463 (by decide) (by decide) good_1270 good_1463
  · exact assemble 1271 1463 (by decide) (by decide) good_1271 good_1463
  · exact assemble 1298 1437 (by decide) (by decide) good_1298 good_1437
  · exact assemble 1327 1409 (by decide) (by decide) good_1327 good_1409
  · exact assemble 1284 1453 (by decide) (by decide) good_1284 good_1453
  · exact assemble 1350 1388 (by decide) (by decide) good_1350 good_1388
  · exact assemble 1350 1389 (by decide) (by decide) good_1350 good_1389
  · exact assemble 1258 1482 (by decide) (by decide) good_1258 good_1482
  · exact assemble 1322 1419 (by decide) (by decide) good_1322 good_1419
  · exact assemble 1341 1401 (by decide) (by decide) good_1341 good_1401
  · exact assemble 1327 1416 (by decide) (by decide) good_1327 good_1416
  · exact assemble 1364 1380 (by decide) (by decide) good_1364 good_1380

private theorem cover_2721_2744 (n : ℕ) (hl : 2721 ≤ n) (hh : n ≤ 2744) : 0 < a n := by
  by_cases hn : n ≤ 2732
  · exact cover_2721_2732 n hl hn
  · exact cover_2733_2744 n (by omega) hh

private theorem cover_2745_2756 (n : ℕ) (hl : 2745 ≤ n) (hh : n ≤ 2756) : 0 < a n := by
  interval_cases n
  · exact assemble 1322 1423 (by decide) (by decide) good_1322 good_1423
  · exact assemble 1327 1419 (by decide) (by decide) good_1327 good_1419
  · exact assemble 1284 1463 (by decide) (by decide) good_1284 good_1463
  · exact assemble 1322 1426 (by decide) (by decide) good_1322 good_1426
  · exact assemble 1291 1458 (by decide) (by decide) good_1291 good_1458
  · exact assemble 1341 1409 (by decide) (by decide) good_1341 good_1409
  · exact assemble 1350 1401 (by decide) (by decide) good_1350 good_1401
  · exact assemble 1364 1388 (by decide) (by decide) good_1364 good_1388
  · exact assemble 1364 1389 (by decide) (by decide) good_1364 good_1389
  · exact assemble 1291 1463 (by decide) (by decide) good_1291 good_1463
  · exact assemble 1271 1484 (by decide) (by decide) good_1271 good_1484
  · exact assemble 1298 1458 (by decide) (by decide) good_1298 good_1458

private theorem cover_2757_2767 (n : ℕ) (hl : 2757 ≤ n) (hh : n ≤ 2767) : 0 < a n := by
  interval_cases n
  · exact assemble 1341 1416 (by decide) (by decide) good_1341 good_1416
  · exact assemble 1327 1431 (by decide) (by decide) good_1327 good_1431
  · exact assemble 1350 1409 (by decide) (by decide) good_1350 good_1409
  · exact assemble 1380 1380 (by decide) (by decide) good_1380 good_1380
  · exact assemble 1298 1463 (by decide) (by decide) good_1298 good_1463
  · exact assemble 1343 1419 (by decide) (by decide) good_1343 good_1419
  · exact assemble 1271 1492 (by decide) (by decide) good_1271 good_1492
  · exact assemble 1341 1423 (by decide) (by decide) good_1341 good_1423
  · exact assemble 1364 1401 (by decide) (by decide) good_1364 good_1401
  · exact assemble 1350 1416 (by decide) (by decide) good_1350 good_1416
  · exact assemble 1341 1426 (by decide) (by decide) good_1341 good_1426

private theorem cover_2745_2767 (n : ℕ) (hl : 2745 ≤ n) (hh : n ≤ 2767) : 0 < a n := by
  by_cases hn : n ≤ 2756
  · exact cover_2745_2756 n hl hn
  · exact cover_2757_2767 n (by omega) hh

private theorem cover_2721_2767 (n : ℕ) (hl : 2721 ≤ n) (hh : n ≤ 2767) : 0 < a n := by
  by_cases hn : n ≤ 2744
  · exact cover_2721_2744 n hl hn
  · exact cover_2745_2767 n (by omega) hh

private theorem cover_2768_2779 (n : ℕ) (hl : 2768 ≤ n) (hh : n ≤ 2779) : 0 < a n := by
  interval_cases n
  · exact assemble 1380 1388 (by decide) (by decide) good_1380 good_1388
  · exact assemble 1380 1389 (by decide) (by decide) good_1380 good_1389
  · exact assemble 1270 1500 (by decide) (by decide) good_1270 good_1500
  · exact assemble 1271 1500 (by decide) (by decide) good_1271 good_1500
  · exact assemble 1341 1431 (by decide) (by decide) good_1341 good_1431
  · exact assemble 1364 1409 (by decide) (by decide) good_1364 good_1409
  · exact assemble 1343 1431 (by decide) (by decide) good_1343 good_1431
  · exact assemble 1322 1453 (by decide) (by decide) good_1322 good_1453
  · exact assemble 1388 1388 (by decide) (by decide) good_1388 good_1388
  · exact assemble 1388 1389 (by decide) (by decide) good_1388 good_1389
  · exact assemble 1389 1389 (by decide) (by decide) good_1389 good_1389
  · exact assemble 1284 1495 (by decide) (by decide) good_1284 good_1495

private theorem cover_2780_2790 (n : ℕ) (hl : 2780 ≤ n) (hh : n ≤ 2790) : 0 < a n := by
  interval_cases n
  · exact assemble 1364 1416 (by decide) (by decide) good_1364 good_1416
  · exact assemble 1380 1401 (by decide) (by decide) good_1380 good_1401
  · exact assemble 1322 1460 (by decide) (by decide) good_1322 good_1460
  · exact assemble 1364 1419 (by decide) (by decide) good_1364 good_1419
  · exact assemble 1284 1500 (by decide) (by decide) good_1284 good_1500
  · exact assemble 1327 1458 (by decide) (by decide) good_1327 good_1458
  · exact assemble 1291 1495 (by decide) (by decide) good_1291 good_1495
  · exact assemble 1364 1423 (by decide) (by decide) good_1364 good_1423
  · exact assemble 1291 1497 (by decide) (by decide) good_1291 good_1497
  · exact assemble 1388 1401 (by decide) (by decide) good_1388 good_1401
  · exact assemble 1389 1401 (by decide) (by decide) good_1389 good_1401

private theorem cover_2768_2790 (n : ℕ) (hl : 2768 ≤ n) (hh : n ≤ 2790) : 0 < a n := by
  by_cases hn : n ≤ 2779
  · exact cover_2768_2779 n hl hn
  · exact cover_2780_2790 n (by omega) hh

private theorem cover_2791_2802 (n : ℕ) (hl : 2791 ≤ n) (hh : n ≤ 2802) : 0 < a n := by
  interval_cases n
  · exact assemble 1291 1500 (by decide) (by decide) good_1291 good_1500
  · exact assemble 1291 1501 (by decide) (by decide) good_1291 good_1501
  · exact assemble 1298 1495 (by decide) (by decide) good_1298 good_1495
  · exact assemble 1341 1453 (by decide) (by decide) good_1341 good_1453
  · exact assemble 1364 1431 (by decide) (by decide) good_1364 good_1431
  · exact assemble 1380 1416 (by decide) (by decide) good_1380 good_1416
  · exact assemble 1388 1409 (by decide) (by decide) good_1388 good_1409
  · exact assemble 1389 1409 (by decide) (by decide) good_1389 good_1409
  · exact assemble 1380 1419 (by decide) (by decide) good_1380 good_1419
  · exact assemble 1322 1478 (by decide) (by decide) good_1322 good_1478
  · exact assemble 1364 1437 (by decide) (by decide) good_1364 good_1437
  · exact assemble 1401 1401 (by decide) (by decide) good_1401 good_1401

private theorem cover_2803_2813 (n : ℕ) (hl : 2803 ≤ n) (hh : n ≤ 2813) : 0 < a n := by
  interval_cases n
  · exact assemble 1380 1423 (by decide) (by decide) good_1380 good_1423
  · exact assemble 1388 1416 (by decide) (by decide) good_1388 good_1416
  · exact assemble 1389 1416 (by decide) (by decide) good_1389 good_1416
  · exact assemble 1380 1426 (by decide) (by decide) good_1380 good_1426
  · exact assemble 1388 1419 (by decide) (by decide) good_1388 good_1419
  · exact assemble 1389 1419 (by decide) (by decide) good_1389 good_1419
  · exact assemble 1327 1482 (by decide) (by decide) good_1327 good_1482
  · exact assemble 1401 1409 (by decide) (by decide) good_1401 good_1409
  · exact assemble 1388 1423 (by decide) (by decide) good_1388 good_1423
  · exact assemble 1389 1423 (by decide) (by decide) good_1389 good_1423
  · exact assemble 1350 1463 (by decide) (by decide) good_1350 good_1463

private theorem cover_2791_2813 (n : ℕ) (hl : 2791 ≤ n) (hh : n ≤ 2813) : 0 < a n := by
  by_cases hn : n ≤ 2802
  · exact cover_2791_2802 n hl hn
  · exact cover_2803_2813 n (by omega) hh

private theorem cover_2768_2813 (n : ℕ) (hl : 2768 ≤ n) (hh : n ≤ 2813) : 0 < a n := by
  by_cases hn : n ≤ 2790
  · exact cover_2768_2790 n hl hn
  · exact cover_2791_2813 n (by omega) hh

private theorem cover_2721_2813 (n : ℕ) (hl : 2721 ≤ n) (hh : n ≤ 2813) : 0 < a n := by
  by_cases hn : n ≤ 2767
  · exact cover_2721_2767 n hl hn
  · exact cover_2768_2813 n (by omega) hh

private theorem cover_2627_2813 (n : ℕ) (hl : 2627 ≤ n) (hh : n ≤ 2813) : 0 < a n := by
  by_cases hn : n ≤ 2720
  · exact cover_2627_2720 n hl hn
  · exact cover_2721_2813 n (by omega) hh

private theorem cover_2814_2825 (n : ℕ) (hl : 2814 ≤ n) (hh : n ≤ 2825) : 0 < a n := by
  interval_cases n
  · exact assemble 1388 1426 (by decide) (by decide) good_1388 good_1426
  · exact assemble 1389 1426 (by decide) (by decide) good_1389 good_1426
  · exact assemble 1327 1489 (by decide) (by decide) good_1327 good_1489
  · exact assemble 1401 1416 (by decide) (by decide) good_1401 good_1416
  · exact assemble 1409 1409 (by decide) (by decide) good_1409 good_1409
  · exact assemble 1388 1431 (by decide) (by decide) good_1388 good_1431
  · exact assemble 1401 1419 (by decide) (by decide) good_1401 good_1419
  · exact assemble 1343 1478 (by decide) (by decide) good_1343 good_1478
  · exact assemble 1364 1458 (by decide) (by decide) good_1364 good_1458
  · exact assemble 1341 1482 (by decide) (by decide) good_1341 good_1482
  · exact assemble 1401 1423 (by decide) (by decide) good_1401 good_1423
  · exact assemble 1409 1416 (by decide) (by decide) good_1409 good_1416

private theorem cover_2826_2837 (n : ℕ) (hl : 2826 ≤ n) (hh : n ≤ 2837) : 0 < a n := by
  interval_cases n
  · exact assemble 1389 1437 (by decide) (by decide) good_1389 good_1437
  · exact assemble 1401 1426 (by decide) (by decide) good_1401 good_1426
  · exact assemble 1409 1419 (by decide) (by decide) good_1409 good_1419
  · exact assemble 1327 1502 (by decide) (by decide) good_1327 good_1502
  · exact assemble 1341 1489 (by decide) (by decide) good_1341 good_1489
  · exact assemble 1364 1467 (by decide) (by decide) good_1364 good_1467
  · exact assemble 1416 1416 (by decide) (by decide) good_1416 good_1416
  · exact assemble 1380 1453 (by decide) (by decide) good_1380 good_1453
  · exact assemble 1350 1484 (by decide) (by decide) good_1350 good_1484
  · exact assemble 1416 1419 (by decide) (by decide) good_1416 good_1419
  · exact assemble 1341 1495 (by decide) (by decide) good_1341 good_1495
  · exact assemble 1341 1496 (by decide) (by decide) good_1341 good_1496

private theorem cover_2814_2837 (n : ℕ) (hl : 2814 ≤ n) (hh : n ≤ 2837) : 0 < a n := by
  by_cases hn : n ≤ 2825
  · exact cover_2814_2825 n hl hn
  · exact cover_2826_2837 n (by omega) hh

private theorem cover_2838_2849 (n : ℕ) (hl : 2838 ≤ n) (hh : n ≤ 2849) : 0 < a n := by
  interval_cases n
  · exact assemble 1419 1419 (by decide) (by decide) good_1419 good_1419
  · exact assemble 1416 1423 (by decide) (by decide) good_1416 good_1423
  · exact assemble 1409 1431 (by decide) (by decide) good_1409 good_1431
  · exact assemble 1388 1453 (by decide) (by decide) good_1388 good_1453
  · exact assemble 1419 1423 (by decide) (by decide) good_1419 good_1423
  · exact assemble 1380 1463 (by decide) (by decide) good_1380 good_1463
  · exact assemble 1343 1501 (by decide) (by decide) good_1343 good_1501
  · exact assemble 1419 1426 (by decide) (by decide) good_1419 good_1426
  · exact assemble 1423 1423 (by decide) (by decide) good_1423 good_1423
  · exact assemble 1416 1431 (by decide) (by decide) good_1416 good_1431
  · exact assemble 1388 1460 (by decide) (by decide) good_1388 good_1460
  · exact assemble 1423 1426 (by decide) (by decide) good_1423 good_1426

private theorem cover_2850_2860 (n : ℕ) (hl : 2850 ≤ n) (hh : n ≤ 2860) : 0 < a n := by
  interval_cases n
  · exact assemble 1419 1431 (by decide) (by decide) good_1419 good_1431
  · exact assemble 1388 1463 (by decide) (by decide) good_1388 good_1463
  · exact assemble 1426 1426 (by decide) (by decide) good_1426 good_1426
  · exact assemble 1416 1437 (by decide) (by decide) good_1416 good_1437
  · exact assemble 1423 1431 (by decide) (by decide) good_1423 good_1431
  · exact assemble 1388 1467 (by decide) (by decide) good_1388 good_1467
  · exact assemble 1419 1437 (by decide) (by decide) good_1419 good_1437
  · exact assemble 1426 1431 (by decide) (by decide) good_1426 good_1431
  · exact assemble 1380 1478 (by decide) (by decide) good_1380 good_1478
  · exact assemble 1401 1458 (by decide) (by decide) good_1401 good_1458
  · exact assemble 1423 1437 (by decide) (by decide) good_1423 good_1437

private theorem cover_2838_2860 (n : ℕ) (hl : 2838 ≤ n) (hh : n ≤ 2860) : 0 < a n := by
  by_cases hn : n ≤ 2849
  · exact cover_2838_2849 n hl hn
  · exact cover_2850_2860 n (by omega) hh

private theorem cover_2814_2860 (n : ℕ) (hl : 2814 ≤ n) (hh : n ≤ 2860) : 0 < a n := by
  by_cases hn : n ≤ 2837
  · exact cover_2814_2837 n hl hn
  · exact cover_2838_2860 n (by omega) hh

private theorem cover_2861_2872 (n : ℕ) (hl : 2861 ≤ n) (hh : n ≤ 2872) : 0 < a n := by
  interval_cases n
  · exact assemble 1401 1460 (by decide) (by decide) good_1401 good_1460
  · exact assemble 1431 1431 (by decide) (by decide) good_1431 good_1431
  · exact assemble 1426 1437 (by decide) (by decide) good_1426 good_1437
  · exact assemble 1401 1463 (by decide) (by decide) good_1401 good_1463
  · exact assemble 1364 1501 (by decide) (by decide) good_1364 good_1501
  · exact assemble 1388 1478 (by decide) (by decide) good_1388 good_1478
  · exact assemble 1409 1458 (by decide) (by decide) good_1409 good_1458
  · exact assemble 1431 1437 (by decide) (by decide) good_1431 good_1437
  · exact assemble 1416 1453 (by decide) (by decide) good_1416 good_1453
  · exact assemble 1388 1482 (by decide) (by decide) good_1388 good_1482
  · exact assemble 1389 1482 (by decide) (by decide) good_1389 good_1482
  · exact assemble 1419 1453 (by decide) (by decide) good_1419 good_1453

private theorem cover_2873_2884 (n : ℕ) (hl : 2873 ≤ n) (hh : n ≤ 2884) : 0 < a n := by
  interval_cases n
  · exact assemble 1389 1484 (by decide) (by decide) good_1389 good_1484
  · exact assemble 1437 1437 (by decide) (by decide) good_1437 good_1437
  · exact assemble 1380 1495 (by decide) (by decide) good_1380 good_1495
  · exact assemble 1423 1453 (by decide) (by decide) good_1423 good_1453
  · exact assemble 1419 1458 (by decide) (by decide) good_1419 good_1458
  · exact assemble 1389 1489 (by decide) (by decide) good_1389 good_1489
  · exact assemble 1426 1453 (by decide) (by decide) good_1426 good_1453
  · exact assemble 1388 1492 (by decide) (by decide) good_1388 good_1492
  · exact assemble 1423 1458 (by decide) (by decide) good_1423 good_1458
  · exact assemble 1419 1463 (by decide) (by decide) good_1419 good_1463
  · exact assemble 1423 1460 (by decide) (by decide) good_1423 good_1460
  · exact assemble 1431 1453 (by decide) (by decide) good_1431 good_1453

private theorem cover_2861_2884 (n : ℕ) (hl : 2861 ≤ n) (hh : n ≤ 2884) : 0 < a n := by
  by_cases hn : n ≤ 2872
  · exact cover_2861_2872 n hl hn
  · exact cover_2873_2884 n (by omega) hh

private theorem cover_2885_2896 (n : ℕ) (hl : 2885 ≤ n) (hh : n ≤ 2896) : 0 < a n := by
  interval_cases n
  · exact assemble 1401 1484 (by decide) (by decide) good_1401 good_1484
  · exact assemble 1426 1460 (by decide) (by decide) good_1426 good_1460
  · exact assemble 1409 1478 (by decide) (by decide) good_1409 good_1478
  · exact assemble 1388 1500 (by decide) (by decide) good_1388 good_1500
  · exact assemble 1431 1458 (by decide) (by decide) good_1431 good_1458
  · exact assemble 1437 1453 (by decide) (by decide) good_1437 good_1453
  · exact assemble 1431 1460 (by decide) (by decide) good_1431 good_1460
  · exact assemble 1409 1483 (by decide) (by decide) good_1409 good_1483
  · exact assemble 1426 1467 (by decide) (by decide) good_1426 good_1467
  · exact assemble 1431 1463 (by decide) (by decide) good_1431 good_1463
  · exact assemble 1437 1458 (by decide) (by decide) good_1437 good_1458
  · exact assemble 1401 1495 (by decide) (by decide) good_1401 good_1495

private theorem cover_2897_2907 (n : ℕ) (hl : 2897 ≤ n) (hh : n ≤ 2907) : 0 < a n := by
  interval_cases n
  · exact assemble 1437 1460 (by decide) (by decide) good_1437 good_1460
  · exact assemble 1431 1467 (by decide) (by decide) good_1431 good_1467
  · exact assemble 1416 1483 (by decide) (by decide) good_1416 good_1483
  · exact assemble 1437 1463 (by decide) (by decide) good_1437 good_1463
  · exact assemble 1423 1478 (by decide) (by decide) good_1423 good_1478
  · exact assemble 1419 1483 (by decide) (by decide) good_1419 good_1483
  · exact assemble 1419 1484 (by decide) (by decide) good_1419 good_1484
  · exact assemble 1437 1467 (by decide) (by decide) good_1437 good_1467
  · exact assemble 1423 1482 (by decide) (by decide) good_1423 good_1482
  · exact assemble 1453 1453 (by decide) (by decide) good_1453 good_1453
  · exact assemble 1423 1484 (by decide) (by decide) good_1423 good_1484

private theorem cover_2885_2907 (n : ℕ) (hl : 2885 ≤ n) (hh : n ≤ 2907) : 0 < a n := by
  by_cases hn : n ≤ 2896
  · exact cover_2885_2896 n hl hn
  · exact cover_2897_2907 n (by omega) hh

private theorem cover_2861_2907 (n : ℕ) (hl : 2861 ≤ n) (hh : n ≤ 2907) : 0 < a n := by
  by_cases hn : n ≤ 2884
  · exact cover_2861_2884 n hl hn
  · exact cover_2885_2907 n (by omega) hh

private theorem cover_2814_2907 (n : ℕ) (hl : 2814 ≤ n) (hh : n ≤ 2907) : 0 < a n := by
  by_cases hn : n ≤ 2860
  · exact cover_2814_2860 n hl hn
  · exact cover_2861_2907 n (by omega) hh

private theorem cover_2908_2919 (n : ℕ) (hl : 2908 ≤ n) (hh : n ≤ 2919) : 0 < a n := by
  interval_cases n
  · exact assemble 1426 1482 (by decide) (by decide) good_1426 good_1482
  · exact assemble 1431 1478 (by decide) (by decide) good_1431 good_1478
  · exact assemble 1426 1484 (by decide) (by decide) good_1426 good_1484
  · exact assemble 1453 1458 (by decide) (by decide) good_1453 good_1458
  · exact assemble 1423 1489 (by decide) (by decide) good_1423 good_1489
  · exact assemble 1453 1460 (by decide) (by decide) good_1453 good_1460
  · exact assemble 1431 1483 (by decide) (by decide) good_1431 good_1483
  · exact assemble 1437 1478 (by decide) (by decide) good_1437 good_1478
  · exact assemble 1458 1458 (by decide) (by decide) good_1458 good_1458
  · exact assemble 1416 1501 (by decide) (by decide) good_1416 good_1501
  · exact assemble 1458 1460 (by decide) (by decide) good_1458 good_1460
  · exact assemble 1437 1482 (by decide) (by decide) good_1437 good_1482

private theorem cover_2920_2931 (n : ℕ) (hl : 2920 ≤ n) (hh : n ≤ 2931) : 0 < a n := by
  interval_cases n
  · exact assemble 1460 1460 (by decide) (by decide) good_1460 good_1460
  · exact assemble 1458 1463 (by decide) (by decide) good_1458 good_1463
  · exact assemble 1426 1496 (by decide) (by decide) good_1426 good_1496
  · exact assemble 1460 1463 (by decide) (by decide) good_1460 good_1463
  · exact assemble 1423 1501 (by decide) (by decide) good_1423 good_1501
  · exact assemble 1458 1467 (by decide) (by decide) good_1458 good_1467
  · exact assemble 1463 1463 (by decide) (by decide) good_1463 good_1463
  · exact assemble 1460 1467 (by decide) (by decide) good_1460 good_1467
  · exact assemble 1431 1497 (by decide) (by decide) good_1431 good_1497
  · exact assemble 1437 1492 (by decide) (by decide) good_1437 good_1492
  · exact assemble 1463 1467 (by decide) (by decide) good_1463 good_1467
  · exact assemble 1453 1478 (by decide) (by decide) good_1453 good_1478

private theorem cover_2908_2931 (n : ℕ) (hl : 2908 ≤ n) (hh : n ≤ 2931) : 0 < a n := by
  by_cases hn : n ≤ 2919
  · exact cover_2908_2919 n hl hn
  · exact cover_2920_2931 n (by omega) hh

private theorem cover_2932_2943 (n : ℕ) (hl : 2932 ≤ n) (hh : n ≤ 2943) : 0 < a n := by
  interval_cases n
  · exact assemble 1437 1495 (by decide) (by decide) good_1437 good_1495
  · exact assemble 1437 1496 (by decide) (by decide) good_1437 good_1496
  · exact assemble 1467 1467 (by decide) (by decide) good_1467 good_1467
  · exact assemble 1453 1482 (by decide) (by decide) good_1453 good_1482
  · exact assemble 1458 1478 (by decide) (by decide) good_1458 good_1478
  · exact assemble 1453 1484 (by decide) (by decide) good_1453 good_1484
  · exact assemble 1460 1478 (by decide) (by decide) good_1460 good_1478
  · exact assemble 1437 1502 (by decide) (by decide) good_1437 good_1502
  · exact assemble 1458 1482 (by decide) (by decide) good_1458 good_1482
  · exact assemble 1463 1478 (by decide) (by decide) good_1463 good_1478
  · exact assemble 1460 1482 (by decide) (by decide) good_1460 good_1482
  · exact assemble 1460 1483 (by decide) (by decide) good_1460 good_1483

private theorem cover_2944_2954 (n : ℕ) (hl : 2944 ≤ n) (hh : n ≤ 2954) : 0 < a n := by
  interval_cases n
  · exact assemble 1460 1484 (by decide) (by decide) good_1460 good_1484
  · exact assemble 1467 1478 (by decide) (by decide) good_1467 good_1478
  · exact assemble 1463 1483 (by decide) (by decide) good_1463 good_1483
  · exact assemble 1463 1484 (by decide) (by decide) good_1463 good_1484
  · exact assemble 1453 1495 (by decide) (by decide) good_1453 good_1495
  · exact assemble 1467 1482 (by decide) (by decide) good_1467 good_1482
  · exact assemble 1467 1483 (by decide) (by decide) good_1467 good_1483
  · exact assemble 1467 1484 (by decide) (by decide) good_1467 good_1484
  · exact assemble 1463 1489 (by decide) (by decide) good_1463 good_1489
  · exact assemble 1458 1495 (by decide) (by decide) good_1458 good_1495
  · exact assemble 1458 1496 (by decide) (by decide) good_1458 good_1496

private theorem cover_2932_2954 (n : ℕ) (hl : 2932 ≤ n) (hh : n ≤ 2954) : 0 < a n := by
  by_cases hn : n ≤ 2943
  · exact cover_2932_2943 n hl hn
  · exact cover_2944_2954 n (by omega) hh

private theorem cover_2908_2954 (n : ℕ) (hl : 2908 ≤ n) (hh : n ≤ 2954) : 0 < a n := by
  by_cases hn : n ≤ 2931
  · exact cover_2908_2931 n hl hn
  · exact cover_2932_2954 n (by omega) hh

private theorem cover_2955_2966 (n : ℕ) (hl : 2955 ≤ n) (hh : n ≤ 2966) : 0 < a n := by
  interval_cases n
  · exact assemble 1463 1492 (by decide) (by decide) good_1463 good_1492
  · exact assemble 1478 1478 (by decide) (by decide) good_1478 good_1478
  · exact assemble 1460 1497 (by decide) (by decide) good_1460 good_1497
  · exact assemble 1463 1495 (by decide) (by decide) good_1463 good_1495
  · exact assemble 1467 1492 (by decide) (by decide) good_1467 good_1492
  · exact assemble 1478 1482 (by decide) (by decide) good_1478 good_1482
  · exact assemble 1478 1483 (by decide) (by decide) good_1478 good_1483
  · exact assemble 1478 1484 (by decide) (by decide) good_1478 good_1484
  · exact assemble 1467 1496 (by decide) (by decide) good_1467 good_1496
  · exact assemble 1482 1482 (by decide) (by decide) good_1482 good_1482
  · exact assemble 1482 1483 (by decide) (by decide) good_1482 good_1483
  · exact assemble 1483 1483 (by decide) (by decide) good_1483 good_1483

private theorem cover_2967_2977 (n : ℕ) (hl : 2967 ≤ n) (hh : n ≤ 2977) : 0 < a n := by
  interval_cases n
  · exact assemble 1483 1484 (by decide) (by decide) good_1483 good_1484
  · exact assemble 1484 1484 (by decide) (by decide) good_1484 good_1484
  · exact assemble 1467 1502 (by decide) (by decide) good_1467 good_1502
  · exact assemble 1478 1492 (by decide) (by decide) good_1478 good_1492
  · exact assemble 1482 1489 (by decide) (by decide) good_1482 good_1489
  · exact assemble 1483 1489 (by decide) (by decide) good_1483 good_1489
  · exact assemble 1484 1489 (by decide) (by decide) good_1484 good_1489
  · exact assemble 1482 1492 (by decide) (by decide) good_1482 good_1492
  · exact assemble 1483 1492 (by decide) (by decide) good_1483 good_1492
  · exact assemble 1484 1492 (by decide) (by decide) good_1484 good_1492
  · exact assemble 1482 1495 (by decide) (by decide) good_1482 good_1495

private theorem cover_2955_2977 (n : ℕ) (hl : 2955 ≤ n) (hh : n ≤ 2977) : 0 < a n := by
  by_cases hn : n ≤ 2966
  · exact cover_2955_2966 n hl hn
  · exact cover_2967_2977 n (by omega) hh

private theorem cover_2978_2989 (n : ℕ) (hl : 2978 ≤ n) (hh : n ≤ 2989) : 0 < a n := by
  interval_cases n
  · exact assemble 1489 1489 (by decide) (by decide) good_1489 good_1489
  · exact assemble 1484 1495 (by decide) (by decide) good_1484 good_1495
  · exact assemble 1484 1496 (by decide) (by decide) good_1484 good_1496
  · exact assemble 1489 1492 (by decide) (by decide) good_1489 good_1492
  · exact assemble 1482 1500 (by decide) (by decide) good_1482 good_1500
  · exact assemble 1483 1500 (by decide) (by decide) good_1483 good_1500
  · exact assemble 1492 1492 (by decide) (by decide) good_1492 good_1492
  · exact assemble 1489 1496 (by decide) (by decide) good_1489 good_1496
  · exact assemble 1489 1497 (by decide) (by decide) good_1489 good_1497
  · exact assemble 1492 1495 (by decide) (by decide) good_1492 good_1495
  · exact assemble 1492 1496 (by decide) (by decide) good_1492 good_1496
  · exact assemble 1492 1497 (by decide) (by decide) good_1492 good_1497

private theorem cover_2990_3000 (n : ℕ) (hl : 2990 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  interval_cases n
  · exact assemble 1495 1495 (by decide) (by decide) good_1495 good_1495
  · exact assemble 1495 1496 (by decide) (by decide) good_1495 good_1496
  · exact assemble 1496 1496 (by decide) (by decide) good_1496 good_1496
  · exact assemble 1496 1497 (by decide) (by decide) good_1496 good_1497
  · exact assemble 1497 1497 (by decide) (by decide) good_1497 good_1497
  · exact assemble 1495 1500 (by decide) (by decide) good_1495 good_1500
  · exact assemble 1496 1500 (by decide) (by decide) good_1496 good_1500
  · exact assemble 1497 1500 (by decide) (by decide) good_1497 good_1500
  · exact assemble 1497 1501 (by decide) (by decide) good_1497 good_1501
  · exact assemble 1497 1502 (by decide) (by decide) good_1497 good_1502
  · exact assemble 1500 1500 (by decide) (by decide) good_1500 good_1500

private theorem cover_2978_3000 (n : ℕ) (hl : 2978 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2989
  · exact cover_2978_2989 n hl hn
  · exact cover_2990_3000 n (by omega) hh

private theorem cover_2955_3000 (n : ℕ) (hl : 2955 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2977
  · exact cover_2955_2977 n hl hn
  · exact cover_2978_3000 n (by omega) hh

private theorem cover_2908_3000 (n : ℕ) (hl : 2908 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2954
  · exact cover_2908_2954 n hl hn
  · exact cover_2955_3000 n (by omega) hh

private theorem cover_2814_3000 (n : ℕ) (hl : 2814 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2907
  · exact cover_2814_2907 n hl hn
  · exact cover_2908_3000 n (by omega) hh

private theorem cover_2627_3000 (n : ℕ) (hl : 2627 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2813
  · exact cover_2627_2813 n hl hn
  · exact cover_2814_3000 n (by omega) hh

private theorem cover_2252_3000 (n : ℕ) (hl : 2252 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2626
  · exact cover_2252_2626 n hl hn
  · exact cover_2627_3000 n (by omega) hh

private theorem cover_1502_3000 (n : ℕ) (hl : 1502 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 2251
  · exact cover_1502_2251 n hl hn
  · exact cover_2252_3000 n (by omega) hh

private theorem cover_2_3000 (n : ℕ) (hl : 2 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases hn : n ≤ 1501
  · exact cover_2_1501 n hl hn
  · exact cover_1502_3000 n (by omega) hh

end Scout242748

theorem OMA.solution : OMA.R_oeis_a242748_R1.H1 := by
  intro n hn hi
  exact Scout242748.cover_2_3000 n hn hi
