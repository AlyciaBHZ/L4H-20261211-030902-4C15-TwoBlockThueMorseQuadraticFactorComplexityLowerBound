import MirrorEnergy
namespace Mirror
open Finset

def pick (p r i : ℕ) : ℤ := if i%p=r then 1 else 0
theorem oneBlock {p r : ℕ} (hr : r < p) :
    ∑ i ∈ range p, pick p r i = 1 := by
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · simp [pick,Nat.mod_eq_of_lt hr]
  · intro i hi ne
    simp [pick,Nat.mod_eq_of_lt (mem_range.mp hi),ne]

theorem blocks {p r : ℕ} (hr : r < p) (m : ℕ) :
    ∑ i ∈ range (m*p), pick p r i = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    have e (i : ℕ) : pick p r (m*p+i) = pick p r i := by
      simp [pick,Nat.add_comm (m*p)]
    simp only [e,oneBlock hr,Nat.cast_succ]

theorem growth (k : ℕ) : ((k:ℤ)+1)*6^k ≤ 2*9^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ (6:ℤ),pow_succ (9:ℤ)]
    have u : (6:ℤ)^k ≤ 9^k := by
      exact pow_le_pow_left₀ (by decide) (by decide) _
    linarith

theorem hit {x : Vec} (hx : Fixed x) (hs : ∀ i, x i ^ 2 = 1)
    {p r : ℕ} (hp : 1 < p) (hc : p.Coprime 3) (hr : r < p) :
    ∀ j, ∃ i < 3^(2*p)*p, i%p=r ∧ x (3^(2*p)*j+i) ≠ 1 := by
  intro j
  by_contra! bad
  have hv : Per p (pick p r) := by intro i; simp [pick]
  have h : C p (pick p r) 1 = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases e : i%p=r
    · have u : (i+1)%p ≠ r := by
        intro eq
        have h1 : i+1 ≡ i+0 [MOD p] := eq.trans e.symm
        have h2 : 1%p = 0%p := h1.add_left_cancel' i
        rw [Nat.mod_eq_of_lt hp,Nat.zero_mod] at h2
        contradiction
      simp [pick,u]
    · simp [pick,e]
  have energyOne : C p (pick p r) 0 = 1 := by
    unfold C
    simpa [pick] using (show ∑ i ∈ range p, pick p r i * pick p r (i+0) = 1 by
      rw [← oneBlock hr]
      apply sum_congr rfl
      intro i _
      simp only [pick,Nat.add_zero]
      split <;> simp)
  let k := 2*p
  have bound := estimate hx hs k j (by omega : 0 < p) hc hv h
  have eq : S (offset x (3^k*j)) (pick p r) (3^k*p) = (3:ℤ)^k := by
    unfold S
    have e (i : ℕ) (hi : i ∈ range (3^k*p)) : offset x (3^k*j) i * pick p r i = pick p r i := by
      by_cases u : i%p=r
      · rw [offset,bad i (mem_range.mp hi) u,one_mul]
      · simp [pick,u]
    rw [sum_congr rfl e,blocks hr,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq,energyOne,mul_one,← pow_mul,Nat.mul_comm k, pow_mul,
    show (3:ℤ)^2=9 by decide] at bound
  have g := growth k
  have ek : (k:ℤ) = 2*p := by simp [k]
  have pos : (0:ℤ)<6^k := by positivity
  rw [ek] at g
  linarith
end Mirror
