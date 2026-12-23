import MirrorPrefix
namespace Mirror

def word (n : ℕ) : Bool :=
  if n < 2 then false else
  if n%3=0 then word (2*(n/3)) else
  if n%3=1 then word (2*(n/3)+1) else !word (2*(n/3)+1)
termination_by n
decreasing_by all_goals omega

theorem w0 : word 0 = false := by rw [word];rfl
theorem w1 : word 1 = false := by rw [word];rfl

theorem rule : Rule word := by
  intro n
  refine ⟨?_,?_,?_⟩
  · by_cases e : n=0
    · rw [e]
    rw [word,ite_eq_right (by omega),ite_eq_left (by omega),show 3*n/3=n by omega]
  · by_cases e : n=0
    · rw [e]
    rw [word,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show (3*n+1)/3=n by omega]
  · rw [word,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show (3*n+2)/3=n by omega]

theorem bounded (m : ℕ) (w : Fin m → Bool)
    (hw : ∃ a : ℕ, ∀ j : Fin m, word (a+j.val) = w j) :
    ∃ L : ℕ, ∀ s : ℕ, ∃ t : ℕ, s ≤ t ∧ t+m ≤ s+L ∧
      ∀ j : Fin m, word (t+j.val) = w j := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨D,hD,g⟩ := repeated rule w0 w1 (a+m) 0
  refine ⟨4*D+a+m,?_⟩
  intro s
  obtain ⟨j,lo,hi,_,e⟩ := g (s/(2*D)+1)
  have d := Nat.mod_add_div s (2*D)
  have u := Nat.mod_lt s (show 0 < 2*D by omega)
  simp only [Nat.mul_add,Nat.mul_one] at lo hi
  refine ⟨j+a,by omega,by omega,?_⟩
  intro i
  rw [Nat.add_assoc,e _ (by omega),ha]
end Mirror
