import MirrorResidue
namespace Mirror
def Rule (x : ℕ → Bool) := ∀ n, x (3*n) = x (2*n) ∧
  x (3*n+1) = x (2*n+1) ∧ x (3*n+2) = !(x (2*n+1))

variable {x : ℕ → Bool}
theorem aligned (h : Rule x) (k : ℕ) :
    ∃ D > 0, ∀ q : ℕ, ∃ j, 2*D*q ≤ j ∧ j ≤ 2*D*(q+1) ∧ 2^k ∣ j ∧ x j = false ∧ x (j+1) = false := by
  let p := 2^k
  have hp : 0 < p := by unfold p; positivity
  have hc : p.Coprime 3 := Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
  obtain ⟨t,ht⟩ := (onto hp (hc.mul_right hc) 2).surjective ⟨0,hp⟩
  have dv : p ∣ 9*t.val+2 := Nat.dvd_of_mod_eq_zero (congrArg Fin.val ht)
  let y : Vec := fun i => if x i then -1 else 1
  have hy : Fixed y := by
    intro i
    obtain ⟨u,v,w⟩ := h i
    simp only [y,u,v,w]
    cases x (2*i+1) <;> simp
  have sqr (i : ℕ) : y i ^ 2 = 1 := by unfold y; split <;> norm_num
  have r : 4*t.val+1 < 4*p := by omega
  let Q : ℕ := 3^(2*(4*p))
  have qp : 0 < Q := by unfold Q; positivity
  refine ⟨9*Q*p,by positivity,?_⟩
  intro q
  obtain ⟨i,ib,hi,ne⟩ := hit hy sqr (show 1 < 4*p by omega)
    (Nat.Coprime.mul_left (by decide) hc) r (8*p*q)
  let w := t.val+p*(i/(4*p))
  let u := 2*Q*p*q+w
  have id : 4*w+1 = i := by
    have m := Nat.mod_add_div i (4*p)
    rw [hi] at m
    unfold w
    exact Eq.trans (by ring) m
  have z : x (4*u+1) = true := by
    have eq : 4*u+1=Q*(8*p*q)+i := by unfold u; rw [← id];ring
    rw [eq]
    cases e : x (Q*(8*p*q)+i)
    · exact False.elim (ne (by change y (Q*(8*p*q)+i) = 1; simp [y,e]))
    · rfl
  refine ⟨9*u+2,?_,?_,?_,?_,?_⟩
  · unfold u; nlinarith
  · change i < Q*(4*p) at ib
    have ub : w < Q*p := by nlinarith
    unfold u; nlinarith
  · change p ∣ 9*u+2
    rw [show 9*u+2 = 9*t.val+2 + p*(18*Q*q+9*(i/(4*p))) by unfold u w;ring]
    exact dvd_add dv (dvd_mul_right _ _)
  · rw [show 9*u+2=3*(3*u)+2 by omega,(h _).2.2,
      show 2*(3*u)+1=3*(2*u)+1 by omega,(h _).2.1,show 2*(2*u)+1=4*u+1 by omega,z]
    rfl
  · rw [show 9*u+2+1=3*(3*u+1) by omega,(h _).1,
      show 2*(3*u+1)=3*(2*u)+2 by omega,(h _).2.2,show 2*(2*u)+1=4*u+1 by omega,z]
    rfl

theorem repeated (h : Rule x) (x0 : x 0 = false) (x1 : x 1 = false) (n k : ℕ) :
    ∃ D > 0, ∀ q : ℕ, ∃ j, 2*D*q ≤ j ∧ j ≤ 2*D*(q+1) ∧ 2^k ∣ j ∧ ∀ i < n+2, x (j+i) = x i := by
  induction n generalizing k with
  | zero =>
    obtain ⟨D,hD,g⟩ := aligned h k
    refine ⟨D,hD,?_⟩
    intro q
    obtain ⟨j,l,r,d,a,b⟩ := g q
    refine ⟨j,l,r,d,?_⟩
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with e|e <;> simp [e,x0,x1,a,b]
  | succ n ih =>
    obtain ⟨D,hD,g⟩ := ih (k+1)
    refine ⟨3*D,by omega,?_⟩
    intro q
    obtain ⟨j,lo,hi,d,e⟩ := g (2*q)
    rw [pow_succ] at d
    obtain ⟨s,rfl⟩ := d
    let u := 2^k*s
    have f (a : ℕ) (ha : a < n+2) : x (2*u+a) = x a := by
      rw [show 2*u=2^k*2*s by unfold u;ring]
      exact e a ha
    have eq : 2^k*2*s=2*u := by unfold u;ring
    rw [eq] at lo hi
    refine ⟨3*u,?_,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    intro i hi
    let t := i/3
    have l : 3*t ≤ i ∧ i ≤ 3*t+2 := by unfold t;omega
    rcases (show i=3*t ∨ i=3*t+1 ∨ i=3*t+2 by omega) with a|a|a
    · rw [a,← Nat.mul_add,(h _).1,(h t).1,Nat.mul_add,f _ (by omega)]
    · rw [a,show 3*u+(3*t+1)=3*(u+t)+1 by omega,(h _).2.1,(h t).2.1,
        show 2*(u+t)+1=2*u+(2*t+1) by omega,f _ (by omega)]
    · rw [a,show 3*u+(3*t+2)=3*(u+t)+2 by omega,(h _).2.2,(h t).2.2,
        show 2*(u+t)+1=2*u+(2*t+1) by omega,f _ (by omega)]
end Mirror
