import Word
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Pi

/- A copy of 0011 determines the phase modulo three. Equality of long
blocks thus descends to equality of shorter blocks at two thirds of
the original separation. -/
namespace Mirror

def Same (n i j : ℕ) := ∀ t < n, word (i+t) = word (j+t)

theorem phase {i : ℕ} (h : ∀ j : Fin 4, word (i+j.val)=word j.val) : i%3=0 := by
  have a : word i = word (i+1) := by
    have u : word i=word 0 := h 0
    have v : word (i+1)=word 1 := h 1
    rw [u,v,w0,w1]
  have b : word (i+2)=word (i+3) := by
    have u : word (i+2)=word 2 := h 2
    have v : word (i+3)=word 3 := h 3
    rw [u,v]
    exact (rule 1).1.symm
  have f (k : ℕ) : word (3*k+1) ≠ word (3*k+2) := by
    rw [(rule k).2.1,(rule k).2.2]
    cases word (2*k+1) <;> decide
  by_contra e
  rcases (show i%3=1 ∨ i%3=2 by omega) with t|t
  · apply f (i/3)
    rwa [show 3*(i/3)+1=i by omega,show 3*(i/3)+2=i+1 by omega]
  · apply f (i/3+1)
    rwa [show 3*(i/3+1)+1=i+2 by omega,show 3*(i/3+1)+2=i+3 by omega]

theorem detect : ∃ L, ∀ n i j, L ≤ n → Same n i j → i%3=j%3 := by
  obtain ⟨L,h⟩ := bounded 4 (fun j => word j.val) ⟨0,fun j => by simp⟩
  refine ⟨L,?_⟩
  intro n i j hl e
  obtain ⟨t,u,v,w⟩ := h i
  have a := phase w
  have b : (j+(t-i))%3=0 := by
    apply phase
    intro k
    rw [Nat.add_assoc,← e _ (by omega),show i+(t-i+k.val)=t+k.val by omega,w]
  omega

def down (i : ℕ) := 2*(i/3+1)

theorem smaller {i j n : ℕ} (eq : i%3=j%3) (e : Same n i j) :
    Same (2*n/3-3) (down i) (down j) := by
  have back (s t : ℕ) :
      word (down s+t) = word (s+(3-s%3+t+t/2)) := by
    unfold down
    rcases (show t%2=0 ∨ t%2=1 by omega) with u|u
    · rw [show 2*(s/3+1)+t=2*(s/3+1+t/2) by omega,
        show s+(3-s%3+t+t/2)=3*(s/3+1+t/2) by omega,(rule _).1]
    · rw [show 2*(s/3+1)+t=2*(s/3+1+t/2)+1 by omega,
        show s+(3-s%3+t+t/2)=3*(s/3+1+t/2)+1 by omega,(rule _).2.1]
  intro t ht
  rw [back,back,eq,e _ (by omega)]

theorem spacing : ∃ C : ℕ, 0 < C ∧ ∀ n i j, i < j → Same n i j → n^2 ≤ C*(j-i) := by
  obtain ⟨L,g⟩ := detect
  let C := (L+60)^2
  have div (n : ℕ) : ∃ k : ℕ, n^2 ≤ C*3^k ∧
      ∀ i j, i < j → Same n i j → 3^k ∣ j-i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases b : n ≤ L+60
      · refine ⟨0,?_,by simp⟩
        rw [pow_zero,mul_one]
        unfold C
        gcongr
      let m := 2*n/3-3
      obtain ⟨k,f,step⟩ := ih m (by unfold m;omega)
      refine ⟨k+1,?_,?_⟩
      · have l : 3*n ≤ 5*m := by unfold m;omega
        have v := Nat.pow_le_pow_left l 2
        rw [pow_succ (3:ℕ) k]
        nlinarith
      intro i j hij e
      have u := g n i j (by omega) e
      have a : down i < down j := by unfold down;omega
      have r : 3*(down j-down i)=2*(j-i) := by unfold down;omega
      have hd := step _ _ a (smaller u e)
      have cop : (3^(k+1)).Coprime 2 := Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2)
      apply cop.dvd_of_dvd_mul_left
      rw [← r,pow_succ']
      exact Nat.mul_dvd_mul_left _ hd
  refine ⟨C,by unfold C;positivity,?_⟩
  intro n i j hij e
  obtain ⟨k,b,d⟩ := div n
  exact b.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) (d i j hij e)))

abbrev Factor (n : ℕ) := {w : Fin n → Bool // ∃ i, ∀ t : Fin n, w t=word (i+t.val)}

theorem many (C : ℕ) (g : ∀ n i j, i < j → Same n i j → n^2 ≤ C*(j-i)) (n : ℕ) :
    n^2 ≤ C * Nat.card (Factor n) := by
  let N := Nat.card (Factor n)
  by_contra! h
  let f (i : Fin (N+1)) : Factor n := ⟨fun t => word (i.val+t.val),i.val,fun _ => rfl⟩
  have ne (i j : Fin (N+1)) (l : i.val < j.val) (e : f i=f j) : False := by
    have u : Same n i.val j.val := fun t ht =>
      congrArg (fun y : Factor n => y.val ⟨t,ht⟩) e
    exact h.not_ge ((g _ _ _ l u).trans (Nat.mul_le_mul_left C
      (show j.val-i.val ≤ N by omega)))
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with u|u|u
    · exact (ne i j u e).elim
    · exact Fin.ext u
    · exact (ne j i u e.symm).elim
  have hcard := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard
end Mirror
