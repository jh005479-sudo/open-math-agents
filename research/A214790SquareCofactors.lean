import research.A214791Odd

/-!
# Odd square cofactors on the minus branch

For an odd prime q, the putative terminal indices 9q−7 and 169q−7 are
never Fibonacci hits at −8 modulo 9q and 169q, respectively.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem minus_terminal {c q : Nat} [NeZero q] (cp : 7≤c) (odd : c%2=1)
    (qp : 1<q) (hit : q∣fib (c*q-7)+8) :
    (phase q q=(0,1) → q∣fib (c-7)+8) ∧ (phase q q=(1,-1) → q∣fib (c+7)+8) := by
  have hi : 7≤c*q := Nat.le_trans cp (Nat.le_mul_of_pos_right _ (by omega))
  constructor
  · intro split
    have eq : c*q-7=(q-1)*c+(c-7) := by
      have h : q-1+1=q := by omega
      have sub : c*q-7+7=c*q := by omega
      have sub' : c-7+7=c := by omega
      grobner
    exact residue_transfer hit (by rw [eq,period (split_period qp split)])
  · intro inert
    have half : phase q (q+1)=(-1,0) := by
      rw [ph_add,inert,show phase q 1=(0,1) from rfl];apply Prod.ext <;> dsimp only [mul] <;> grobner
    apply residue_transfer hit;apply even_inverse (by omega)
    have idx : c*q-7+(c+7)=2*(q+1)*(c/2)+(q+1) := by
      have cs : 2*(c/2)+1=c := by omega
      have sub : c*q-7+7=c*q := by omega
      grobner
    rw [idx,period (inert_period inert),half]

private theorem inert83 : phase 83 83≠(0,1) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem inert1427 : phase 1427 1427≠(0,1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem minus_square_cofactor {p q : Nat} (choice : p=3 ∨ p=13) (hq : PrimeFactor q)
    (odd : q%2=1) (hit : p^2*q∣fib (p^2*q-7)+8) : False := by
  have qp:=hq.1
  letI : NeZero q:=⟨by omega⟩
  have hqhit:=Nat.dvd_trans (Nat.dvd_mul_left q (p^2)) hit
  have opts:=roots hq
  rcases choice with h|h <;> subst p
  · have mod9:=terminal_residue (Nat.dvd_mul_right 9 q) hit (by decide : 0<24) (by decide +kernel)
    change ((A214791PrimePowers.state 9 ((9*q-7)%24)).1+8)%9=0 at mod9
    rw [show (9*q-7)%24=(9*(q%8)-7)%24 by omega] at mod9
    have tab : ∀ i : Fin 8,i.val%2=1 → ((A214791PrimePowers.state 9 ((9*i.val-7)%24)).1+8)%9=0 → i.val=1 := by decide +kernel
    have res : q%8=1 := tab ⟨q%8,Nat.mod_lt _ (by decide)⟩ (by change q%8%2=1;omega) mod9
    have cases:=minus_terminal (c:=9) (by decide) (by decide) qp hqhit
    have small : q∣5 ∨ q∣995 ∨ q∣9 := by
      rcases opts with d|s|i
      · exact Or.inl d
      · have z:=cases.1 s;rw [←fib_power] at z;exact Or.inr (Or.inr z)
      · have z:=cases.2 i;rw [←fib_power] at z;exact Or.inr (Or.inl z)
    have sel : q∣5 ∨ q∣199 ∨ q∣3 := by
      rcases small with d|d|d
      · exact Or.inl d
      · rcases hq.2 5 199 d with x|x
        · exact Or.inl x
        · exact Or.inr (Or.inl x)
      · rcases hq.2 3 3 d with x|x <;> exact Or.inr (Or.inr x)
    have bound : q≤199 := by rcases sel with d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
    have tab2 : ∀ i : Fin 200,1<i.val → i.val%8=1 → ¬(i.val∣5 ∨ i.val∣199 ∨ i.val∣3) := by decide +kernel
    exact tab2 ⟨q,by omega⟩ qp res sel
  · have mod169:=terminal_residue (Nat.dvd_mul_right 169 q) hit (by decide : 0<364) (by decide +kernel)
    change ((A214791PrimePowers.state 169 ((169*q-7)%364)).1+8)%169=0 at mod169
    rw [show (169*q-7)%364=(169*(q%28)-7)%364 by omega] at mod169
    have tab : ∀ i : Fin 28,i.val%2=1 → ((A214791PrimePowers.state 169 ((169*i.val-7)%364)).1+8)%169=0 → i.val=27 := by decide +kernel
    have res : q%28=27 := tab ⟨q%28,Nat.mod_lt _ (by decide)⟩ (by change q%28%2=1;omega) mod169
    have three : q%4=3 := by omega
    have cases:=minus_terminal (c:=169) (by decide) (by decide) qp hqhit
    rcases opts with five|split|inert
    · have bd:=Nat.le_of_dvd (by decide : 0<5) five;omega
    · have z:=cases.1 split;rw [←fib_power] at z
      rw [show (power (169-7)).2+8=64776804192*49555652667603397244917 by decide +kernel] at z
      rcases hq.2 _ _ z with small|large
      · change q∣2^5*3^4*83*211*1427 at small
        have primePow (x k : Nat) (d:q∣x^k) : q∣x := by
          induction k with
          | zero => exact False.elim (by have :=Nat.dvd_one.mp d;omega)
          | succ k ih =>
            rw [Nat.pow_succ] at d;rcases hq.2 _ _ d with dx|dx
            · exact ih dx
            · exact dx
        have factors : q∣2 ∨ q∣3 ∨ q∣83 ∨ q∣211 ∨ q∣1427 := by
          rcases hq.2 _ _ small with u|v
          · rcases hq.2 _ _ u with u|v
            · rcases hq.2 _ _ u with u|v
              · rcases hq.2 _ _ u with u|v
                · exact Or.inl (primePow 2 5 u)
                · exact Or.inr (Or.inl (primePow 3 4 v))
              · exact Or.inr (Or.inr (Or.inl v))
            · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr v)))
        have bd : q≤1427 := by rcases factors with d|d|d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
        have only : ∀ i : Fin 1428, i.val%28=27 → (i.val∣2 ∨ i.val∣3 ∨ i.val∣83 ∨ i.val∣211 ∨ i.val∣1427) → i.val=83 ∨ i.val=1427 := by decide +kernel
        have eq:=only ⟨q,by omega⟩ res factors;change q=83 ∨ q=1427 at eq
        rcases eq with h|h <;> subst q
        · exact inert83 split
        · exact inert1427 split
      · exact root_obstruction (x:=14305491317748295309159) hq three (by decide +kernel) large

    · have z:=cases.2 inert;rw [←fib_power] at z
      rw [show (power (169+7)).2+8=2706074082469569338358691163510069165 by decide +kernel] at z
      exact root_obstruction (x:=1047719875027619403942473736537962137) hq three (by decide +kernel) z

end A214791TwicePrime
#print axioms A214791TwicePrime.minus_square_cofactor
