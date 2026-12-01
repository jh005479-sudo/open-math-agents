import A362809ComponentProof

namespace A362809PublishedRange
open OMA.S_oeis_a362809 A362809Width A362809Block A362809Geometry Finset ArithmeticFunction

theorem transfer_bound (B : ℕ)
    (exclude : ∀ v, 0<v → v<B → v.Coprime 2310 → 2*sigma 1 v≠3*(v+1))
    (n : ℕ) (hn : 1 ≤ n) (hlim : n < 6*B)
    (harea : 3*(firstPart n).ncard=sigma 1 n) :
    ∀ k ∈ Icc 1 (rowLen n), (∀ j ∈ Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1 := by
  obtain ⟨a,q,hq,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  have hqpos : 0 < q := by obtain ⟨l,hl⟩ := hq; omega
  obtain ⟨u,v,huv,hu,hv,hd,hg⟩ := initial_block (2*2^a) q hqpos
  apply (width_iff a q hq).mpr
  intro p hp hpq
  by_contra! hsmall
  have hlu : p ∣ u := by
    rw [← huv] at hpq
    rcases hp.dvd_mul.mp hpq with h|h
    · exact h
    · have hg' := hg p hp h
      have h := Nat.mul_le_mul_left (2*2^a) hu
      simp only [Nat.mul_one] at h
      omega
  have hodd := Nat.odd_iff.mp (hq.of_dvd_nat hpq)
  have hleast := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hRp : p < 2*2^a := by omega
  have pu : p ≤ u := Nat.le_of_dvd hu hlu
  have hsu : 6 ≤ 2^a*u := Nat.mul_le_mul (by omega : 2 ≤ 2^a) (hp3.trans pu)
  have hRu : 11 ≤ 2*2^a*u := by rw [mul_assoc];omega
  have hc := coprime_2310_of_gap hRu hg
  have H := component_area a u v hu hv (huv ▸ hq) hd hg
  rw [← huv] at harea hlim
  rw [OMA.R_oeis_a362809_R1.sigma_gap hu (huv ▸ hq) hg] at harea
  have hσ := sigma_pos 1 (2^a*u) (by positivity)
  have eqn : 2*sigma 1 v=3*(v+1) := by
    apply Nat.eq_of_mul_eq_mul_left hσ
    nlinarith [H,harea]
  have low := Nat.mul_le_mul_right v hsu
  rw [←mul_assoc] at hlim
  exact exclude v hv (by omega) hc eqn

/-- The solutions recorded below the exhaustive bound in Alekseyev, section 5.2,
arXiv:2601.17832v2. The following implication deliberately takes completeness of
that external search as a hypothesis. -/
def reported : Finset ℕ := {15,207,1023,2975,19359,147455,1207359,5017599,2170814463,58946212863,1166333691001023,36472996363223648799}

theorem recorded_non_coprime (v : ℕ) (hv : v ∈ reported) : ¬v.Coprime 2310 := by
  have h : ∀ x ∈ reported, ¬x.Coprime 2310 := by decide +kernel
  exact h v hv

theorem published_range
    (complete_search : ∀ v : ℕ, 0<v → v<37*10^22 → 2*sigma 1 v=3*(v+1) → v ∈ reported)
    (n : ℕ) (hn : 1 ≤ n) (bound : n<222*10^22) (area : 3*(firstPart n).ncard=sigma 1 n) :
    ∀ k ∈ Icc 1 (rowLen n), (∀ j ∈ Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1 := by
  exact transfer_bound (37*10^22)
    (fun v hv hlim hc eqn => recorded_non_coprime v (complete_search v hv hlim eqn) hc)
    n hn (by simpa using bound) area

end A362809PublishedRange
