import Mathlib

/-! In seven dimensions the decaying radial exterior modes give a polynomial of
degree five after multiplying by the exponential and the fifth power of radius.
We certify an exact incompatibility between its coefficients and the fourth,
fifth and sixth order boundary data of the prescribed Gaussian. The accompanying
manuscript derives the three necessary equations from the potential. -/
namespace GaussianBallSeven

private def equation1 (s t : ℝ) : ℝ :=
  s*((720 + s*((1800 + s*((1200 + s*((300 + s*((30 + s*(1))))))))))) + t*(
      (-1800 + s*((-3600 + s*((-1800 + s*((-300 + s*(-15)))))))) + t*(
      (900 + s*((450 + s*(45)))) + t*(
      -15)))

private def equation2 (s t : ℝ) : ℝ :=
  s*((720 + s*((1500 + s*((900 + s*((225 + s*((25 + s*(1))))))))))) + t*(
      (-1380 + s*((-2100 + s*((-750 + s*((-50 + s*((10 + s*(1)))))))))) + t*(
      (75 + s*((-225 + s*((-105 + s*(-10)))))) + t*(
      (60 + s*(15)))))

private def equation3 (s t : ℝ) : ℝ :=
  s*((-7200 + s*((-17100 + s*((-14580 + s*((-4950 + s*((-450 + s*((90 + s*((20 + s*(1))))))))))))))) + t*(
      (11700 + s*((18900 + s*((7560 + s*(s*(s*((210 + s*((50 + s*(3)))))))))))) + t*(
      (7650 + s*((10710 + s*((3150 + s*(s*((15 + s*((30 + s*(3))))))))))) + t*(
      (-1980 + s*((-1050 + s*((-660 + s*((-195 + s*((-10 + s*(1)))))))))) + t*(
      (-240 + s*((-180 + s*((-75 + s*(-10)))))) + t*(
      (60 + s*(15)))))))

private def multiplier1 (s t : ℝ) : ℝ :=
  (-3444525000 + s*((116898436575 + s*((353617106625 + s*((390832437600 + s*((223534671525 + s*((74628734625 + s*((15078905295 + s*((1759289250 + s*((83138505 + s*((-6254380 + s*((-1239875 + s*((-78197 + s*(-1890)))))))))))))))))))))))) + t*(
      (-238877785800 + s*((-557209480275 + s*((-475709790150 + s*((-195641932725 + s*((-39616854150 + s*((-2560168680 + s*((456069930 + s*((101436005 + s*((5995120 + s*((-255920 + s*((-49847 + s*(-1890)))))))))))))))))))))) + t*(
      (9047564100 + s*((-34471404000 + s*((-50488641675 + s*((-25400432100 + s*((-6135828450 + s*((-720581895 + s*((-22673275 + s*((4090510 + s*((507920 + s*(18900)))))))))))))))))) + t*(
      (10467282600 + s*((10557012150 + s*((3962205000 + s*((673302750 + s*((41847300 + s*((-2572995 + s*((-577605 + s*(-28350)))))))))))))) + t*(
      (150160500 + s*((75704625 + s*((10193625 + s*(163125))))))))))

private def multiplier2 (s t : ℝ) : ℝ :=
  (10359090000 + s*((-98289277200 + s*((-383974782750 + s*((-471676693725 + s*((-285274385550 + s*((-97299582525 + s*((-19505095020 + s*((-2191684575 + s*((-91521105 + s*((8857260 + s*((1511005 + s*((87192 + s*(1890)))))))))))))))))))))))) + t*(
      (318092049000 + s*((885686253525 + s*((889863645600 + s*((445047102450 + s*((122924700450 + s*((18813566925 + s*((1311165870 + s*((-35513970 + s*((-14403090 + s*((-1084190 + s*(-29260)))))))))))))))))))) + t*(
      (-147636870750 + s*((-194862233925 + s*((-99864908100 + s*((-25304882850 + s*((-3240929475 + s*((-150637725 + s*((10833585 + s*((1667220 + s*((57420 + s*(-455))))))))))))))))))))

private def multiplier3 (s t : ℝ) : ℝ :=
  (691456500 + s*((1515719250 + s*((1432674900 + s*((754906725 + s*((248998725 + s*((54050100 + s*((7565625 + s*((632595 + s*((27630 + s*(455)))))))))))))))))) + t*(
      (514573650 + s*((399621375 + s*((133537500 + s*((17936250 + s*((-1096800 + s*((-464205 + s*(-28350)))))))))))) + t*(
      (37540125 + s*((9541125 + s*(163125))))))

/-- A polynomial identity in the boundary parameters forces radius squared zero. -/
theorem jets_impossible (s t : ℝ) (ht : 0 < t)
    (h₁ : equation1 s t = 0) (h₂ : equation2 s t = 0) (h₃ : equation3 s t = 0) : False := by
  have id : (-5358150000:ℝ)*t = multiplier1 s t*equation1 s t + multiplier2 s t*equation2 s t + multiplier3 s t*equation3 s t := by
    unfold multiplier1 multiplier2 multiplier3 equation1 equation2 equation3
    ring
  rw [h₁,h₂,h₃] at id
  linarith

/-- 120 times the coefficient of w^0 in the fifth Taylor polynomial centered at w=1. -/
def translated0 (s t : ℝ) : ℝ :=
  s*((-120 + s*((-240 + s*((-120 + s*((-20 + s*(-1))))))))) + t*(
      (240 + s*((360 + s*((120 + s*(10)))))) + t*(
      (-60 + s*(-15))))

/-- 120 times the coefficient of w^1 in the fifth Taylor polynomial centered at w=1. -/
def translated1 (s t : ℝ) : ℝ :=
  s*((720 + s*((1380 + s*((660 + s*((105 + s*(5))))))))) + t*(
      (-1380 + s*((-1980 + s*((-630 + s*(-50)))))) + t*(
      (315 + s*(75))))

/-- 120 times the coefficient of w^2 in the fifth Taylor polynomial centered at w=1. -/
def translated2 (s t : ℝ) : ℝ :=
  s*((-1800 + s*((-3240 + s*((-1460 + s*((-220 + s*(-10))))))))) + t*(
      (3240 + s*((4380 + s*((1320 + s*(100)))))) + t*(
      (-660 + s*(-150))))

/-- 120 times the coefficient of w^3 in the fifth Taylor polynomial centered at w=1. -/
def translated3 (s t : ℝ) : ℝ :=
  s*((2400 + s*((3900 + s*((1620 + s*((230 + s*(10))))))))) + t*(
      (-3900 + s*((-4860 + s*((-1380 + s*(-100)))))) + t*(
      (690 + s*(150))))

/-- The sixth derivative of (1+v)^5 exp(sv-tv²/2) at v=0. -/
def sixth (s t : ℝ) : ℝ :=
  s*((720 + s*((1800 + s*((1200 + s*((300 + s*((30 + s*(1))))))))))) + t*(
      (-1800 + s*((-3600 + s*((-1800 + s*((-300 + s*(-15)))))))) + t*(
      (900 + s*((450 + s*(45)))) + t*(
      -15)))

/-- No real rate can satisfy the Gaussian boundary equations for a positive radius. -/
theorem no_matching_exterior (R rate : ℝ) (hR : 0 < R) :
    let t := R^2
    let s := R*(rate-R)
    let z := s+t
    ¬ (sixth s t = 0 ∧ translated1 s t = z*translated0 s t ∧
        3*z*translated2 s t-3*translated3 s t = z^3*translated0 s t) := by
  dsimp only
  rintro ⟨h₁,h₂,h₃⟩
  apply jets_impossible (R*(rate-R)) (R^2) (sq_pos_of_pos hR)
  · unfold equation1
    unfold sixth at h₁
    linear_combination (1/(1:ℝ))*h₁
  · unfold equation2
    unfold translated1 translated0 at h₂
    linear_combination (1/(1:ℝ))*h₂
  · unfold equation3
    unfold translated2 translated3 translated0 at h₃
    linear_combination (1/(1:ℝ))*h₃

end GaussianBallSeven

#print axioms GaussianBallSeven.jets_impossible
#print axioms GaussianBallSeven.no_matching_exterior
