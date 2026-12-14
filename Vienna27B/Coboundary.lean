module

public import Vienna27B.Coefficient

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Vienna27B

def allTriple {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, g i j k

def upperTriple {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ) : ℝ :=
  allTriple fun i j k => if i < j ∧ j < k then g i j k else 0

def upperPair {d : ℕ} (g : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, if i < j then g i j else 0

theorem allTriple_swap₁₂ {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ) :
    allTriple (fun i j k => g j i k) = allTriple g := by unfold allTriple; rw [Finset.sum_comm]

theorem allTriple_swap₂₃ {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ) :
    allTriple (fun i j k => g i k j) = allTriple g := by
  unfold allTriple
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem allTriple_rotate {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ) :
    allTriple (fun i j k => g k i j) = allTriple g := by
  calc
    _ = allTriple (fun i j k => g j i k) := allTriple_swap₂₃ _
    _ = _ := allTriple_swap₁₂ _

theorem allTriple_rotate' {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ) :
    allTriple (fun i j k => g j k i) = allTriple g := by
  symm
  exact allTriple_rotate (fun i j k => g j k i)

private theorem allTriple_add {d : ℕ} (g h : Fin d → Fin d → Fin d → ℝ) :
    allTriple (fun i j k => g i j k + h i j k) = allTriple g + allTriple h := by
  unfold allTriple
  simp only [Finset.sum_add_distrib]

/-- Count the six orderings of unequal triples, without imposing distinctness
in the ambient sums. -/
theorem allTriple_eq_six_upper {d : ℕ} (g : Fin d → Fin d → Fin d → ℝ)
    (h₁ : ∀ i j k, g j i k = g i j k) (h₂ : ∀ i j k, g i k j = g i j k)
    (hz : ∀ i k, g i i k = 0) :
    allTriple g = 6 * upperTriple g := by
  have h := sum_pair_split (fun i j => ∑ k : Fin d, g i j k)
    (fun i j => Finset.sum_congr rfl (fun _ _ => h₁ j i _)) (fun i => by simp [hz])
  change allTriple g = 2 * _ at h
  have he : (∑ i : Fin d, ∑ j : Fin d, if i < j then ∑ k : Fin d, g i j k else 0) =
      allTriple (fun i j k => if i < j then g i j k else 0) := by
    unfold allTriple
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij]
  rw [he] at h
  have hsplit :
      allTriple (fun i j k => if i < j then g i j k else 0) =
        upperTriple g +
          allTriple (fun i j k => if i < k ∧ k < j then g i j k else 0) +
          allTriple (fun i j k => if k < i ∧ i < j then g i j k else 0) := by
    unfold upperTriple
    rw [← allTriple_add, ← allTriple_add]
    unfold allTriple
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hij : i < j
    · rcases lt_trichotomy k i with hki | rfl | hik
      · simp [hij, hki, not_lt_of_gt hki, not_lt_of_ge (hki.le.trans hij.le)]
      · have hzero : g k j k = 0 := by rw [h₂, hz]
        simp [hij, hzero, not_lt_of_ge hij.le]
      · rcases lt_trichotomy k j with hkj | rfl | hjk
        · simp [hij, hik, hkj, not_lt_of_gt hkj, not_lt_of_gt hik]
        · have hzero : g i k k = 0 := by rw [h₁ k i k, h₂ k k i, hz]
          simp [hij, hzero, not_lt_of_ge hij.le]
        · simp [hij, hik, hjk, not_lt_of_gt hik, not_lt_of_gt hjk]
    · have hno : ¬ (i < k ∧ k < j) := fun hh => hij (hh.1.trans hh.2)
      simp [hij, hno]
  have hswap : allTriple (fun i j k => if i < k ∧ k < j then g i j k else 0) = upperTriple g := by
    unfold upperTriple
    rw [← allTriple_swap₂₃ (fun i j k => if i < j ∧ j < k then g i j k else 0)]
    simp only [h₂]
  have hrotate : allTriple (fun i j k => if k < i ∧ i < j then g i j k else 0) = upperTriple g := by
    unfold upperTriple
    rw [← allTriple_rotate (fun i j k => if i < j ∧ j < k then g i j k else 0)]
    congr 1
    funext i j k
    rw [h₁ i k j, h₂ i j k]
  rw [h, hsplit, hswap, hrotate]
  ring

def edgeCurl {d : ℕ} (t : Fin d → Fin d → ℝ) (i j k : Fin d) : ℝ :=
  t i j + t j k - t i k

private theorem curl_rotate {d : ℕ} (t : Fin d → Fin d → ℝ) (ht : ∀ i j, t j i = -t i j)
    (i j k : Fin d) : edgeCurl t k i j = edgeCurl t i j k := by
  unfold edgeCurl
  rw [ht i k, ht j k]
  ring

private theorem curl_swap₁₂ {d : ℕ} (t : Fin d → Fin d → ℝ) (ht : ∀ i j, t j i = -t i j)
    (i j k : Fin d) : edgeCurl t j i k = -edgeCurl t i j k := by
  unfold edgeCurl
  rw [ht i j]
  ring

private theorem curl_swap₂₃ {d : ℕ} (t : Fin d → Fin d → ℝ) (ht : ∀ i j, t j i = -t i j)
    (i j k : Fin d) : edgeCurl t i k j = -edgeCurl t i j k := by
  unfold edgeCurl
  rw [ht j k]
  ring

private theorem skew_diagonal {d : ℕ} (t : Fin d → Fin d → ℝ) (ht : ∀ i j, t j i = -t i j)
    (i : Fin d) : t i i = 0 := by linarith [ht i i]

theorem edgeCurl_sum_right {d : ℕ} (t : Fin d → Fin d → ℝ)
    (hrow : ∀ i, ∑ j : Fin d, t i j = 0) (i j : Fin d) :
    ∑ k : Fin d, edgeCurl t i j k = (d : ℝ) * t i j := by
  simp [edgeCurl, Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow, nsmul_eq_mul]

/-- The exact coefficient-curl assembly identity in the upper triangle. -/
theorem upperCurl_pairing {d : ℕ} (t f : Fin d → Fin d → ℝ)
    (ht : ∀ i j, t j i = -t i j) (hf : ∀ i j, f j i = -f i j)
    (hrow : ∀ i, ∑ j : Fin d, t i j = 0) :
    upperTriple (fun i j k => edgeCurl t i j k * edgeCurl f i j k) =
      (d : ℝ) * upperPair (fun i j => t i j * f i j) := by
  let g (i j k : Fin d) := edgeCurl t i j k * edgeCurl f i j k
  have hg : allTriple g = 6 * upperTriple g := by
    apply allTriple_eq_six_upper
    · intro i j k
      unfold g
      rw [curl_swap₁₂ t ht i j k, curl_swap₁₂ f hf i j k, neg_mul_neg]
    · intro i j k
      unfold g
      rw [curl_swap₂₃ t ht i j k, curl_swap₂₃ f hf i j k, neg_mul_neg]
    · intro i k
      simp [g, edgeCurl, skew_diagonal t ht]
  let h (i j k : Fin d) := edgeCurl t i j k * f i j
  have he : allTriple g = 3 * allTriple h := by
    have hh₁ : allTriple (fun i j k => edgeCurl t i j k * f j k) = allTriple h := by
      rw [← allTriple_rotate' h]
      congr 1
      funext i j k
      simp only [h, curl_rotate t ht j k i]
    have hh₂ : allTriple (fun i j k => edgeCurl t i j k * f k i) = allTriple h := by
      rw [← allTriple_rotate h]
      congr 1
      funext i j k
      simp only [h, curl_rotate t ht i j k]
    have hpoint (i j k : Fin d) : g i j k =
        (edgeCurl t i j k * f i j + edgeCurl t i j k * f j k) +
          edgeCurl t i j k * f k i := by
      unfold g
      rw [hf i k]
      unfold edgeCurl
      ring
    have hp' : g = fun i j k =>
        (edgeCurl t i j k * f i j + edgeCurl t i j k * f j k) +
          edgeCurl t i j k * f k i := funext fun i => funext fun j => funext (hpoint i j)
    rw [hp', allTriple_add, allTriple_add, hh₁, hh₂]
    change allTriple h + allTriple h + allTriple h = _
    ring
  have hp : allTriple h = (d : ℝ) * (∑ i : Fin d, ∑ j : Fin d, t i j * f i j) := by
    unfold allTriple h
    simp_rw [← Finset.sum_mul, edgeCurl_sum_right t hrow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs := sum_pair_split (fun i j => t i j * f i j)
    (fun i j => by rw [ht, hf, neg_mul_neg])
    (fun i => by rw [skew_diagonal t ht, zero_mul])
  rw [he, hp, hs] at hg
  change _ = (d : ℝ) * _
  change (3 * ((d : ℝ) * (2 * upperPair (fun i j => t i j * f i j)))) = 6 * upperTriple g at hg
  linarith


def curlIncidence {d : ℕ} (t : Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∑ k : Fin d, |edgeCurl t i j k|

/-- Converting the triangle losses into incident-edge losses is exact. -/
theorem upperCurl_weighted_incidence {d : ℕ} (t p : Fin d → Fin d → ℝ)
    (ht : ∀ i j, t j i = -t i j) (hp : ∀ i j, p j i = p i j) :
    upperTriple (fun i j k => |edgeCurl t i j k| * (p i j + p j k + p i k)) =
      upperPair (fun i j => curlIncidence t i j * p i j) := by
  let g (i j k : Fin d) := |edgeCurl t i j k| * (p i j + p j k + p i k)
  have hg : allTriple g = 6 * upperTriple g := by
    apply allTriple_eq_six_upper
    · intro i j k
      unfold g
      rw [curl_swap₁₂ t ht i j k, abs_neg, hp i j]
      ring
    · intro i j k
      unfold g
      rw [curl_swap₂₃ t ht i j k, abs_neg, hp j k]
      ring
    · intro i k
      simp [g, edgeCurl, skew_diagonal t ht]
  let h (i j k : Fin d) := |edgeCurl t i j k| * p i j
  have he : allTriple g = 3 * allTriple h := by
    have hh₁ : allTriple (fun i j k => |edgeCurl t i j k| * p j k) = allTriple h := by
      rw [← allTriple_rotate' h]
      congr 1
      funext i j k
      simp only [h, curl_rotate t ht j k i]
    have hh₂ : allTriple (fun i j k => |edgeCurl t i j k| * p i k) = allTriple h := by
      rw [← allTriple_rotate h]
      congr 1
      funext i j k
      simp only [h, curl_rotate t ht i j k]
      rw [hp i k]
    have hp' : g = fun i j k =>
        (|edgeCurl t i j k| * p i j + |edgeCurl t i j k| * p j k) +
          |edgeCurl t i j k| * p i k := by
      funext i j k
      unfold g
      ring
    rw [hp', allTriple_add, allTriple_add, hh₁, hh₂]
    change allTriple h + allTriple h + allTriple h = _
    ring
  have hp' : allTriple h = (∑ i : Fin d, ∑ j : Fin d, curlIncidence t i j * p i j) := by
    unfold allTriple h curlIncidence
    simp_rw [← Finset.sum_mul]
  have hs := sum_pair_split (fun i j => curlIncidence t i j * p i j)
    (fun i j => by unfold curlIncidence; simp_rw [curl_swap₁₂ t ht i j, abs_neg]; rw [hp i j])
    (fun i => by simp [curlIncidence, edgeCurl, skew_diagonal t ht])
  rw [he, hp', hs] at hg
  change 3 * (2 * upperPair _) = 6 * upperTriple g at hg
  linarith

theorem upperTriple_mono {d : ℕ} {f g : Fin d → Fin d → Fin d → ℝ}
    (h : ∀ i j k, i < j → j < k → f i j k ≤ g i j k) :
    upperTriple f ≤ upperTriple g := by
  unfold upperTriple allTriple
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : i < j ∧ j < k
  · simpa [hk] using h i j k hk.1 hk.2
  · simp [hk]

theorem upperTriple_add {d : ℕ} (f g : Fin d → Fin d → Fin d → ℝ) :
    upperTriple (fun i j k => f i j k + g i j k) = upperTriple f + upperTriple g := by
  unfold upperTriple
  simp only [ite_add_zero, ← allTriple_add]

theorem upperTriple_smul {d : ℕ} (r : ℝ) (f : Fin d → Fin d → Fin d → ℝ) :
    upperTriple (fun i j k => r * f i j k) = r * upperTriple f := by
  unfold upperTriple allTriple
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]

theorem upperTriple_abs_le {d : ℕ} (f : Fin d → Fin d → Fin d → ℝ) :
    |upperTriple f| ≤ upperTriple (fun i j k => |f i j k|) := by
  unfold upperTriple allTriple
  calc
    _ ≤ ∑ i : Fin d, |∑ j : Fin d, ∑ k : Fin d,
        if i < j ∧ j < k then f i j k else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_ite, abs_zero])

/-- If the imaginary edge correlations have the local triangle estimate, the
skew pairing incurs at most four incident-weighted costs per edge. -/
theorem curl_triangle_global {d : ℕ} (t f p : Fin d → Fin d → ℝ)
    (ht : ∀ i j, t j i = -t i j) (hf : ∀ i j, f j i = -f i j)
    (hrow : ∀ i, ∑ j : Fin d, t i j = 0) (hp : ∀ i j, p j i = p i j)
    (htriangle : ∀ i j k, i < j → j < k →
      |edgeCurl f i j k| ≤ 4 * (p i j + p j k + p i k)) :
    |(d : ℝ) * upperPair (fun i j => t i j * f i j)| ≤
      4 * upperPair (fun i j => curlIncidence t i j * p i j) := by
  rw [← upperCurl_pairing t f ht hf hrow]
  apply (upperTriple_abs_le _).trans
  rw [← upperCurl_weighted_incidence t p ht hp, ← upperTriple_smul]
  apply upperTriple_mono
  intro i j k hij hjk
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (htriangle i j k hij hjk) (abs_nonneg _)


theorem upperPair_add {d : ℕ} (f g : Fin d → Fin d → ℝ) :
    upperPair (fun i j => f i j + g i j) = upperPair f + upperPair g := by
  unfold upperPair
  simp only [← Finset.sum_add_distrib, ite_add_zero]

theorem upperPair_sub {d : ℕ} (f g : Fin d → Fin d → ℝ) :
    upperPair (fun i j => f i j - g i j) = upperPair f - upperPair g := by
  unfold upperPair
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

theorem upperPair_smul {d : ℕ} (r : ℝ) (f : Fin d → Fin d → ℝ) :
    upperPair (fun i j => r * f i j) = r * upperPair f := by
  unfold upperPair
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]

theorem upperPair_mono {d : ℕ} {f g : Fin d → Fin d → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : upperPair f ≤ upperPair g := by
  unfold upperPair
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : i < j
  · simpa [hj] using h i j hj
  · simp [hj]

def cyclicSkew {d : ℕ} [NeZero d] (e : Fin d → ℝ) (i j : Fin d) : ℝ :=
  e (i-j) - e (j-i)

theorem cyclicSkew_anti {d : ℕ} [NeZero d] (e : Fin d → ℝ) (i j : Fin d) :
    cyclicSkew e j i = -cyclicSkew e i j := by unfold cyclicSkew; ring

theorem cyclicSkew_row_zero {d : ℕ} [NeZero d] (e : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin d, cyclicSkew e i j = 0 := by
  unfold cyclicSkew
  rw [Finset.sum_sub_distrib]
  have h₁ : (∑ j : Fin d, e (i-j)) = ∑ j : Fin d, e j :=
    Equiv.sum_comp (Equiv.subLeft i) e
  have h₂ : (∑ j : Fin d, e (j-i)) = ∑ j : Fin d, e j :=
    Equiv.sum_comp (Equiv.subRight i) e
  rw [h₁, h₂, sub_self]

/-- The symmetric extension of the upper-triangle costs. -/
def symmetricCost {n d : ℕ} (P : Strategy n d) (i j : Fin d) : ℝ :=
  if i < j then correlationCost P i j else correlationCost P j i

theorem symmetricCost_symm {n d : ℕ} (P : Strategy n d) (i j : Fin d) :
    symmetricCost P j i = symmetricCost P i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symmetricCost, h, not_lt_of_gt h]
  · rfl
  · simp [symmetricCost, h, not_lt_of_gt h]

/-- The two complementary coefficients of a finite partition loss. -/
def weightedFiniteLoss {n d : ℕ} [NeZero d] (P : Strategy n d) (w : Fin d → ℝ) : ℝ :=
  upperPair fun j k => w (k-j) * (1 - (normalizedCorrelation P j k).re) +
    w (j-k) * (normalizedCorrelation P j k).im

theorem weightedFiniteLoss_split {n d : ℕ} [NeZero d] (P : Strategy n d)
    (e s : Fin d → ℝ) (hs : ∀ j k : Fin d, s (j-k) = s (k-j)) :
    weightedFiniteLoss P (fun x => e x + s x) =
        2 * upperPair (fun j k => (e (k-j) + s (k-j)) * correlationCost P j k) +
        upperPair (fun j k => cyclicSkew e j k * (normalizedCorrelation P j k).im) := by
  unfold weightedFiniteLoss
  rw [← upperPair_smul, ← upperPair_add]
  congr 1
  funext i j
  dsimp only
  rw [hs i j]
  unfold correlationCost cyclicSkew
  ring

theorem actual_cyclicSkew_triangle {n d : ℕ} [NeZero d] (hn : 0 < n)
    (P : Strategy n d) (e : Fin d → ℝ) :
    |(d : ℝ) * upperPair (fun j k => cyclicSkew e j k * (normalizedCorrelation P j k).im)| ≤
      4 * upperPair (fun j k => curlIncidence (cyclicSkew e) j k * correlationCost P j k) := by
  have h := curl_triangle_global (cyclicSkew e) (fun j k => (normalizedCorrelation P j k).im)
    (symmetricCost P) (cyclicSkew_anti e)
    (fun j k => by rw [normalizedCorrelation_swap]; simp)
    (cyclicSkew_row_zero e) (symmetricCost_symm P) (fun i j k hij hjk => by
      simpa [edgeCurl, symmetricCost, hij, hjk, hij.trans hjk, Complex.sub_im, Complex.add_im]
        using transport_triangle hn P i j k)
  convert h using 2
  unfold upperPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j <;> simp [hij, symmetricCost]

/-- The finite combinatorial step: lower bounds on the partition
coefficients after charging every incident triangle imply the uniform gap
estimate. The analytic partition comparison is the only premise relating
the chosen weights to the gap. -/
theorem uniform_cost_of_partition_margin {n d : ℕ} [NeZero d] (hn : 0 < n)
    (P : Strategy n d) (e s : Fin d → ℝ)
    (hs : ∀ j k : Fin d, s (j-k) = s (k-j))
    (hPartition : weightedFiniteLoss P (fun x => e x + s x) / (2 * (d : ℝ)^2) ≤ scaledBellGap P)
    (hMargin : ∀ j k : Fin d, j < k →
      1 / (8 * ((d : ℝ)+1)) ≤ e (k-j) + s (k-j) - 2 / (d : ℝ) * curlIncidence (cyclicSkew e) j k) :
    (1 / (8 * (d : ℝ)^2 * (d + 1))) *
      (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤ scaledBellGap P := by
  let f (j k : Fin d) := (normalizedCorrelation P j k).im
  let t := cyclicSkew e
  let p := correlationCost P
  let w (j k : Fin d) := curlIncidence t j k
  let r (j k : Fin d) := e (k-j) + s (k-j)
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have htri := actual_cyclicSkew_triangle hn P e
  change |(d : ℝ) * upperPair (fun j k => t j k * f j k)| ≤
    4 * upperPair (fun j k => w j k * p j k) at htri
  have htri' : -((4 : ℝ) / d * upperPair (fun j k => w j k * p j k)) ≤
      upperPair (fun j k => t j k * f j k) := by
    rw [show -(4 / (d : ℝ) * upperPair (fun j k => w j k * p j k)) =
      (-4 * upperPair (fun j k => w j k * p j k)) / (d : ℝ) by ring]
    apply (div_le_iff₀ hd).2
    linarith [(abs_le.mp htri).1]
  have hL := weightedFiniteLoss_split P e s hs
  change weightedFiniteLoss P (fun x => e x + s x) =
    2 * upperPair (fun j k => r j k * p j k) + upperPair (fun j k => t j k * f j k) at hL
  have hW :
      2 * upperPair (fun j k => (r j k - 2 / (d : ℝ) * w j k) * p j k) ≤
      weightedFiniteLoss P (fun x => e x + s x) := by
    have he : upperPair (fun j k => (r j k - 2 / (d : ℝ) * w j k) * p j k) =
        upperPair (fun j k => r j k * p j k) - 2 / (d : ℝ) * upperPair (fun j k => w j k * p j k) := by
      simp only [sub_mul, mul_assoc, upperPair_sub, upperPair_smul]
    rw [he, hL]
    rw [show 2 * (upperPair (fun j k => r j k * p j k) -
      2 / (d : ℝ) * upperPair (fun j k => w j k * p j k)) =
      2 * upperPair (fun j k => r j k * p j k) +
        -(4 / (d : ℝ) * upperPair (fun j k => w j k * p j k)) by ring]
    exact add_le_add_right htri' _
  have hl : (1 / (8 * ((d : ℝ)+1))) * upperPair p ≤
      upperPair (fun j k => (r j k - 2 / (d : ℝ) * w j k) * p j k) := by
    rw [← upperPair_smul]
    apply upperPair_mono
    intro j k h
    exact mul_le_mul_of_nonneg_right (hMargin j k h) (correlationCost_nonneg hn P j k)
  have hfinal := (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)).trans hW
  change _ * upperPair p ≤ _
  calc
    _ = 2 * (1 / (8 * ((d : ℝ)+1)) * upperPair p) / (2 * (d : ℝ)^2) := by
      have hdp : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right hfinal (by positivity)).trans hPartition


/-- Direct incidence bound from the maximum coefficient error. The two
coincident third vertices contribute exactly zero. -/
theorem cyclicSkew_incidence_upper {d : ℕ} [NeZero d] (e : Fin d → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ x : Fin d, x ≠ 0 → |e x| ≤ b)
    {i j : Fin d} (hij : i ≠ j) :
    curlIncidence (cyclicSkew e) i j ≤ 6 * ((d-2 : ℕ) : ℝ) * b := by
  let t := cyclicSkew e
  have hb2 (i j : Fin d) : |t i j| ≤ 2*b := by
    by_cases h : i = j
    · subst j
      simp only [t, cyclicSkew, sub_self, abs_zero]
      linarith
    · unfold t cyclicSkew
      have h₁ := he (i-j) (sub_ne_zero.mpr h)
      have h₂ := he (j-i) (sub_ne_zero.mpr (Ne.symm h))
      linarith [abs_sub (e (i-j)) (e (j-i))]
  have ht : ∀ l : Fin d, |edgeCurl t i j l| ≤ 6*b := by
    intro l
    unfold edgeCurl
    linarith [abs_add_le (t i j) (t j l), abs_sub (t i j + t j l) (t i l),
      hb2 i j, hb2 j l, hb2 i l]
  have hz₁ : |edgeCurl t i j i| = 0 := by
    unfold edgeCurl t
    rw [cyclicSkew_anti e i j, skew_diagonal (cyclicSkew e) (cyclicSkew_anti e), add_neg_cancel, sub_zero, abs_zero]
  have hz₂ : |edgeCurl t i j j| = 0 := by
    unfold edgeCurl
    rw [skew_diagonal t (cyclicSkew_anti e), add_zero, sub_self, abs_zero]
  unfold curlIncidence
  have hi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ hi, hz₁, add_zero,
    ← Finset.sum_erase_add _ _ hj, hz₂, add_zero]
  calc
    _ ≤ ∑ l ∈ ((Finset.univ : Finset (Fin d)).erase i).erase j, 6*b :=
      Finset.sum_le_sum (fun l _ => ht l)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNat : d-1-1 = d-2 := by omega
      rw [hNat]
      ring

/-- Direct large-dimension coefficient closure for the actual cyclic array. -/
theorem cyclicSkew_large_margin {d : ℕ} [NeZero d] (hd : 96 ≤ d) (e s : Fin d → ℝ)
    (he : ∀ x : Fin d, x ≠ 0 → |e x| ≤ 45/(32*((d : ℝ)+1)*((d : ℝ)+2)))
    (hs : ∀ x : Fin d, x ≠ 0 → 1/(3*((d : ℝ)+1)) ≤ s x)
    (i j : Fin d) (hij : i < j) :
    1 / (8 * ((d : ℝ)+1)) ≤ e (j-i) + s (j-i) -
      2 / (d : ℝ) * curlIncidence (cyclicSkew e) i j := by
  let b : ℝ := 45/(32*((d : ℝ)+1)*((d : ℝ)+2))
  let M := e (j-i) + s (j-i) - 2 / (d : ℝ) * curlIncidence (cyclicSkew e) i j
  have hd' : (96 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hp₁ : 0 < (d : ℝ)+1 := by linarith
  have hp₂ : 0 < (d : ℝ)+2 := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hk := sub_ne_zero.mpr hij.ne.symm
  have h0 : -(b : ℝ) ≤ e (j-i) := by linarith [neg_abs_le (e (j-i)), he (j-i) hk]
  have h₁ := cyclicSkew_incidence_upper e hb he hij.ne
  rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat] at h₁
  have h₃ : 2 * curlIncidence (cyclicSkew e) i j / (d : ℝ) ≤ 12*b := by
    apply (div_le_iff₀ hp).2
    nlinarith
  have h₄ : ((d : ℝ)+1) * b = 45/(32*((d : ℝ)+2)) := by
    dsimp [b]
    field_simp
  have h₅ : 45/(32*((d : ℝ)+2)) ≤ 45/(32*98) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hL : 1/(3*((d : ℝ)+1)) - 13*b ≤ M := by
    dsimp [M]
    rw [show 2 / (d : ℝ) * curlIncidence (cyclicSkew e) i j =
      2 * curlIncidence (cyclicSkew e) i j / (d : ℝ) by ring]
    linarith [hs (j-i) hk]
  have hL' := mul_le_mul_of_nonneg_left hL hp₁.le
  rw [mul_sub, show ((d : ℝ)+1) * (1/(3*((d : ℝ)+1))) = 1/3 by field_simp,
    show ((d : ℝ)+1) * (13*b) = 13 * (((d : ℝ)+1)*b) by ring, h₄] at hL'
  change _ ≤ M
  apply (div_le_iff₀ (by positivity : 0 < 8*((d : ℝ)+1))).2
  nlinarith

end Vienna27B
