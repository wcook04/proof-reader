import JustRHLean

/-!
Paper 1, *An Arithmetic Criterion for the Riemann Hypothesis*. The checks below cover all
13 numbered theorems, propositions, lemmas and corollaries. Each guard checks the axioms
of the corresponding proof. The final theorem assumes Hypothesis 6.1 (`OneShiftArithmetic`).
-/

example : JustRH.OneShiftArithmetic → RiemannHypothesis := JustRH.arithmetic_rh

example (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 < J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      JustRH.FieldWindowAt ε J U q d := JustRH.field_window ε J hε hε' hJ

-- Lemma 2.1 (first inequality)
/-- info: 'JustRH.exponential_tail_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.exponential_tail_left

-- Lemma 2.1 (second inequality)
/-- info: 'JustRH.exponential_tail_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.exponential_tail_right

-- Lemma 2.2
/-- info: 'JustRH.cosine_blocks_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.cosine_blocks_int

-- Lemma 2.3
/-- info: 'JustRH.nearest_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.nearest_poles

-- Lemma 2.3 (last sentence)
/-- info: 'JustRH.nearest_poles_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.nearest_poles_ratio

-- Theorem 2.4
/-- info: 'JustRH.window_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.window_criterion

-- Corollary 2.5
/-- info: 'JustRH.rh_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.rh_criterion

-- Lemma 2.7
/-- info: 'JustRH.sparse_sampling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.sparse_sampling

-- Corollary 2.8
/-- info: 'JustRH.power_sampling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.power_sampling

-- Proposition 3.1
/-- info: 'JustRH.accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.accounting

-- Proposition 4.1
/-- info: 'JustRH.aux_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.aux_field

-- Proposition 4.2
/-- info: 'JustRH.field_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.field_window

-- Lemma 5.1
/-- info: 'JustRH.weight_count_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.weight_count_at

-- Proposition 5.2
/-- info: 'JustRH.one_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.one_shift

-- Theorem 6.2 (Hypothesis 6.1 is `JustRH.OneShiftArithmetic`)
/-- info: 'JustRH.arithmetic_rh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JustRH.arithmetic_rh
