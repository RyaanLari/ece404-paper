import ECE404
import Lean

/-! Check the dependencies of the main results, including dependencies
    used in intermediate proofs. Fail if an admitted proof or any axiom
    outside the standard three occurs in this set. -/
open Lean

run_cmd do
  let claims := #[
    ``ECE404.prefix_uniform,
    ``ECE404.suffix_normalized,
    ``ECE404.row_gram,
    ``ECE404.Complement.phase_complement,
    ``ECE404.Complement.sign_complement,
    ``ECE404.Complement.sign_complement38,
    ``ECE404.Tail.total,
    ``ECE404.Tail.two_strings,
    ``ECE404.Tail.graph_tail,
    ``ECE404.Tail.accurate38,
    ``ECE404.Tail.cannot_skip,
    ``ECE404.Cut.crossing_parity,
    ``ECE404.Cut.recover_pattern,
    ``ECE404.Cut.cut18_injective,
    ``ECE404.Split.joined_left,
    ``ECE404.Split.joined_right,
    ``ECE404.Split.factor_sign,
    ``ECE404.Walsh.words_nodup,
    ``ECE404.Walsh.mem_words,
    ``ECE404.Walsh.orth,
    ``ECE404.Dot.cauchy,
    ``ECE404.Dot.form_bound,
    ``ECE404.Weights.weight_sq,
    ``ECE404.Cancellation.normalization,
    ``ECE404.Cancellation.certifies_zero,
    ``ECE404.Sampling.succeeds_iff_six,
    ``ECE404.Sampling.balanced_count,
    ``ECE404.Sampling.success_probability_bound,
    ``ECE404.Cancellation.sample_ceiling,
    ``ECE404.tail_at_one_in_a_thousand,
    ``ECE404.zero_at_three_tenths,
    ``ECE404.balanced_probability_rounding,
    ``ECE404.all_orders_rounding,
    ``ECE404.chain_order_rounding]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in claims do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected dependency {dep} in {name}"
    logInfo m!"{name} uses {deps.toList}"
  logInfo m!"PASS  Checked axiom dependencies of {claims.size} results."

-- Separate data check. Read the file on every audit, even with a cached build.
-- List comparison preserves duplicates. Only line endings are normalized.
run_cmd do
  let raw ← IO.FS.readFile "../verification/graph38.txt"
  let pairs := ECE404.Complement.edges38.map fun (a,b) => (min a b, max a b)
  let sorted := pairs.mergeSort fun (a,b) (c,d) => decide (38*a+b ≤ 38*c+d)
  let lines := sorted.map fun (a,b) => s!"{a} {b}"
  let expected := "38 342 13 2\n" ++ String.intercalate "\n" lines ++ "\n"
  unless raw.replace "\r\n" "\n" == expected do
    throwError "The graph header or sorted edge list differs from the 38-site Lean instance."
  logInfo "PASS  The header and 342 undirected edges match verification/graph38.txt."
