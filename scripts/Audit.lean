module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Goodman1961/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Goodman1961 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in NetworkScience NetSciSampling; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all Goodman1961.Basic.Analysis.Series
import all Goodman1961.Basic.Combinatorics.Counting
import all Goodman1961.Basic.Probability.BernoulliSet
import all Goodman1961.Basic.Probability.BinomialCompleteness
import all Goodman1961.Basic.Probability.DiscreteCondDistrib
import all Goodman1961.Basic.Probability.UniformOn
import all Goodman1961.Basic.Probability.VarianceBounds
import all Goodman1961.Blocks
import all Goodman1961.Circular
import all Goodman1961.Constructions
import all Goodman1961.Defs
import all Goodman1961.Estimation
import all Goodman1961.External.Blackwell1947.RaoBlackwell
import all Goodman1961.External.HodgesLehmann1950.Jensen
import all Goodman1961.FixedSize
import all Goodman1961.General.Comparison
import all Goodman1961.General.Estimators
import all Goodman1961.General.Interviewed
import all Goodman1961.General.OtherRelationships
import all Goodman1961.General.OtherSizes
import all Goodman1961.General.TwoStages
import all Goodman1961.Introduction
import all Goodman1961.Multinomial
import all Goodman1961.Namers
import all Goodman1961.OneStage.Counts
import all Goodman1961.OneStage.FirstStagePairs
import all Goodman1961.OneStage.Interviewed
import all Goodman1961.OneStage.KnownSize
import all Goodman1961.OneStage.MinimumVariance
import all Goodman1961.Population
import all Goodman1961.RandomChoices.Influence
import all Goodman1961.RandomChoices.Limits
import all Goodman1961.RandomChoices.Relationships
import all Goodman1961.Simplified
import all Goodman1961.Solution
import all NetSciSampling
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `scripts/route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Blackwell 1947, the expectation of the improved estimator",
      ``External.Blackwell1947.integral_condExp_eq),
   ("Blackwell 1947, the variance of the improved estimator",
      ``External.Blackwell1947.variance_condExp_le),
   ("Hodges, Lehmann 1950, a convex function at the mean",
      ``External.HodgesLehmann1950.map_mean_le_mean_map),
   ("Hodges, Lehmann 1950, the mean of the logarithms",
      ``External.HodgesLehmann1950.mean_log_le_log_mean)]

/-- The paper's claims and the results that it cites, in the order of the paper. The paper numbers its
theorems and one equation only; the labels of the other claims are those of
`docs/Goodman1961/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("blackwell1947:sufficient", ``External.Blackwell1947.integral_condExp_eq),
   ("blackwell1947:sufficient", ``External.Blackwell1947.variance_condExp_le),
   ("hodgesLehmann1950:convex", ``External.HodgesLehmann1950.map_mean_le_mean_map),
   ("hodgesLehmann1950:convex", ``External.HodgesLehmann1950.mean_log_le_log_mean),
   ("s1:binomial", ``Goodman1961.binomial_sampling),
   ("s1:ratio", ``Goodman1961.integral_variance_ratio),
   ("s1:ratio-limit", ``Goodman1961.tendsto_variance_ratio),
   ("s1:mutual", ``Goodman1961.numRelationships_one_two),
   ("s1:mutual", ``Goodman1961.mem_relationships_one_two),
   ("s1:twice", ``Goodman1961.two_mul_variance_le),
   ("s2:members", ``Goodman1961.card_members),
   ("s2:y", ``Goodman1961.hasLaw_y),
   ("s2:counts", ``Goodman1961.counts),
   ("s2:y2", ``Goodman1961.hasLaw_y₂),
   ("s2:y1", ``Goodman1961.hasLaw_y₁),
   ("s2:Ey", ``Goodman1961.integral_y_eq),
   ("s2:x", ``Goodman1961.hasLaw_x₁₁),
   ("s2:zero", ``Goodman1961.estimators_eq_zero),
   ("s2:zero-limit", ``Goodman1961.tendsto_empty_sample),
   ("s2:linear", ``Goodman1961.unbiased_linear_iff),
   ("s2:trinomial", ``Goodman1961.trinomial),
   ("s2:trinomial", ``Goodman1961.Population.hasLaw_observed),
   ("s2:moments", ``Goodman1961.variance_Y),
   ("s2:varA", ``Goodman1961.variance_linear),
   ("s2:minA", ``Goodman1961.variance_linear_min),
   ("s2:Mhat", ``Goodman1961.variance_x₁₁),
   ("s2:Mhat", ``Goodman1961.linear_min_eq_Mhat),
   ("s2:A-q", ``Goodman1961.linear_q),
   ("s2:mvu-w", ``Goodman1961.variance_Mhat_le_of_w),
   ("thm:1", ``Goodman1961.theorem1_cartesian),
   ("thm:1", ``Goodman1961.theorem1),
   ("thm:1-false", ``Goodman1961.theorem1_counterexample),
   ("thm:1-nonempty", ``Goodman1961.theorem1_counterexample_of_nonempty),
   ("s2:n", ``Goodman1961.integral_sample_size),
   ("s2:joint", ``Goodman1961.joint_distribution),
   ("s2:joint", ``Goodman1961.Population.hasLaw_simplified),
   ("s2:Pr-x", ``Goodman1961.hasLaw_total),
   ("s2:Pr-x", ``Goodman1961.distribution_x₁₁),
   ("s2:cond", ``Goodman1961.hasCondDistrib_simplifiedLaw),
   ("s2:cond", ``Goodman1961.conditional_distribution),
   ("eq:1", ``Goodman1961.indepFun_simplifiedLaw),
   ("eq:1", ``Goodman1961.equation1),
   ("s2:blackwell", ``Goodman1961.integral_improve),
   ("s2:blackwell", ``Goodman1961.variance_improve_le),
   ("s2:blackwell", ``Goodman1961.exists_estimator_of_x₁₁),
   ("s2:unique", ``Goodman1961.variance_binomial_le),
   ("s2:unique", ``Goodman1961.unique_estimator_of_x₁₁),
   ("s2:unique-xz", ``Goodman1961.unique_estimator_of_x₁₁_z₁₁_cartesian),
   ("s2:unique-xz-false", ``Goodman1961.not_unique_estimator_of_x₁₁_z₁₁),
   ("s2:N-known", ``Goodman1961.not_sufficient_x₁₁),
   ("s2:N-known-sufficient", ``Goodman1961.sufficient_x₁₁_z₁₁),
   ("s2:z", ``Goodman1961.hasLaw_z₁₁),
   ("s2:E", ``Goodman1961.variance_ratio),
   ("s2:average", ``Goodman1961.weighted_average),
   ("s2:G", ``Goodman1961.weighted_average_min),
   ("s2:plugin", ``Goodman1961.weighted_average_estimated_biased),
   ("s2:varhat", ``Goodman1961.integral_varhat_Mhat_Mtilde),
   ("s2:quartic", ``Goodman1961.exists_quartic),
   ("s2:interview", ``Goodman1961.one_stage_integral_interviewed),
   ("s2:sum-b", ``Goodman1961.one_stage_influenceProportion),
   ("thm:2", ``Goodman1961.one_stage_integral_interviewed_le),
   ("thm:2", ``Goodman1961.theorem2),
   ("s2:attained", ``Goodman1961.theorem2_attained),
   ("s2:invert", ``Goodman1961.one_stage_eq_one_sub_sqrt),
   ("s2:zero-data", ``Goodman1961.no_stage_data),
   ("s2:Mstar", ``Goodman1961.no_stage_estimator),
   ("s2:Mstar-mvu", ``Goodman1961.no_stage_minimum_variance),
   ("s2:compare", ``Goodman1961.compare_with_no_stage),
   ("s2:wdot", ``Goodman1961.observed_pairs_sum),
   ("s2:Mdot", ``Goodman1961.pairs_sum),
   ("s2:bar", ``Goodman1961.integral_observedPairs),
   ("s2:bar-unbiased", ``Goodman1961.determinedByData_Mbar),
   ("s2:bar-unbiased", ``Goodman1961.integral_Mbar),
   ("s2:bar-moments", ``Goodman1961.variance_observedPairs),
   ("s2:bar-variance", ``Goodman1961.variance_Mbar),
   ("s2:bar-equal", ``Goodman1961.Mbar_eq_Mhat),
   ("s2:bar-1111", ``Goodman1961.variance_Mbar_of_pairs_one_one),
   ("s2:bar-large", ``Goodman1961.exists_large_decrease),
   ("s2:bar-le", ``Goodman1961.variance_Mbar_le),
   ("s2:Mij", ``Goodman1961.integral_Mhatij),
   ("s3:x", ``Goodman1961.circular_hasLaw_x),
   ("s3:Mhat", ``Goodman1961.circular_Mhat),
   ("s3:mvu", ``Goodman1961.circular_variance_Mhat_le),
   ("s3:var-mvu", ``Goodman1961.circular_variance_varhat_le),
   ("s3:N-known", ``Goodman1961.circular_known_size),
   ("s3:N-known-mvu", ``Goodman1961.circular_known_size_not_minimum),
   ("s3:interview", ``Goodman1961.circular_integral_interviewed),
   ("s3:max", ``Goodman1961.circular_isGreatest),
   ("s3:invert", ``Goodman1961.circular_eq_one_sub_rpow),
   ("s3:P", ``Goodman1961.missProb_one),
   ("s3:Mstar", ``Goodman1961.circular_Mstar),
   ("s3:Mstar-mvu", ``Goodman1961.circular_variance_Mstar_le),
   ("s3:compare", ``Goodman1961.circular_compare),
   ("s3:other-t", ``Goodman1961.circular_other_sizes),
   ("s3:closed", ``Goodman1961.isCircular_iff_closed),
   ("s3:direction", ``Goodman1961.isCircular_iff_mem_relationships),
   ("s4:cliques", ``Goodman1961.relationships_one_eq_cliques),
   ("s4:observed", ``Goodman1961.determinedByData_simplified),
   ("s4:x", ``Goodman1961.hasLaw_x),
   ("s4:unbiased", ``Goodman1961.integral_Mhat),
   ("s4:var", ``Goodman1961.variance_Mhat),
   ("s4:varhat", ``Goodman1961.integral_varhat),
   ("s4:mvu", ``Goodman1961.variance_Mhat_le),
   ("s4:mvu-cartesian", ``Goodman1961.variance_Mhat_le_of_cartesian),
   ("s4:mvu-false", ``Goodman1961.exists_variance_lt_Mhat),
   ("s4:mvu-nonempty", ``Goodman1961.exists_variance_lt_Mhat_of_nonempty),
   ("s4:var-mvu", ``Goodman1961.variance_varhat_le),
   ("s4:var-mvu-false", ``Goodman1961.exists_variance_lt_varhat),
   ("s4:N-known", ``Goodman1961.known_size),
   ("s4:N-known-mvu", ``Goodman1961.known_size_not_minimum),
   ("s4:interview", ``Goodman1961.integral_interviewed),
   ("s4:sum-b", ``Goodman1961.sum_influenceProportion),
   ("s4:sum-ib", ``Goodman1961.sum_mul_influenceProportion_le),
   ("thm:3", ``Goodman1961.integral_interviewed_le),
   ("thm:3", ``Goodman1961.exists_influenceProportion_eq_one),
   ("thm:3", ``Goodman1961.theorem3),
   ("s4:attained", ``Goodman1961.integral_interviewed_eq_of_influenceProportion),
   ("s4:invert", ``Goodman1961.eq_one_sub_rpow),
   ("s4:fraction", ``Goodman1961.fraction_iff),
   ("s4:detect-first", ``Goodman1961.names_subset_interviewed_one),
   ("s4:detect", ``Goodman1961.detected),
   ("s4:w", ``Goodman1961.hasLaw_w),
   ("s4:Mstar", ``Goodman1961.integral_variance_Mstar),
   ("s4:Mstar-mvu", ``Goodman1961.variance_Mstar_le),
   ("s4:exponents", ``Goodman1961.variance_Mhat_eq_rpow),
   ("s4:difference", ``Goodman1961.variance_Mstar_sub_variance_Mhat),
   ("s4:s1-inequality", ``Goodman1961.one_stage_inequality),
   ("s4:s1", ``Goodman1961.variance_Mhat_lt_variance_Mstar_one),
   ("s4:negative", ``Goodman1961.variance_Mstar_lt_variance_Mhat),
   ("s4:t-le-s", ``Goodman1961.determinedByData_mono),
   ("s4:two-stage", ``Goodman1961.two_stage_improvement),
   ("s4:ranked", ``Goodman1961.RankedPopulation.estimate_restrict),
   ("s4:g-eq", ``Goodman1961.relationships_eq_of_le),
   ("s4:g-bound", ``Goodman1961.card_relationship_le),
   ("s4:g-bound-not-attained", ``Goodman1961.not_exists_relationship_two_two),
   ("s4:g-one", ``Goodman1961.relationships_eq_of_one),
   ("s4:g-est", ``Goodman1961.estimate_numRelationships),
   ("s4:other", ``Goodman1961.other_relationships),
   ("s4:other-overlap", ``Goodman1961.other_relationships_overlapping),
   ("s4:other-d", ``Goodman1961.other_relationships_of_card),
   ("s4:other-members", ``Goodman1961.other_relationships_of_membership),
   ("s5:model", ``Goodman1961.randomChoices_apply),
   ("s5:cliques", ``Goodman1961.integral_cliques),
   ("s5:clique-members", ``Goodman1961.integral_clique_members),
   ("s5:circles", ``Goodman1961.integral_circles),
   ("s5:circle-members", ``Goodman1961.integral_circle_members),
   ("s5:limits", ``Goodman1961.tendsto_integral_circles_cliques),
   ("s5:bound", ``Goodman1961.integral_numRelationships_le),
   ("s5:bound-limit", ``Goodman1961.tendsto_integral_numRelationships),
   ("s5:b1", ``Goodman1961.integral_influenceProportion_one),
   ("s5:prop1", ``Goodman1961.integral_proportion_one_stage),
   ("s5:prop1-limit", ``Goodman1961.tendsto_integral_proportion_one_stage),
   ("s5:prop", ``Goodman1961.integral_proportion),
   ("s5:sum-profile", ``Goodman1961.sum_profileProportion),
   ("s5:Pr", ``Goodman1961.integral_profileProportion),
   ("s5:Pr-2-3", ``Goodman1961.Prk_two_three),
   ("s5:Pr-limit-form", ``Goodman1961.PrkLimit_eq),
   ("s5:Pr-limit", ``Goodman1961.tendsto_Prk),
   ("s5:conv-b", ``Goodman1961.profileProportion_tendsto),
   ("s5:conv-mean", ``Goodman1961.mean_influence_tendsto),
   ("s5:conv-prop", ``Goodman1961.proportion_interviewed_tendsto),
   ("s5:Is-sum", ``Goodman1961.limitProportion_eq_tsum),
   ("s5:Is-1-2", ``Goodman1961.limitProportion_one_two),
   ("s5:Is-bound", ``Goodman1961.limitProportion_le_of_theorem3),
   ("s5:Is-induction", ``Goodman1961.limitProportion_le),
   ("s6:y", ``Goodman1961.fixedSize_y),
   ("s6:binomial-y", ``Goodman1961.fixedSize_y_binomial),
   ("s6:means", ``Goodman1961.fixedSize_means),
   ("s6:limits", ``Goodman1961.fixedSize_tendsto),
   ("s6:limits-explicit", ``Goodman1961.fixedSize_tendsto_explicit)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Goodman1961/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Goodman1961Challenge.mem_relationships_one_two,
   ``Goodman1961Challenge.relationships_one_eq_cliques,
   ``Goodman1961Challenge.relationships_eq_circular,
   ``Goodman1961Challenge.estimator,
   ``Goodman1961Challenge.theorem1,
   ``Goodman1961Challenge.theorem1_counterexample,
   ``Goodman1961Challenge.minimum_variance,
   ``Goodman1961Challenge.theorem2,
   ``Goodman1961Challenge.theorem3,
   ``Goodman1961Challenge.expected_cliques,
   ``Goodman1961Challenge.expected_circles,
   ``Goodman1961Challenge.proportion_interviewed]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Goodman1961` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or of a library that this repository
requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Goodman1961).isPrefixOf m && m != `Goodman1961.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciSampling).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
