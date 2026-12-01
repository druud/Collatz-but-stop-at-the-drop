# Collatz, but stop at the drop

Lean 4 / Mathlib formalization, with a Python companion, of the papers
*Collatz, but stop at the drop*: paper 1, *Now with less noise*, an
introduction without proofs (Ruud H.G. van Tol, with assistance from Claude,
Anthropic), and paper 2, *A game with two letters: the proofs* (Ruud H.G. van Tol
and Mike Winkler, with assistance from Claude, Anthropic, and ChatGPT, OpenAI).

The question studied is not whether every start reaches 1, but whether every
x > 1 eventually falls below itself: its *drop*. The two are equivalent
(`tDrop_equiv_collatzT` for the step T, `drop_equiv_collatz` for the fast map
R). Everything here looks at the way to the drop, never beyond it.

All results are proved without `sorry`. Two statements remain open and are
stated as definitions, not assumed: `Covering` and `WidthIdentity`
(Terras 1976, Conjecture 2.9), equivalent to `ClassDrops`. One published theorem
is stated the same way and used only as a hypothesis: `SweepBijective`
(Thomas, Williams 2018, Thm 6.3), for q = 3 and for the words of every
odd q >= 3 (the q-family of Winkler 2026). Rhin's (1987) lower bound on
2^p2(n) - 3^n enters the same way, as `RhinBound`.

## Contents

| Path | What |
|---|---|
| `AcceleratedCollatz/` | the Lean library (namespace `AcceleratedCollatz`) |
| `AcceleratedCollatz/DeadCode.lean` | unused declarations, not imported by the library |
| `AcceleratedCollatz/ChainDecomposition.lean` | self-contained extract (Mathlib only): chain decomposition, deficit budget, record lows, counts of A100982 |
| `AcceleratedCollatz/ChainQ.lean` | self-contained extract (Mathlib only): for the words of every odd q >= 3, the chain decomposition with its codes, count and deficit budget, the gaps of the record Orders, and the first word of each Order as a chain of first words |
| `AcceleratedCollatz/SmoothPlace.lean` | self-contained extract (Mathlib only): the place of p^a q^b among the numbers p^i q^j for any two bases p, q > 1 (Mintz 1981, Theorems 1 to 4), and for 2 and 3 the place of 2^a 3^b among the 3-smooth numbers |
| `AcceleratedCollatz/SmoothRuler.lean` | Mathlib only: the 3-smooth numbers on a plain ruler; the open statement `RulerGap` (between neighbours a < b no 3-smooth number lies after 2b - a and before b^2 / a), its form on exponents (`rulerGap_iff_ordersGap`), the reduction for bounded exponents (`rulerGapUpTo_of_ordersGapFrame`), and a rule that fails (`border_rule_fails`); the library imports it through `TRulerRecord`, which states its steps by the record Orders (`stepAt_two_three_iff`, `stepAt_three_two_iff`) and `RulerGap` over the record Orders only (`rulerGap_iff_records`, `rulerGapUpTo_of_records`), and `TRulerDeficit`, which states the gap condition as an inequality on deficits (`gapAt_two_three_iff_deficit`, `gapAt_three_two_iff_deficit`), the timing of a step as ending at the next record Order (`upperTiming_at_iff_next`, `lowerTiming_at_iff_next`) and `RulerGap` as the two deficit conditions (`rulerGap_iff_deficit`), and `TRulerPair`, which states `RulerGap` as one deficit inequality per pair of neighbouring record Orders, at the largest record Order c ≤ b + b' (upper) or c < P + P' (lower) (`rulerGap_iff_pairs`), and `TRulerCheck`, which checks those inequalities for every pair up to 10^60 by a kernel walk (`rulerPairs_upTo`) and so gives the ruler gap for every exponent of 2 and every exponent of 3 up to 10^59 (`rulerGapUpTo_ten_pow`) |
| `AcceleratedCollatz/Rule505.lean` | self-contained extract (Mathlib only): the cellular automaton Rule 505 of OEIS A282798 and Barker's two closed forms of its x-axis, a(n) = 2^(n+1) - 1 for n even and 2 (2^n - 2)/3 for n odd (`axisVal_eq`), with his recurrence (`axisVal_rec`), from an invariant at the odd stages (`OddInv`); with T(x) = x/2, (3x + 1)/2, a(n) + 1 is the T-preimage of 2^n of the reverse steps, the odd one where there is one (`axisVal_add_one`, `odd_preimage_iff`) |
| `AcceleratedCollatz/A349414Run.lean` | self-contained extract (Mathlib only): the map of OEIS A349414 on odd k (U: (3y + 1)/2, D: (3y + 1)/4, S: (y - 1)/4), run to the first value below k; it stops when the T-path of k drops (`stops_of_drops`); a stop by D is the drop (`stop_D`), a stop by S is a merge before the drop (`stop_S`), and the stop has 3^m < 2^e (`pow_lt_of_stop`); it stops for every odd k ≥ 3 iff every T-path reaches 1 (`stops_iff`); the letter powers U^n, D^n, S^n in closed form with the A401763 entries h(3,2), h(4,3), h(4,1) (`run_U`, `run_D`, `run_S`); a word's starts form one class (`run_class`), and a Terras-type density: the share of odd k (mod 2^(E+1)) with no word of e ≤ E below product 1 goes to 0 (`density`) |
| `AcceleratedCollatz/A349414Count.lean` | self-contained extract (Mathlib and `ChainDecomposition` only): the stop words of the A349414 run (product at least 1 on every proper prefix, below 1 in all; U 3/2, D 3/4, S 1/4) with a ≥ 1 letters U or D number 2 A100982(a) (`stop_count`), S is the only one with none (`stop_count_zero`); with U -> 1, D -> 10, S -> 00 (injective, `enc_inj`) a stop word is an admissible PV or one followed by a 0 (`enc_of_stop`), and each admissible PV v gives the two stop words of v and v0 (`stop_of_adm`, `stop_of_adm_zero`) |
| `AcceleratedCollatz/A349414Pre.lean` | self-contained extract (Mathlib and the extracts `Rule505`, `A349414Run` only): the entry h 4 1 m = (4^(m+1) - 1)/3 of A401763 (1, 5, 21, 85, ..., A002450) is the odd T-preimage of 2^(2m+1) (`tPre_odd_eq`, `T_h41`), A282798(2m+1) + 1 (`axisVal_odd_add_one`; A282798(2m+3) = 4 h 4 1 m, `axisVal_odd_eq_four_mul`) and the offset of the letter power S^(m+1) (`pow_S_tPre`); the letter S takes h 4 1 (m+1) to h 4 1 m (`st_h41`), so the odd T-preimages of 2, 8, 32, 128, ... form one S-chain 85 → 21 → 5 → 1 (`st_iter_h41`); both extracts define the same T (`T_eq`) |
| `AcceleratedCollatz/SweepQ.lean` | self-contained extract (Mathlib only): the sweep map on the admissible words of every odd q >= 3, with its start variant (upper record Orders) and its cut variant (lower record Orders) |
| `AcceleratedCollatz/PowDiff.lean` | self-contained (Mathlib only): the numbers \|2^i - 3^j\| up to 328256967394000206715, the 3000th term of A014121: A014121 (i, j >= 0, 3000 terms: Kevin Ryde's conjectured table is right) and A363999 (i, j >= 1, 2891 terms), by a congruence sieve modulo 2^8 3^3 and 13 primes (`a014121_iff`, `a363999_iff`) |
| `AcceleratedCollatz/PowDiffRhin.lean` | the numbers \|2^i - 3^j\| for every bound under `RhinInt`, an integer form of Rhin's bound (no reals): min(2^i, 3^j) <= H^14 \|2^i - 3^j\|, H = max(i, j), so a finite search decides each v (`isPowDiff_iff_searchB`) |
| `AcceleratedCollatz/PowDiffWalk.lean` | the lower side of TRhinCheck, 2^(Q-1) (1 + Q^2) <= Q^2 3^n for Q = p2(n), n <= 10^60, by a kernel walk (`lowAt_upTo`); with the upper side, min(2^i, 3^j) <= p2(j)^2 \|2^i - 3^j\| for 1 <= j <= 10^60, unconditionally (`min_le_of_walk`, `lt_of_walk`) |
| `AcceleratedCollatz/PowDiffFar.lean` | the two walk bounds for any certified range, also from a walk in stretches (`walkTo`, `walkedTo_next`): a walk at K = 2^m (bracket from B bits) up to N that returns true gives the upper side (`rhinBoundUpTo_of_walk`), the lower side (`lowAt_of_walk`) and min(2^i, 3^j) <= p2(j)^2 \|2^i - 3^j\| for 1 <= j <= N (`min_le_of_walks`) |
| `AcceleratedCollatz/PowDiffFarNodes.lean` | the end nodes of four stretches of the walk to 10^200 at K = 2^1330 (steps 1460, 2920, 4380, 5839) |
| `AcceleratedCollatz/PowDiffFarBracket.lean` | the bracket of the walk to 10^200 (K = 2^1330 from 2663 bits) from 14 kernel-checked chunks of squarings, each from a literal state: its ends as literals (`farLo200_eq`, `farHi200_eq`); 241 s, peak 3.0 GB |
| `AcceleratedCollatz/PowDiffFarRhin1.lean` .. `PowDiffFarRhin4.lean` | the upper walk to 10^200 in four stretches, each computed by the kernel (`rhinStretch_200_1` .. `_4`, by `walkTo`); heavy checks, each imports the one before |
| `AcceleratedCollatz/PowDiffFarLow1.lean` .. `PowDiffFarLow4.lean` | the lower walk to 10^200 in four stretches (`lowStretch_200_1` .. `_4`); `PowDiffFarLow1` imports `PowDiffFarRhin4` |
| `AcceleratedCollatz/PowDiffFarCheck.lean` | the stretches joined (`walkedTo_start`, `walkedTo_next`): `rhinBoundUpTo_one_two_200`, `lowAt_upTo_200` and min(2^i, 3^j) <= p2(j)^2 \|2^i - 3^j\| for 1 <= j <= 10^200 (`min_le_of_walk_200`) |
| `AcceleratedCollatz/Zeta/` | the paper beside the series, *The drop zeta function* (`R_collatz_stop_at_the_drop_zeta.tex`; the floors and the best of the Order merged into it, 25 Nov 2026): the counts and masses (`TCycleCount`, `TCycleCountQ`, `TMassShareQ`, `TCycleZeroQ`, `TCycleZero`, `TLogZ`; the words that never drop, `TNoDropCount`, `TNoDropLower`, for any multiplier q `TNoDropQ`, the mass of the blocks `TNoDropMass`; the parity map an isometry by levels, `TParityIsometry`, and on all of Z_2, `TParityZ2`; the cycle point's binary digits, `TCyclePointDigits`), `Floor/` the floors (`TFloorGaps`, `TRowLength`), `Best/` the best of the Order (cited by paper 3, Ch. 4 and 5, since C167; namespace `AcceleratedCollatz.Best`: `Base`, `CyclePoint`, `StartParts`, `Dinkelbach`, `MeetingSplit`, `Window`, `Walk`, `Certificates`, `CertData`; see `zeta/README.md`) |
| `zeta/` | the scripts and data of the best of the Order (`zeta/README.md`; run them from `zeta/`) |
| `pv.py` | virtual cache of admissible words: counts, ranks, class ids, chains, excess/gap, record Orders, first words, sweeps, bracket words, the 3-smooth numbers in order; `./pv.py test` runs the self-test |
| `media/building.html` | the game of paper 1 in a browser: a building with stairs and poles, a rider to its drop |
| `R_collatz_stop_at_the_drop_1.tex`, `_2.tex` | the two papers (`pdflatex`; build paper 1 first, paper 2 links to it) |

## Build

```sh
lake exe cache get      # Mathlib binaries
lake build              # every file under AcceleratedCollatz/
```

`TFiniteCheck` lets the kernel compare numbers of about 1.7·10^7 bits, so every `lean` that
compiles it needs `LEAN_NAT_MAX_SIZE` of at least 300000000 (Lean 4.33.1 or later). For
`lake build` the target `natMaxSize` of `lakefile.lean` sets it to 1000000000 in Lake's own
process when it is unset; `lake env lean` and the editor's Lean server need it in the
environment, else `TFiniteCheck` stops with that message. `TFiniteCheckNext` compares numbers of
about 8.5·10^7 bits and needs `LEAN_NAT_MAX_SIZE` of 1000000000 (300000000 is too small). The Lean toolchain is pinned in
`lean-toolchain`; the Mathlib version in `lakefile.lean`. `lake build` builds every file under
`AcceleratedCollatz/` (the `globs` of `lakefile.lean`), so also `DeadCode.lean` and the
extracts `ChainDecomposition.lean`, `ChainQ.lean`, `SmoothPlace.lean`, `SweepQ.lean`, `Rule505.lean`, `A349414Run.lean`, `A349414Count.lean` and `A349414Pre.lean`, which
the library does not import and which build in any Mathlib project; `SmoothRuler.lean` and
`PowDiff.lean` build there too. `PowDiffRhin.lean` and `PowDiffWalk.lean` import the library. The walks to 10^200
are cut into eight stretches (`PowDiffFarRhin1` to `PowDiffFarLow4`), each in its own file; each
imports the one before, so they build one after the other. They take the bracket ends as literals
from `PowDiffFarBracket` (computed in one go, the bracket alone took 48 minutes and 18.6 GB);
now the bracket takes 4 minutes (3.0 GB) and each stretch about 5 s (1.6 GB).

`pv.py` needs Python 3.8 or later and no extra packages:

```sh
./pv.py list 5          # the 7 admissible words of Order 5
./pv.py count 20 40     # A100982(20), A100982(40)
./pv.py attrs 1101      # class id 11, drop 10, rho 23, chain
./pv.py maxq 1 2 3 4 5  # class id closest to its cycle point, per Order
```

## Map of the library

Grouped by the chapters of paper 2, each module with the chapter it belongs to.

| Chapter | Modules | Main results |
|---|---|---|
| 1 Only go all the way down if needed | `DescendToMinimum`, `DropEquivalence`, `DropEquivalenceT` | `drop_equiv_collatz`, `tDrop_equiv_collatzT` |
| 2 Words and levels | `AdmissibleLength`, `TStaircase`, `TParity`, `TActive`, `TSurvivors`, `TPrefixCount`, `TRank`, `TMonksQ`, `TMonksDrop`, `TMonksXi` | `admissible_length`, `admissible_not_prefix`, `admissible_iff_steps`, `card_admSet_add_active`, `card_survivorSet`, `lt_tStep_iterate_of_survives`, `tStep_iterate_lt_of_not_survives`, `card_admSet_eq_count`, `rowStep_eq_rowStepFast`, `admIndex_eq_unrank`, `admIndex_symm_eq_rank`, `X_pow_mul_monksT_iterate`, `monksT_one_mul`, `X_pow_mul_conj_iterate`, `monksConj_drop`, `monksConj_two_mul`, `isXi_unique`, `isXi_of_periodic`, `monksQ_isXi`, `monksQ_isXi_of_dropOdd`, `monksQ_isXi_two_mul` |
| 3 From words to numbers: the cycle point | `TCorrespondence`, `TAffine`, `TDrop`, `TClass`, `TSieve`, `TRhoLower`, `TCongruenceSplit`, `TPrefixBlock`, `TPrefixBlockRun`, `TPrefixBlockMod3`, `TPrefixBlockFail`, `TGapRatio`, `TGapRecord`, `TA398772`, `TUpperRecord`, `TEvenDrop`, `TRhinSplit`, `TGersonides`, `Zeta.TCyclePointDigits` | `classEquiv`, `affine_classId`, `drop_iff_rho`, `fixed_iff_rho`, `rho_pos_iff`, `split_bound_iff`, `split_one_iff`, `classDrop_of_prefixBlockBound`, `prefixBlockBound_11010`, `gap_identity`, `gap_mul_lt_of_lt`, `eq_classId_of_gapRecord_mod4`, `eq_classId_of_gapRecord_mod4_le_64497106`, `gap_ratio_eq`, `sieve_skip_16`, `upperRecord_iff`, `drop_succ_of_even`, `three_mul_widthBound_add_one_le_upTo`, `three_mul_widthBound_add_one_le_of_rhin`, `three_pow_add_one_eq_two_pow`, `two_pow_add_one_eq_three_pow`, `periodic_iff`, `tail_periodic_iff` |
| 4 The chain decomposition | `TSplit`, `TSplitGrammar`, `TChain`, `TChainOrders`, `TBudget`, `TRecordLow`, `TFirstWord`, `TFirstWordQ`, `TFirstOrders`, `TNest`, `TBracket`, `TBracketDrop`, `TBracketDyck`, `TBracketChain`, `TBracketTree`, `TBracketParse`, `TBracketDecode`, `TBracketCount`, `TChainEquiv`, `TChainParse`, `TAttrs`, `TSweep`, `TSweepPerm`, `TStartSweep`, `TGridOrder`, `TBlockRecord`, `TWordQ`, `TSweepQ`, `TSweepZ`, `TSweepPermQ`, `TGridOrderQ`, `TBlockRecordQ`, `TStartSweepQ`, `TStartSweepPermQ`, `TStartSweepInjQ`, `TCutSweepQ`, `TRecordGapQ`, `TSmoothNext`, `TSmoothBetween`, `TSmoothNextQ`, `TLastRecordsQ`, `TSmoothClass`, `TSmoothClassQ`, `TSmoothPlace`, `TSmoothPlaceQ`, `TSternBrocot`, `TSternBrocotQ`, `TSternBrocotConv`, `TSternBrocotConvQ`, `TSmoothSucc`, `TSmoothSuccQ`, `TFloorSum`, `TBisect`, `TRecordFloor`, `TChristoffel`, `TRecordWalk`, `TSmoothRank`, `TSmoothProgram`, `TSmoothProgramConv`, `TSternBrocotCert`, `TSplitQ`, `TChainQ`, `TRecordLowQ`, `TFirstChainQ`, `TFirstOrdersQ`, `TFirstGreedy`, `TFirstGreedyQ`, `TChainEquivQ`, `TCountQ`, `TBudgetQ`, `TBracketQ`, `TBracketDyckQ`, `TBracketChainQ`, `TBracketTreeQ`, `TBracketParseQ`, `TBracketDecodeQ`, `TBracketWordTreeQ`, `TBracketOneQ`, `TBracketClashQ`, `TBracketCountQ`, `TChainParseQ`, `TBracketDropQ`, `Zeta.Floor.TFloorGaps` | `exists_chain`, `chain_unique`, `admissible_iff_chain`, `chainEquiv`, `codeEquiv`, `chainEquiv_eq_chainOf`, `codeEquiv_eq_codeOf`, `classIdC_eq`, `keyPV_core`, `attrs_drop`, `validOrders_iff_dropLast`, `exists_chain_recordLow`, `unrank_zero`, `isRecordLow_firstWord`, `firstWord_chain`, `upperRecord_order_of_firstWord`, `upperRecord_sub_of_lowerRecord`, `lowerRecord_sub_of_upperRecord`, `smooth_next`, `upperRecord_iff_none_between`, `blockFactor_mul_mod_lt`, `smooth_class_mul_mod_lt`, `card_smoothBelow`, `card_smoothBelowAt`, `latticePlace_eq`, `bracketWord_injective`, `lvlDrop_iff_isTDrop` (under `WidthIdentity`), `sum_bracketWord`, `bracketWord_chain`, `image_bracketWord_admSet`, `isBracketTree_iff`, `invOn_bracketDecode`, `ncard_isBracketTree`, `sweep_mem_admSet`, `sweep_bijOn` (under `SweepBijective`), `mapsTo_startSweep_iff`, `startSweep_bijOn_iff` (under `SweepBijective`), `startSweep_injOn` (under `SweepBijective`), `cutSweep_mem_admSet`, `cutSweep_bijOn_iff` (under `SweepBijective`), `not_injOn_cutSweep`, `gridLinear_iff_upperRecord`, `upperRecord_iff_blockFactor`, `sweepQ_mem_admSetQ`, `sweepQ_bijOn` (under `SweepBijective`), `gridLinearQ_iff_upperRecordQ`, `upperRecordQ_iff_blockFactorQ`, `upperRecord_iff_sbWalk`, `lowerRecord_iff_sbWalk`, `upperRecordQ_iff_sbWalkQ`, `upperRecord_iff_semiconv`, `lowerRecord_iff_semiconv`, `log2_three_convs`, `smooth_succ`, `floorSum_eq`, `div_record_add_one`, `div_record_swap_add_one`, `take_firstWord_recordFrac`, `RecordFrac.coprime`, `recordWalk_spec`, `classCount_eq`, `smoothJI_spec`, `latticeOrd_smoothJI_conv`, `exists_sbCert`, `latticeOrd_smoothJIFind`, `firstWord_eq_greedy`, `admissibleQ_iff_exists_chainQ`, `splitQ_unique`, `isRecordLowQ_iff_cut`, `firstWordQ_le`, `firstWordQ_blocks`, `firstWordQ_chain`, `upperRecordQ_order_of_firstWordQ`, `chainEquivQ`, `codeEquivQ`, `card_admSetQ_succ`, `levelUpQ_iff_budgetQ`, `bracketWordQ_injective`, `sum_bracketWordQ`, `bracketWordQ_chainWordQ`, `lvlDropQ_zero_iff_cut`, `word_bijOn_validTreesQ`, `ncard_validTreesQ`, `parseTreeQ_eq_some_iff`, `isTreeWordQ_iff`, `validQ_iff`, `decodeQ_encQ`, `encQ_node_eq`, `bracketWordQ_word_eq_encQ`, `decodeQ_bracketWordQ`, `bracketWordOneQ_chain`, `not_injOn_bracketWordOneQ`, `card_bracketTreesQ`, `mem_bracketTreesQ`, `chainEquivQ_eq_chainOfQ`, `codeEquivQ_eq_codeOfQ`, `lvlDropQ_iff_valueDropQ` (under `WidthAtQ`), `gap_up`, `gap_down`, `gap_mid` |
| 5 Counting the words | `TAdmSet`, `TCount`, `TBinomial`, `TBinomialRange`, `TPersistent`, `TSubword`, `TSubwordSuffix`, `TSubwordCycle`, `TSubwordShort`, `TSubwordJoint`, `Zeta.TCycleCount`, `Zeta.TCycleCountQ`, `Zeta.TMassShareQ`, `Zeta.TCycleZeroQ`, `Zeta.TCycleZero`, `Zeta.TLogZ`, `Zeta.TNoDropCount`, `Zeta.TNoDropLower`, `Zeta.TNoDropQ`, `Zeta.TNoDropMass`, `Zeta.TParityIsometry`, `Zeta.TParityZ2`, `Zeta.Floor.TRowLength` | `card_admSet_succ`, `choose_eq_sum_admSet`, `choose_eq_sum_admSet_of_le`, `card_persSet`, `occ_first_passage`, `suffix_first_passage`, `occAdm_rec`, `sufAdm_rec`, `sufAdm_ten`, `sufAdm_hundred`, `p2_mul_card_admSet`, `pred_p2_mul_card_admSet`, `occAdm_add_wrap_of_upperRecord`, `occAdm_add_wrap_of_lowerRecord`, `occAdm_short_of_upperRecord`, `joint_first_passage`, `jointAdm_rec`, `choose_p2_eq_split`, `mem_splitOrders_iff`, `choose_p2Q_eq_split`, `mem_splitOrdersQ_iff`, `one_sub_mass_eq_sum_shareQ`, `shareQ_eq`, `p2Q_mul_wQ_le`, `p2Q_mul_card_eq_choose_iff`, `p2_mul_card_admSet_eq_choose_iff`, `choose_eq_logz`, `rowLength_eq_min`, `noDropCount_mul_le`, `noDropCount_add_sum`, `p2_of_firstDrop`, `choose_pow_le_noDropCount`, `noDropCount_le_succ`, `firstDropCount_eq`, `noDropCount_add_sum_admSet`, `tBits_eq_iff_modEq`, `tBits_bijOn`, `toZModPow_parityZ2_eq_iff`, `parityZ2_bijective`, `pow_le_succ_mul_choose`, `pow_le_mul_noDropCount`, `noDropCountQ_mul_le`, `pow_le_mul_noDropCountQ`, `card_prefix_runBlockSet_le`, `card_prefix_pow_mul_le` |
| 6 The fast map and sorting | `RMap`, `RShift`, `Core`, `MarkedVector`, `MarkedVectorShift`, `OrderPreservation`, `Tree`, `TLex`, `TVectorLex`, `TEncode`, `TBridge`, `TFold`, `TRLink`, `TMarkerPoint`, `TMarkerPointHigh`, `TMarkerTree`, `TWordPoint`, `TSternBrocotTree`, `TSternBrocotInterval`, `TSternBrocotOnto`, `TUds`, `TUdsDrop`, `TUdsCount` | `order_preservation`, `lex_enumeration`, `tBits_lt_iff_markedVector_lt`, `markerPoint_ht`, `hiPoint_runs`, `aytPoint_complement`, `hcsPoint_complement`, `sbPoint_runs`, `sbPoint_lt_iff_lt`, `sbPoint_eq_sbMed`, `admissible_interval_le`, `admissible_touch_iff`, `existsUnique_sbPoint_eq`, `existsUnique_class_point`, `exists_admissible_between`, `isUdsStop_iff_of_large`, `udsWord_class`, `le_order_of_isUdsStop`, `card_udsStopSet` |
| 7 What is still open | `TWidth`, `TCovering`, `TTerras`, `TDropPeriod`, `TA399760`, `DropTermination`, `TRhoBound`, `TRhoMax`, `TRhoMaxBound`, `TRhoMaxCheck`, `TRhoMaxRecord`, `TRhoSlack`, `TWidthBound`, `TWidthRecord`, `TFiniteCheck`, `TFiniteCheckNext`, `TRulerRecord`, `TRulerDeficit`, `TRulerPair`, `TRulerCheck`, `TRhinBound`, `TRhinCheck`, `TRhinLog`, `TCycle`, `TMersenne`, `TMerge`, `TMod4`, `TGMap`, `TRunCoord`, `TFlip`, `TPairLink`, `TOddPartDrop` | `widthIdentity_iff_classDrops`, `dropConjecture_iff_acc`, `drops_of_covering_width`, `covering_of_drops`, `terras_density`, `isTDrop_add_of_admissible`, `a399760_period`, `take_tBits_four_mul_sub_one`, `a399760_length`, `a399760_first_oddWord_iff`, `three_pow_le_rho_add`, `rho_add_eq_three_pow_iff` (both in `TRhoLower`, row 3), `rho_le_rhoMax`, `rho_eq_rhoMax_iff`, `rhoMax_slack`, `lowerRecord_iff_slackTerm`, `classDrops_iff_small`, `classDropsAt_of_verified`, `classDrops_iff_small_rhoMax`, `classDropsAt_of_verifiedMax`, `upperRecord_iff_rmax`, `upperRecord_iff_widthBoundMax`, `classDropsAt_of_verifiedMax_record`, `rhinBoundUpTo_one_two`, `upperRecord_iff_widthBound`, `classDropsAt_of_verified_record`, `classDropsAt_le_10781273`, `classDropsAt_le_64497106`, `classDrops_of_rhinBound`, `rhinBound_of_rhinLog`, `exists_rhinBound_of_rhinLogFrom`, `no_cycle_of_widthIdentity`, `order_mersenne_succ_le`, `tStep_eq_tStep_iff`, `merge_thirtytwo_add_five`, `classId_mod4`, `gStep_spec`, `gStep_formula`, `gChain_drop_iff`, `odd_run_end_shift`, `one_in_front`, `run_coord_iterate`, `point_of_reach_one`, `flip_digit`, `pair_link`, `pair_link_double`, `orderOf_two_zmod_three_pow`, `exists_odd_part_at_drop`, `rulerGap_iff_records`, `rulerGap_iff_deficit`, `rulerGap_iff_pairs`, `rulerGapUpTo_ten_pow` |
| (shared) | `Numlib` | general number theory |

## OEIS

The papers connect these sequences: A000265, A003586, A014682, A020914, A022921, A056576,
A060412, A076227, A100982, A122442, A177789, A186008, A206788, A243115,
A260591, A324245, A349414, A350082, A368514, A375782, A375961, A387325. The G-step counts of `TGMap` are A400742.

## Acknowledgements

M. Winkler (Ruhr University Bochum) for the range form of the binomial
identity, the deficit-budget formulation, a careful review of the chain
decomposition, and the question that led to the sweep for every odd q.
A. Wechsler for his reading of paper 1.
