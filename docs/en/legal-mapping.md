# Mapping Table Between Statutory Provisions and Lean 4 Formal Declarations (Legal Mapping)

This index provides bidirectional lookup between currently effective PRC statutory texts (`corpus/*.md`) and the Lean 4 modules, structured representations, executable functions, and proved theorems in this repository, enabling legal reviewers to verify exactly which statutory provision corresponds to which piece of code and theorem.

---

## I. Corpus-Wide Structural Skeleton Layer (Automated Extraction & Kernel Verification)

| Official Text File | `lexifina/china-law` Source Path | Lean 4 Skeleton Module | Articles | Paragraphs | Numbering Continuity Theorem |
|---|---|---|---:|---:|---|
| [`corpus/labor_contract_law.md`](../../corpus/labor_contract_law.md) | `法律/劳动合同法` | `CnLaw.Generated.LaborContractLaw` | 98 | 152 | `labor_contract_law_numbering_ok` |
| [`corpus/labor_contract_law_impl.md`](../../corpus/labor_contract_law_impl.md) | `行政法规/中华人民共和国劳动合同法实施条例` | `CnLaw.Generated.LaborContractLawImpl` | 38 | 40 | `labor_contract_law_impl_numbering_ok` |
| [`corpus/income_tax_law.md`](../../corpus/income_tax_law.md) | `法律/个人所得税法` | `CnLaw.Generated.IncomeTaxLaw` | 22 | 43 | `income_tax_law_numbering_ok` |
| [`corpus/income_tax_impl.md`](../../corpus/income_tax_impl.md) | `行政法规/中华人民共和国个人所得税法实施条例` | `CnLaw.Generated.IncomeTaxImpl` | 36 | 52 | `income_tax_impl_numbering_ok` |
| [`corpus/civil_code_succession.md`](../../corpus/civil_code_succession.md) | `法律/民法典` (Arts. 1119–1163) | `CnLaw.Generated.CivilCodeSuccession` | 45 | 71 | `civil_code_succession_numbering_ok` |
| [`corpus/civil_code_succession_interp1.md`](../../corpus/civil_code_succession_interp1.md) | `司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）` | `CnLaw.Generated.CivilCodeSuccessionInterp1` | 45 | 52 | `civil_code_succession_interp1_numbering_ok` |

Cross-text structural proofs reside in [`CnLaw/Generated/SkeletonProofs.lean`](../../CnLaw/Generated/SkeletonProofs.lean):
- `all_resolved_refs_sound` (proves that all 90 unique, deduplicated in-corpus cross-reference targets exist and are currently effective)
- `labor_hierarchy_ok`, `tax_hierarchy_ok`, `succession_hierarchy_ok` (proves consistency of upper- and lower-tier legal hierarchy)

---

## II. Semantic Mapping for the *Labor Contract Law* and Its *Implementing Regulation* (`CnLaw/Semantics/LaborContract.lean`)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Proved Theorems |
|---|---|---|---|
| *Labor Contract Law* Arts. 12, 19(1), 19(3), 70 | Contract categories and maximum probationary periods (1/2/6 months; 0 months for part-time and task-based contracts) | `ContractKind`, `maxProbationMonths` | `probation_cliff_at_36_months` |
| *Labor Contract Law* Art. 20 + *Implementing Regulation* Art. 15 | Probationary wage floor (80% threshold and local minimum wage) | `minProbationWageFen` | — |
| *Labor Contract Law* Art. 14(2)(3) + Art. 44(1) | Beijing vs. Shanghai interpretive split on open-ended contract renewal after two consecutive fixed-term contracts | `Art14SecondTermInterpretation`, `mustSignOpenEnded` | `art14_interpretation_divergence` |
| *Labor Contract Law* Art. 47(1), Art. 47(2) | Severance pay calculation (half-month conversion, 3× local average wage cap & 12-year dual cap) | `Tenure`, `countedHalfMonths`, `severanceFen` | `severance_monotone_when_tenure_le_12y`, `severance_non_monotone_cliff`, `severance_cliff_concrete_20y` |
| *Labor Contract Law* Art. 47(2) (Proposed Amendment Patches) | Option A (decoupling the 12-year cap) and Option B (uniform 36× local average wage total ceiling) | `severancePatchedFen`, `severancePatchedTotalCapFen` | `severance_patched_monotone_wage`, `severance_patched_monotone_tenure`, `severance_total_cap_monotone_wage`, `severance_total_cap_monotone_tenure` |
| *Labor Contract Law* Art. 87 + *Implementing Regulation* Art. 25 | Damages for unlawful termination or expiration (2N) | `unlawfulTerminationDamagesFen` | `unlawful_damages_eq_two_times_severance` |
| *Labor Contract Law* Arts. 40, 47(3) + *Implementing Regulation* Art. 20 | Pay in lieu of notice (preceding month's wage) vs. economic compensation (12-month average wage) divergence and unification patch | `noticePayFen`, `avg12MonthWageFen`, `noticePayPatchedFen` | `notice_pay_base_divergence`, `notice_pay_patched_eq_severance_base` |
| *Labor Contract Law* Art. 82(1) + *Implementing Regulation* Arts. 6, 7 | Maximum duration for double-wage differential penalty without a written contract (11 months) | `doubleWagePenaltyMonths` | `double_wage_max_11_months` |

---

## III. Semantic Mapping for the *Individual Income Tax Law* and Annual Bonus Policy (`CnLaw/Semantics/IncomeTax.lean`)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Proved Theorems |
|---|---|---|---|
| *Individual Income Tax Law* Art. 2(1)(1)–(4), Art. 6(2) | Comprehensive income (wages 100%, labor services 80%, royalties 80%, author's remuneration 56%) | `ComprehensiveGross`, `comprehensiveIncomeAmountFen` | — |
| *Interim Measures* (as raised by Guo Fa [2023] No. 13) Art. 20 | Seven special additional deductions and mutual exclusivity between housing loan interest and housing rent | `SpecialAdditionalDeductions`, `specialAdditionalTotalFen` | — |
| *Individual Income Tax Law* Art. 3(1), Art. 6(1)(1) & Tax Rate Table I | 7-bracket progressive quick-deduction formula vs. bracket-by-bracket summation | `comprehensiveTaxQuickFen`, `comprehensiveTaxBracketSumFen`, `comprehensiveNetFen` | `comprehensive_quick_eq_bracket_sum`, `comprehensive_net_monotone`, `comprehensive_net_strictly_monotone_yuan` |
| Circular Cai Shui [2018] No. 164 & MOF/STA Announcement [2023] No. 30 | Separate annual bonus taxation formula and its 6 bracket-jump cliffs | `bonusSeparateTaxFen`, `bonusSeparateNetFen` | `bonus_cliff_36k` .. `bonus_cliff_960k`, `bonus_all_six_cliffs` |
| Annual Bonus Policy Alignment Amendment Proposal | Correcting the monthly quick deduction to `12 × monthly quick deduction` | `bonusPatchedTaxFen`, `bonusPatchedNetFen` | `bonus_patched_monotone`, `bonus_patched_strictly_monotone_yuan` |
| *Individual Income Tax Law* Art. 6(1)(1) vs. MOF/STA Announcement [2023] No. 30 Art. 2 | Low-wage "negative tax-base trap" and automatic optimal election | `totalTaxSeparateFen`, `totalTaxCombinedFen`, `optimalBonusChoice` | `optimalBonusChoice_spec`, `combined_zero_when_total_le_deduction`, `separate_tax_negative_base_trap` |

---

## IV. Semantic Mapping for Book VI (Succession) of the *Civil Code* and *Interpretation (I)* (`CnLaw/Semantics/Succession.lean`)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Proved Theorems |
|---|---|---|---|
| *Civil Code* Art. 1123 | Legacy-support agreement > will/legacy > statutory succession | `SuccessionMode`, `resolveSuccessionMode` | `mode_priority_agreement` |
| *Civil Code* Art. 1125(1)–(2) | Absolute disqualification from succession (Items 1–2) and restoration upon forgiveness (Items 3–5) | `DisqualifyReason`, `retainsRight` | `absolute_cannot_be_forgiven`, `relative_forgiven_restores` |
| *Civil Code* Arts. 1127, 1128, 1129, 1130(1), 1155, 1160 | Full statutory succession equal-division baseline (unbounded lineal subrogation, 1-generation collateral subrogation, widowed daughter-in-law/son-in-law, fetus reserved share, escheat to state/collective; excluding discretionary unequal adjustments) | `LinealDescendant`, `SiblingBranch`, `FamilyCase`, `statutoryDistribute` | `statutory_shares_conserved`, `second_order_zero_when_first_order_present`, `subrogation_branch_sum_eq_share`, `subrogation_per_stirpes_conserved` |
| *Civil Code* Art. 1121(2) (and Patch Draft) | Simultaneous-death presumption defect ("neither has other heirs" deadlock + non-transitivity) | `diesBeforeLiteral`, `mutuallyEligible`, `resolveDeathOrderPatched` | `art1121_both_no_other_heirs_contradiction`, `art1121_kinship_not_transitive`, `art1121_patched_asymmetric` |
| *Civil Code* Arts. 1134–1137, Art. 1142(3) (and Patch) | Will date granularity limited to "year, month, and day," leaving multiple conflicting same-day wills without a unique maximum | `FormalWill`, `dateLater`, `resolveConflictingWillsPatched` | `art1142_same_day_wills_no_unique_latest`, `art1142_patched_strict_later_wins`, `art1142_patched_same_day_conflict_symmetric` |
| *Civil Code* Art. 1124(1) vs. Art. 1124(2) | Opposite silence deadlines and presumptions: no written renunciation before estate settlement deemed acceptance vs. no declaration within 60 days of knowledge deemed renunciation | `silenceOutcomeAfterDeadline` | `art1124_silence_asymmetry` |
| *Civil Code* Art. 1128(1) vs. Art. 1128(2) | Unbounded lineal subrogation depth vs. collateral subrogation truncated at generation 1 | `canSubrogateAtDepth` | `art1128_subrogation_depth_asymmetry` |

---

<!-- phase:v0.2 -->

## V. *Enterprise Bankruptcy Law* Skeleton & Semantic Mapping (`CnLaw/Semantics/Bankruptcy.lean`, Stage II v0.2 Increment)

### 1. Corpus Skeleton & Cross-Reference Verification

| Official Text File | `lexifina/china-law` Source Path | Lean 4 Skeleton Module | Articles | Paragraphs | Numbering Continuity Theorem |
|---|---|---|---:|---:|---|
| [`corpus/enterprise_bankruptcy_law.md`](../../corpus/enterprise_bankruptcy_law.md) | `法律/企业破产法` | `CnLaw.Generated.EnterpriseBankruptcyLaw` | 136 | 231 | `enterprise_bankruptcy_law_numbering_ok` |

- `all_resolved_refs_sound` (adds 49 verified in-corpus cross-references from the *Enterprise Bankruptcy Law* to the 90 from Phase 1, bringing the repository cumulative total to 139 unique, deduplicated targets proved live and valid).

### 2. Semantic Modeling & Proof Mapping

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Theorems |
|---|---|---|---|
| *Enterprise Bankruptcy Law* Arts. 109, 110 | Priority recovery from collateral and conversion of the deficiency into an ordinary claim | `securedRecoveryFen`, `securedDeficiencyFen`, `collateralSurplusFen` | `secured_claim_split_conserved`, `collateral_value_split_conserved` |
| *Enterprise Bankruptcy Law* Art. 43(1)–(2), Art. 113(1) | Distribution priority: bankruptcy expenses → common-benefit debts → employee claims → social insurance and taxes → ordinary bankruptcy claims | `waterfall`, `ClaimClasses`, `Distribution`, `liquidate` | `waterfall_conserved`, `waterfall_strict_priority`, `liquidate_conserved`, `liquidate_no_overpayment`, `liquidate_ordinary_paid_implies_senior_full`, `liquidate_tax_paid_implies_employee_full`, `liquidate_monotone_assets` |
| *Enterprise Bankruptcy Law* Art. 43(3), Art. 113(2) | Pro rata distribution within one rank (rounded down to the fen) | `proRataFen`, `proRataAll` | `proRata_le_claim`, `proRata_monotone_claim`, `proRata_sum_le_div`, `proRata_total_le_pool`, `div_add_div_le_add_div` |
| *Enterprise Bankruptcy Law* Arts. 41, 42, Art. 43(1) vs. Art. 43(2) (and Patch) | Due-date order dependence between "paid as they fall due" and "bankruptcy expenses first" | `ExpenseEvent`, `payAsYouGo`, `expensesByPriority` | `art43_pay_as_you_go_path_dependence`, `art43_patched_order_independent`, `art43_patched_fees_first` |
| *Enterprise Bankruptcy Law* Art. 59(3), Art. 61(1), Art. 64(1) (and Patch) | Dual threshold for ordinary resolutions and the split over the amount numerator | `Voter`, `Art64AmountReading`, `art64Passes`, `art64PatchedPasses` | `art64_secured_voter_amount_divergence`, `art64_unsecured_only_ratio_le_one`, `art64_patched_ratio_le_one`, `art64_patched_agrees_when_no_secured`, `amountWhere_mono`, `amountWhere_congr` |
| *Enterprise Bankruptcy Law* Art. 84(2) | Group voting on a draft reorganization plan (more than half of attendees + two thirds of the group's total claims) and the implicit attendance threshold | `art84GroupPasses` | `art84_fails_when_attendance_below_two_thirds`, `art84_unanimous_attendees_still_fail` |
| *Enterprise Bankruptcy Law* Art. 87(2)(3) | Ordinary creditors' liquidation recovery floor or adoption by their voting group | `art84GroupPasses`, `liquidate`, `art87OrdinaryCondition` | `art87_none_iff`, `art87_dissenting_group_iff`, `art87_one_fen_boundary`, `art87_zero_liquidation_floor`, `art87_assenting_group` |
| *Enterprise Bankruptcy Law* Art. 113(3) (and Patch) | Literal replacement of executive wages by the average wage, and the cap patch | `execWageLiteralFen`, `execWagePriorityFen`, `execWageOrdinaryFen` | `art113_exec_wage_literal_exceeds_actual_debt`, `art113_exec_wage_concrete_supervisor`, `exec_wage_patched_le_actual`, `exec_wage_patched_split_conserved`, `exec_wage_patched_eq_literal_when_high`, `exec_wage_patched_monotone` |
| *Enterprise Bankruptcy Law* Arts. 31, 32 (and Policy Alternative) | Avoidance look-back periods anchored on the acceptance date | `withinAvoidanceWindow`, `withinAvoidanceWindowPatched` | `avoidance_window_antitone_in_acceptance`, `avoidance_lost_by_acceptance_delay`, `art31_window_concrete_acceptance_delay`, `avoidance_patched_independent_of_acceptance`, `avoidance_patched_covers_review_period` |

Not modeled: the transitional rule in Article 132, Article 82(2) small-claims subgroups and tiered, deferred, or non-cash repayment valuation, the remaining conditions for court-imposed approval under Article 87, the rescission deadlines for executory contracts under Article 18, and every matter requiring case-by-case discretion by the people's court.

---

## VI. Supplement for Judicial Interpretations on Labor & Public-Institution Disputes (`CnLaw/Semantics/LaborDispute.lean`, Stage II v0.2 Increment)

Following the Phase-1 pilot, 6 judicial interpretations and replies on labor and public-institution personnel disputes were added (96 numbered articles plus 1 unnumbered reply preserving its original section numbering). This increment tracks the partial repeal of Article 32(1) of *Labor Dispute Interpretation (I)* effective `2025-09-01` via historical reference location, together with bounded rule models (18 public theorems) for Articles 18–20 of *Labor Dispute Interpretation (II)*, *Fa Shi [2026] No. 14* on full-time academic education service periods, and Article 3 of the *Work Injury Administrative Cases Provisions*. See [Labor and Public-Institution Disputes: Additional Judicial Interpretations](labor-judicial-interpretations.md) for official sources, version boundaries, and modeled-rule summaries.

---

## VII. Supplement for *Civil Code* & Related Civil Judicial Interpretations (`CnLaw/Semantics/CivilProcedureAndCompensation.lean`, Stage II v0.2 Increment)

Building on the existing Book VI (Succession) *Interpretation (I)*, this increment adds 26 officially promulgated *Civil Code* and related civil judicial interpretations and provisions (pinned by SHA-256 to the official promulgated or republished amended editions, integrated into `all_resolved_refs_sound`, and paired with 25 public theorems in `CnLaw/Semantics/CivilProcedureAndCompensation.lean`), covering Civil Code temporal effect and transitional rules (Construction II, Traffic II, Personal Injury), construction-price vs. mortgage and 10-day movable purchase-money super-priority gates, Traffic II actual-receipt caps and excess recourse, and personal-injury compensation-year age boundaries. See [Civil Code and Related Judicial Interpretations](civil-judicial-interpretations.md) for the complete 26-instrument register, version boundaries, and modeled-rule scope.

---

## VIII. *Company Law of the PRC* (2023 Revision) Skeleton & Semantic Mapping (`CnLaw/Semantics/CompanyLaw.lean`, Stage II v0.2 Increment)

### 1. Corpus Skeleton & Cross-Reference Verification

| Official Corpus File | `lexifina/china-law` Path | Lean 4 Skeleton Module | Articles | Paragraphs | Numbering Theorem |
|---|---|---|---:|---:|---|
| [`corpus/company_law.md`](../../corpus/company_law.md) | `法律/公司法` | `CnLaw.Generated.CompanyLaw` | 266 | 490 | `company_law_numbering_ok` |

- `all_resolved_refs_sound` (adds **84** verified live in-corpus cross-references from the *Company Law* to the prior 274, bringing the repository cumulative total to **358** unique deduplicated targets proved live and valid, alongside 1 historical repealed location and 329 external cross-Book *Civil Code* references).

### 2. Semantic Modeling & Proof Mapping (80 Semantic + 2 Skeleton Public Theorems)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Theorems |
|---|---|---|---|
| *Company Law* Art. 214(3) | Statutory-reserve conversion 25% retention floor and arbitrary finite-round anti-splitting | `reserveConversionValid`, `reserveConversionRoundsValid` | `art214_conversion_equity_conserved`, `art214_max_conversion_bound`, `art214_splitting_cannot_exceed_single_round`, `art214_arbitrary_rounds_cannot_exceed_single_round`, `art214_arbitrary_rounds_equity_conserved` |
| *Company Law* Arts. 142(3), 213 | No-par share minimum 1/2 registered-capital credit and capital-reserve conservation | `noParSplitValid`, `noParCapitalReserve` | `art142_no_par_conserved` |
| *Company Law* Arts. 236(2), 237 | Non-bankruptcy liquidation priority conservation, full prior satisfaction & Art. 237 insolvency branch | `LiquidationClaims`, `LiquidationDist`, `art237MustApplyBankruptcy`, `liquidateCompany` | `art236_liquidation_conserved`, `art236_shareholders_paid_implies_all_creditors_full`, `art236_solvent_liquidation_full_payment`, `art237_insolvent_leaves_zero_for_shareholders` |
| *Company Law* Art. 265(2) (vs. 2018 Art. 216(2) and Patch) | Exact 50% blind spot in strict literal model and monotonic patch | `isControllingLiteral`, `isControlling2018`, `isControllingPatched` | `art265_exact_half_excluded`, `art265_non_monotone_at_half`, `art265_2018_had_no_half_gap`, `art265_patched_monotone`, `art265_patched_exact_half_semantics`, `art265_patched_agrees_away_from_half` |
| *Company Law* Art. 252 (and Policy Option Patch) | Potential statutory penalty-range inversion via exact cross-multiplication and fen ceil/floor bounds | `art252OrdinaryFineValid`, `art252SeriousFineValid`, `art252SeriousMinCeilFen`, `art252SeriousMaxFloorFen`, `art252SeriousFinePatchedValid` | `art252_discrete_bounds_iff`, `art252_disjoint_penalty_inversion`, `art252_ceiling_inversion`, `art252_concrete_inversion`, `art252_patched_no_inversion`, `art252_patched_nonempty`, `art252_patched_iff_original_above_4m` |
| *Company Law* Arts. 115(1), 159(2) (Scheduling Observation, Not Listed as a Defect) | 15-day minimum EGM notice vs. 20-day share-register freeze overlap & `>= 20`-day compatibility | `MeetingKind`, `minNoticeDays`, `noticeValid`, `inRegisterFreezeLiteral`, `inRegisterFreezePatched` | `art159_egm_15day_overlaps_freeze_window`, `art159_egm_20day_notice_avoids_overlap`, `art159_concrete_scheduling_contrast`, `art159_patched_no_overlap_before_notice` |
| *Company Law* Arts. 52(2), 66(3) (with Largest-Remainder Allocation) | Conditional forfeited-equity supermajority deadlock and backfill conservation with Hamilton fen allocation | `llcSpecialResolutionLiteral`, `llcSpecialResolutionPatched`, `backfillNumerator`, `backfillFloorFen`, `maxRem`, `countPosRem`, `bumpFirstEq`, `applyBumps`, `backfillExactFen` | `art52_art66_reduction_deadlock_if_unadjusted`, `art52_art66_concrete_deadlock`, `art52_art66_patched_unanimous_passes`, `art52_backfill_empty_others_impossible`, `art52_raw_ratio_shortfall`, `art52_renormalized_rational_conserved`, `art52_floor_sum_le_forfeited`, `art52_exact_fen_conserved`, `art52_exact_fen_pointwise_bracket`, `art52_exact_fen_zero_weight_pays_zero`, `art52_backfill_concrete` |
| *Company Law* Art. 15(3) (with *Security System Interp.* Art. 10 and Patch) | Specific full-recusal guarantee scenarios (`.guaranteedControllerControlsAll`) & one-person JSC gap | `art15GuaranteePasses`, `GuaranteeCompanyProfile`, `securityInterpArt10BarsProceduralDefense`, `art15GuaranteePatched` | `art15_empty_eligible_impossible`, `art15_security_interp_gap_for_one_person_jsc`, `art15_patched_unblocks_empty_set`, `art15_patched_agrees_when_eligible_pos` |
| *Company Law* Art. 152(1) | Authorized capital 50% in 3 years: ordinary share-count ratio (static vs. hypothetical rolling) | `authCapStaticValid`, `applyDynamicTranches` | `art152_dynamic_two_tranches_dilutes_below_half`, `art152_static_preserves_two_thirds_share_ratio` |
| *Company Law* Arts. 116(2)–(3), 103, 104 | Zero statutory attendance quorum under stated preconditions vs. >50% founding-meeting quorum | `jscResolutionPasses`, `foundingMeetingPasses` | `art116_zero_quorum_single_share_passes`, `art103_founding_meeting_exceeds_quarter` |
| *Company Law* Arts. 68, 73, 116(1), 120, 124 (`CompanyLawGovernance.lean`) | Exact `> 1/2` vs. `>= 1/2` vs. `>= 2/3` thresholds, treasury-share exclusion monotonicity, board double-majority & even-board deadlock | `strictMajority`, `atLeastHalf`, `twoThirdsOrMore`, `jscOrdinaryWithTreasury`, `boardQuorumMet`, `boardResolutionPasses` | `strictMajority_vs_atLeastHalf_even`, `twoThirds_implies_strictMajority`, `strictMajority_exclusive`, `jsc_treasury_exclusion_monotone_ordinary`, `jsc_treasury_exclusion_flips_outcome`, `board_invalid_inputs_rejected`, `board_majority_implies_quorum`, `board_even_deadlock` |
| *Company Law* Art. 139 (`CompanyLawGovernance.lean`) | Listed-company related-director recusal dual threshold, `< 3` submission to shareholders & 3-of-4 unanimous threshold | `RelatedBoardOutcome`, `listedRelatedBoardOutcome` | `art139_invalid_attendance_rejected`, `art139_lt3_unrelated_always_submits_to_shareholders`, `art139_insufficient_quorum_rejected`, `art139_four_unrelated_three_attending_requires_unanimous` |
| *Company Law* Art. 210 (`CompanyLawGovernance.lean`) | Universal 50% statutory-reserve step jump, monotone capped top-up interpretation & annual profit allocation conservation | `statReserveRequiredLiteral`, `statReserveRequiredCapped`, `maxDistributableLiteral`, `maxDistributableCapped` | `art210_literal_50pct_cliff_universal`, `art210_literal_50pct_cliff_concrete`, `art210_capped_monotone_distributable`, `art210_capped_agrees_away_from_cap`, `art210_profit_allocation_conserved` |
| *Company Law* Arts. 214(2), 225 (`CompanyLawGovernance.lean`) | Strict loss-coverage waterfall (discretionary/statutory -> capital reserve -> simplified reduction), immediate post-reduction dividend lock & 5x-profit unlock floor | `LossCoverInput`, `LossCoverResult`, `coverLossWaterfall`, `canDistributeAfterSimpleReduction` | `loss_waterfall_conserved`, `loss_waterfall_no_simple_reduction_when_disabled`, `loss_waterfall_capital_reserve_priority`, `loss_waterfall_simple_reduction_priority`, `art225_post_reduction_blocks_immediate_dividend`, `art225_statutory_only_requires_5x_profit` |
| *Company Law* Arts. 47, 51, 52, 98, 107, 224(2) (`CompanyLawGovernance.lean`) | Capital-call & forfeiture lifecycle state machine (full `Option` defensive bounds), dispatch-vs-receipt timing asymmetry & 45-day reduction notice window squeeze | `EquityState`, `stepPayFull`, `stepSendCallNotice`, `stepSendForfeitureNotice`, `stepDisposeWithin6Months`, `stepTriggerOtherShareholdersLiability`, `forfeitureObjectionDeadline`, `minCapReductionCompletionDay` | `art52_payFull_after_forfeiture_none`, `art52_short_grace_period_rejected`, `art52_call_requires_overdue_unpaid`, `art52_valid_call_transitions`, `art52_premature_forfeiture_rejected`, `art52_forfeiture_requires_valid_board_resolution`, `art52_forfeiture_requires_prior_call`, `art52_valid_forfeiture_transitions`, `art52_disposal_and_liability_exclusive`, `art52_forfeiture_effective_vs_objection_asymmetry`, `art52_art224_reduction_window_squeeze` |

Not modeled: transitional 5-year paid-in capital adjustment rules for pre-2024 companies under Article 266(2) (delegated to State Council regulations), detailed multi-class share combinations under Articles 144–146, listed-company CSRC rules, and the 103 open-textured articles reserved for registry and judicial discretion.
