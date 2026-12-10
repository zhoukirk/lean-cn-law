# 法条与 Lean 4 形式化声明映射表（Legal Mapping）

本索引提供中国现行法律条文（`corpus/*.md`）与仓库内 Lean 4 模块、结构化数据、可执行函数及证明定理的双向检索，方便法学审阅者核对“哪一条法条对应哪一段代码与定理”。

---

## 一、全量骨架层（自动抽取与内核校验）

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/labor_contract_law.md`](../corpus/labor_contract_law.md) | `法律/劳动合同法` | `CnLaw.Generated.LaborContractLaw` | 98 | 152 | `labor_contract_law_numbering_ok` |
| [`corpus/labor_contract_law_impl.md`](../corpus/labor_contract_law_impl.md) | `行政法规/中华人民共和国劳动合同法实施条例` | `CnLaw.Generated.LaborContractLawImpl` | 38 | 40 | `labor_contract_law_impl_numbering_ok` |
| [`corpus/income_tax_law.md`](../corpus/income_tax_law.md) | `法律/个人所得税法` | `CnLaw.Generated.IncomeTaxLaw` | 22 | 43 | `income_tax_law_numbering_ok` |
| [`corpus/income_tax_impl.md`](../corpus/income_tax_impl.md) | `行政法规/中华人民共和国个人所得税法实施条例` | `CnLaw.Generated.IncomeTaxImpl` | 36 | 52 | `income_tax_impl_numbering_ok` |
| [`corpus/civil_code_succession.md`](../corpus/civil_code_succession.md) | `法律/民法典`（第1119–1163条） | `CnLaw.Generated.CivilCodeSuccession` | 45 | 71 | `civil_code_succession_numbering_ok` |
| [`corpus/civil_code_succession_interp1.md`](../corpus/civil_code_succession_interp1.md) | `司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）` | `CnLaw.Generated.CivilCodeSuccessionInterp1` | 45 | 52 | `civil_code_succession_interp1_numbering_ok` |

跨文本结构证明位于 [`CnLaw/Generated/SkeletonProofs.lean`](../CnLaw/Generated/SkeletonProofs.lean)：
- `all_resolved_refs_sound`（证明全部 90 处体内唯一去重交叉引用目标真实存在且现行有效）
- `labor_hierarchy_ok`、`tax_hierarchy_ok`、`succession_hierarchy_ok`（证明上下位法效力位阶一致）

---

## 二、《劳动合同法》及《实施条例》语义映射（`CnLaw/Semantics/LaborContract.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《劳动合同法》第12条、第19条第1/3款、第70条 | 合同类型与最长试用期上限（1/2/6个月、非全日制与任务型0个月） | `ContractKind`, `maxProbationMonths` | `probation_cliff_at_36_months` |
| 《劳动合同法》第20条 + 《实施条例》第15条 | 试用期工资底线（80%与当地最低工资） | `minProbationWageFen` | — |
| 《劳动合同法》第14条第2款第(三)项 + 第44条第(一)项 | 连续两次固定期限合同续订无固定期限的北京/上海口径分歧 | `Art14SecondTermInterpretation`, `mustSignOpenEnded` | `art14_interpretation_divergence` |
| 《劳动合同法》第47条第1款、第2款 | 经济补偿计算（半月折算、3倍社平与12年双封顶） | `Tenure`, `countedHalfMonths`, `severanceFen` | `severance_monotone_when_tenure_le_12y`, `severance_non_monotone_cliff`, `severance_cliff_concrete_20y` |
| 《劳动合同法》第47条第2款（修法草案补丁） | 方案 A（解除12年耦合）与方案 B（统一36倍社平总额上限） | `severancePatchedFen`, `severancePatchedTotalCapFen` | `severance_patched_monotone_wage`, `severance_patched_monotone_tenure`, `severance_total_cap_monotone_wage`, `severance_total_cap_monotone_tenure` |
| 《劳动合同法》第87条 + 《实施条例》第25条 | 违法解除/终止赔偿金（2N） | `unlawfulTerminationDamagesFen` | `unlawful_damages_eq_two_times_severance` |
| 《劳动合同法》第40条、第47条第3款 + 《实施条例》第20条 | 代通知金（上月工资）vs 经济补偿（12个月均薪）口径对比及统一补丁 | `noticePayFen`, `avg12MonthWageFen`, `noticePayPatchedFen` | `notice_pay_base_divergence`, `notice_pay_patched_eq_severance_base` |
| 《劳动合同法》第82条第1款 + 《实施条例》第6条、第7条 | 未签书面合同双倍工资差额月数上限（11个月） | `doubleWagePenaltyMonths` | `double_wage_max_11_months` |

---

## 三、《个人所得税法》及年终奖政策映射（`CnLaw/Semantics/IncomeTax.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《个人所得税法》第2条第1款第1–4项、第6条第2款 | 综合所得（工资100%、劳务80%、特许权80%、稿酬56%） | `ComprehensiveGross`, `comprehensiveIncomeAmountFen` | — |
| 《暂行办法》（国发〔2023〕13号提高标准后）第20条 | 七项专项附加扣除与房贷/房租互斥 | `SpecialAdditionalDeductions`, `specialAdditionalTotalFen` | — |
| 《个人所得税法》第3条第(一)项、第6条第1款第(一)项及税率表一 | 7级超额累进速算扣除法 vs 逐级分段累加法 | `comprehensiveTaxQuickFen`, `comprehensiveTaxBracketSumFen`, `comprehensiveNetFen` | `comprehensive_quick_eq_bracket_sum`, `comprehensive_net_monotone`, `comprehensive_net_strictly_monotone_yuan` |
| 财税〔2018〕164号 & 财政部 税务总局公告2023年第30号 | 年终奖单独计税公式与6大跳档悬崖 | `bonusSeparateTaxFen`, `bonusSeparateNetFen` | `bonus_cliff_36k` .. `bonus_cliff_960k`, `bonus_all_six_cliffs` |
| 年终奖政策衔接修法草案 | 将月速算扣除数修正为 `12 × 月速算扣除数` | `bonusPatchedTaxFen`, `bonusPatchedNetFen` | `bonus_patched_monotone`, `bonus_patched_strictly_monotone_yuan` |
| 《个人所得税法》第6条第1款第(一)项 vs 2023年第30号公告第2条 | 低薪“负税基陷阱”与自动择优 | `totalTaxSeparateFen`, `totalTaxCombinedFen`, `optimalBonusChoice` | `optimalBonusChoice_spec`, `combined_zero_when_total_le_deduction`, `separate_tax_negative_base_trap` |

---

## 四、《民法典》第六编（继承）及司法解释（一）映射（`CnLaw/Semantics/Succession.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《民法典》第1123条 | 遗赠扶养协议 > 遗嘱/遗赠 > 法定继承 | `SuccessionMode`, `resolveSuccessionMode` | `mode_priority_agreement` |
| 《民法典》第1125条第1–2款 | 继承权绝对丧失（1-2项）与宽恕恢复（3-5项） | `DisqualifyReason`, `retainsRight` | `absolute_cannot_be_forgiven`, `relative_forgiven_restores` |
| 《民法典》第1127、1128、1129、1130(1)、1155、1160条 | 法定继承均等基准全量分配（直系无限代位、旁系1代代位、丧偶儿媳/女婿、胎儿保留份、收归国有/集体；不含酌情增减分产） | `LinealDescendant`, `SiblingBranch`, `FamilyCase`, `statutoryDistribute` | `statutory_shares_conserved`, `second_order_zero_when_first_order_present`, `subrogation_branch_sum_eq_share`, `subrogation_per_stirpes_conserved` |
| 《民法典》第1121条第2款（及补丁草案） | 同一事件死亡先后推定漏洞（均无其他继承人死锁 + 非传递性） | `diesBeforeLiteral`, `mutuallyEligible`, `resolveDeathOrderPatched` | `art1121_both_no_other_heirs_contradiction`, `art1121_kinship_not_transitive`, `art1121_patched_asymmetric` |
| 《民法典》第1134–1137条、第1142条第3款（及补丁） | 遗嘱日期仅到“年、月、日”导致同日多份抵触遗嘱无唯一最大值 | `FormalWill`, `dateLater`, `resolveConflictingWillsPatched` | `art1142_same_day_wills_no_unique_latest`, `art1142_patched_strict_later_wins`, `art1142_patched_same_day_conflict_symmetric` |
| 《民法典》第1124条第1款 vs 第2款 | 沉默期限与推定相反：遗产处理前未书面放弃视为接受 vs 知悉后60日未表示视为放弃 | `silenceOutcomeAfterDeadline` | `art1124_silence_asymmetry` |
| 《民法典》第1128条第1款 vs 第2款 | 直系代位无限深度 vs 旁系代位截断于第1代 | `canSubrogateAtDepth` | `art1128_subrogation_depth_asymmetry` |

---

<!-- phase:v0.2 -->

## 五、《企业破产法》骨架与语义映射（`CnLaw/Semantics/Bankruptcy.lean`，第二阶段 v0.2 增量）

### 1. 语料骨架与交叉引用验证

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/enterprise_bankruptcy_law.md`](../corpus/enterprise_bankruptcy_law.md) | `法律/企业破产法` | `CnLaw.Generated.EnterpriseBankruptcyLaw` | 136 | 231 | `enterprise_bankruptcy_law_numbering_ok` |

- `all_resolved_refs_sound`（在第一期 90 处基础上新增《企业破产法》49 处体内交叉引用，全库累计 139 处唯一去重目标经证明全部真实存在且现行有效）。

### 2. 语义建模与证明映射

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《企业破产法》第109条、第110条 | 别除权优先受偿与不足额转普通债权 | `securedRecoveryFen`, `securedDeficiencyFen`, `collateralSurplusFen` | `secured_claim_split_conserved`, `collateral_value_split_conserved` |
| 《企业破产法》第43条第1–2款、第113条第1款 | 破产费用 → 共益债务 → 职工债权 → 社保与税款 → 普通破产债权的清偿顺位 | `waterfall`, `ClaimClasses`, `Distribution`, `liquidate` | `waterfall_conserved`, `waterfall_strict_priority`, `liquidate_conserved`, `liquidate_no_overpayment`, `liquidate_ordinary_paid_implies_senior_full`, `liquidate_tax_paid_implies_employee_full`, `liquidate_monotone_assets` |
| 《企业破产法》第43条第3款、第113条第2款 | 同一顺序按比例分配（向下取整到分） | `proRataFen`, `proRataAll` | `proRata_le_claim`, `proRata_monotone_claim`, `proRata_sum_le_div`, `proRata_total_le_pool`, `div_add_div_le_add_div` |
| 《企业破产法》第41条、第42条、第43条第1款 vs 第2款（及补丁） | “随时清偿”与“先行清偿破产费用”的到期先后依赖 | `ExpenseEvent`, `payAsYouGo`, `expensesByPriority` | `art43_pay_as_you_go_path_dependence`, `art43_patched_order_independent`, `art43_patched_fees_first` |
| 《企业破产法》第59条第3款、第61条第1款、第64条第1款（及补丁） | 一般决议双重门槛与债权额分子口径分裂 | `Voter`, `Art64AmountReading`, `art64Passes`, `art64PatchedPasses` | `art64_secured_voter_amount_divergence`, `art64_unsecured_only_ratio_le_one`, `art64_patched_ratio_le_one`, `art64_patched_agrees_when_no_secured`, `amountWhere_mono`, `amountWhere_congr` |
| 《企业破产法》第84条第2款 | 重整计划草案分组表决（出席人数过半 + 该组债权总额三分之二）与隐含出席门槛 | `art84GroupPasses` | `art84_fails_when_attendance_below_two_thirds`, `art84_unanimous_attendees_still_fail` |
| 《企业破产法》第87条第2款第3项 | 普通债权清偿比例的清算底线，或普通债权组已通过 | `art84GroupPasses`, `liquidate`, `art87OrdinaryCondition` | `art87_none_iff`, `art87_dissenting_group_iff`, `art87_one_fen_boundary`, `art87_zero_liquidation_floor`, `art87_assenting_group` |
| 《企业破产法》第113条第3款（及补丁） | 董事、监事和高级管理人员工资“按照平均工资计算”的字面替换与封顶补丁 | `execWageLiteralFen`, `execWagePriorityFen`, `execWageOrdinaryFen` | `art113_exec_wage_literal_exceeds_actual_debt`, `art113_exec_wage_concrete_supervisor`, `exec_wage_patched_le_actual`, `exec_wage_patched_split_conserved`, `exec_wage_patched_eq_literal_when_high`, `exec_wage_patched_monotone` |
| 《企业破产法》第31条、第32条（及政策备选） | 撤销权临界期以受理日为锚 | `withinAvoidanceWindow`, `withinAvoidanceWindowPatched` | `avoidance_window_antitone_in_acceptance`, `avoidance_lost_by_acceptance_delay`, `art31_window_concrete_acceptance_delay`, `avoidance_patched_independent_of_acceptance`, `avoidance_patched_covers_review_period` |

未建模事项：第132条历史过渡规则、第82条第2款小额债权组与阶梯/延期/非现金清偿估值、第87条强制批准的其余条件、第18条待履行合同的解除期限，以及一切需要人民法院个案裁量的事项。

---

## 六、劳动与人事争议司法解释增补（`CnLaw/Semantics/LaborDispute.lean`，第二阶段 v0.2 增量）

第一期试点之后新增 6 份劳动与人事争议司法解释及批复（共 96 条编号条文 + 1 份保留原分段的无条号批复），涵盖《劳动争议司法解释（一）》第 32 条第 1 款自 2025-09-01 废止的局部时效追溯与历史引用定位，以及《劳动争议司法解释（二）》第 18–20 条、事业单位全日制学历教育服务期批复（法释〔2026〕14 号）、《工伤保险行政案件规定》第 3 条的小范围规则模型（18 条公开定理）。完整语料来源、版本边界与核心规则说明见 [劳动与人事争议：司法解释增补](labor-judicial-interpretations.md)。

---

## 七、民法典配套及相关司法解释增补（`CnLaw/Semantics/CivilProcedureAndCompensation.lean`，第二阶段 v0.2 增量）

在继承编既有基础上新增 26 件民法典配套及相关民事司法解释与规定（以官方正式版本及修正重刊文本固定 SHA-256，纳入 `all_resolved_refs_sound` 全库跨条文引用验证与 `CnLaw/Semantics/CivilProcedureAndCompensation.lean` 边界核验模块，含 25 条公开定理），覆盖民法典时间效力与建工/道交/人身损害过渡边界、建工价款与动产价款超级优先权登记顺位、交通事故实际受偿上限与追偿及人身损害赔偿年限边界。完整 26 件语料清单、版本边界与规则说明见 [民法典配套及相关司法解释](civil-judicial-interpretations.md)。

---

## 八、《中华人民共和国公司法》（2023 修订）骨架与语义映射（`CnLaw/Semantics/CompanyLaw.lean`，第二阶段 v0.2 增量）

### 1. 语料骨架与交叉引用验证

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/company_law.md`](../corpus/company_law.md) | `法律/公司法` | `CnLaw.Generated.CompanyLaw` | 266 | 490 | `company_law_numbering_ok` |

- `all_resolved_refs_sound`（在既有 274 处基础上新增《公司法》84 处体内交叉引用，全库累计 **358 处**唯一去重目标经证明全部真实存在且现行有效，另有 1 处已废止历史引用及 329 处《民法典》跨编外部引用）。

### 2. 语义建模与证明映射（共 80 条公开语义定理 + 2 条骨架定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《公司法》第214条第3款 | 法定公积金转增注册资本 25% 留存底线与任意有限轮次抗分拆 | `reserveConversionValid`, `reserveConversionRoundsValid` | `art214_conversion_equity_conserved`, `art214_max_conversion_bound`, `art214_splitting_cannot_exceed_single_round`, `art214_arbitrary_rounds_cannot_exceed_single_round`, `art214_arbitrary_rounds_equity_conserved` |
| 《公司法》第142条第3款、第213条 | 无面额股计入注册资本二分之一底线与资本公积金守恒 | `noParSplitValid`, `noParCapitalReserve` | `art142_no_par_conserved` |
| 《公司法》第236条第2款、第237条 | 非破产清算分配顺位守恒、全额先偿与资不抵债转破产分流 | `LiquidationClaims`, `LiquidationDist`, `art237MustApplyBankruptcy`, `liquidateCompany` | `art236_liquidation_conserved`, `art236_shareholders_paid_implies_all_creditors_full`, `art236_solvent_liquidation_full_payment`, `art237_insolvent_leaves_zero_for_shareholders` |
| 《公司法》第265条第（二）项（对照 2018 年第216条及补丁） | “控股股东”严格字面模型在 50% 处的漏空与单调补丁 | `isControllingLiteral`, `isControlling2018`, `isControllingPatched` | `art265_exact_half_excluded`, `art265_non_monotone_at_half`, `art265_2018_had_no_half_gap`, `art265_patched_monotone`, `art265_patched_exact_half_semantics`, `art265_patched_agrees_away_from_half` |
| 《公司法》第252条（及政策备选补丁） | 虚假出资/未按期出资法定罚款区间潜在倒挂（精确交叉相乘与按分上下取整） | `art252OrdinaryFineValid`, `art252SeriousFineValid`, `art252SeriousMinCeilFen`, `art252SeriousMaxFloorFen`, `art252SeriousFinePatchedValid` | `art252_discrete_bounds_iff`, `art252_disjoint_penalty_inversion`, `art252_ceiling_inversion`, `art252_concrete_inversion`, `art252_patched_no_inversion`, `art252_patched_nonempty`, `art252_patched_iff_original_above_4m` |
| 《公司法》第115条第1款、第159条第2款（排期模型观察，未计入缺陷表） | 临时股东会 15 日最短通知与 20 日名册冻结期排期窗口重叠及可兼容路径 | `MeetingKind`, `minNoticeDays`, `noticeValid`, `inRegisterFreezeLiteral`, `inRegisterFreezePatched` | `art159_egm_15day_overlaps_freeze_window`, `art159_egm_20day_notice_avoids_overlap`, `art159_concrete_scheduling_contrast`, `art159_patched_no_overlap_before_notice` |
| 《公司法》第52条第2款、第66条第3款（及最大余数法补缴规则） | 失权股权减资表决权条件僵局、有效分母守恒与按分最大余数法逐户/总额守恒 | `llcSpecialResolutionLiteral`, `llcSpecialResolutionPatched`, `backfillNumerator`, `backfillFloorFen`, `maxRem`, `countPosRem`, `bumpFirstEq`, `applyBumps`, `backfillExactFen` | `art52_art66_reduction_deadlock_if_unadjusted`, `art52_art66_concrete_deadlock`, `art52_art66_patched_unanimous_passes`, `art52_backfill_empty_others_impossible`, `art52_raw_ratio_shortfall`, `art52_renormalized_rational_conserved`, `art52_floor_sum_le_forfeited`, `art52_exact_fen_conserved`, `art52_exact_fen_pointwise_bracket`, `art52_exact_fen_zero_weight_pays_zero`, `art52_backfill_concrete` |
| 《公司法》第15条第3款（联动《担保制度解释》第10条及补丁） | 特定全员回避场景（含 `.guaranteedControllerControlsAll`）内部决议空集与一人股份公司空白 | `art15GuaranteePasses`, `GuaranteeCompanyProfile`, `securityInterpArt10BarsProceduralDefense`, `art15GuaranteePatched` | `art15_empty_eligible_impossible`, `art15_security_interp_gap_for_one_person_jsc`, `art15_patched_unblocks_empty_set`, `art15_patched_agrees_when_eligible_pos` |
| 《公司法》第152条第1款 | 授权资本制“三年内 50%”普通股股本数量占比（静态累计 vs 假设动态滚雪球） | `authCapStaticValid`, `applyDynamicTranches` | `art152_dynamic_two_tranches_dilutes_below_half`, `art152_static_preserves_two_thirds_share_ratio` |
| 《公司法》第116条第2–3款、第103条、第104条 | 限定前提下股份公司股东会无最低出席门槛 vs 成立大会过半出席门槛 | `jscResolutionPasses`, `foundingMeetingPasses` | `art116_zero_quorum_single_share_passes`, `art103_founding_meeting_exceeds_quarter` |
| 《公司法》第68、73、116第1款、120、124条（`CompanyLawGovernance.lean`） | 过半数/二分之一以上/三分之二以上精确区分、库存股剔除单调性、董事会双过半与偶数僵局 | `strictMajority`, `atLeastHalf`, `twoThirdsOrMore`, `jscOrdinaryWithTreasury`, `boardQuorumMet`, `boardResolutionPasses` | `strictMajority_vs_atLeastHalf_even`, `twoThirds_implies_strictMajority`, `strictMajority_exclusive`, `jsc_treasury_exclusion_monotone_ordinary`, `jsc_treasury_exclusion_flips_outcome`, `board_invalid_inputs_rejected`, `board_majority_implies_quorum`, `board_even_deadlock` |
| 《公司法》第139条（`CompanyLawGovernance.lean`） | 上市公司关联董事回避双门槛、不足三人提交股东会与四缺一实质全票门槛 | `RelatedBoardOutcome`, `listedRelatedBoardOutcome` | `art139_invalid_attendance_rejected`, `art139_lt3_unrelated_always_submits_to_shareholders`, `art139_insufficient_quorum_rejected`, `art139_four_unrelated_three_attending_requires_unanimous` |
| 《公司法》第210条（`CompanyLawGovernance.lean`） | 法定公积金 50% 停提线全称跳变、差额补足单调口径与当年税后利润分配全额守恒 | `statReserveRequiredLiteral`, `statReserveRequiredCapped`, `maxDistributableLiteral`, `maxDistributableCapped` | `art210_literal_50pct_cliff_universal`, `art210_literal_50pct_cliff_concrete`, `art210_capped_monotone_distributable`, `art210_capped_agrees_away_from_cap`, `art210_profit_allocation_conserved` |
| 《公司法》第214条第2款、第225条（`CompanyLawGovernance.lean`） | 任意+法定→资本公积金→简易减资严格补亏瀑布、减资完成瞬间禁红与 5 倍利润解禁门槛 | `LossCoverInput`, `LossCoverResult`, `coverLossWaterfall`, `canDistributeAfterSimpleReduction` | `loss_waterfall_conserved`, `loss_waterfall_no_simple_reduction_when_disabled`, `loss_waterfall_capital_reserve_priority`, `loss_waterfall_simple_reduction_priority`, `art225_post_reduction_blocks_immediate_dividend`, `art225_statutory_only_requires_5x_profit` |
| 《公司法》第47、51、52、98、107、224第2款（`CompanyLawGovernance.lean`） | 催缴失权生命周期状态机全量 `Option` 边界、发信生效与到达起算时间差、45 日减资公告期窗口挤压 | `EquityState`, `stepPayFull`, `stepSendCallNotice`, `stepSendForfeitureNotice`, `stepDisposeWithin6Months`, `stepTriggerOtherShareholdersLiability`, `forfeitureObjectionDeadline`, `minCapReductionCompletionDay` | `art52_payFull_after_forfeiture_none`, `art52_short_grace_period_rejected`, `art52_call_requires_overdue_unpaid`, `art52_valid_call_transitions`, `art52_premature_forfeiture_rejected`, `art52_forfeiture_requires_valid_board_resolution`, `art52_forfeiture_requires_prior_call`, `art52_valid_forfeiture_transitions`, `art52_disposal_and_liability_exclusive`, `art52_forfeiture_effective_vs_objection_asymmetry`, `art52_art224_reduction_window_squeeze` |

未建模事项：第 266 条第 2 款存量公司五年出资期限过渡安排（由国务院另行规定）、第 144–146 条类别股精细组合表决、上市证券监管细则以及一切需要公司登记机关或人民法院个案裁量的开放纹理条款（103 条）。
