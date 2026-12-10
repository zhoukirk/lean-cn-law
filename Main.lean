import CnLaw

open CnLaw
open CnLaw.Generated
open CnLaw.Semantics.LaborContract
open CnLaw.Semantics.IncomeTax
open CnLaw.Semantics.Succession
open CnLaw.Semantics.Bankruptcy
open CnLaw.Semantics.LaborDispute
open CnLaw.Semantics.CivilProcedureAndCompensation
open CnLaw.Semantics.CompanyLaw
open CnLaw.Semantics.CompanyLawGovernance

private def formatFen (fen : Nat) : String :=
  let yuan := fen / 100
  let cents := fen % 100
  let centStr := if cents < 10 then s!"0{cents}" else s!"{cents}"
  s!"{yuan}.{centStr} 元"

private def formatFrac (f : Frac) : String :=
  let g := Nat.gcd f.num f.den
  if g == 0 then s!"{f.num}/{f.den}" else s!"{f.num / g}/{f.den / g}"

def main : IO Unit := do
  IO.println "======================================================================"
  IO.println "  lean-cn-law 中国法律 Lean 4 形式化核验与立法漏洞审计报告"
  IO.println "======================================================================"

  let allSections := allStatutes.flatMap (·.sections)
  let numbered := allSections.filter (·.articleNo > 0)
  let unnumbered := allSections.filter (·.articleNo == 0)
  let totalArts := numbered.length
  let totalOpenTex := countOpenTextureSections numbered
  IO.println s!"[1] 规范骨架覆盖与内核证明（Skeleton Layer）"
  IO.println s!"    - 收录法规/解释数量: {allStatutes.length} 部"
  IO.println s!"    - 条文总数: {totalArts} 条；无条号正文: {unnumbered.length} 个"
  IO.println s!"    - 快照有效、可定位的交叉引用: {resolvedRefs.length} 处（allRefsOk = {allRefsOk resolvedRefs}）"
  IO.println s!"    - 可定位但涉及已废止条款的历史引用: {historicalRefs.length} 处"
  IO.println s!"    - 开放纹理/人类裁量条款数: {totalOpenTex} / {totalArts} 条"
  for st in allStatutes do
    let ot := countOpenTextureSections st.sections
    if st.expectedStartArticle == 0 then
      IO.println s!"      * {st.titleZh}（{st.level.labelZh}）: {st.sections.length} 个无条号正文，含开放纹理节点 {ot} 个"
    else
      IO.println s!"      * {st.titleZh}（{st.level.labelZh}）: {st.sections.length} 条, 编号连续={statuteNumberingOk st}, 开放纹理={ot} 条"

  IO.println ""
  IO.println "[2] 专题一：《劳动合同法》现行计算与修法补丁对比"
  let t20 : Tenure := { fullYears := 20, extraMonths := 0 }
  let avg := 1_000_000 -- 社平 10,000 元
  let wBefore := 3_000_000 -- 30,000 元
  let wAfter := 3_000_100  -- 30,001 元
  IO.println s!"    - 第47条第2款“双封顶”非单调悬崖（20年工龄，社平 {formatFen avg}）:"
  IO.println s!"      * 现行法 | 月薪 30,000 元 -> N = {formatFen (severanceFen t20 wBefore avg)}, 2N = {formatFen (unlawfulTerminationDamagesFen t20 wBefore avg)}"
  IO.println s!"      * 现行法 | 月薪 30,001 元 -> N = {formatFen (severanceFen t20 wAfter avg)}, 2N = {formatFen (unlawfulTerminationDamagesFen t20 wAfter avg)}"
  IO.println s!"      * 修法补丁 | 月薪 30,000 元 -> N = {formatFen (severancePatchedFen t20 wBefore avg)}"
  IO.println s!"      * 修法补丁 | 月薪 30,001 元 -> N = {formatFen (severancePatchedFen t20 wAfter avg)} （已证明全局单调，悬崖消除）"
  IO.println s!"    - 第19条试用期阶梯跳变: 35个月合同上限 = {maxProbationMonths (.fixedTerm 35)} 个月 vs 36个月合同上限 = {maxProbationMonths (.fixedTerm 36)} 个月"

  IO.println ""
  IO.println "[3] 专题二：《个人所得税法》年终奖六大悬崖与补丁对比"
  let cliffs : List (Nat × Nat) :=
    [ (3_600_000, 3_600_100)
    , (14_400_000, 14_400_100)
    , (30_000_000, 30_000_100)
    , (42_000_000, 42_000_100)
    , (66_000_000, 66_000_100)
    , (96_000_000, 96_000_100) ]
  for (b1, b2) in cliffs do
    let n1 := bonusSeparateNetFen b1
    let n2 := bonusSeparateNetFen b2
    let p1 := bonusPatchedNetFen b1
    let p2 := bonusPatchedNetFen b2
    IO.println s!"    - 奖金 {formatFen b1} -> {formatFen b2}:"
    IO.println s!"      * 现行单独计税净得: {formatFen n1} -> {formatFen n2} (倒挂损失: {formatFen (n1 - n2)})"
    IO.println s!"      * 修法补丁(12x扣除)净得: {formatFen p1} -> {formatFen p2} (净增: {formatFen (p2 - p1)})"
  let taxSep := totalTaxSeparateFen 5_000_000 8_400_000 3_000_000
  let taxComb := totalTaxCombinedFen 5_000_000 8_400_000 3_000_000
  IO.println s!"    - 低薪“负税基陷阱”（年薪5万、扣除8.4万、年终奖3万）: 单独计税={formatFen taxSep} vs 合并计税={formatFen taxComb}"

  IO.println ""
  IO.println "[4] 专题三：《民法典》继承编（第1119–1163条）漏洞与守恒验证"
  let pA : DisasterPerson := { id := "甲", hasOtherHeirs := false, generation := 1 }
  let pB : DisasterPerson := { id := "乙", hasOtherHeirs := false, generation := 1 }
  IO.println s!"    - 第1121条第2款“均无其他继承人”字面死锁: coveredByClause2={coveredByClause2 pA pB}, 甲先死={diesBeforeLiteral pA pB}, 乙先死={diesBeforeLiteral pB pA}"
  IO.println s!"    - 第1121条补丁裁决结果: {repr (resolveDeathOrderPatched pA pB)}（严格反对称、全覆盖）"
  let fam : FamilyCase :=
    { spouseId := some "配偶"
      children :=
        [ LinealDescendant.mk "长子" true []
        , LinealDescendant.mk "先亡次子" false
            [ LinealDescendant.mk "孙甲" true []
            , LinealDescendant.mk "孙乙" true [] ] ]
      livingParentIds := []
      widowedInLawIds := []
      hasFetus := false
      siblings := []
      grandparentIds := [] }
  let out := statutoryDistribute fam
  IO.println "    - 代位继承份额守恒示例（配偶 + 长子 + 先亡次子之二孙）:"
  for (who, sh) in out.firstOrderShares do
    IO.println s!"      * {who}: {formatFrac sh}"
  IO.println s!"      * 分配总和: {formatFrac (Frac.sum (out.firstOrderShares.map Prod.snd))}（Lean 4 已证对任意家庭结构恒等于 1/1）"

  IO.println ""
  IO.println "[5] 专题四：《企业破产法》清偿顺位守恒与表决门槛核验"
  let classes : ClaimClasses :=
    { feesFen := 50_000_000, commonBenefitFen := 30_000_000, employeeFen := 120_000_000
      taxSocialFen := 80_000_000, ordinaryFen := 1_000_000_000 }
  let estate := 400_000_000
  let dist := liquidate estate classes
  IO.println s!"    - 第113条清偿顺位（破产财产 {formatFen estate}，债权总额 {formatFen classes.totalFen}）:"
  IO.println s!"      * 破产费用 {formatFen dist.feesFen} / 共益债务 {formatFen dist.commonBenefitFen} / 职工债权 {formatFen dist.employeeFen} / 社保与税款 {formatFen dist.taxSocialFen} / 普通债权 {formatFen dist.ordinaryFen}"
  IO.println s!"      * 分配总额: {formatFen dist.totalFen}（Lean 4 已证恒等于 min(破产财产, 债权总额)，且无清偿倒挂）"
  let cb : ExpenseEvent := { kind := .commonBenefit, amountFen := 60_000_000 }
  let fee : ExpenseEvent := { kind := .fee, amountFen := 80_000_000 }
  let paidGo := payAsYouGo 100_000_000 [cb, fee]
  let paidRank := expensesByPriority 100_000_000 [cb, fee]
  IO.println s!"    - 第43条路径依赖（财产 100 万元，共益债务 60 万元先到期，破产费用 80 万元后到期）:"
  IO.println s!"      * 随时清偿 | 破产费用 {formatFen paidGo.feesFen}, 共益债务 {formatFen paidGo.commonBenefitFen}"
  IO.println s!"      * 静态顺位 | 破产费用 {formatFen paidRank.feesFen}, 共益债务 {formatFen paidRank.commonBenefitFen}"
  let voters : List Voter :=
    [ { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
    , { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
    , { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
    , { claimFen := 600_000_000, secured := false, attends := true, votesYes := false }
    , { claimFen := 400_000_000, secured := false, attends := true, votesYes := false } ]
  IO.println s!"    - 第64条第1款分子口径分裂（3 户担保债权人同意、2 户无担保债权人反对）:"
  IO.println s!"      * 字面口径通过={art64Passes .allYesVoters voters}, 限缩口径通过={art64Passes .unsecuredYesOnly voters}, 同口径补丁通过={art64PatchedPasses voters}"
  let ordinaryGroup := voters.filter (fun v => !v.secured)
  let assentingGroup := ordinaryGroup.map (fun v => { v with votesYes := true })
  let floorFen := dist.ordinaryFen
  let itemResult := fun group planFen =>
    match art87OrdinaryCondition estate classes group planFen with
    | some true => "满足"
    | some false => "不满足"
    | none => "无法比较"
  IO.println s!"    - 第87条第2款第3项（提请批准时普通债权清算可获 {formatFen floorFen}）:"
  IO.println s!"      * 普通债权组未通过，等额{itemResult ordinaryGroup floorFen}，少一分{itemResult ordinaryGroup (floorFen - 1)}"
  IO.println s!"      * 普通债权组已通过，少一分{itemResult assentingGroup (floorFen - 1)}"
  IO.println s!"    - 第113条第3款（职工监事月薪 4,000 元、平均工资 6,000 元、欠薪 6 个月）: 实欠 {formatFen (6 * 400_000)}, 字面口径 {formatFen (execWageLiteralFen 6 600_000)}, 补丁口径 {formatFen (execWagePriorityFen 6 400_000 600_000)}"
  IO.println s!"    - 第31条临界期（行为后第 350 日申请）: 第 360 日受理可撤销={withinAvoidanceWindow 365 0 360}, 第 370 日受理可撤销={withinAvoidanceWindow 365 0 370}"
  IO.println ""
  IO.println "[6] 专题五：劳动与人事争议司法解释适用边界核验"
  IO.println s!"    - 解释（一）第 32 条（2025-09-01 仅第 1 款废止）: 8 月 31 日第 1 款={repr (interp1Article32ParagraphStatus 1 20250831)}, 9 月 1 日第 1 款={repr (interp1Article32ParagraphStatus 1 20250901)}, 第 2 款={repr (interp1Article32ParagraphStatus 2 20250901)}"
  IO.println s!"    - 解释（二）第 18 条继续履行工资（非双方均有过错 vs 双方均过错）: {repr (continuationWageDecision true true true false [41000, 39000, 42000])} vs {repr (continuationWageDecision true true true true [41000])}"
  IO.println s!"    - 解释（二）第 20 条时效抗辩（一/二审新证据 vs 再审未按前款提出）: {repr (limitationDefense (.firstOrSecondInstance true true))} vs {repr (limitationDefense (.retrial false))}"
  IO.println s!"    - 法释〔2026〕14号事业单位全日制学历教育服务期（费用上限抗辩 vs 违约金酌减）: {repr (publicEducationService true .educationIsTrainingClaimingFeeCap)} vs {repr (publicEducationService true .clearlyDisproportionatePenaltyReduction)}"
  IO.println ""
  IO.println "[7] 民事司法解释：过渡与赔偿示例（限定场景）"
  IO.println s!"    - 2026-06-29 已受理的建工一审，建工（二）过渡条款匹配：{constructionIIArt23 20260629}；道交（二）尚未终审的案件匹配：{trafficIIArt12 none}"
  IO.println s!"    - 建工价款优先范围 80 元、抵押 60 元，同一财产可分配 100 元（两项权利均已认定）：{repr (constructionMortgagePayments 10000 8000 6000)} 分"
  IO.println s!"    - 道交受偿损失上限 100 元、已收到 60 元，新的 70 元给付请求：尚可计入受偿 {formatFen (remainingCappedPayment 10000 6000 7000)}"
  IO.println s!"    - 人身损害赔偿年限：60 岁 {personalInjuryYears 60} 年，61 岁 {personalInjuryYears 61} 年，75 岁 {personalInjuryYears 75} 年"
  IO.println ""
  IO.println "[8] 专题六：《公司法》（2023修订）资本制度、治理表决与法律责任核验"
  IO.println s!"    - 第214条第3款多轮转增底线（资本 100 万、公积金 80 万）: 单轮 55 万合法={reserveConversionValid 100 80 55}, 56 万合法={reserveConversionValid 100 80 56}; 多轮[20,20]合法={reserveConversionRoundsValid 100 80 [20, 20]}"
  IO.println s!"    - 第236/237条非破产清算分流（债务总计 100 万，资产 80 万）: 须转破产清算={art237MustApplyBankruptcy 80_000_000 { feesFen := 10_000_000, employeeFen := 30_000_000, taxFen := 10_000_000, debtFen := 50_000_000 }}"
  IO.println s!"    - 第265条第（二）项50%控股股东字面漏空: 49%={isControllingLiteral 49 100 true}, 50%={isControllingLiteral 50 100 true}, 51%={isControllingLiteral 51 100 true} | 补丁后 50%={isControllingPatched 50 100 true}"
  IO.println s!"    - 第252条未出资罚款区间倒挂（10 万元，精确整数交叉相乘/分取整）: 一般最低 {formatFen art252GeneralMinFen}, 情节严重最高 {formatFen (art252SeriousMaxFloorFen 10_000_000)} | 101分情节严重精确下限 {art252SeriousMinCeilFen 101} 分"
  IO.println s!"    - [排期观察] 第115条 vs 第159条排期窗口（第30日开会）: 第15日通知时第12日过户重叠={inRegisterFreezeLiteral 12 30}, 提前至第10日通知时第9日过户重叠={inRegisterFreezeLiteral 9 30}"
  IO.println s!"    - 第52条+第66条失权补缴（最大余数法）: [1,1,1]分100分={repr (backfillExactFen [1, 1, 1] 100)}, [0,1,1]分1分={repr (backfillExactFen [0, 1, 1] 1)}, [2,1,1]分2分={repr (backfillExactFen [2, 1, 1] 2)}"
  IO.println s!"    - 第15条第3款特定全员回避（含为实际控制人担保且全部股东受其支配）: 现行内部通过={art15GuaranteePasses 0 0 0}, 补丁一致书面同意={art15GuaranteePatched 0 0 0 true}"
  IO.println s!"    - 第152条授权资本股本占比（初始100股，假设动态两轮[50,75]）: 总股本={repr (applyDynamicTranches 100 [50, 75])}, 静态允许={authCapStaticValid 100 [50, 75]}"
  IO.println s!"    - 第116条股份公司无最低出席门槛（限定前提下1亿股中仅1股出席赞成2/3特别决议）: 通过={jscResolutionPasses true 100_000_000 1 1}"
  IO.println s!"    - 第73/124/139条与第116条第1款（治理表决增量）: 4人董事会2:2僵局={boardResolutionPasses 2 4 4}, 上市公司4名无关联董事3人出席2票赞成={repr (listedRelatedBoardOutcome 2 3 4)}, 剔除20%库存股后45/80通过={jscOrdinaryWithTreasury 45 100 20}"
  let wf := coverLossWaterfall
    { initialLossFen := 50_000_000
      discReserveFen := 10_000_000
      statReserveFen := 15_000_000
      capReserveFen := 10_000_000
      regCapitalFen := 100_000_000 } true
  IO.println s!"    - 第210/214(2)/225条（公积金与补亏瀑布）: 差1分到50%字面提取={formatFen (statReserveRequiredLiteral 100_000_000 49_999_999 100_000_000)} vs 差额补足={formatFen (statReserveRequiredCapped 100_000_000 49_999_999 100_000_000)}; 简易减资补亏后即时可分红={canDistributeAfterSimpleReduction wf.remStat wf.remDisc wf.remRegCap}"
  let st0 := EquityState.subscribed 100 30_000_000
  IO.println s!"    - 第51/52/224条（催缴失权状态机）: 59日宽限期催缴={repr (stepSendCallNotice st0 101 59)}, 60日宽限期催缴成功={(stepSendCallNotice st0 101 60).isSome}, 失权第136日才决议减资最早完成日={minCapReductionCompletionDay 136 0} > 180"
  IO.println "======================================================================"
