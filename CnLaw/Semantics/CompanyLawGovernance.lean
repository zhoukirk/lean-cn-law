/-!
# CnLaw.Semantics.CompanyLawGovernance — 《公司法》（2023修订）治理表决、公积金补亏与催缴失权状态机

本模块作为 `CnLaw.Semantics.CompanyLaw` 的无重叠增量补充，逐字对照 `corpus/company_law.md`
（2023年12月29日第二次修订，2024年7月1日施行），对三组高度确定性、纯算术/状态机规则进行
零 Mathlib、零浮点误差的 Lean 4 形式化建模（所有金额统一以 **分** 为单位，`1 元 = 100 分`）：

1. **董事会双过半、偶数僵局、关联董事回避与库存股剔除**（第68、73、116第1款、120、124、139条）：
   - 精确区分“过半数”（`2 * v > b`）与“二分之一以上”（`b > 0 ∧ 2 * v ≥ b`）以及“三分之二以上”（`b > 0 ∧ 3 * v ≥ 2 * b`）；
   - 证明股份公司剔除库存股（第116条第1款）在有效赞成票不超基数时的单调性及结果翻转算例；
   - 证明董事会全体过半数赞成蕴含出席过半数、偶数董事会 `k:k` 对半僵局及非法输入防御性拒绝（第73、124条）；
   - 形式化上市公司关联董事回避双门槛（第139条），刻画全部防御分支、无关联董事不足 3 人强制提交股东会与 4 人 3 人出席实质全票门槛。

2. **法定公积金 50% 停提临界、利润分配守恒、严格补亏瀑布与简易减资禁红**（第210、214第2款、225条）：
   - 全称证明第210条第1款 50% 停提线在“字面全提 10%”口径下的 1 分钱边界跳变（附 100 万元具体算例），并证明“差额补足至 50%”口径全局单调不减且在远离阈值时与字面口径一致；
   - 证明第210条当年税后利润分配全额守恒；
   - 形式化第214条第2款 + 第225条第1款“任意+法定公积金 → 资本公积金 → 简易减资”严格补亏瀑布，证明亏损守恒、两级顺位前置清零不变量及禁用简易减资分支；
   - 证明第225条简易减资完成瞬间必禁分红，且不另提任意公积金时仅靠 10% 法定公积金解禁至少需累计 5 倍新注册资本的税后利润。

3. **催缴失权生命周期状态机与减资 45 日债权人异议窗口挤压**（第47、51、52、98、107、224第2款）：
   - 形式化认缴→书面催缴（宽限期 ≥ 60日）→董事会决议失权→6个月处置/逾期其他股东补缴的状态机，对每个 `Option` 转移函数给出全称 `none` 防御边界与成功转移定理；
   - 证明第52条第1款“发信生效”与第3款“到达起算 30 日异议期”的时间差；
   - 证明第224条第2款 45 日公告债权人异议期对第52条第2款 6 个月（按 180 日基准）减资窗口的挤压。
-/

namespace CnLaw.Semantics.CompanyLawGovernance

/-! ============================================================================
    第一部分：董事会双过半、关联董事回避与库存股剔除（第68、73、116第1款、120、124、139条）
    ============================================================================ -/

/-- 法定“过半数”（严格大于 1/2：`2 * votes > base`）。 -/
def strictMajority (votes base : Nat) : Bool :=
  decide (2 * votes > base)

/-- “二分之一以上”（含本数，且分母为正：`base > 0 ∧ 2 * votes ≥ base`），用于与“过半数”精确对照。 -/
def atLeastHalf (votes base : Nat) : Bool :=
  decide (0 < base ∧ 2 * votes ≥ base)

/-- 法定“三分之二以上”（含本数，且要求分母 `base > 0`）。 -/
def twoThirdsOrMore (votes base : Nat) : Bool :=
  decide (0 < base ∧ 3 * votes ≥ 2 * base)

/-- 定理 1.1（精确语义区分）：偶数总票数 `2 * k`（`k > 0`）获恰好 `k` 票时，
满足“二分之一以上”，但**不满足**法定“过半数”。 -/
theorem strictMajority_vs_atLeastHalf_even (k : Nat) (hk : 0 < k) :
    atLeastHalf k (2 * k) = true ∧ strictMajority k (2 * k) = false := by
  unfold atLeastHalf strictMajority
  constructor <;> simp <;> omega

/-- 定理 1.2（门槛嵌套）：凡达到“三分之二以上”者，必然达到“过半数”。 -/
theorem twoThirds_implies_strictMajority (votes base : Nat)
    (h : twoThirdsOrMore votes base = true) :
    strictMajority votes base = true := by
  unfold twoThirdsOrMore strictMajority at *
  simp only [decide_eq_true_eq] at *
  omega

/-- 定理 1.3（互斥性）：当赞成票与反对票之和不超过总票数时，不可能同时过半数。 -/
theorem strictMajority_exclusive (yesVotes noVotes base : Nat)
    (hsum : yesVotes + noVotes ≤ base) :
    ¬ (strictMajority yesVotes base = true ∧ strictMajority noVotes base = true) := by
  unfold strictMajority
  simp only [decide_eq_true_eq]
  omega

/-- 股份有限公司出席有效表决权基数（《公司法》第116条第1款：公司持有的本公司股份没有表决权）。 -/
def jscEffectiveVotingBase (attendingVotes treasuryAttending : Nat) : Nat :=
  attendingVotes - treasuryAttending

/-- 计入库存股剔除后的股份公司普通决议通过判定（第116条第1、2款）。 -/
def jscOrdinaryWithTreasury (yesVotes attendingVotes treasuryAttending : Nat) : Bool :=
  let base := jscEffectiveVotingBase attendingVotes treasuryAttending
  decide (yesVotes ≤ base) && strictMajority yesVotes base

/-- 定理 1.4（库存股剔除单调性，第116条第1款）：
只要赞成票不超过剔除库存股后的有效出席基数，剔除公司持有的库存股不会降低普通决议通过性。 -/
theorem jsc_treasury_exclusion_monotone_ordinary
    (yesVotes attendingVotes treasuryAttending : Nat)
    (hvalid : yesVotes ≤ jscEffectiveVotingBase attendingVotes treasuryAttending)
    (hpass : jscOrdinaryWithTreasury yesVotes attendingVotes 0 = true) :
    jscOrdinaryWithTreasury yesVotes attendingVotes treasuryAttending = true := by
  unfold jscOrdinaryWithTreasury jscEffectiveVotingBase strictMajority at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨hvalid, by omega⟩

/-- 定理 1.5（库存股剔除结果翻转算例，第116条第1款）：
出席 100 股中含公司库存股 20 股、外部股东赞成 45 股时，
误把库存股计入分母（45/100）不通过，依法剔除库存股（45/80）后通过普通决议。 -/
theorem jsc_treasury_exclusion_flips_outcome :
    jscOrdinaryWithTreasury 45 100 0 = false ∧
    jscOrdinaryWithTreasury 45 100 20 = true := by
  decide

/-- 董事会出席门槛判定（《公司法》第73条第2款、第124条第1款：过半数董事出席方可举行）。 -/
def boardQuorumMet (attendingDirectors totalDirectors : Nat) : Bool :=
  decide (attendingDirectors ≤ totalDirectors) && strictMajority attendingDirectors totalDirectors

/-- 董事会决议通过判定（《公司法》第73条第2–3款、第124条第1–2款：
过半数董事出席 + 全体董事过半数通过 + 一人一票）。 -/
def boardResolutionPasses (yesDirectors attendingDirectors totalDirectors : Nat) : Bool :=
  decide (yesDirectors ≤ attendingDirectors) &&
  boardQuorumMet attendingDirectors totalDirectors &&
  strictMajority yesDirectors totalDirectors

/-- 定理 1.6（董事会决议非法输入防御）：
赞成人数超过出席人数或出席人数超过董事总数时，决议必然返回 `false`。 -/
theorem board_invalid_inputs_rejected (yesDirectors attendingDirectors totalDirectors : Nat)
    (hbad : yesDirectors > attendingDirectors ∨ attendingDirectors > totalDirectors) :
    boardResolutionPasses yesDirectors attendingDirectors totalDirectors = false := by
  unfold boardResolutionPasses boardQuorumMet strictMajority
  rcases hbad with h1 | h2
  · have hn : ¬ (yesDirectors ≤ attendingDirectors) := by omega
    simp [hn]
  · have hn : ¬ (attendingDirectors ≤ totalDirectors) := by omega
    simp [hn]

/-- 定理 1.7（董事会决议门槛强于出席门槛）：
只要有效赞成人数超过全体董事半数（且 `yes ≤ attending ≤ total`），会议出席人数必然已过半数且决议通过。 -/
theorem board_majority_implies_quorum (yesDirectors attendingDirectors totalDirectors : Nat)
    (hya : yesDirectors ≤ attendingDirectors)
    (hat : attendingDirectors ≤ totalDirectors)
    (hmaj : strictMajority yesDirectors totalDirectors = true) :
    boardQuorumMet attendingDirectors totalDirectors = true ∧
    boardResolutionPasses yesDirectors attendingDirectors totalDirectors = true := by
  unfold boardResolutionPasses boardQuorumMet strictMajority at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨⟨hat, by omega⟩, ⟨⟨hya, ⟨hat, by omega⟩⟩, hmaj⟩⟩

/-- 定理 1.8（偶数董事会对半僵局，第73条、第124条）：
任意 `2 * k` 人董事会即使全员出席，若赞成与反对各 `k` 票，因法定“过半数”且“一人一票”，必然陷入僵局。 -/
theorem board_even_deadlock (k : Nat) :
    boardResolutionPasses k (2 * k) (2 * k) = false := by
  unfold boardResolutionPasses boardQuorumMet strictMajority
  have hnot : ¬ (2 * k > 2 * k) := by omega
  simp [hnot]

/-- 上市公司关联董事回避表决结果（《公司法》第139条）。 -/
inductive RelatedBoardOutcome where
  | submitToShareholders  -- 出席无关联关系董事不足三人，须提交股东会审议
  | invalidQuorum         -- 未达到无关联关系董事过半数出席（或输入非法）
  | approved              -- 经无关联关系董事过半数通过
  | rejected              -- 有效召开但未获无关联关系董事过半数通过
  deriving DecidableEq, Repr

/-- 上市公司关联董事回避表决引擎（《公司法》第139条）。 -/
def listedRelatedBoardOutcome (yesUnrelated attendingUnrelated totalUnrelated : Nat) :
    RelatedBoardOutcome :=
  if attendingUnrelated > totalUnrelated then .invalidQuorum
  else if attendingUnrelated < 3 then .submitToShareholders
  else if !strictMajority attendingUnrelated totalUnrelated then .invalidQuorum
  else if yesUnrelated ≤ attendingUnrelated && strictMajority yesUnrelated totalUnrelated then .approved
  else .rejected

/-- 定理 1.9（第139条防御边界：出席人数超总数恒判定非法）。 -/
theorem art139_invalid_attendance_rejected
    (yesUnrelated attendingUnrelated totalUnrelated : Nat)
    (hgt : attendingUnrelated > totalUnrelated) :
    listedRelatedBoardOutcome yesUnrelated attendingUnrelated totalUnrelated = .invalidQuorum := by
  unfold listedRelatedBoardOutcome
  simp [hgt]

/-- 定理 1.10（第139条强制提交股东会）：
只要上市公司无关联关系董事总数不足 3 人（`totalUnrelated < 3`）或出席无关联董事不足 3 人，
在合法出席人数下董事会均必然无法自行表决而须提交股东会审议。 -/
theorem art139_lt3_unrelated_always_submits_to_shareholders
    (yesUnrelated attendingUnrelated totalUnrelated : Nat)
    (hle : attendingUnrelated ≤ totalUnrelated)
    (hlt : attendingUnrelated < 3) :
    listedRelatedBoardOutcome yesUnrelated attendingUnrelated totalUnrelated =
      .submitToShareholders := by
  unfold listedRelatedBoardOutcome
  have h1 : ¬ (attendingUnrelated > totalUnrelated) := by omega
  simp [h1, hlt]

/-- 定理 1.11（第139条出席人数满足 ≥ 3 但未过半数时不得召开）。 -/
theorem art139_insufficient_quorum_rejected
    (yesUnrelated attendingUnrelated totalUnrelated : Nat)
    (hle : attendingUnrelated ≤ totalUnrelated)
    (hge3 : 3 ≤ attendingUnrelated)
    (hnoq : 2 * attendingUnrelated ≤ totalUnrelated) :
    listedRelatedBoardOutcome yesUnrelated attendingUnrelated totalUnrelated = .invalidQuorum := by
  unfold listedRelatedBoardOutcome strictMajority
  have h1 : ¬ (attendingUnrelated > totalUnrelated) := by omega
  have h2 : ¬ (attendingUnrelated < 3) := by omega
  have h3 : ¬ (2 * attendingUnrelated > totalUnrelated) := by omega
  simp [h1, h2, h3]

/-- 定理 1.12（第139条 4 名无关联董事、3 人出席时的实质全票门槛）：
4 名无关联董事中恰有 3 人出席时满足出席条件，但因决议须经全体无关联董事过半数（≥3 票），
出席 3 人中哪怕仅有 1 人反对或弃权（2 票赞成）即被否决，唯有 3 票全赞成方可通过。 -/
theorem art139_four_unrelated_three_attending_requires_unanimous :
    listedRelatedBoardOutcome 2 3 4 = .rejected ∧
    listedRelatedBoardOutcome 3 3 4 = .approved := by
  decide

/-! ============================================================================
    第二部分：法定公积金 50% 停提临界、补亏瀑布与简易减资禁红（第210、214第2款、225条）
    ============================================================================ -/

/-- 先用当年税后利润弥补以前年度亏损后的剩余基数（《公司法》第210条第2款，单位：分）。 -/
def profitAfterPriorLossFen (profitFen priorLossFen : Nat) : Nat :=
  profitFen - priorLossFen

/-- 法定公积金累计额是否已达注册资本的 50% 以上（《公司法》第210条第1款）。 -/
def statReserve50PctReached (statReserveFen regCapitalFen : Nat) : Bool :=
  decide (2 * statReserveFen ≥ regCapitalFen)

/-- 达到注册资本 50% 所需的最小法定公积金整数金额（精确上取整 `⌈regCap / 2⌉`）。 -/
def halfRegCapitalCeilFen (regCapitalFen : Nat) : Nat :=
  (regCapitalFen + 1) / 2

/-- 第210条第1款法定公积金提取额——口径 A（字面条件触发）：
提取前累计未达注册资本 50% 时，按补亏后利润的 10% 全额提取；已达 50% 以上可不提（0）。 -/
def statReserveRequiredLiteral (profitAfterLoss statReserve regCapital : Nat) : Nat :=
  if statReserve50PctReached statReserve regCapital then 0
  else profitAfterLoss / 10

/-- 第210条第1款法定公积金提取额——口径 B（差额补足封顶）：
提取前未达注册资本 50% 时，提取额不超过“补足至 50% 所需差额”与“利润 10%”之较小值。 -/
def statReserveRequiredCapped (profitAfterLoss statReserve regCapital : Nat) : Nat :=
  if statReserve50PctReached statReserve regCapital then 0
  else min (profitAfterLoss / 10) (halfRegCapitalCeilFen regCapital - statReserve)

/-- 扣除法定公积金后的最大可分配（含待提任意公积金）利润额。 -/
def maxDistributableLiteral (profitAfterLoss statReserve regCapital : Nat) : Nat :=
  profitAfterLoss - statReserveRequiredLiteral profitAfterLoss statReserve regCapital

def maxDistributableCapped (profitAfterLoss statReserve regCapital : Nat) : Nat :=
  profitAfterLoss - statReserveRequiredCapped profitAfterLoss statReserve regCapital

/-- 定理 2.1（第210条第1款 50% 停提线全称临界跳变——字面口径）：
对任意注册资本 `regCap ≥ 2`（分）和任意补亏后利润 `profit ≥ 10`（分），
令停提阈值为 `thr := halfRegCapitalCeilFen regCap`：
当提取前法定公积金从 `thr - 1` 增加 1 分至 `thr` 时，字面 10% 口径的最低法定提取额从 `profit / 10`
骤降至 `0`，最大可分配利润发生等于 `profit / 10` 的严格阶梯跃升。 -/
theorem art210_literal_50pct_cliff_universal (profit regCap : Nat)
    (hcap : 2 ≤ regCap) (hprof : 10 ≤ profit) :
    let thr := halfRegCapitalCeilFen regCap
    statReserveRequiredLiteral profit (thr - 1) regCap = profit / 10 ∧
    statReserveRequiredLiteral profit thr regCap = 0 ∧
    maxDistributableLiteral profit (thr - 1) regCap + profit / 10 =
      maxDistributableLiteral profit thr regCap ∧
    maxDistributableLiteral profit (thr - 1) regCap <
      maxDistributableLiteral profit thr regCap := by
  unfold maxDistributableLiteral statReserveRequiredLiteral statReserve50PctReached halfRegCapitalCeilFen
  dsimp only
  have hbelow : ¬ (2 * ((regCap + 1) / 2 - 1) ≥ regCap) := by omega
  have hat : 2 * ((regCap + 1) / 2) ≥ regCap := by omega
  simp only [hbelow, hat, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, by omega, by omega⟩

/-- 定理 2.2（第210条第1款具体算例）：
注册资本 100 万元、当年税后利润 100 万元：
法定公积金 499,999.99 元（差 1 分到 50%）时字面需提 10 万元（可分配 90 万元）；
500,000.00 元（刚满 50%）时法定最低提取为 0（可分配 100 万元）。 -/
theorem art210_literal_50pct_cliff_concrete :
    let regCap := 100_000_000
    let profit := 100_000_000
    let statBelow := 49_999_999
    let statAt := 50_000_000
    statReserveRequiredLiteral profit statBelow regCap = 10_000_000 ∧
    statReserveRequiredLiteral profit statAt regCap = 0 ∧
    maxDistributableLiteral profit statBelow regCap = 90_000_000 ∧
    maxDistributableLiteral profit statAt regCap = 100_000_000 := by
  decide

/-- 定理 2.3（差额补足口径的全局单调性）：
采用“差额补足至 50%”口径时，提取前法定公积金越多，当年强制提取额单调不增，
最大可分配利润全局单调不减，彻底消除 50% 边界跳变。 -/
theorem art210_capped_monotone_distributable
    (profitAfterLoss regCap s₁ s₂ : Nat) (hs : s₁ ≤ s₂) :
    statReserveRequiredCapped profitAfterLoss s₂ regCap ≤
      statReserveRequiredCapped profitAfterLoss s₁ regCap ∧
    maxDistributableCapped profitAfterLoss s₁ regCap ≤
      maxDistributableCapped profitAfterLoss s₂ regCap := by
  unfold maxDistributableCapped statReserveRequiredCapped statReserve50PctReached halfRegCapitalCeilFen
  have hstep :
      (if decide (2 * s₂ ≥ regCap) then 0 else min (profitAfterLoss / 10) ((regCap + 1) / 2 - s₂)) ≤
      (if decide (2 * s₁ ≥ regCap) then 0 else min (profitAfterLoss / 10) ((regCap + 1) / 2 - s₁)) := by
    by_cases h2 : 2 * s₂ ≥ regCap
    · simp [h2]
    · have h1 : ¬ (2 * s₁ ≥ regCap) := by omega
      simp [h1, h2]
      omega
  exact ⟨hstep, by omega⟩

/-- 定理 2.4（差额补足口径零回归性）：
当已达 50% 停提线，或提取利润 10% 后仍不超过 50% 停提线时，差额补足口径与字面口径完全一致。 -/
theorem art210_capped_agrees_away_from_cap (profitAfterLoss statReserve regCap : Nat)
    (haway : 2 * statReserve ≥ regCap ∨ statReserve + profitAfterLoss / 10 ≤ halfRegCapitalCeilFen regCap) :
    statReserveRequiredCapped profitAfterLoss statReserve regCap =
      statReserveRequiredLiteral profitAfterLoss statReserve regCap := by
  unfold statReserveRequiredCapped statReserveRequiredLiteral statReserve50PctReached halfRegCapitalCeilFen at *
  rcases haway with hge | hle
  · simp [hge]
  · by_cases h50 : 2 * statReserve ≥ regCap
    · simp [h50]
    · simp only [h50, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- 定理 2.5（第210条当年税后利润分配全额守恒）：
当年税后利润依次用于弥补以前年度亏损、提取法定公积金、提取任意公积金后，
各项去向与剩余可分配利润之和恒等于当年税后利润，一分不差。 -/
theorem art210_profit_allocation_conserved
    (profitFen priorLossFen statAddFen discAddFen : Nat)
    (hstat : statAddFen ≤ profitAfterPriorLossFen profitFen priorLossFen)
    (hdisc : discAddFen ≤ profitAfterPriorLossFen profitFen priorLossFen - statAddFen) :
    let lossCovered := min profitFen priorLossFen
    let distributable := profitAfterPriorLossFen profitFen priorLossFen - statAddFen - discAddFen
    lossCovered + statAddFen + discAddFen + distributable = profitFen := by
  unfold profitAfterPriorLossFen at *
  dsimp only
  omega

/-- 补亏顺位瀑布输入参数（《公司法》第214条第2款、第225条第1款，单位：分）。 -/
structure LossCoverInput where
  initialLossFen : Nat
  discReserveFen : Nat  -- 任意公积金
  statReserveFen : Nat  -- 法定公积金
  capReserveFen : Nat   -- 资本公积金
  regCapitalFen : Nat   -- 注册资本
  deriving DecidableEq, Repr

/-- 补亏顺位瀑布输出结果。 -/
structure LossCoverResult where
  coveredByDisc : Nat
  coveredByStat : Nat
  coveredByCap : Nat
  coveredBySimpleRed : Nat
  remDisc : Nat
  remStat : Nat
  remCap : Nat
  remRegCap : Nat
  remLoss : Nat
  deriving DecidableEq, Repr

/-- 严格法定补亏顺位瀑布引擎（《公司法》第214条第2款 + 第225条第1款）：
1. 先使用任意公积金和法定公积金弥补亏损；
2. 仍不能弥补的，方可使用资本公积金；
3. 依第214条第2款弥补后仍有亏损的，方可依第225条第1款简易减资弥补亏损。 -/
def coverLossWaterfall (inp : LossCoverInput) (allowSimpleReduction : Bool) : LossCoverResult :=
  let cDisc := min inp.initialLossFen inp.discReserveFen
  let l1 := inp.initialLossFen - cDisc
  let cStat := min l1 inp.statReserveFen
  let l2 := l1 - cStat
  let cCap := min l2 inp.capReserveFen
  let l3 := l2 - cCap
  let cRed := if allowSimpleReduction then min l3 inp.regCapitalFen else 0
  let l4 := l3 - cRed
  { coveredByDisc := cDisc
    coveredByStat := cStat
    coveredByCap := cCap
    coveredBySimpleRed := cRed
    remDisc := inp.discReserveFen - cDisc
    remStat := inp.statReserveFen - cStat
    remCap := inp.capReserveFen - cCap
    remRegCap := inp.regCapitalFen - cRed
    remLoss := l4 }

/-- 定理 2.6（补亏瀑布亏损守恒定律）：
各顺位抵减亏损额与最终剩余未弥补亏损之和，恒等于初始亏损总额。 -/
theorem loss_waterfall_conserved (inp : LossCoverInput) (allowRed : Bool) :
    let r := coverLossWaterfall inp allowRed
    r.coveredByDisc + r.coveredByStat + r.coveredByCap + r.coveredBySimpleRed + r.remLoss =
      inp.initialLossFen := by
  unfold coverLossWaterfall
  cases allowRed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- 定理 2.7（未启用简易减资时注册资本保持不变）。 -/
theorem loss_waterfall_no_simple_reduction_when_disabled (inp : LossCoverInput) :
    (coverLossWaterfall inp false).coveredBySimpleRed = 0 ∧
    (coverLossWaterfall inp false).remRegCap = inp.regCapitalFen := by
  unfold coverLossWaterfall
  simp

/-- 定理 2.8（第214条第2款顺位不变量）：
只要动用了资本公积金补亏，任意公积金与法定公积金必然均已清零。 -/
theorem loss_waterfall_capital_reserve_priority (inp : LossCoverInput) (allowRed : Bool)
    (hcap : 0 < (coverLossWaterfall inp allowRed).coveredByCap) :
    (coverLossWaterfall inp allowRed).remDisc = 0 ∧
    (coverLossWaterfall inp allowRed).remStat = 0 := by
  unfold coverLossWaterfall at *
  dsimp only at *
  omega

/-- 定理 2.9（第225条第1款简易减资前置顺位不变量）：
只要启动了第225条简易减资补亏，任意公积金、法定公积金与资本公积金必然全部已清零。 -/
theorem loss_waterfall_simple_reduction_priority (inp : LossCoverInput) (allowRed : Bool)
    (hred : 0 < (coverLossWaterfall inp allowRed).coveredBySimpleRed) :
    (coverLossWaterfall inp allowRed).remDisc = 0 ∧
    (coverLossWaterfall inp allowRed).remStat = 0 ∧
    (coverLossWaterfall inp allowRed).remCap = 0 := by
  unfold coverLossWaterfall at *
  cases allowRed <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- 简易减资后的利润分配解禁判定（《公司法》第225条第3款）：
在法定公积金和任意公积金累计额达到公司注册资本 50% 前，不得分配利润。 -/
def canDistributeAfterSimpleReduction (statReserve discReserve newRegCapital : Nat) : Bool :=
  decide (2 * (statReserve + discReserve) ≥ newRegCapital)

/-- 定理 2.10（第225条第1款与第3款联动：简易减资完成瞬间必禁分红）：
只要依法执行了简易减资补亏（`coveredBySimpleRed > 0`）且减资后注册资本仍为正，
由于前置顺位已将任意与法定公积金全部清零，减资完成瞬间必然触发第225条第3款分红禁令。 -/
theorem art225_post_reduction_blocks_immediate_dividend (inp : LossCoverInput)
    (hred : 0 < (coverLossWaterfall inp true).coveredBySimpleRed)
    (hcap : 0 < (coverLossWaterfall inp true).remRegCap) :
    let r := coverLossWaterfall inp true
    canDistributeAfterSimpleReduction r.remStat r.remDisc r.remRegCap = false := by
  have hpri := loss_waterfall_simple_reduction_priority inp true hred
  unfold canDistributeAfterSimpleReduction
  simp only [decide_eq_false_iff_not]
  omega

/-- 定理 2.11（第225条第3款 × 第210条第1款解禁门槛）：
简易减资后若不另提任意公积金（`discReserve = 0`），仅依靠每年提取税后利润 10% 列入法定公积金
（`statReserve = cumProfit / 10`），则解除分红禁令至少需要累计实现新注册资本 **5 倍**的税后利润。 -/
theorem art225_statutory_only_requires_5x_profit (cumProfit newRegCap : Nat)
    (h : canDistributeAfterSimpleReduction (cumProfit / 10) 0 newRegCap = true) :
    cumProfit ≥ 5 * newRegCap := by
  unfold canDistributeAfterSimpleReduction at h
  simp only [decide_eq_true_eq] at h
  omega

/-! ============================================================================
    第三部分：催缴失权生命周期状态机与减资 45 日窗口挤压（第47、51、52、98、107、224第2款）
    ============================================================================ -/

/-- 新设有限责任公司五年实缴期限校验（《公司法》第47条第1款）。 -/
def llcFiveYearLimitOk (yearsFromIncorporation : Nat) : Bool :=
  decide (yearsFromIncorporation ≤ 5)

/-- 股份有限公司发起人成立前全额实缴校验（《公司法》第98条第1款）。 -/
def jscPromoterUpfrontOk (unpaidAtIncorporationFen : Nat) : Bool :=
  decide (unpaidAtIncorporationFen = 0)

/-- 股东出资与催缴失权生命周期状态机（《公司法》第51、52条，依第107条亦适用于股份有限公司）。 -/
inductive EquityState where
  | subscribed (dueDay unpaidFen : Nat)                 -- 已认缴，尚有未缴出资
  | paidInFull                                          -- 已足额缴纳出资
  | called (callSentDay graceDays unpaidFen : Nat)      -- 已发书面催缴书（载明宽限期）
  | forfeited (noticeSentDay unpaidFen : Nat)           -- 已发书面失权通知（发信日生效）
  | disposedByTransfer                                  -- 6 个月内已依法转让
  | disposedByCapReduction                              -- 6 个月内已减资注销
  | otherShareholdersLiable (unpaidFen : Nat)           -- 逾 6 个月未处置，由其他股东按比例补缴
  deriving DecidableEq, Repr

/-- 状态迁移 1：股东在未失权前足额缴纳出资。 -/
def stepPayFull : EquityState → Option EquityState
  | .subscribed _ _ => some .paidInFull
  | .called _ _ _ => some .paidInFull
  | _ => none

/-- 状态迁移 2：董事会核查逾期未缴后发出书面催缴书（第51条、第52条第1款）。
强制要求：存在未缴出资、已逾出资日期，且宽限期自发出催缴书之日起**不得少于 60 日**。 -/
def stepSendCallNotice (st : EquityState) (callSentDay graceDays : Nat) : Option EquityState :=
  match st with
  | .subscribed dueDay unpaidFen =>
      if 0 < unpaidFen && callSentDay > dueDay && graceDays ≥ 60 then
        some (.called callSentDay graceDays unpaidFen)
      else
        none
  | _ => none

/-- 状态迁移 3：宽限期届满仍未缴纳，经董事会有效决议（联动第一部分第73/124条）发出书面失权通知。 -/
def stepSendForfeitureNotice (st : EquityState) (noticeSentDay : Nat)
    (boardYes boardAttending boardTotal : Nat) : Option EquityState :=
  match st with
  | .called callSentDay graceDays unpaidFen =>
      if noticeSentDay ≥ callSentDay + graceDays &&
         boardResolutionPasses boardYes boardAttending boardTotal then
        some (.forfeited noticeSentDay unpaidFen)
      else
        none
  | _ => none

/-- 失权股权 6 个月处置期（按 180 日基准建模，第52条第2款）。 -/
def sixMonthDisposalDays : Nat := 180

/-- 状态迁移 4：6 个月内完成转让或减资注销（第52条第2款）。 -/
def stepDisposeWithin6Months (st : EquityState) (disposeDay : Nat) (byTransfer : Bool) :
    Option EquityState :=
  match st with
  | .forfeited noticeSentDay _ =>
      if disposeDay ≥ noticeSentDay && disposeDay ≤ noticeSentDay + sixMonthDisposalDays then
        some (if byTransfer then .disposedByTransfer else .disposedByCapReduction)
      else
        none
  | _ => none

/-- 状态迁移 5：逾 6 个月未转让或注销，触发其他股东按出资比例足额缴纳责任（第52条第2款）。 -/
def stepTriggerOtherShareholdersLiability (st : EquityState) (currentDay : Nat) :
    Option EquityState :=
  match st with
  | .forfeited noticeSentDay unpaidFen =>
      if currentDay > noticeSentDay + sixMonthDisposalDays then
        some (.otherShareholdersLiable unpaidFen)
      else
        none
  | _ => none

/-- 定理 3.1（失权后不可通过普通缴款直接恢复）。 -/
theorem art52_payFull_after_forfeiture_none (noticeSentDay unpaidFen : Nat) :
    stepPayFull (.forfeited noticeSentDay unpaidFen) = none ∧
    stepPayFull .disposedByTransfer = none ∧
    stepPayFull .disposedByCapReduction = none ∧
    stepPayFull (.otherShareholdersLiable unpaidFen) = none := by
  simp [stepPayFull]

/-- 定理 3.2（第52条第1款宽限期红线）：宽限期少于 60 日的催缴书无法合法启动失权状态机。 -/
theorem art52_short_grace_period_rejected (dueDay unpaidFen callSentDay graceDays : Nat)
    (hshort : graceDays < 60) :
    stepSendCallNotice (.subscribed dueDay unpaidFen) callSentDay graceDays = none := by
  unfold stepSendCallNotice
  have hge : ¬ (graceDays ≥ 60) := by omega
  simp [hge]

/-- 定理 3.3（第51/52条催缴前置防御）：无未缴出资或尚未届满出资日期时不得合法发出催缴书。 -/
theorem art52_call_requires_overdue_unpaid (dueDay unpaidFen callSentDay graceDays : Nat)
    (hpre : unpaidFen = 0 ∨ callSentDay ≤ dueDay) :
    stepSendCallNotice (.subscribed dueDay unpaidFen) callSentDay graceDays = none := by
  unfold stepSendCallNotice
  rcases hpre with hz | hle
  · subst hz; simp
  · have hgt : ¬ (callSentDay > dueDay) := by omega
    simp [hgt]

/-- 定理 3.4（合法催缴必然转移至 `called` 状态）。 -/
theorem art52_valid_call_transitions (dueDay unpaidFen callSentDay graceDays : Nat)
    (hu : 0 < unpaidFen) (hover : callSentDay > dueDay) (hgrace : graceDays ≥ 60) :
    stepSendCallNotice (.subscribed dueDay unpaidFen) callSentDay graceDays =
      some (.called callSentDay graceDays unpaidFen) := by
  unfold stepSendCallNotice
  simp [hu, hover, hgrace]

/-- 定理 3.5（第52条第1款宽限期保护）：宽限期届满前，即使董事会全票同意亦不得合法发出失权通知。 -/
theorem art52_premature_forfeiture_rejected
    (callSentDay graceDays unpaidFen noticeSentDay boardYes boardAttending boardTotal : Nat)
    (hearly : noticeSentDay < callSentDay + graceDays) :
    stepSendForfeitureNotice (.called callSentDay graceDays unpaidFen)
      noticeSentDay boardYes boardAttending boardTotal = none := by
  unfold stepSendForfeitureNotice
  have hnot : ¬ (noticeSentDay ≥ callSentDay + graceDays) := by omega
  simp [hnot]

/-- 定理 3.6（第52条第1款 × 第73/124条程序联动）：
未获董事会有效决议通过（如偶数董事会僵局或未过半数），即使宽限期届满亦不得合法发出失权通知。 -/
theorem art52_forfeiture_requires_valid_board_resolution
    (callSentDay graceDays unpaidFen noticeSentDay boardYes boardAttending boardTotal : Nat)
    (hfail : boardResolutionPasses boardYes boardAttending boardTotal = false) :
    stepSendForfeitureNotice (.called callSentDay graceDays unpaidFen)
      noticeSentDay boardYes boardAttending boardTotal = none := by
  unfold stepSendForfeitureNotice
  simp [hfail]

/-- 定理 3.7（跳过催缴阶段不得直接失权）：未处于 `called` 状态时发出失权通知一律返回 `none`。 -/
theorem art52_forfeiture_requires_prior_call (dueDay unpaidFen noticeSentDay bys ba bt : Nat) :
    stepSendForfeitureNotice (.subscribed dueDay unpaidFen) noticeSentDay bys ba bt = none ∧
    stepSendForfeitureNotice .paidInFull noticeSentDay bys ba bt = none := by
  simp [stepSendForfeitureNotice]

/-- 定理 3.8（满足宽限期届满与有效董事会决议时必然合法失权）。 -/
theorem art52_valid_forfeiture_transitions
    (callSentDay graceDays unpaidFen noticeSentDay boardYes boardAttending boardTotal : Nat)
    (hdue : noticeSentDay ≥ callSentDay + graceDays)
    (hboard : boardResolutionPasses boardYes boardAttending boardTotal = true) :
    stepSendForfeitureNotice (.called callSentDay graceDays unpaidFen)
      noticeSentDay boardYes boardAttending boardTotal =
      some (.forfeited noticeSentDay unpaidFen) := by
  unfold stepSendForfeitureNotice
  simp [hdue, hboard]

/-- 定理 3.9（第52条第2款 6 个月处置期与逾期补缴责任严格互斥）：
- 6 个月（180 日）处置期内不得提前触发其他股东补缴责任；
- 超过 180 日或早于失权发出日不得归类为 6 个月内合法处置。 -/
theorem art52_disposal_and_liability_exclusive
    (noticeSentDay unpaidFen day : Nat) (byTransfer : Bool) :
    (day ≤ noticeSentDay + sixMonthDisposalDays →
      stepTriggerOtherShareholdersLiability (.forfeited noticeSentDay unpaidFen) day = none) ∧
    ((day < noticeSentDay ∨ day > noticeSentDay + sixMonthDisposalDays) →
      stepDisposeWithin6Months (.forfeited noticeSentDay unpaidFen) day byTransfer = none) := by
  constructor
  · intro hle
    unfold stepTriggerOtherShareholdersLiability
    have hgt : ¬ (day > noticeSentDay + sixMonthDisposalDays) := by omega
    simp [hgt]
  · intro hout
    unfold stepDisposeWithin6Months
    rcases hout with hlt | hgt
    · have hge : ¬ (day ≥ noticeSentDay) := by omega
      simp [hge]
    · have hle : ¬ (day ≤ noticeSentDay + sixMonthDisposalDays) := by omega
      simp [hle]

/-- 第52条第3款失权异议诉讼截止日（自**接到**失权通知之日起 30 日内）。 -/
def forfeitureObjectionDeadline (noticeReceivedDay : Nat) : Nat :=
  noticeReceivedDay + 30

/-- 定理 3.10（第52条第1款“发信生效”与第3款“到达起算异议期”时间差）：
当书面通知送达存在在途耗时（`noticeReceivedDay > noticeSentDay`）时，
股东丧失股权的生效日严格早于 30 日起诉期起算日，且法定起诉截止日顺延至 `noticeReceivedDay + 30`。 -/
theorem art52_forfeiture_effective_vs_objection_asymmetry
    (noticeSentDay noticeReceivedDay : Nat) (htransit : noticeSentDay < noticeReceivedDay) :
    noticeSentDay < noticeReceivedDay ∧
    noticeSentDay + 30 < forfeitureObjectionDeadline noticeReceivedDay := by
  unfold forfeitureObjectionDeadline
  omega

/-- 第224条第2款一般减资程序的最短合法完成日：
决议后 30 日内公告，未接到通知的债权人自公告之日起 45 日内有权要求清偿或提供担保。 -/
def minCapReductionCompletionDay (resolutionDay announceDelayDays : Nat) : Nat :=
  resolutionDay + announceDelayDays + 45

/-- 定理 3.11（第52条第2款 × 第224条第2款减资窗口挤压）：
若失权后选择一般减资注销，即使股东会决议当日立即公告（`announceDelayDays = 0`），
仍须经历 45 日公告债权人异议期；因此拖至失权后第 136 日及以后（`resolutionDay > noticeSentDay + 135`）
才作出减资决议时，必不可能在 180 日（6 个月）处置期内合法完成减资程序。 -/
theorem art52_art224_reduction_window_squeeze
    (noticeSentDay resolutionDay announceDelayDays : Nat)
    (hlate : resolutionDay > noticeSentDay + 135) :
    minCapReductionCompletionDay resolutionDay announceDelayDays >
      noticeSentDay + sixMonthDisposalDays := by
  unfold minCapReductionCompletionDay sixMonthDisposalDays
  omega

end CnLaw.Semantics.CompanyLawGovernance
