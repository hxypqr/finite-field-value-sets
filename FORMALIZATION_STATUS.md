# 形式化覆盖状态

## 总结

当前成果是“**内部证明核心已经大范围形式化，外部深定理被精确隔离，最终主结论保留显式条件**”，不是“整篇论文已经无条件全形式化”。

具体而言：

- 两条主线的变换代数、有限 Cauchy--Schwarz、二阶矩重排、参数注入、极点处理、射影求值纤维和自然数指数运算已经由 Lean 检查。
- Stevens--de Zeeuw 定理 4、Bourgain 2012 命题 1、`SL₂(F_p)` 完美性以及所需的 Dickson 分类后果被准确写成 `Prop` 接口；本项目不形式化这些文献定理的证明。
- 应用中的仿射比值、线性分式共轭、二项式/Catalan/中心二项式比值、错排与有序子集消元、`q`-整数递推等恒等式已经证明，并明确列出分母非零条件。
- `8/15` 仿射结论和 `1/2+η` Möbius 结论目前是清分母/清幂后的**条件式 assembly**。完整文献输入到这些专用不等式的专门化桥，以及多个具体序列从恒等式到最终统一常数下界的组装，尚未全部闭合。

本文档中的“内部已证明”只表示相应 Lean 定理具有完整证明项；若该定理带有 `hIncidence`、`hBourgain`、`hDickson` 或 `hcompat` 等假设，结论仍然只在这些假设下成立。

## 状态标记

| 标记 | 含义 |
| --- | --- |
| 内部已证明 | 论文自己的该段推理已成为 Lean 定理，不依赖项目自定义公理或占位符。 |
| 外部精确 `Prop` | 文献陈述或表示兼容性被精确建模，但证明项由工程外提供。 |
| 恒等式已证明 | 应用的局部代数正确性已检查，不等同于最终像集下界已经组装。 |
| 条件式 assembly | Lean 已证明“给定明确外部/专用估计假设即可推出数值结论”。 |
| 尚未闭合 | 论文分支的某个专门化、有限小情形或最终应用接线没有顶层 Lean 定理。 |

## 当前 16 个新模块

这里的 16 个模块是 15 个专题源码加一个统一入口；`AuditFiniteFieldValueSets.lean` 是验证脚本，不计入模块数。

| # | 模块 | 已形式化内容 | 准确状态 |
| ---: | --- | --- | --- |
| 1 | `FiniteFieldValueSets/ExternalInputs.lean` | 一般仿射线与笛卡尔积关联数；Stevens--de Zeeuw 素域版本；Bourgain 双曲线关联与左陪集非集中；`SL₂(F_p)` 完美性陈述 | 接口定义完成；三项文献结果都是外部精确 `Prop`，本模块不证明它们。 |
| 2 | `FiniteFieldValueSets/TransitionCounting.lean` | 内部转移集合、响应数、符合数、二阶矩及有限 Cauchy--Schwarz/换序 | 内部已证明；两条主线共享。 |
| 3 | `FiniteFieldValueSets/AffineAlgebra.lean` | `T(x)=b+c/x` 的逆、单射、相对仿射线、恒等商判别；二次参数族非恒等商表示数至多 2 | 内部已证明；一般二次结论明确要求 `(2 : F) ≠ 0`。直接复用旧 `FactorialResidues.Basic` 的仿射线数据。 |
| 4 | `FiniteFieldValueSets/AffineCounting.lean` | 仿射 good 转移、线关联、表示纤维、按纤维重排、恒等/非恒等项聚合、带一般重数 `μ` 的二阶矩 | 内部计数已证明；`affine_cleared_eight_fifteenths` 是以 `hIncidence` 为外部专用估计的条件式 assembly。 |
| 5 | `FiniteFieldValueSets/ExponentArithmetic.lean` | 仿射 `8/15` 与 Möbius `2q/(4q-1)>1/2` 的无开根自然数幂运算和大小情形分拆 | 内部已证明；分析/关联输入仍通过假设进入。 |
| 6 | `FiniteFieldValueSets/AffineApplications.lean` | 仿射比值消元、零项间隔计数、错排和有序子集的索引恢复/二次式消元、`q`-整数递推 | 恒等式和局部有限计数已证明；Pochhammer、`q`-阶乘、错排、有序子集的最终像集下界未在本模块完整组装。 |
| 7 | `FiniteFieldValueSets/MobiusAlgebra.lean` | `G_a`、归一化相对矩阵 `H_{a,b}`、显式条目、行列式 1、非对角参数对注入 | 内部已证明。 |
| 8 | `FiniteFieldValueSets/MobiusCounting.lean` | 显式分母有效性、矩阵曲线关联、对角/非对角分拆、符合数到关联数的注入与二阶矩总估计 | 内部已证明；未调用 Bourgain。 |
| 9 | `FiniteFieldValueSets/ProjectiveEvaluation.lean` | 有限点加无穷远点的射影作用；极点分支；固定输入/输出的参数纤维至多 2，参数对纤维至多 `2 · card(V)` | 内部已证明。 |
| 10 | `FiniteFieldValueSets/SubgroupEscape.lean` | Borel 点稳定、torus-normalizer 二点稳定和例外群 `≤120` 三种控制下的 `4m+120` 计数 | 内部推论已证明；`DicksonCosetClassificationInput` 本身是外部精确 `Prop`。 |
| 11 | `FiniteFieldValueSets/MobiusEscape.lean` | 显式矩阵的极点安全作用、`H_{a,b}` 与 `T_b ∘ T_a⁻¹` 的内部作用恒等式、实现后的 `H` 集、求值纤维、proper-coset 上界 | 在 `QuotientActionCompatibility` 与 `DicksonCosetClassificationInput` 假设下内部已证明；表示兼容与分类输入本身未在模块内证明。 |
| 12 | `FiniteFieldValueSets/MobiusMain.lean` | 对角/非对角参数对精确计数、抽象矩阵集及忠实实现后均满足 `card(S_V)=m(m-1)`、抽象 Möbius 幂节省结论 | `mobius_value_set_power_saving` 是以 `BourgainClearedSpecialization` 为显式假设的条件式 assembly。 |
| 13 | `FiniteFieldValueSets/RatioDynamics.lean` | Möbius 比值递推到合法内部转移；可用相邻对注入；序列版无开根结论 | 桥接内部已证明；最终 `ratio_dynamics_value_set_power_saving` 仍以清幂 Bourgain 专用输入为条件。 |
| 14 | `FiniteFieldValueSets/SequenceIdentities.lean` | 线性分式映射与平移的矩阵共轭；二项式、Catalan、中心二项式的 Möbius 比值恒等式 | 恒等式已证明且分母条件逐项显式；各序列的区间非零、不同性和最终像集结论未在此组装。 |
| 15 | `FiniteFieldValueSets/BoundaryCorrections.lean` | `p=2` 时两条二项式边界公式的直接反例；奇素数和 `2≠0` 的接口 | 反例和条件接口内部已证明；论文中奇素数 `N=p-2,p-1` 的两个完整精确基数公式没有在本模块证明。 |
| 16 | `MerelyTrue/FiniteFieldValueSets.lean` | 导入上述 15 个专题模块的统一入口 | 入口模块；不新增数学结论。 |

## 逐论文分支状态

### A. 倒数仿射主定理与 `8/15` 指数

| 论文环节 | Lean 覆盖 | 状态 |
| --- | --- | --- |
| `T_θ(x)=b_θ+c_θ/x` 的逆与相对商为仿射线 | `AffineAlgebra` | 内部已证明。 |
| 相同输入上的二阶矩、换元到 `A×A` 上的线关联 | `TransitionCounting`、`AffineCounting` | 内部已证明。 |
| 恒等线贡献、非恒等线去重与一般重数 `μ` | `AffineCounting` | 内部已证明。 |
| 二次 `Q(t)` 参数族的商表示数 `≤2` | `AffineAlgebra.quadraticRepresentationFiber_card_le_two` | 内部已证明；奇特征假设显式。 |
| Stevens--de Zeeuw 定理 4 的原始素域陈述 | `ExternalInputs.StevensDeZeeuwTheorem4PrimeField` | 外部精确 `Prop`；未证明。 |
| 原始 SdZ 陈述到 `hIncidence : (m²+I)^4≤K m^11` 的加线、阈值和常数专门化 | 无闭合顶层定理 | 尚未闭合；当前 `hIncidence` 直接作为假设。 |
| 根式消去和特征范围互补情形 | `ExponentArithmetic.affine_eight_fifteenths_arithmetic` | 内部已证明。 |
| 一般仿射主结论 | `AffineCounting.affine_cleared_eight_fifteenths` | 条件式 assembly，不是无条件 SdZ 推论。 |
| 一般不可约仿射曲线的 Bézout 重数准则 | 未安装全局 Bézout 接口 | 尚未形式化；当前应用使用显式二次参数法。 |

### B. 倒数仿射应用

| 论文应用 | 已证明部分 | 尚缺的完整组装 |
| --- | --- | --- |
| 仿射比值递推 | `affineRatio_eliminate` 验证从相邻比值到 reciprocal-quadratic 转移的代数式。 | 尚无与 Möbius `RatioDynamics` 同等完整的序列转移计数和最终 `8/15` 顶层推论。 |
| 普通阶乘 | 旧六模块工程已证明非零、相邻对不同、转移数、商线重数和阶乘专用最终清幂定理。 | 旧最终定理仍以旧的 `StevensDeZeeuwWeightedCorollary` 专用命题为假设；它不是完整 SdZ 定理的 Lean 证明。 |
| 算术 Pochhammer / 双阶乘 | 可使用已证仿射比值恒等式和通用仿射核心。 | 产品定义、因子范围、`p∣d` 小块分拆、相邻对不同及最终下界尚未形成专用顶层定理。 |
| Gaussian `q`-阶乘 | `qInteger_succ_succ` 已证明。 | 乘积序列、阶数区间内非零/不同性、小阶情况和最终 `L^{8/15}` 尚未组装。 |
| 错排数 | 零项间隔通用计数、固定奇偶后的索引恢复、二次消元和系数非零已证明。 | 从整数递推到 `ZMod p` 选择出的 `≫p` 个不同合法转移，以及统一小素数常数和最终下界尚未组装。 |
| 有序子集数 | 零项间隔通用计数、索引恢复、二次消元和系数非零已证明。 | 完整递推实例、`≫p` 个不同合法转移、小素数处理和最终下界尚未组装。 |

### C. Möbius 主定理与 `1/2+η` 指数

| 论文环节 | Lean 覆盖 | 状态 |
| --- | --- | --- |
| `T_a`、`G_a`、`H_{a,b}` 公式、行列式与非对角注入 | `MobiusAlgebra` | 内部已证明。 |
| 分母非零的转移计数和矩阵曲线二阶矩 | `MobiusCounting` | 内部已证明；不会把 Lean 的 `/0=0` 当作有限像。 |
| 射影求值纤维 `≤ 2 · card(V)` | `ProjectiveEvaluation`、`MobiusEscape` | 代数纤维及 `H_{a,b}` 的商作用恒等式内部已证明；仅环境群作用与标准矩阵作用的对应使用 `hcompat`。 |
| Borel/torus/exceptional 三类到 `4 · card(V) + 120` | `SubgroupEscape`、`MobiusEscape` | 给定 Dickson 后果与作用兼容性后内部已证明。 |
| Dickson 分类与 proper `SL₂` 子群的 proper 射影像 | `DicksonCosetClassificationInput`、`SL2PerfectnessPrimeField` | 仅精确外部接口；二者到具体 `SL₂` 作用的完整桥未闭合。 |
| Bourgain 2012 命题 1 原始陈述 | `Bourgain2012Proposition1PrimeField` | 外部精确 `Prop`，保留 `p` 和 `card(A)` 阈值；未证明。 |
| 原始 Bourgain 陈述到 `BourgainClearedSpecialization` | 无闭合顶层定理 | 尚未闭合；阈值吸收、非集中验证、表示转换和常数清幂仍位于外部边界。 |
| 抽象 Möbius 像集幂节省 | `mobius_value_set_power_saving` | 条件式 assembly；指数写成 `2q/(4q-1)>1/2` 的自然数幂不等式。 |

### D. Möbius 比值序列及具体应用

| 论文应用 | 已证明部分 | 尚缺的完整组装 |
| --- | --- | --- |
| 一般 Möbius 比值动力学 | 合法相邻对成为内部转移、转移数下界和序列版幂不等式均已证明。 | 终点仍依赖 `BourgainClearedSpecialization`；尚不是带绝对 `c,η` 的无条件实数下界。 |
| 一般线性分式/超几何比值 | 平移共轭矩阵、显式系数和行列式恒等式已证明。 | 对具体指标区间验证四系数非零、比值不同和全部分母条件的通用应用定理尚未组装。 |
| Pascal 固定行 | `binomialRatio_succ_mobius` 已证明；`p=2` 对两个边界公式的反例已机械检查。 | `1≤N≤p-3` 的非零/不同性到最终幂节省尚未组装；奇素数的 `N=p-2,p-1` 两个精确基数公式也未形成 Lean 定理。 |
| Catalan 初始半块 | `catalanRatio_succ_mobius` 已证明，所需分母条件显式。 | `p≥7` 区间内非零、比值注入、相邻对计数和最终 `cp^{1/2+η}` 尚未组装。 |
| 中心二项式初始半块 | `centralBinomialRatio_succ_mobius` 已证明，所需分母条件显式。 | 奇素数区间验证、相邻对计数和最终 `cp^{1/2+η}` 尚未组装。 |

## 外部输入及桥接边界

| 输入 | 当前 Lean 表示 | 当前覆盖 |
| --- | --- | --- |
| Stevens--de Zeeuw 定理 4 | `StevensDeZeeuwTheorem4PrimeField` | 陈述已核对并精确建模；证明不在项目中；到仿射 `hIncidence` 的专门化未闭合。 |
| Bourgain 2012 命题 1 | `Bourgain2012Proposition1PrimeField` | 陈述已核对并精确建模；证明不在项目中；到 `BourgainClearedSpecialization` 的专门化未闭合。 |
| `SL₂(F_p)` 在 `p≥5` 时完美 | `SL2PerfectnessPrimeField` | 外部精确 `Prop`；未在项目中证明。 |
| Dickson 分类所需后果 | `DicksonCosetClassificationInput` | 针对计数所需的精确后果；未形式化完整分类证明。 |
| 选定 `HSet V C` 与环境 `SL₂` 作用兼容 | `QuotientActionCompatibility` | 只在实际有限矩阵集上要求忠实、只对 `V` 中参数要求环境作用等于标准矩阵作用；商变换恒等式已移入内部证明。基域/扩域、标量扩张和 `HSet` 输运未由类型系统具体编码，因此预期的 `F_p/F_{p²}` 实例仍未给出。 |
| Bézout | 当前未设全局接口 | 论文的一般仿射曲线可选准则未形式化；显式二次分支不依赖它。 |

外部命题被作为普通定理参数传入，而不是项目公理。因此内核公理审计中没有这些名字是正确现象，但不能据此把它们误报为已经在 Lean 内证明。

## 与旧 factorial 六模块的复用关系

旧来源为 `Factorial_Residues_Lean_Formalization_2026-07-20.zip`，SHA-256 为：

```text
0E8B2B40B479671813259806405FB275C397C9178E1CB5D6A8DAE6AE5E17D15A
```

| 旧模块 | 新形式化中的关系 |
| --- | --- |
| `FactorialResidues/Basic.lean` | `AffineAlgebra.lean` 直接导入并复用 `AffineLineData`、线求值和恒等线；在其上推广到一般 `b+c/x`。 |
| `FactorialResidues/FactorialTransitions.lean` | 原样保留为普通阶乘的已检查专用应用；阶乘非零和不同相邻对没有重复证明。 |
| `FactorialResidues/LineMultiplicity.lean` | 保留 `a+a²/x` 的专用重数二证明；新 `AffineAlgebra` 另给一般二次 `Q` 的带奇特征核心。 |
| `FactorialResidues/Counting.lean` | 其可共享二阶矩结构被抽象为 `TransitionCounting.lean`，再由 `AffineCounting` 和 `MobiusCounting` 使用。 |
| `FactorialResidues/IncidenceAggregation.lean` | 固定重数 2 的重排推广为 `AffineCounting.lean` 中一般 `μ` 的表示纤维聚合。 |
| `FactorialResidues/Main.lean` | 阶乘专用清幂结论继续保留；通用自然数指数运算被提取到 `ExponentArithmetic.lean`，供新仿射分支复用。 |

这里的“复用”既包括直接导入，也包括把已经验证过的证明模式抽象为通用模块；不表示旧工程已经覆盖新增的 Möbius、射影、Dickson/Bourgain 或具体新序列分支。

## 验收口径

最终交付应同时满足：

- Lean/Mathlib 锁定版本下完整构建成功；
- 新旧相关源码中无 `sorry`、`admit` 或项目自定义 `axiom`；
- 代表性 `#print axioms` 输出的并集只含 `propext`、`Classical.choice`、`Quot.sound`；
- 外部接口继续以显式定理假设存在，不能通过删除假设或改成项目公理来“完成”结论；
- 对外描述必须使用“内部核心已证明、外部输入精确隔离、最终结论部分为条件式 assembly”的准确表述。

最终集成运行的实际结果记录在 `VERIFICATION.md`；本状态说明不代替该运行记录。
