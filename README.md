# Elliptic ranks and point fields in multiquadratic extensions

多重二次扩张中的椭圆曲线秩与单点生成域

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成

**Research preprint · 未经同行评议。** 本文给出若干带明确前提的推论。关于一般 Mordell–Weil 秩、BSD 首项和素数分布的结论各有不同的输入。Lean 核验覆盖从文中接口出发的推理和有限证书。

[论文 PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean 定理索引](lean/Minima.lean) · [复核说明](lean/README.md) · [254 条依赖记录](lean/verification.txt) · [独立计算](audit/README.md) · [输入边界](docs/inputs.md)

## 一个可以逐项复算的秩 16 例子

取 [1800.j2](https://www.lmfdb.org/EllipticCurve/Q/1800/j/2) 和下面的 128 次域。定理 O 给出

```math
\begin{aligned}
E&\colon y^2=x^3+15x^2+45x,\\[3pt]
L&=\mathbb Q(\sqrt{-2},\sqrt3,\sqrt5,\sqrt7,\sqrt{17},\sqrt{23},\sqrt{37}),\\[3pt]
\operatorname{rank}E(L)&=\operatorname{ord}_{s=1}L(E/L,s)=16,\qquad
\lvert\operatorname{Sha}(E/L)\rvert<\infty .
\end{aligned}
```

每个子域都对应一个平方类子空间。其秩和解析秩等于其中在二进域上为平方的类数，包括平凡类。各子域的 Sha 都有限。就整个 $`L`$ 而言，上述核对应一个 16 次子域 $`M`$。加入二扭点就有 $`E(L)=E(M)+E[2]`$，且 $`[E(L):E(M)]=2`$。

**代数秩有独立的点证书。** [第 48–49 节](paper/witness.tex) 给出 [16 行整数](audit/points.json)。每行 $`(d,t,u,v,w)`$ 在有理扭转 $`E^d`$ 上给出点 $`(-tu^2/v^2,tuw/v^3)`$。转移到 $`L`$ 后，它们分属 16 个不同的特征子空间。结合二同源下降，即可证明秩为 16，无需计算中心值。[Lean](lean/Minima/Witness.lean) 检查坐标等式、角色覆盖和从显式前提到秩公式的推理。

每个秩一有理因子上的点和有理二扭点一起生成奇指数子群。所有 128 个有理因子的 Sha 二主部均平凡。这两条结论限于有理因子，未断言 16 点生成整个自由部分，也未断言扩域后 Sha 二主部平凡。

**解析秩和 Sha 有限性另有一条验证路径。**

* [整数区间程序](audit/central.py) 逐项包住有理扭转的中心值或一阶导数。112 个正根数因子的中心值都大于 0.078，16 个负根数因子的一阶导数都大于 0.872。全部端点见 [128 行证书](audit/central.json)。
* 从非消失到秩和 Sha 有限性采用 [Gross、Zagier 和 Kolyvagin 的经典定理](https://arxiv.org/abs/1405.7294)。这部分无需 OpenAI 预印本。精确 BSD 首项另用 Family 002 的定理 1.1。
* [Lean](lean/Minima/Central.lean) 检查角色列表、导子公式的取值、符号、端点、求和项数和推论。素数迹、大规模区间求和、解析公式与经典算术定理分别由程序和论文提供。第 46 节用四元二次型的表示数复核了全部 23,209,145 个奇数下标系数。第 47 节还给出另一个 64 次域上秩为 8 的显式点证书。

## 秩相同，单点生成域仍然可以不同

[Kim–Yu 的问题 2](https://arxiv.org/abs/2611.07259) 询问，非 CM 椭圆曲线的单点生成域集合相同，能否推出两条曲线同构。定理 J 对一族二同源曲线给出部分结果。取素数 $`t\equiv1\pmod4`$ 且 $`t\ge37`$，令 $`b=t^2-64`$。

```math
E\colon y^2=x^3+bx^2-16bx,\qquad
E'\colon y^2=x^3-2bx^2+bt^2x .
```

两条曲线在每个数域上的秩相同。对每个固定的 $`t`$，将两条曲线同时按同一有符号无平方因子整数 $`d`$ 扭转，按绝对值排序。对密度一的 $`d`$，两个固定域 $`\mathbb Q(\sqrt b)`$ 和 $`\mathbb Q(\sqrt{-b})`$ 中至少有一个能由其中一条扭转曲线上的单点生成，却不能由另一条曲线上的任何单点生成。

这里用到 Smith 的密度定理和 Monsky 的奇偶定理，无需下面的假设 (P)。若再假设 (P)，对其中基曲线根数为负的扭转，在每个更高的固定二幂次数上都有无穷多个区分域。一般非 CM 问题仍待解决。

### 固定数域，改变扭转

定理 K 适用于任意固定的多重二次域 $`F`$。对几乎所有 $`d`$，在每个子域 $`F_J`$ 上，所有点都能下降到同一个最小子域，且有一个点恰好生成该域。它是可见二扭点的坐标域与下列二次域的合成。

```math
\mathbb Q(\sqrt u), \qquad u\in J,\quad
\operatorname{rank} E^{du}(\mathbb Q)>0 .
```

这里 $`J`$ 表示 $`F_J`$ 对应的平方类子空间。定理给出例外集的对数幂上界。用根数代替实际正秩时需要 (P)，例外集只保证密度为零。

## 固定曲线，改变数域

取一条根数为负的椭圆曲线 $`E/\mathbb Q`$，在给定次数的多重二次数域中寻找最小的全 $`2^\infty`$-Selmer 余秩。记它为 $`c(E/K)`$。令 $`q`$ 为满足局部条件、除零类外全为正根数的最大局部子空间的大小。若无局部限制，$`q\in\{2,4,8\}`$。

```math
h_n=\frac{2^n}{\min(2^n,q)},\qquad
\min_{[K : \mathbb Q]=2^n} c(E/K)=c(E/\mathbb Q)+h_n-1.
```

这里的最小值只遍历允许的多重二次数域。同一条嵌套塔在每一级都取到等号。证明使用 [Smith 的密度定理](https://arxiv.org/abs/2503.17619) 和 Monsky 的奇偶定理。若每个负根数扭转都有正秩，实际秩也有同样的最小增量。这个额外假设记作 **(P)**。

对一组曲线，局部坏集合取各负根数集合的并。只要有一条基曲线根数为负，(P) 就给出下式，$`P`$ 是乘积簇上的一个点。

```math
\min_K\ \max_{P\in(\prod_i E_i)(K)}
       [\mathbb Q(P):\mathbb Q]=h_n .
```

所有基曲线根数都为正时，可以让整条塔上的每一条曲线都保持原有点群，包括扭点和可能的除点。这一步不需要 (P)。

### 可直接查验的八次例子

```math
E\colon\ y^2=x^3+15x^2+45x,\qquad
K=\mathbb Q(\sqrt{-2},\sqrt3,\sqrt7),\qquad
E(K)=E(\mathbb Q),\quad \operatorname{rank}E(\mathbb Q)=1.
```

平移后是 [LMFDB 1800.j2](https://www.lmfdb.org/EllipticCurve/Q/1800/j/2)。两条同源曲线的下降证书在 288 个候选中排除 254 个。素数 59 和 83 完全分裂，对应点数为 48 和 82。此例不依赖密度定理、RH 或 BSD 预印本。

### 从这个八次域延伸到无界秩

以该八次域为起点，可以逐层翻倍，使次数 $`2^{3+j}`$ 处的全二幂 Selmer 余秩等于 $`2^j`$。所有有理二次角色因子的余秩都至多为一。只需额外采用 [Family 002 的定理 1.1](docs/inputs.md)，就能逐层得到同样的代数秩和解析秩、有限 Sha 以及精确 BSD 首项。此推论没有给出任意高秩有理曲线的首项公式。

### 直接识别最小余秩域

定理 M 对这条曲线的一个无穷族给出统一的二同源下降。设平方类子空间 $`V`$ 的每个元素都有有符号无平方因子代表 $`d`$，其素因子只允许取 2、5 和在 $`\mathbb Q(\sqrt5)`$ 中惰性的奇素数。每个有理扭转的二幂 Selmer 余秩至多为一。设 $`n=\dim V\ge3`$，则余秩达到全局最小值 $`2^{n-3}`$ 的充要条件是

1. 对每个 $`d`$，它为负当且仅当它为偶数。
2. $`V`$ 在二进平方类群上的像包含全部八个类。

按绝对判别式上限 $`X`$ 排列，定理 N 给出上述支撑范围内所有极小域的渐近等价式和首项常数。在每个子域上，考察全部点是否都能下降到由二进平方类核确定的子域。令 $`B_n(X)`$ 计数至少一次下降失败的极小域，$`M_n(X)`$ 计数所有极小域。对每个固定的 $`n\ge3`$，

```math
\frac{B_n(X)}{M_n(X)}\asymp_n(\log X)^{-2^{n-2}} .
```

八次、十六次和三十二次域对应的对数指数依次为 2、4 和 8。下界来自含 $`\sqrt5`$ 的域，八次时这些域恰好是全部例外。上界用到一个计数事实。每个例外域都能由某个次数减半的子域上的点取二等分点得到。模掉该子域上的倍点后，每个子域只给出有界多个候选扩张。

[命题 42.1](paper/asymptotic.tex) 还给出每个子域上更精确的结论。若点群不能全部下降到二进平方类核对应的域，已下降的点恰好组成指数为 2 的子群。对于含有 $`\sqrt5`$ 的域，新增的二扭点就能补齐点群。对每个 $`n\ge4`$，也存在无穷多个不增加扭点而下降失败的极小域。取素数 $`p\ge41`$ 且 $`p\equiv3\pmod{40}`$，从下列四个平方类出发，再添入 $`n-4`$ 个不同的模 40 余 17 的素数即可。

```math
-2,\quad p,\quad 37,\quad 777.
```

[独立验算](audit/inert.py) 在四次域中构造了新点，并核对它在同源曲线上的像。

## 按判别式计数

设 $`N_n(X)`$ 计数判别式绝对值至多为 $`X`$、满足定理 H 所固定的局部数据及成对赋值条件、所有非平凡扭转的余秩都至多为一的不同数域。固定 $`n\ge2`$，置

```math
l=2^{n-1},\quad \kappa=\frac{2^n-1}{l},\quad
\beta_n=\kappa-1+\kappa\log l .
```

对每个固定的 $`A\ge0`$ 都有

```math
\lim_{X\to\infty}
\frac{N_n(X)}
{X^{1/l}(\log X)^{\beta_n}\exp(A\sqrt{\log\log X})}=+\infty .
```

二次域情形有线性下界。这里的对数指数在只知道每个固定平移的例外密度为零时达到该信息所允许的界限。真实秩分布仍可能给出更大的计数。论文第 17–20 节给出证明和界限实例。

## 同时取到各自最小值的首层可以任意高

给定一张有限简单图，为每条边配一条负根数曲线，再加一条正根数曲线，全部具有 $`j=1728`$。对任意 $`n\ge1`$，存在次数为 $`2^n`$ 的多重二次域使所有曲线同时取到各自的最小余秩，当且仅当

```math
                     \chi(G)\le 2^n .
```

这里没有施加局部限制。例如三角形的四条曲线在二次域中不能同时取到各自的最小值，在某些双二次域中可以。若指定正根数曲线的余秩不增长，每条同色边的额外余秩下界为 $`2^{n-1}`$，所有边的下界可以同时达到。定理 I 的余秩版本不依赖 (P)。

### 首次共同达到最小值的上界

对任意固定曲线族，记 $`s_j`$ 为个别局部指数等于 $`j`$ 的负根数曲线数目。令 $`q_*`$ 为这些个别指数和 1 中的最大值。若在域次数至少为 $`q_*`$ 时能同时取到全部最小余秩，则满足这个次数要求的首次成功层 $`m`$ 服从

```math
\log_2 q_*\le m \le \left\lfloor \log_2(1+s_2+3s_4+7\mathbf 1_{s_8>0})\right\rfloor .
```

从该层开始，可以在同一条塔上逐层同时取到各自最小值。所有指数为 8 的条件只算一次，原因是它们在成功的域中有相同的二进投影核。定理 L 给出上界取等的无穷族。

## Main results and proof map

The sentences below are the common claim summaries in the abstract, theorem statements, Lean index and this file. Each Lean name is in the `Minima` namespace. The supplementary [dependency guide](docs/inputs.md) specifies where the arithmetic or analytic input enters.

**A.** With a negative base sign, the largest local subspace avoiding every nonzero negative class has size q at most eight.

`index_bound` · `lower` · `rigid_lower` · `Tables.index_two` · `Tables.index_eight`

**B.** For a single negative base sign, the least full two-primary Selmer corank is the base corank plus h minus one, where h is the field degree divided by the smaller of that degree and q.

`min_bound` · `single_subfield` · `single_minimum` · `upper_comparison` · `Stage.quotient` · `Stage.member_total`

**C.** Positive base signs allow one infinite tower on which every point of every curve is rational.

`tower` · `Points.pair_fixes` · `stable_tower`

**D.** Assuming positive rank on negative twists, h is the least possible largest point degree for the product when some base sign is negative. One tower attains the bounds at every level.

`positive_rank` · `Points.capture` · `positive_minimum` · `family_descent`

**E.** Under the stated rank, finiteness and low-corank BSD inputs, the normalized leading coefficient on every selected subfield equals its base value.

`Comparison.additive` · `Comparison.defect` · `Comparison.stage` · `full_tower` · `Stage.family`

**F.** A rank-one curve has unchanged point group over an explicit degree-eight field. Its descent uses 254 exclusions among 288 candidates.

`Example.checked` · `Example.counts` · `Example.IsogenyData.upper` · `Example.torsion_size` · `Example.Octic.stability`

**G.** Given the stated row and central estimates, either signed tail in a coset of index D has weight at least one quarter of X/D.

`Frob.cell_bound` · `Frob.large_cell` · `Frob.survives` · `Frob.generate`

**H.** In each fixed degree, weighted prime labels give a lower bound by discriminant for the number of fields realizing the construction.

`Count.marginal` · `Count.convolution` · `Count.tilt` · `Count.field_bound` · `Count.count` · `Count.recover` · `Stage.extend`

**I.** For a family attached to a finite graph, simultaneous attainment of the individual corank minima is equivalent to proper colouring with at most as many colours as the field degree.

`read_columns` · `write_columns` · `Colour.edge_bound` · `Colour.edge_equal` · `Colour.criterion`

**J.** For each pair in an infinite family of non-CM isogenous curves, almost every simultaneous quadratic twist gives different collections of fields generated by one point.

`Twins.coefficients` · `Twins.nonsquare` · `Twins.Test.vanish` · `Twins.fixed` · `Twins.distinguish` · `Twins.density` · `Twins.adjoin`

**K.** On every subfield of a fixed multiquadratic field, positive-rank characters and visible two-torsion determine the largest point field for almost every twist.

`Twins.Weak.twice` · `Twins.no_two` · `Twins.Paired.fixes` · `Twins.descend` · `Twins.support_span` · `Twins.spectrum`

**L.** When it exists, the first simultaneous minimum at or beyond the individual thresholds satisfies a sharp logarithmic bound.

`rigid_lower` · `Threshold.perp_join` · `Threshold.budget` · `Threshold.compress` · `write_columns`

**M.** For 1800.j2 every twist by a squarefree integer with no prime divisor splitting in the real quadratic field of discriminant five has corank at most one.

`Inert.anisotropic` · `Inert.no_ramification` · `Inert.test_five` · `Inert.five_dominance` · `Inert.Descent.low` · `Inert.Descent.parity` · `Inert.sign_sum` · `Inert.criterion`

**N.** We count the corank minimizers with this support and give the sharp order of the exceptions to point descent on all subfields.

`Mass.coefficient_nonzero` · `Mass.gap` · `Mass.dyadic` · `Mass.factor_sum` · `Mass.assemble` · `Mass.counts` · `Mass.torsion_bound` · `Mass.descend` · `Mass.missing_four` · `Mass.octic_constant` · `Halves.double_fixed` · `Halves.translate` · `Halves.bound` · `Halves.exponent` · `Halves.relative` · `Halves.fixed_difference` · `Halves.unit_tests` · `Halves.last_step` · `Halves.lift_example`

**O.** Over an explicit field of degree 128, 1800.j2 has rank and analytic order sixteen and finite Tate–Shafarevich group.

`Central.checked` · `Central.factors` · `Central.weighted` · `Central.Inputs.positive` · `Central.Inputs.order` · `Central.Inputs.transfer` · `Central.Inputs.result` · `Central.points` · `Theta.elliptic` · `Theta.diagonal` · `Witness.substitution` · `Witness.coverage` · `Witness.supply` · `Witness.exactRank` · `Witness.subfield` · `Witness.total`

## Conditional inputs

* **D.** Positivity on negative twists suffices. Either the rational rank statement or the finiteness statement in Family 386 implies (P). Parts A–C and F, and the Selmer instance of H, do not require those manuscripts.
* **E.** The full rank, finiteness and low-corank leading-term inputs transport the normalized BSD quotient to every selected subfield. An arbitrary high-corank base keeps its own quotient. When the base corank is at most one, the low-corank input suffices on every rational factor.
* **G.** For a non-CM curve, use pure symmetric-power RH on rational twists and degree-one RH. For index $`D`$, the cut is $`1/(8D)`$ and the sufficient scale is $`X\ge B_w D^4\log^2(2DF)`$. The constant depends on the fixed smooth weight. No general mixed symmetric-power hypothesis is inferred.
* **H.** The label count uses ordinary prime estimates and qualitative exceptional-set density. The Lean reduction has explicit moment, divisibility-pattern, error, scale and injectivity inputs. It does not verify the external prime estimates.

## 与三元二次型工作的交叉核验

对[三元二次型论文](https://github.com/MewBeyond/ramanujan-kaplansky-ternary/blob/0901db387879a8ce52899409cb17cfcd2d2662d5/paper/ternary.pdf)的 13 个有理椭圆曲线来源，[独立脚本](audit/ternary.py) 从本原扭转的系数出发，以整数区间重算 246 条级数。全部 358 个校准值都落在原表所列的区间内。[复算说明](audit/README.md) 给出了输入文件、固定版本和[区间端点](audit/ternary.json)。该检验只涉及校准值，三元二次型论文所用的 RH 前提仍然保留。

## Replay

```sh
python audit/check.py
python audit/classify.py
python audit/labels.py
python audit/spectrum.py
python audit/pari_checks.py
python audit/fields.py
python audit/colour.py
python audit/twins.py
python audit/threshold.py
python audit/inert.py
python audit/critical_points.py
python audit/theta.py
python audit/central.py
```

See [Lean replay](lean/README.md) for the clean kernel check and [paper build](paper/README.md) for the A4 document. See [audit details](audit/README.md) for the PARI binding and the scope of the finite tests.
