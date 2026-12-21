> 此为历史检查点。已完成的连通度为三的定理请见 README.zh.md 和 WowKappaThree.lean。

# WOWII 第 199 题，顶点连通度等于三

**已核验范围**　本私有检查点证明了含诱导四叶星的全部情形，允许任意多个远端分量。还证明了有支配边的情形和独立数至多四的情形。还证明了无爪图情形和一个关于单个爪的充分条件。含爪但无诱导四叶星的一般情形仍待解决。

总归约见 `WowResidual.lean`，分支入口为 `WowStar.lean`、`WowEdge.lean` 与 `WowClaw.lean`。对 `G : SimpleGraph V`，取 `[Fintype V]` 与 `[DecidableEq V]`。原题在本分支中的两个数值条件为

```lean
(hk : G.vertexConnectivity = 3)
(hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
```

`Wow199.MathlibBridge.conjecture199_kappaThree_star` 只再要求
`∃ c l, Wow199.ZeroBridge.IsStar G.Adj c l 4`，即某顶点有四个互异且相互独立的邻点。结论是 `∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian`。远端结构、路径覆盖、枚举覆盖和证书有效性均在证明内部处理。两个数值定义取自 Formal Conjectures 的 `3bc39c3ca064f803f3c959ece04039846e6b3b33` 版。来源和许可见 `Wow/Upstream.lean`、`NOTICE` 与 `LICENSE`。

## 在全新解压目录中复验

固定 Lean **4.34.1**，Mathlib **v4.34.1**，提交 `d13f23b723b8a846827a245b89c10fc7d3f11612`。保留锁定清单。准备好 elan 和 Git 后，在解压根目录运行

```sh
lake exe cache get
sh verify.sh
```

第一条命令取得 Mathlib 缓存。第二条运行 `lake build` 和 `lake env lean -s65536 Audit.lean`，Lake 配置也为源码构建指定了 `-s65536`。默认使用四个 Lean 线程。首次构建请预留数十分钟，内存较小时可用 `LEAN_NUM_THREADS=2 sh verify.sh`。单独试验首块可用 `lake build Resolve3`。证书由 elaborator 直接读取，单独改动文本可能不会触发 Lake 重新编译，所以改动后应使用全新的项目构建目录。

`BUILD.txt` 和 `AXIOMS.txt` 记录实际验证结果。压缩包没有编译缓存。验证过程由 Lean 内核检查证明项，无需生成证书的程序。

## 证明结构

1. **消除有限缺口**　`Wow199.Resolution.frameOfCandidate` 把任意没有合法次序的候选转换成布尔条件。`NormalizePackets`、`Rolled` 与 `MapBits` 将两个不同的叶接触位置换到 0、1，对余下各段定向并按前五位排序。翻转和置换同时保留排列与代表点选择。`ChooseRows` 以位置区分重复段和相同掩码。`GrowFree` 证明逐次去掉仅有一个后继邻点的顶点给出六点诱导树。`PathPull` 把验证通过的次序还原，逐段检查方向。`FramePull` 证明段数 3、4、5 穷尽所有可能。

2. **压缩证书**　`CubeKernel` 证明部分赋值上的归结规则。第 2i 位固定变量 i 为假，第 2i+1 位固定它为真。`CubeTests` 通过上下界证明初始规则对整个部分赋值有效，包括不合法掩码、接触或顺序冲突、强制诱导树和显式拼接次序。`CubeReplay` 将数据转成内核检查的普通证明项，最终排除空限制下的所有赋值。`res3.txt`、`res4.txt`、`res5.txt` 各含 11,571、54,522、30,614 条记录。C++ 和 SAT 工具只参与发现数据。覆盖性对任意布尔赋值成立，不依赖外部枚举报告的总数。`WowSingle` 得到 `Wow199.Packets.noFiniteGap`、`Wow199.Packets.candidateHasOrder` 和 `Wow199.MathlibBridge.singleRemote_from_graph`。

3. **多个远端分量**　远端顶点位于该星之外且与星的全部顶点不相邻。若同一远端团的两个网关合起来接触至少三片叶，先保留该团。`PortedCover` 把其他各团穿入两个互异网关之间。`VisibleCover` 与 `VisiblePicks` 在端点远离远端集合的条件下取最小路径覆盖，证明端点的独立性与旋转所需性质。`MultiWide` 与 `WowMulti` 复用上述有限定理。否则每组网关固定接触同一对叶。`GroupTours` 及扩展后的同叶对证明处理任意多个共用一对叶的组。

4. **两对互补叶**　`OppositePairs` 证明叶对不全相同时，只剩两对互补叶。`Zones`、`ClassifyZone`、`ZoneGroups` 分类各顶点并为两侧分别构造一条或两条覆盖路径。每条路径的端点都接到含中心的非空中间集的全部顶点。中间集的独立数至多三。`TwoSides` 把它的一、二或三条路径分别与两、三或四条侧路径交替拼接。`WowStar` 综合上述情形及先前的支配星定理。

5. **无四叶星分支**　`Wow199.MathlibBridge.boundary_edges` 证明反例必无诱导四叶星，且有五个互异独立顶点 W。每条边都在 W 中漏掉至少一个与其两端均不相邻的顶点。否则两端各至多看到三个点，公共邻点至多一个，至少四个点只接到一端，形成六点诱导双星。由此得 `Wow199.MathlibBridge.conjecture199_kappaThree_dominatingEdge`。该边限制对任意五点独立集都成立。

6. **爪形条件**　`Wow199.MathlibBridge.boundary_claws` 证明同一组 W 还满足对所有诱导爪的限制。对中心 c 和叶 a、b、d 的每个爪，W 中存在一点不邻接 c，且至多接触一片叶。因此 `Wow199.MathlibBridge.conjecture199_kappaThree_claw` 证明了如下情形。存在一个爪，全图每个顶点或者邻接中心，或者至少接触两片叶。中心自身接触全部三片叶，也满足条件。

   在 `ClawFive` 中将 W 分为邻接中心的 P 和不邻接中心的 D。任意一片叶在 P、D 中的邻点数分别记为 p、x。禁止四叶星和六点双星给出 p+x ≤ 3 与 x+|P| ≤ 3+p，证明中另行处理了空集。若 D 中每点至少接触两片叶，求和迫使 |P|=2、|D|=3，且每片叶有 x=2、p=1。每片叶都接触 D 中两点，因而不属于 P。P 中每点必须接触叶，否则出现四叶星。故其中有一点只接触一片叶，记作 a。再取 D 中分别漏接 d 和 a 的两点，它们分别接触 a、b 和 b、d。这三个点与三片叶交替排列，形成六点诱导路径。`Wow199.Claw.chordless` 通过邻接关系证明六点互异。

7. **无爪图**　`Wow199.AvoidClaw.Rules.boundaryUnique` 证明，在无爪且无六点诱导树的图中，最长路径外的任意连通顶点集 H 至多接触路径上的一个顶点。该引理对宿主图不要求连通度。`Wow199.AvoidClaw.allLongest` 利用三连通性推出每条最长路径都生成全图，从而得到 `Wow199.MathlibBridge.conjecture199_kappaThree_clawFree`。

   设最长路径上依次有两个接触 H 的点 x、y。接触点不能连续，也不能位于路径末端。无爪性迫使接触点的前驱和后继相邻，因此可把末端前一位的接触点换到末端，同样导出矛盾。两个接触点也不能相隔两步。否则它们的后继因经过 H 的绕行和中段反转而互不相邻，于是在第二个接触点处，两个路径邻点和一个 H 中的邻点组成爪。

   将路径写为 A、x、M、y、C，M 以 u、r 开始，C 以 v、t 开始。极小化 |M|+2|C|。若 x 邻接 r，可借助前驱边交换 x、u。若 y 邻接 t，可交换 y、v。两种操作都严格降低该量。对每个接触点独立选择是否把后继移至该点前方，随后从 x 经 H 到 y，反向走中段。集合 {u,r} 和 {v,t} 间的任意一条边都会使相应方案拼成更长路径。`Rules.jumps` 逐一核验四个方案。两处的后继、第二后继都不接触 H。因此 x、y 处的无爪性也排除了到对方两个后继的交叉边。

   若 x、y 相邻，r、u、x、y、v、t 是六点诱导路径。若不相邻，在内部全部位于 H 的最短 x 到 y 路径两端补上 r、u 和 v，得到至少六点的诱导路径。`Rules.blocked` 用可达性归纳实现了后一步。若没有六点诱导路径，H 中每个点或者邻接 x，或者在 H 内邻接 x 的某个邻点。对 y 在 H 中的邻点，两种可能均给出禁形。

**准确的剩余目标**　`Wow199.MathlibBridge.residual` 从原题两个数值假设推出存在哈密顿路径，或者图无四叶星、含诱导爪且有同一组五个独立顶点同时满足所有边与爪的限制。后者是反例的必要条件，项目尚未证明它必然导致矛盾。

本项目沿用 Dot 的前序私有模块和核验结果，由 OpenAI Codex 参与数学论证、Lean 编写、证书搜索和构建检查。未主张优先权或独立人工审稿。
