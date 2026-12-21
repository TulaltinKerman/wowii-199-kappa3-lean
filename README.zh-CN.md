[English](README.md)

# WOWII 第 199 题，顶点连通度为三

这个 Lean 4 工程证明了 Written on the Wall II 第 199 号猜想在顶点连通度为三时的结论。覆盖所有满足前提的有限简单无向图，包括完全图的边界情形。总定理不要求额外的爪、度数、独立数、邻域、割集或路径条件。其他更高连通度不在本项目的结论内。

## 定理入口

导入 `WowKappaThree`。在命名空间 `Wow199.MathlibBridge` 中，总定理为

```lean
theorem conjecture199_kappaThree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian
```

另一个入口 `Wow199.MathlibBridge.conjecture199_kappaThree_five` 直接采用 `G.largestInducedTreeSize ≤ 5`。顶点连通度为三时，这与原题的自然数减法不等式等价。顶点类型位于 Lean 的 `Type`，带有限类型和可判定相等实例。路径两端自由，结论是 Hamilton 路径。`Client.lean` 是单独的导入文件，按两种形式调用总定理。

## 复现

使用 Lean 4.34.1、Git 和 Mathlib v4.34.1，提交 `d13f23b723b8a846827a245b89c10fc7d3f11612`。在新目录解压后运行

```sh
lake exe cache get
sh verify.sh
lake env lean -s65536 Client.lean
```

验证脚本打印工具版本，运行 `lake build` 和 `lake env lean -s65536 Audit.lean`。默认四线程。请保留早期证书输入 res3.txt、res4.txt 和 res5.txt，Lean 在 elaboration 阶段读取它们，修改后可能需要重新构建。首次项目构建可能需数十分钟。压缩包不含第三方依赖和构建缓存。

本次从空项目构建目录分阶段编译 225 个项目模块，第三方依赖使用锁定版本和缓存。最后一阶段逐字节核对前 211 个模块的源码，私下复制其构建结果，再编译最后 14 个模块。最终 1,431 个 Lake 任务完成，含依赖与重放。`Audit.lean` 核验 239 个具名声明，程序逐一检查声明名称、顺序和依赖列表。两条最终定理的公理输出均为

```text
[propext, Classical.choice, Quot.sound]
```

项目没有占位证明、新公理、不安全证明或 native_decide 调用。`BUILD.txt` 保存构建证据，`AXIOMS.txt` 保存审计输出。省略了非致命的代码风格警告。外部调用文件中两种形式均已编译。证明没有把求解器、Python 或外部证书的结论作为公理。

## 证明导航

1. 早期四叶星、边及爪的归约给出 `residual_isles`。爪的中心为 c，叶为 a,b,d。远端是三片叶以外且完全漏接三片叶的顶点。每个规则远端分量压到一个代表，压缩图的生成路径可以扩回较大图。`residual_all_claws` 的归纳使所有合格爪的必要条件在同一诱导子图上同时成立。
2. 经 Rival、Split、Stripe、Sweep 等模块，`residual_all_conflicts` 证明，若仍有无生成路径的诱导子图，其中每个合格压缩爪都必须有分属不同远端组、互不相邻且叶邻域互补的网关对。所有网关接触 c。重命名后，该对分别只接触叶 a 和恰接触叶 b,d。所有单叶网关都选 a。双叶网关或者全选 bd，或者都在同一个组。
3. `ConflictTable`、`ConflictSingle`、`ConflictDouble` 和 `ConflictBase` 直接从禁形证明局部表的必要条件。`Frame8.single` 对实际八个基底顶点的全部关联逐项分支。`Frame8.pair` 处理十四乘十四种行对及边的两种状态。每一个被排除的情形都调用具体诱导四叶星或六点树的 Lean 定理。源文件已包含证明，不需要生成器。
4. `ConflictMark`、`ConflictLinks`、`ConflictPivot`、`ConflictDeck` 完成全体顶点分类与邻接推导。特别地，`Board.Bcontact` 对每个需要证明邻接的网关重新选取基底，再应用单点表，避免从固定基底错误外推。
5. `ConflictRun`、`ConflictGroups`、`ConflictLeft`、`ConflictRight`、`ConflictNarrow` 构造顶点集合精确的路径。对右侧指定组中目标双叶网关的个数，分别处理一个、两个和至少三个。`Deck.combine` 核对集合不交、全覆盖和连接边。`WowKappaThree` 将该路径用于归约末端的诱导子图，排除无生成路径的另一分支。

COMPLETION.zh.md 给出第三步起的数学论证。实例和独立局部表检查可选用 Python 3 标准库运行

```sh
python3 -B Example.py
python3 -B LocalConflict.py
python3 -B MinimumConflict.py
python3 -B OpposedExample.py
```

LocalConflict.py 和 Witnesses.tsv 仅用于交叉核对。十二点实例说明换爪未必能消除互补网关对。示例图及其阶数说明与 Lean 总定理分开。

## 来源及范围

定义和许可证见 LICENSE、NOTICE、Wow/Upstream.lean。两个数值定义来自所注明的 Formal Conjectures 版本。这个项目独立于已发布的连通度为二的仓库。CONFLICTS.zh.md、JOINING.zh.md、SEPARATED.zh.md、BASELINE.zh.md 保留的是各早期阶段的历史记录。其中列出的连通度为三的缺口已在后续阶段处理。当前范围以本说明和最终 Lean 入口为准。

研究和实现由 OpenAI Codex 与 Dot 辅助完成。Codex 在先前共同工作基础上完成本轮新增构造、分类证明、总定理连接与核验。成果已经本地 Lean 检查，未声称经人类独立同行评审、首创、上游接纳。
