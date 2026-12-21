> 此为历史检查点。已完成的连通度为三的定理请见 README.zh.md 和 WowKappaThree.lean。

# WOWII 第 199 题，顶点连通度为三

本私有检查点把问题在 Lean 中归约到一对不相邻的互补网关。最后一步的**纸面证明待复核**，详见 COMPLETION.zh.md 及局部证书。包内尚无不带额外条件的最终 Lean 生成路径定理。

## 复现

使用 Lean 4.34.1、Mathlib v4.34.1，提交 `d13f23b723b8a846827a245b89c10fc7d3f11612`，以及 Git。可选检查只需 Python 3 标准库。在新的解压目录运行

```sh
lake exe cache get
sh verify.sh
python3 -B Example.py
python3 -B LocalConflict.py
python3 -B MinimumConflict.py
python3 -B OpposedExample.py
```

验证脚本运行 `lake build` 和 `lake env lean -s65536 Audit.lean`。请保留三个 res*.txt 输入，修改后可能需要重新构建。默认四线程，首次构建可能需要数十分钟。Python 检查独立运行，Lean 定理不依赖它们的输出。

本次从空项目构建目录开始，第三方依赖使用锁定版本及缓存，分阶段编译。原有 185 个模块和新增 26 个模块都有新编译记录。最终运行完成 1,417 个 Lake 任务，含依赖和重放。逐项核对 215 条审计名称和顺序，依赖均限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。构建及公理证据见 BUILD.txt、AXIOMS.txt，实例和局部检查输出见 EXAMPLE.txt、CONFLICT.txt。存在非致命代码风格警告，未打包构建缓存。

## 已机证范围

三个总入口位于 `Wow199.MathlibBridge`，均使用原图、顶点连通度为三及 `G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity`。合格爪的精确定义可见前两条定理的 f,u,v,diff,reg 假设。远端由三片叶之外且不邻接这些叶的顶点组成。需要至少两个远端分量，每个都是团，并完全接触其所有外部网关。这些是前两条充分条件中的显式前提，第三条归约无需指定爪，也无附加前提。

* WowGateways.lean 中的 `conjecture199_kappaThree_gateways` 证明，若合格爪的网关叶邻域全相同，或存在漏接中心的网关，或存在所有网关都漏接的叶，则有生成路径。
* AllConflicts.lean 中的 `conjecture199_kappaThree_noConflict` 证明，若一个合格爪没有来自不同分量、互不相邻、叶邻域分别为一片叶和另两片叶的网关对，则有生成路径。
* AllConflicts.lean 中的 `residual_all_conflicts` 给出生成路径，或一个无生成路径、满足 `AllConflicts` 的诱导子图。后一图至少有一个合格的压缩爪，且其中每个这样的爪都满足 `Obstruction`。循环重命名后，所有网关都接触中心，所有单叶网关只接触 a，且有一个单叶网关和另一组的 bd 网关不相邻。双叶网关或者全为 bd，或者全部集中在同一个有多种双叶邻域的组中。后一组也允许存在单叶网关。压缩只使用从压缩图向原图提升路径的方向。

## 新增证明结构

* RivalBarrier、RivalClaw、BlankClique、RivalFringe 和 RivalPath 直接处理正色同型，包括两至三组出现独立冲突对的情形，无需换爪或另加独立数条件。完全漏接网关的余部与部分接触网关的余部之间无边，可插入一个团，再用已机证的路径拼接引理处理其余顶点。
* SplitColors 至 SplitAssembly 及 ColorsLift 处理存在负色网关的情形。两色并存时至多一个组混色，其中允许单叶正色网关。它们归入完全接触纯正色网关的部分。证明使用顶点集合精确的路径，并显式安排两片主叶和中心。
* StripeEnd、StripeWidth、StripePath、PaleClaw 和 WowGateways 处理共同漏接一片叶。该叶一侧的团可插入路径，另外两片叶支配余部，余部独立数至多三。
* SoloChoice、ClawProfiles、SweepStart、SweepContact、SweepWidth、SweepPath、ForceConflict 和 AllConflicts 完成分类及跨组完全相邻的路径构造。对每个压缩爪同时成立的结论，是在 `residual_all_claws` 给出的同一无生成路径诱导子图上应用新定理得到的。

COMPLETION.zh.md 说明余下的构造和局部核验范围。MinimumConflict.py 给出一个压缩构型下阶数最小的例子，表明换爪不一定能消去最后的冲突。满足这些局部条件的图仍可能有生成路径。

## 来源

前轮文档及其当时的限制见 JOINING.zh.md、SEPARATED.zh.md、BASELINE.zh.md。定义来源见 LICENSE、NOTICE 和 Wow/Upstream.lean。上轮私有包的 SHA-256 记录在 BUILD.txt。Codex 在 Dot 与 Codex 前期工作的基础上完成了本轮新增的 Lean 证明、纸面收尾论证和实例、证书检查。本项目有 AI 参与，不主张首创或已获人类独立评审。没有公开发表，也没有改动连通度为二的仓库。
