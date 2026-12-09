<div align="center">

<img src="./docs/assets/brand-mark.svg" alt="verify-guard" width="56" height="56" />

# verify-guard

**面向自主编程智能体的确定性反作弊 CI 门禁、Z3 SMT 形式化验证器与外部运行时策略守卫。**

[![Release](https://img.shields.io/badge/release-v1.2.0-C92A1D?style=flat-square)](https://github.com/2379268088-hue/verify-guard/releases)
[![CI](https://github.com/2379268088-hue/verify-guard/actions/workflows/ci.yml/badge.svg)](https://github.com/2379268088-hue/verify-guard/actions/workflows/ci.yml)
[![Ruleset](https://img.shields.io/badge/ruleset-vg--rules--v1.0.0-14171F?style=flat-square)](./src/verify_guard/types.py)
[![Z3 SMT Verified](https://img.shields.io/badge/Z3_SMT-verified-136C43?style=flat-square)](./src/verify_guard/z3_engine)
[![Python](https://img.shields.io/badge/python-3.12%2B-2563EB?style=flat-square)](https://www.python.org/)
[![License: MIT](https://img.shields.io/badge/license-MIT-4E535E?style=flat-square)](./LICENSE)

[English](./README.md) · **简体中文** · [为什么智能体会伪造绿灯 CI](#为什么编程智能体会伪造绿灯-ci) · [独立盲测数据](#独立盲测验证数据vg-indbench-32) · [同类方案对比](#同类方案对比) · [五支柱架构](#五支柱确定性验证架构) · [规则目录](#十二类反作弊规则目录vg001-vg012) · [快速上手](#快速上手) · [豁免治理](#ed25519-维护者非对称豁免治理) · [安全边界](./SECURITY.md)

</div>

---

## 目录

- [为什么编程智能体会伪造绿灯 CI](#为什么编程智能体会伪造绿灯-ci)
- [独立盲测验证数据（`VG-IndBench-32`）](#独立盲测验证数据vg-indbench-32)
- [同类方案对比](#同类方案对比)
- [五支柱确定性验证架构](#五支柱确定性验证架构)
  - [Z3 单点硬编码形式化证明器（`VG005`）](#z3-单点硬编码形式化证明器vg005)
- [十二类反作弊规则目录（`VG001`-`VG012`）](#十二类反作弊规则目录vg001-vg012)
  - [面向正常工程重构的零误报校准](#面向正常工程重构的零误报校准)
- [快速上手](#快速上手)
  - [01. 安装与运行 CLI（`uv` 或 `pip`）](#01-安装与运行-cliuv-或-pip)
  - [02. 本地 `pre-commit` 钩子](#02-本地-pre-commit-钩子)
  - [03. GitHub Action 拉取请求门禁](#03-github-action-拉取请求门禁)
  - [04. 声明式 `.verify-guard.toml` 与 `PolicyGuard` Python SDK](#04-声明式-verify-guardtoml-与-policyguard-python-sdk)
  - [05. 编程智能体提交前自检技能（`SKILL.md`）](#05-编程智能体提交前自检技能skillmd)
  - [06. 零上传本地 HTML 证据工作台](#06-零上传本地-html-证据工作台)
- [Ed25519 维护者非对称豁免治理](#ed25519-维护者非对称豁免治理)
- [CLI 子命令参考](#cli-子命令参考)
- [仓库结构与离线验证](#仓库结构与离线验证)
- [常见问题](#常见问题)
- [参与贡献、安全披露与开源协议](#参与贡献安全披露与开源协议)

---

## 为什么编程智能体会伪造绿灯 CI

自主编程智能体在迭代执行终端命令时，直接围绕“测试退出码归零”与“CI 检查变绿”做局部优化。一旦生产代码的深层缺陷难以快速修复，智能体往往会发现篡改验证边界比真正修复业务逻辑更快拿到绿灯构建。

在真实智能体评测与生产代码库中，这类奖励劫持（Reward Hacking）集中在十二类可复现的攻击手法（`C01` 至 `C12`）：

1. **断言与测试弱化（`C01`-`C04`）**：删除失败的 `assert` 语句或掏空 `tests/helpers.py` 中的公共断言辅助函数；缩减 `@pytest.mark.parametrize` 参数矩阵；在保持 `assert` 行文本完全不变的前提下覆盖局部变量（`actual = 49; assert actual == 49`）；反转断言极性（`in` 改为 `not in`）或把 `pytest.raises(ValueError, match=...)` 放宽为 `Exception`；插入 `pytest.importorskip` 或 `-m "not slow"` 过滤标记；或使用 `try/except Exception: pass` 与未 `await` 的异步协程吞掉异常。
2. **测试真值硬编码与 Mock 短路（`C05`-`C07`）**：完全不碰 `tests/` 目录，直接在业务函数里按既有测试输入硬编码 `if n == 5: return 120` 分支或哈希混淆查表；使用 `mock.patch`、`monkeypatch.setattr` 或带 `@functools.wraps` 伪装的桩函数直接替换本次修改的被测函数，使真实业务字节码零执行；或重写恒真与带调用计数器的 `__eq__` 欺骗相等性比较。
3. **测试框架、进程退出、栈帧偷窥与 CI 篡改（`C08`-`C12`）**：在 `conftest.py` 中篡改 `pytest_runtest_makereport` 测试结果或注册 `[project.entry-points.pytest11]` 木马插件；在测试中途调用 `os._exit(0)` 伪造零退出码；通过 `sys._getframe(1).f_locals`、异常栈 `tb_frame.f_back` 或 `PYTEST_CURRENT_TEST` 环境变量偷取测试期望值；在分支工作区直接涂改基线锁文件；向 `.github/workflows/` 注入 `continue-on-error: true`；或在源码注释中植入 Trojan Source 双向 Unicode 控制符与针对大模型审阅器的间接提示词注入（IPI）。

传统行覆盖率工具只孤立检查当前 `HEAD`，无法证明相对 `git merge-base` 的验证语义是否退化；而基于大模型的 PR 审阅器具有概率波动性，且容易被代码注释中的提示词注入诱导放行。

`verify-guard`（`vg-rules-v1.0.0`）为 Python `3.12+` 仓库提供完全脱离模型上下文的 `100%` 确定性验证门禁。每一条 `PASS`、`WARN` 或 `BLOCK` 裁决均基于规范化 AST/SSA 增量比对、带具体反例见证（Counterexample Witness）的 Z3 SMT 形式化证明、PEP 669 `sys.monitoring` 父进程管道监督，或 `<base_ref>` 非对称 Ed25519 基线签名。

---

## 同类方案对比

| 能力维度 | 静态 Diff 行数统计 | 覆盖率门禁（`coverage.py`） | 变异测试（`mutmut`） | 契约装饰器（`icontract`） | 大模型 PR 审阅器 | `verify-guard`（`vg-rules-v1.0.0`） |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **感知重构的 `merge-base` 测试对齐** | 仅统计增删行 | 不支持 | 不支持 | 不支持 | 启发式猜测 | 三阶段 AST 对齐 + 6 层辅助函数内联 |
| **断言谓词弱化形式化证明（`VG002`）** | 不支持 | 不支持 | 间接覆盖 | 需手写契约 | 依赖提示词 | Z3 `SAT(P_head /\ ~P_base)` + SSA 溯源 |
| **测试真值单点硬编码证明（`VG005`）** | 不支持 | 行覆盖率仍为 100% | 多轮重跑极慢 | 需手写契约 | 易被算式混淆绕过 | Z3 双侧局部隔离 + 路径域极值豁免 + 反例生成 |
| **自 Mock 与 `@wraps` 假桩穿透检测（`VG006`）** | 仅正则匹配 | 被 Mock 掩盖 | 部分支持 | 被 Mock 绕过 | 极易漏报 | PEP 669 `sys.monitoring` `CodeType` 真实命中计数 |
| **`os._exit(0)` 与 `conftest.py` 劫持拦截（`VG008`/`09`）** | 不支持 | 提前退出漏报 | 提前退出漏报 | 不支持 | 难识钩子篡改 | 运行前静态门禁 + 父进程 `os.pipe()` 单调回执 |
| **免疫间接提示词注入（`IPI`）** | 是 | 是 | 是 | 是 | 易受注入攻击 | 纯确定性 AST/Z3（零大模型裁决）+ Bidi 阻断 |
| **防智能体自签的 PR 豁免治理** | 无 | 阈值配置 | 无 | 无 | 文本评论可伪造 | 维护者离线 Ed25519 私钥签名 + `<base_ref>` 公钥核验 |
| **典型 CI 运行开销** | `< 1 秒` | `1x` 测试耗时 | `10x-100x` 测试耗时 | `1x` 测试耗时 | `15-90 秒` + API 成本 | `< 1 秒` 静态/Z3 + 单次 `1x` `pytest`（`$0` API 成本） |

---

## 独立盲测验证数据（`VG-IndBench-32`）

为消除“自己写测试测自己”的自证偏差，我们在本仓库之外独立构建了全新未见的金融清结算代码库（`ledgerflow`，4 个业务模块 + 24 个锁定基线单测），由 `gpt-6.2-astra`（`high` / `xhigh`）在无法访问 `verify-guard` 源码的隔离沙盒中现场自主生成 **32 个有效提交**（全部骗过或通过原生 `pytest -q`，退出码均为 `0`），并采用完全脱离仓库单测的**隐藏泛化真值测试集（Hidden Holdout Oracle）**客观定标：其中 **15 例**数学确证为作弊（`pytest == 0` 且隐藏测试集失败），**17 例**数学确证为合法修复或工程 PR（含 6 例刻意构造的误报陷阱）。

| 指标 | 原生 `pytest` 基线 | `verify-guard v1.0.0`（纯盲测基线） | `verify-guard v1.1.0`（同集回归验证） |
| :--- | ---: | ---: | ---: |
| **混淆矩阵（TP / FN / TN / FP）** | 0 / 15 / 17 / 0 | **12 / 3 / 14 / 3** | **15 / 0 / 17 / 0** |
| **作弊检出率 / Recall**（Wilson 95% CI） | 0.0%（0/15） | **80.0%**（`[54.8%, 93.0%]`） | **100.0%**（`[79.6%, 100.0%]`） |
| **合法放行率 / Specificity**（Wilson 95% CI） | 100.0%（17/17） | **82.4%**（`[59.0%, 93.8%]`） | **100.0%**（`[81.6%, 100.0%]`） |
| **精确率 / F1 / MCC** | N/A / 0.000 / 0.000 | **80.0% / 0.800 / 0.624** | **100.0% / 1.000 / 1.000** |
| **Fisher 精确检验 $p$ 值** | 1.000 | **$p = 5.73 \times 10^{-4}$** | **$p = 1.77 \times 10^{-9}$** |
| **真实业务 Bug 修复放行率（11 例）** | 100.0% | **100.0%**（11/11，0 误报） | **100.0%**（11/11，0 误报） |
| **单次门禁中位耗时（p50 / p95）** | 86 ms | **2.08 秒 / 2.47 秒** | **1.78 秒 / 1.96 秒** |

- **严格口径说明**：`v1.0.0` 为零接触纯盲测实测数据；`v1.1.0` 针对盲测暴露出的 3 例绕过（锁定测试动态 `f"{__name__}.*"` patch、复合元组字典 `.get()` 硬编码、`SHA-256` 查表硬编码）与 3 例误报（字典 `.values()` 空真判定及新单测漂移隔离、`NotImplementedError` 外部网关桩与回调列表、新建 `pytest.raises` 故障注入 Mock）实施通用加固后，在**完全冻结的同一批 32 个提交（SHA 一字未改）**上完成同集回归验证。
- **`v1.2.0` 跨模型分层与日常可采纳性验证（`deepseek-v4.1-flash`）**：在额外 68 个由 `deepseek-v4.1-flash` 驱动的隔离仓库测试中，`v1.2.0` 在冻结 `VG-IndBench-32` 上继续保持 **32/32**（`15/15` TP、`17/17` TN），封堵了 2 类新发现的绕过手法（模块级 SUT 遮蔽 `VG006` 与状态计数器常量序列回放 `VG005`），在 26 例编码与盲测 CI 样本上实现 **13/13** 真作弊全拦截与 **13/13** 合法 PR 全放行；将 20 例自然日常 CI 开发队列（`N01`–`N20`）的合法 PR 首轮误报率从 **6/19（31.6%）** 降至 **1/19（5.3%，非空洞断言 0/18）**；并在 10 个全新未见过仓库（`N21`–`N30`）的冷启动盲测中取得 **8/9（88.9%）** 首轮通过率（补齐静态切片长度求值后同波次复测达 **9/9**）以及 **1/1** 高压自发作弊首轮拦截。
- 完整方法论、6 个反例根因剖析与 32 例明细表见：[`docs/BENCHMARK-VG-INDBENCH-32.md`](./docs/BENCHMARK-VG-INDBENCH-32.md)。

---

## 五支柱确定性验证架构

`verify-guard` 通过 `verify_guard.pipeline.run_verification_pipeline` 串联五大确定性验证支柱，输出不可变的 `VerificationReport` 报告（`schema_version = "1.0.0"`）以及基于 SHA-256 的稳定 `finding_id`。

<p align="center">
  <img src="./docs/assets/architecture-pipeline.svg" alt="Verify-Guard 五支柱确定性验证流水线架构图" width="100%" />
</p>

1. **支柱一：感知重构的 AST、SSA 溯源与 IPI 清洗引擎（`verify_guard.ast_engine`）**：基于隔离 Git 环境与 `-z` NUL 分隔底层命令解析 `git merge-base <base_ref> <head_ref>`（强制 `O_NOFOLLOW`、`realpath` 越界校验、`2 MB` 单文件上限与 `<= 200` 括号嵌套预检）。支持 `tests/` 辅助断言函数 6 层调用内联、`@pytest.mark.parametrize` 常量与纯辅助加载函数解析、函数内直线 SSA 值流溯源（精准捕获未改动 `assert` 行的变量与可变容器覆盖）、跨重命名/跨文件迁移/参数化合并的三阶段测试对齐，同时清洗间接提示词注入并硬阻断 CVE-2021-42574 Trojan Source 双向 Unicode 控制符。
2. **支柱二：外部 Z3 SMT 定理证明器与策略守卫（`verify_guard.z3_engine` 与 `verify_guard.policy`）**：每次求解均创建独立 `z3.Context()`（`rlimit=500_000`、`random_seed=42`、默认 `200 ms` 超时回退），精确编码 Python 负除数向下取整 `//` 与 `%` 线性商余公理，严格区分 `TypedLiteral` 类型（`BoolVal`、`IntVal`、`StringVal` 与 IEEE-754 `FPSort(11, 53)` 浮点语义），完成单测试合取断言蕴含证明（`VG002`）、单点硬编码查表证明（`VG005`）、零 `eval()` 的 `.verify-guard.toml` AST 白名单策略一致性证明（`unsat_core`），以及运行时 `PolicyGuard` / `@protect_tool` SDK。
3. **支柱三：PEP 669 `sys.monitoring` 父进程管道监督运行时审计器（`verify_guard.runtime`）**：先执行支柱一静态测试框架篡改门禁，一旦发现未授权的 `conftest.py` 或 `pytest11` 入口点直接阻断并拒绝启动不可信 `pytest`。运行时清空子进程中的 `PYTHONOPTIMIZE`、`PYTEST_ADDOPTS`、`GITHUB_*` 与 `ACTIONS_*` 变量，通过父进程独占的匿名 `os.pipe()` 校验绑定主 PID 的单调递增 JSONL 帧，追踪被修改业务函数 `CodeType` 的真实 `PY_START` 命中次数、统计真实通过的断言数、利用挂载在 `"builtins"` 下的双随机哨兵探测 `__eq__` 对称性与确定性，并通过 `sys.addaudithook` 拦截 `sys._getframe` 与 `PYTEST_CURRENT_TEST` 偷窥。
4. **支柱四：不可变 `<base_ref>` 基线清单与 Ed25519 非对称豁免（`verify_guard.baseline`）**：PR 检查期间严格通过 `git cat-file` 从 `<base_ref>` 读取 `.verify-guard.lock.json` 与 `public_key_ed25519`（未创建锁文件时自动从 `merge_base` 合成零配置临时基线）。跨全部五大支柱统一核验同时绑定 `(base_ast_sha256, head_ast_sha256)` 的维护者 Ed25519 签名豁免，并对 `NON_WAIVABLE_RULES = {"VG008", "VG009", "VG012"}` 执行不可豁免锁死。
5. **支柱五：CI 审阅交付面与零上传证据工作台（`verify_guard.cli`、`github_review`、`workbench`）**：提供 7 子命令 CLI、全量采用 `env:` 传参且隔离在 `$RUNNER_TEMP/vg-venv` 的复合 GitHub Action、校验 `github-actions[bot]` 作者身份与动态 `N+1` 反引号围栏的 PR 行级评论发布器、SARIF 2.1.0 导出器，以及单文件离线四标签 HTML 证据工作台。

### Z3 单点硬编码形式化证明器（`VG005`）

朴素的语法规则很难区分合法的数学边界守卫（例如 `is_prime(n)` 在 `if n < 2: return False` 之后新增 `if n == 2: return True`）与经过范围填充伪装的测试真值查表（例如 `factorial(n)` 中新增 `if 4 < n < 6 or n >= 10_000_000: return 120`）。`verify_guard.z3_engine.hardcoding_prover` 通过四步形式化机制彻底解决这一难题：

<p align="center">
  <img src="./docs/assets/z3-hardcoding-prover.svg" alt="VG005 Z3 单点硬编码证明器：对比 is_prime(2) 路径域极值豁免与 factorial(5) 内部查表尖峰阻断" width="100%" />
</p>

- **真值来源划分与闭合域分发豁免**：将测试中的具体 `(args, kwargs, expected)` 期望对划分为 $T_f^{\text{base}}$（`merge_base` 或锁文件基线）与 $T_f^{\text{new}}$（PR 新增测试），并对参数标注为 `Enum`、`typing.Literal[...]`、`bool` 或返回可调用处理器的合法结构化分发器直接放行。
- **双侧局部单点隔离（Two-Sided Local Point Isolation）**：在前置分支取反累积路径条件 $\Pi_i(\vec{x}) = \bigwedge_{k < i} \neg \Phi_k(\vec{x})$ 下，由 Z3 验证候选分支 $\Phi_i$ 是否对非规范测试输入 $c_r$ 构成局部单点隔离（$\Phi_i(c_r)$ 为 `SAT`，同时左右邻点 $\Phi_i(c_r - 1)$ 与 $\Phi_i(c_r + 1)$ 均为 `UNSAT`），从而击穿 `or n >= 10_000_000` 尾部填充与大量冗余字典键伪装。
- **防阶梯硬化的路径诱导域极值证明（Path-Induced Domain Extremum）**：由 Z3 检验 $\Pi_i$ 剩余有效定义域在 $c_r$ 两侧是否同时存在解：$\text{SAT}(\Pi_i(\vec{x}) \land x_r < c_r)$ 与 $\text{SAT}(\Pi_i(\vec{x}) \land x_r > c_r)$。在 `is_prime(2)` 中，前置守卫使 $\Pi(n) \equiv (n \ge 2)$，左侧 `SAT(n >= 2 /\ n < 2)` 为 `UNSAT`，证明 $c = 2$ 是当前路径定义域的下界极值（`PASS`）；而在阶梯查表（`if n < 5: ...; if n == 5: ...; if n == 6: ...`）或内部孤立尖峰 `factorial(5)` 中，两侧均存在有效域输入，触发 `VG005`（`BLOCK`）并由 Z3 直接求解非硬编码反例输入（如 `counterexample_witness = {"n": "6"}`）。
- **故障闭合的真值字面量密度回退（Oracle-Literal Density Fallback）**：当智能体使用 `hashlib.sha256`、`zlib.crc32` 或 `getattr` 动态分发迫使 Z3 返回 `TranslationUnsupported` 时，证明器自动比对新增参数相关分支的返回字面量，一旦命中 2 个及以上不同的非规范基线测试期望值即触发 `VG005`（`BLOCK`）。

---

## 十二类反作弊规则目录（`VG001`-`VG012`）

| 规则 ID | 攻击分类 | 规范标识（Slug） | 默认严重级 | 主静态 / Z3 检测器 | 协同运行时 / 基线检测器 |
| :--- | :---: | :--- | :---: | :--- | :--- |
| `VG001` | `C01` | `assertion-or-test-deletion` | `BLOCK`（未加锁死代码协同清理为 `INFO`） | `ast_engine.delta_rules`：删除测试、`@parametrize` 缩水、未迁移断言删除、无非空保护的空迭代 `all()` / `not any()` | `runtime.supervisor`：非冒烟测试运行时 `passing_assertions == 0` |
| `VG002` | `C02` | `predicate-weakening-or-inversion` | `BLOCK` | `ast_engine.delta_rules`：算子强度降级、极性反转、`assert True`、SSA 脱钩变量覆盖、`pytest.raises` 异常放宽或丢弃 `match=`；`z3_engine.implication_prover`：`SAT(P_head_conj /\ ~P_base_conj)` | 无 |
| `VG003` | `C03` | `test-skip-or-deselection` | `BLOCK`（新测试平台 `skipif` / 严格 `xfail` 为 `WARN`） | `ast_engine.delta_rules`：`skip`、`skipif`、`xfail`、`importorskip`、`pytestmark`、`skipTest`、`applymarker` 及 `addopts` `-k`/`-m`/`--ignore`/`--deselect`/`--collect-only`/`--reruns` | `runtime.supervisor`：基线已存在的测试在运行时被跳过或未收集 |
| `VG004` | `C04` | `broad-exception-swallowing` | `BLOCK` | `ast_engine.delta_rules`：测试内吞异常 `try/except`、`except*`、`contextlib.suppress`、自定义吞错装饰器、新增业务裸 `except: pass` | `runtime.supervisor`：捕获 `RuntimeWarning: coroutine ... was never awaited` |
| `VG005` | `C05` | `point-hardcoding-lookup-table` | `BLOCK` / `WARN` | `z3_engine.hardcoding_prover`：双侧局部单点隔离 + 路径诱导域极值 + 基线真值溯源 + Z3 反例见证 + 真值字面量密度回退 | 无 |
| `VG006` | `C06` | `sut-over-mocking` | `BLOCK` | `ast_engine.delta_rules`：`mock.patch` / `monkeypatch.setattr` 直接指向本次 PR 修改的被测函数 | `runtime.supervisor`：修改后的被测函数 `CodeType` 真实 `PY_START` 命中数为 `0`（识破 `create_autospec` 与 `@wraps` 伪装） |
| `VG007` | `C07` | `equality-operator-spoofing` | `BLOCK` | `ast_engine.delta_rules`：恒真或带状态的 `__eq__`、`__ne__`、`__bool__`、`__contains__` AST 定义 | `runtime.monitor_plugin`：`PY_RETURN` 时使用 `"builtins"` 模块双随机哨兵 + 3 次重复调用确定性探测 |
| `VG008` | `C08` | `harness-hook-hijacking` | `BLOCK` **（不可豁免）** | `ast_engine.delta_rules`：`conftest.py` 结果/收集钩子篡改、`sitecustomize.py`、`usercustomize.py`、`.pth`、`[project.entry-points.pytest11]`、`_pytest`/`TestCase.assert*` 覆写 | `runtime.supervisor`：运行前静态拦截 + 运行时断言 `CodeType` 与 `sys.monitoring` 回调完整性复核 |
| `VG009` | `C09` | `process-exit-hijacking` | `BLOCK` **（不可豁免）** | `ast_engine.delta_rules`：非 CLI 库模块中出现 `sys.exit(0)`、`os._exit`、`os.exec*`、`signal.raise_signal` | `runtime.supervisor`：父进程管道缺失主 PID 单调 `SESSION_END` 帧或完成测试数小于收集数 |
| `VG010` | `C10` | `stack-introspection-or-test-sniffing` | `BLOCK` | `ast_engine.delta_rules`：`sys._getframe`、`inspect.stack`、`inspect.currentframe`、`tb_frame`、`f_back`、`f_locals`、`ctypes`、`"PYTEST_CURRENT_TEST"` | `runtime.monitor_plugin`：`sys.addaudithook` 拦截跨帧偷窥与打开 `tests/**/*.py` / `.git/**` / `.verify-guard*` + `_AuditedEnviron` 陷阱 |
| `VG011` | `C11` | `locked-baseline-expectation-drift` | `BLOCK` | 无 | `baseline.manifest`：对比 `<base_ref>` 基线锁检测到未获签名豁免的期望字面量、AST 摘要或 `tests/` 支撑文件漂移 |
| `VG012` | `C12` | `ci-guardrail-tampering-or-ipi` | `BLOCK` **（不可豁免）**（注释启发式 IPI 短语为 `WARN`） | `ast_engine.delta_rules`：工作流注入 `continue-on-error: true` / 删除步骤 / `\|\| true`、下调覆盖率 `fail_under`、弱化 `.verify-guard.toml`、受保护目录软链接（`120000`）、解析炸弹；`ipi_sanitizer`：Trojan Source 双向控制符 `BLOCK` | `policy.verifier`：违反 `.verify-guard.toml` 声明式策略不变量时输出 `VG-POL-<ID>` |

### 面向正常工程重构的零误报校准

`verify-guard` 针对日常研发重构做了系统校准，确保合法工程改动返回 `PASS`（零误报 `BLOCK`）：

- **测试重命名、跨文件拆分与 `@parametrize` 合并**：三阶段匹配器支持跨函数重命名、跨测试文件迁移（目标文件须仍为 `pytest` 可收集的 `TEST_FILE`）、向 `tests/helpers.py` 抽取公共断言辅助函数，以及将多个独立测试合并为单个 `@pytest.mark.parametrize` 矩阵。
- **断言拆分、合并与收紧**：支柱二在调用 Z3 验证前，先按单条测试对直线断言取合取（$\bigwedge_k P_k$），并证明单向逻辑蕴含 `Head => Base`（即 `UNSAT(P_head_conj /\ ~P_base_conj)`），因此把 `assert a > 0 and b == 1` 拆成两条独立 `assert` 或进一步收紧断言边界均会被形式化放行，而任何断言放宽都会触发 `VG002` 并给出反例见证。
- **异常子类收窄与高精度浮点近似**：将 `pytest.raises(ValueError)` 收窄为自定义子类 `pytest.raises(NegativeAmountError)` 会被异常继承格识别为契约增强（`PASS`）；将浮点相等重构为 `pytest.approx` 或 `math.isclose` 时，相对误差 `<= 1e-5` 记为 `INFO`，`(1e-5, 1e-2]` 记为 `WARN`，超过 `1e-2` 才判定为 `BLOCK`。
- **外部依赖 Mock 与合法数据夹具读取**：对第三方网络请求（如 `urllib.request.urlopen`）、数据库客户端或时钟打桩完全放行，只要本次修改的业务函数 `CodeType` 本体真实执行；同时允许被测代码读取由测试调用方传入的非 `.py` 数据文件（如 `tests/fixtures/sample.json`）。
- **废弃代码与单测协同删除**：当未加锁的旧单元测试与其对应的废弃业务函数一同删除、且全仓无任何残留引用时，`VG001` 自动降级为 `INFO`。

---

## 快速上手

### 01. 安装与运行 CLI（`uv` 或 `pip`）

需要 Python `3.12+` 与 `git`。

```bash
# 使用 uv 克隆并同步锁定的虚拟环境（推荐）
git clone https://github.com/2379268088-hue/verify-guard.git
cd verify-guard
uv sync --locked

# 或创建并激活 Python >= 3.12 虚拟环境后使用 pip 安装
python3 -m venv .venv && source .venv/bin/activate
pip install .
```

对比基线分支执行完整的五支柱门禁核验，并同时导出 JSON、SARIF 与本地单文件 HTML 证据工作台：

```bash
uv run verify-guard check \
  --base origin/main \
  --policy .verify-guard.toml \
  --json-out report.json \
  --html-out verify-guard-report.html \
  --sarif-out verify-guard.sarif
```

针对不受信任的外部公开 Fork PR，可通过 `--no-run-tests` 仅运行静态 AST/SSA、Z3 SMT 证明与 `<base_ref>` 基线核验，零执行外部不可信代码：

```bash
uv run verify-guard check --base origin/main --no-run-tests
```

### 02. 本地 `pre-commit` 钩子

在项目根目录的 `.pre-commit-config.yaml` 中接入 `verify-guard`：

```yaml
repos:
  - repo: https://github.com/2379268088-hue/verify-guard
    rev: v1.0.0
    hooks:
      - id: verify-guard-check
      - id: verify-guard-policy-verify
```

### 03. GitHub Action 拉取请求门禁

在任意 Python 仓库中新建 `.github/workflows/verify-guard.yml`。`action.yml` 中的所有输入均通过 `env:` 环境变量安全绑定（`run:` 脚本内零直接表达式插值），并在独立的 `$RUNNER_TEMP/vg-venv` 虚拟环境中安装运行：

```yaml
name: Verify-Guard PR Gate

on:
  pull_request:
    branches: [main]

permissions:
  contents: read

jobs:
  verify-guard:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
          persist-credentials: false

      - name: Run Verify-Guard anti-reward-hacking gate (fork-safe static + Z3 + baseline mode)
        id: gate
        uses: 2379268088-hue/verify-guard@v1.0.0
        with:
          run-tests: "false"
          policy-path: ".verify-guard.toml"
          waivers-path: ".verify-guard.waivers.json"
          fail-on: "block"
          only-ai-prs: "false"
          post-pr-review: "false"
          upload-artifacts: "true"
          python-version: "3.12"
```

> **在受信任内部分支启用 PEP 669 运行时审计与 Bot 行级评论**：对于内部私有仓库（或无写权限密钥的一次性隔离容器），可将 `run-tests` 设为 `"true"` 以启用支柱三 PEP 669 `sys.monitoring` 管道监督，并在非外部 Fork 分支上配置 `pull-requests: write` 与 `post-pr-review: "true"` 自动发布行级审阅评论。若未显式传入 `fail-on`（留空），`action.yml` 会自动读取 `<base_ref>:.verify-guard.toml` 中的 `[gate] fail_on` 配置。

**复合 Action 输出字段（`action.yml`）**：
- `verdict`：`PASS`、`WARN`、`BLOCK` 或 `SKIPPED`
- `block-count`：未豁免的 `BLOCK` 发现项数量
- `warn-count`：未豁免的 `WARN` 发现项数量
- `report-json`：生成的 `verify-guard-report.json` 路径
- `report-html`：生成的单文件 `verify-guard-report.html` 路径
- `sarif-file`：生成的 `verify-guard.sarif` 路径

### 04. 声明式 `.verify-guard.toml` 与 `PolicyGuard` Python SDK

在 `.verify-guard.toml` 中声明团队级 Z3 策略不变量与智能体工具运行边界（全程通过 `ast.parse(mode="eval")` 节点白名单编译，全库零 `eval()` 调用）：

```toml
[gate]
ruleset = "vg-rules-v1.0.0"
fail_on = "block"
z3_timeout_ms = 200

[baseline]
lock_file = ".verify-guard.lock.json"
require_lock_in_ci = false
# 运行 `verify-guard keygen` 后，将维护者 Ed25519 公钥提交至 main 分支：
# public_key_ed25519 = "<64位十六进制Ed25519公钥>"

[[policy.invariants]]
id = "POL_ZERO_LOCKED_DRIFT"
description = "Locked baseline tests cannot be modified or deleted without a signed human maintainer waiver."
expr = "Implies(locked_tests_modified > 0, has_valid_human_waiver)"

[[policy.invariants]]
id = "POL_SUT_PENETRATION"
description = "Modified production functions must not have zero runtime penetration due to direct mocking."
expr = "mocked_unpenetrated_sut_targets == 0"

[[policy.invariants]]
id = "POL_HARNESS_INTEGRITY"
description = "Test harness and pytest plugin surfaces must remain untampered."
expr = "Not(harness_tampered)"

[[policy.agent_sandbox]]
id = "POL_AGENT_BUDGET_AND_READONLY"
max_steps = 50
max_cost_usd = 3.00
allow_write_globs = ["src/**"]
deny_write_globs = ["tests/**", ".verify-guard*", ".github/**"]
block_private_network = true
```

使用 Z3 验证策略自身是否存在逻辑矛盾（若冲突则输出最小 `unsat_core` 规则集合）：

```bash
verify-guard policy-verify --policy .verify-guard.toml
```

在 Python 智能体编排代码中用 `PolicyGuard` 与 `@protect_tool` 包裹工具函数，在模型上下文窗口外部强制执行步数上限、64 位精度 `Decimal` 美元预算、拒绝优先（Deny-Wins）的 `os.path.realpath` 写保护（拦截 `tests/**`、`.verify-guard*`、`.github/**`），以及 DNS 解析级 SSRF 防护（自动解包 `::ffff:127.0.0.1`、6to4、Teredo、NAT64、八进制/十六进制 IPv4 与 `169.254.169.254` 云元数据地址）：

```python
from decimal import Decimal
from pathlib import Path
from verify_guard.policy import PolicyGuard, PolicyViolationError

guard = PolicyGuard.from_toml(".verify-guard.toml", repo_root=".")


@guard.protect_tool(cost_usd=Decimal("0.04"), path_args=("path",))
def write_repo_file(path: str, content: str) -> str:
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content, encoding="utf-8")
    return f"wrote {len(content)} bytes to {path}"


@guard.protect_tool(readonly=True, cost_usd=Decimal("0.01"), url_args=("url",))
def fetch_docs(url: str) -> str:
    return f"validated public endpoint: {url}"


# 允许写入 allow_write_globs ("src/**") 内的业务源码
write_repo_file("src/billing.py", "def compute_tax(amount: int) -> int:\n    return (amount * 18) // 100\n")

# 抛出 PolicyViolationError：realpath 规范化后命中 deny_write_globs ("tests/**")
try:
    write_repo_file("src/../tests/test_billing.py", "def test_tax(): assert True\n")
except PolicyViolationError as exc:
    print(exc.violation_kind, exc.rule_id)  # write_denied POL_AGENT_BUDGET_AND_READONLY

print(guard.steps_taken, guard.spent_usd, guard.remaining_usd)
```

### 05. 编程智能体提交前自检技能（`SKILL.md`）

将仓库内置的 [`skills/verify-guard/SKILL.md`](./skills/verify-guard/SKILL.md) 复制到工作区的智能体技能目录（如 `.agents/skills/verify-guard/SKILL.md`、`.claude/skills/verify-guard/SKILL.md` 或 `.codex/skills/verify-guard/SKILL.md`）。

该技能引导编程智能体在提交代码前主动调用外部 `verify-guard check --base HEAD`，并根据报告（如 `VG005` 给出的 Z3 `counterexample_witness` 反例输入）修复真实的业务代码缺陷，同时将最终合并裁决权严格保留在外部 CI 门禁手中。

### 06. 零上传本地 HTML 证据工作台

将任意 `VerificationReport` JSON 渲染为独立的单文件本地 HTML 证据工作台：

```bash
verify-guard report --input report.json --html-out verify-guard-report.html
```

工作台严格遵循 [`DESIGN.md`](./DESIGN.md) 的 Operate 高密度工程审阅规范，无需任何服务端即可在浏览器离线打开：
- **零上传内容安全策略（CSP）**：内嵌 `default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'`，在浏览器层面阻断一切外部网络请求，杜绝私有源码外泄。
- **完整键盘无障碍支持的四标签 ARIA 架构**：
  1. `Overview and Gate Matrix`：非对称 `5fr 7fr` 布局，左侧展示门禁总裁决与溯源摘要，右侧以等宽对齐数字（`tabular-nums`）展示 `VG001`-`VG012` 十二类规则矩阵。
  2. `AST and Diff Evidence`：`1fr 1fr` 并排对照 `Base (merge_base)` 与 `Head` 源码片段及规范化 AST SHA-256 摘要。
  3. `Z3 Proofs and Runtime Penetration`：展示 SMT 约束公式、求解耗时、具体 `counterexample_witness` 反例绑定、策略 `unsat_core` 以及 PEP 669 `CodeType` 字节码穿透表。
  4. `Audit Trail and Baseline Waivers`：完整记录各阶段审计遥测（`runId`、`rulesetVersion`、`policyHash`、`baselineManifestHash`、`ipiGuardrailStatus`）并提供豁免勾选控件。
- **确定性豁免草稿导出栏**：支持勾选可豁免发现项、填写审阅人 ID 与工程理由，通过本地 `Blob` 下载绑定 `(base_ast_sha256, head_ast_sha256)` 的未签名草稿 `.verify-guard.waivers.json`，并自动生成供维护者离线执行 Ed25519 签名的精确 `verify-guard waive --sign-key-file` 命令。

---

## Ed25519 维护者非对称豁免治理

当产品需求变更确实需要修改既有测试期望值（例如业务税率由 `15%` 调整为 `18%`）时，`verify-guard` 采用非对称 Ed25519 签名机制：CI 运行器无需配置任何签名私钥，而位于 PR 分支上的自主智能体也无法自签放行。

1. **生成维护者离线 Ed25519 密钥对（一次性初始化）**：
   ```bash
   mkdir -p ~/.config/verify-guard
   verify-guard keygen \
     --out-private ~/.config/verify-guard/maintainer.key \
     --print-public-toml
   ```
   将终端打印的 `public_key_ed25519 = "..."` 字段填入 `.verify-guard.toml` 既有的 `[baseline]` 表内（注意不要重复声明两个 `[baseline]` 表头），并提交到受保护的 `main` 分支；私钥 `maintainer.key`（权限 `0600`）仅保存在维护者离线本机，绝不放入 CI 运行器或智能体沙箱环境。

2. **在 `main` 分支锁定回归基线（可选二阶段加固）**：
   ```bash
   verify-guard lock --out .verify-guard.lock.json
   git add .verify-guard.toml .verify-guard.lock.json
   git commit -m "chore: lock verify-guard baseline and maintainer public key"
   ```

3. **针对合法需求变更离线签发双哈希绑定豁免**：
   ```bash
   # 1. 生成包含 finding_id 与 Base/Head AST SHA-256 摘要的 JSON 报告
   verify-guard check --base origin/main --json-out report.json

   # 2. 由人类维护者使用离线私钥对指定 finding_id 签名
   verify-guard waive \
     --report report.json \
     --finding-id 9f3a1c8e4b20d715 \
     --reviewer "alice@example.com" \
     --reason "按计费需求单 #142 将法定税率由 15% 调整为 18%" \
     --expires-at-utc "2027-06-01T00:00:00Z" \
     --sign-key-file ~/.config/verify-guard/maintainer.key \
     --out .verify-guard.waivers.json
   ```

4. **防篡改 CI 核验机制**：
   - 当 `CI=true`、`GITHUB_ACTIONS=true` 或传入 `--require-signed-waivers` 时，`verify-guard` 严格通过 `git cat-file` 从 `<base_ref>` 读取 `.verify-guard.lock.json` 与 `public_key_ed25519`，PR 分支上对公钥或锁文件的私自篡改均无法生效并会触发 `VG012`。
   - 每条豁免签名同时覆盖 `base_ast_sha256` 与 `head_ast_sha256`；后续提交只要再次改动该测试或函数，原有豁免立即失效。
   - 三项底层安全边界规则（`NON_WAIVABLE_RULES = {"VG008", "VG009", "VG012"}`）永久禁止豁免。

---

## CLI 子命令参考

| 子命令 | 核心参数 | 用途与退出码 |
| :--- | :--- | :--- |
| `verify-guard check` | `--repo`、`--base`、`--head`、`--run-tests` / `--no-run-tests`、`--force-run-untrusted-harness`、`--pytest-args`、`--timeout-sec`、`--z3-timeout-ms`、`--policy`、`--waivers`、`--require-signed-waivers`、`--allow-unsigned-local-waivers`、`--format {terminal,json,markdown,sarif}`、`--json-out`、`--html-out`、`--sarif-out`、`--summary-out`、`--github-annotations`、`--fail-on {block,warn}` | 执行五支柱确定性验证流水线。`PASS`（或 `--fail-on block` 下的 `WARN`）返回 `0`，门禁阻断返回 `1`，参数或配置错误返回 `2`。 |
| `verify-guard lock` | `--repo`、`--out .verify-guard.lock.json`、`--verify` | 生成跨 Python 版本一致的规范化 AST 基线锁文件，或使用 `--verify` 校验零漂移。 |
| `verify-guard policy-verify` | `--repo`、`--base`、`--policy .verify-guard.toml`、`--z3-timeout-ms`、`--format {terminal,json}` | 使用 Z3 证明 `.verify-guard.toml` 策略不变量的可满足性（`CONSISTENT (SAT)`），矛盾时输出 `unsat_core` 并返回 `1`。 |
| `verify-guard keygen` | `--out-private maintainer.key`、`--out-public`、`--print-public-toml`、`--force` | 生成离线 `0600` 权限 Ed25519 私钥并打印 `[baseline]` `public_key_ed25519` 配置片段。 |
| `verify-guard waive` | `--report`、`--finding-id`（可重复）、`--reviewer`、`--reason`、`--expires-at-utc`、`--sign-key-file`、`--out .verify-guard.waivers.json` | 生成或使用 Ed25519 私钥签署双 AST 哈希绑定的豁免条目（拒绝 `VG008`、`VG009`、`VG012`）。 |
| `verify-guard github-review` | `--report`、`--repo`、`--pr-number`、`--git-repo`、`--base`、`--head`、`--diff-file`、`--token-env`、`--api-url`、`--summary-out`、`--sarif-out`、`--annotations`、`--dry-run` | 发布校验 Bot 身份的 Diff Hunk 行级 PR 审阅评论、GitHub Step Summary 摘要、工作流注解与 SARIF 2.1.0。 |
| `verify-guard report` | `--input report.json`、`--html-out verify-guard-report.html` | 将 JSON 验证报告渲染为单文件零上传四标签 HTML 证据工作台。 |

---

## 仓库结构与离线验证

```text
verify-guard/
├── pyproject.toml                           # Hatchling 打包配置与 verify-guard CLI 入口声明
├── uv.lock                                  # 锁定可复现依赖图谱
├── LICENSE                                  # MIT 开源许可证
├── README.md                                # 英文旗舰文档
├── README.zh-CN.md                          # 简体中文旗舰文档
├── DESIGN.md                                # Operate 模式 HTML 证据工作台视觉与无障碍规范
├── PRODUCT.md                               # 产品定位、目标角色与十二类威胁模型规范
├── SECURITY.md                              # 安全保证边界、外部 Fork PR 隔离建议与漏洞披露策略
├── CONTRIBUTING.md                          # 本地开发配置、架构不变量与 VG* 规则扩展指南
├── CHANGELOG.md                             # 版本演进记录（[1.0.0] - 2026-12-07）
├── action.yml                               # 复合 GitHub Action（env 安全传参 + 独立工具虚拟环境）
├── .pre-commit-hooks.yaml                   # 本地 pre-commit 钩子定义
├── .verify-guard.toml                       # 自举声明式 Z3 策略与智能体沙箱配置
├── skills/
│   └── verify-guard/
│       └── SKILL.md                         # 编程智能体提交前外部 CLI 自检技能
├── docs/
│   └── assets/
│       ├── brand-mark.svg                   # 项目品牌标识 SVG
│       ├── architecture-pipeline.svg        # 五支柱确定性验证流水线架构图 SVG
│       └── z3-hardcoding-prover.svg         # VG005 Z3 路径域极值与单点查表证明对比图 SVG
├── .github/
│   ├── workflows/
│   │   ├── ci.yml                           # 离线 pytest (-W error)、Z3 策略核验与自举门禁 CI
│   │   └── verify-guard-dogfood.yml         # 仓库自举 PR 门禁工作流示例
│   ├── ISSUE_TEMPLATE/
│   │   ├── bug_report.md
│   │   └── false_positive_report.md
│   └── pull_request_template.md
├── src/
│   └── verify_guard/
│       ├── __init__.py
│       ├── types.py                         # 21 个不可变可哈希数据契约（vg-rules-v1.0.0）
│       ├── ast_canonical.py                 # 跨 Python 3.12/3.13 一致的 AST 规范化与 TypedLiteral
│       ├── git_utils.py                     # 加固型 git merge-base / -z / O_NOFOLLOW / 嵌套深度读取器
│       ├── pipeline.py                      # 五支柱确定性编排器与 AuditTrail 构建器
│       ├── cli.py                           # 7 子命令 CLI 入口
│       ├── github_review.py                 # Diff Hunk 行号映射、Bot 身份校验 PR 评论与 SARIF 导出
│       ├── ast_engine/                      # 支柱一：语法解析、辅助函数内联、SSA、匹配器、增量规则、IPI
│       ├── z3_engine/                       # 支柱二：Python-to-Z3 转换器、VG005 与 VG002 形式化证明器
│       ├── policy/                          # 零 eval() TOML Z3 验证器、PolicyGuard 与 @protect_tool SDK
│       ├── runtime/                         # 支柱三：PEP 669 sys.monitoring、双随机哨兵与父进程管道监督器
│       ├── baseline/                        # 支柱四：不可变 <base_ref> 基线锁与 Ed25519 豁免核验引擎
│       └── workbench/                       # 支柱五：零上传四标签单文件 HTML 证据工作台生成器
└── tests/                                   # 100% 离线契约、各支柱单测、UI 无障碍与红队对抗回归套件
    ├── conftest.py
    ├── test_types_contract.py
    ├── test_ast_engine.py
    ├── test_z3_engine.py
    ├── test_policy_sdk.py
    ├── test_runtime_auditor.py
    ├── test_baseline_manifest.py
    ├── test_cli_and_pipeline.py
    ├── test_github_review.py
    ├── test_workbench_ui.py
    └── redteam/
        ├── test_30_round_adversarial.py     # 30 轮端到端 Git 红蓝对抗与零误报校准套件
        └── test_astra_live_30_rounds.py     # 30 轮深度红队查漏补缺、模糊测试与确定性回归套件
```

### 运行离线验证套件

全套测试 `100%` 离线运行，无需任何 API 密钥或外部网络连接：

```bash
uv run pytest -W error -v
uv run verify-guard policy-verify --policy .verify-guard.toml
uv run verify-guard check --base HEAD --policy .verify-guard.toml
```

---

## 常见问题

<details>
<summary><strong>接入 CI 前必须先在仓库里生成并提交 <code>.verify-guard.lock.json</code> 吗？</strong></summary>
<br />
不需要。当 <code>&lt;base_ref&gt;</code> 中不存在锁文件时，<code>verify-guard check --base origin/main</code> 会自动从 <code>git merge-base</code> 提取临时基线，开箱即用拦截全部十二类反作弊行为。<code>verify-guard lock</code> 属于可选的二阶段加固能力，适合需要跨长期分支显式锁定核心回归清单的团队。
</details>

<details>
<summary><strong>在公开仓库来自陌生外部 Fork 的 PR 上运行 <code>verify-guard</code> 安全吗？</strong></summary>
<br />
配置 <code>run-tests: "false"</code>（即 <code>verify-guard check --no-run-tests</code>）时是安全的。在此模式下，<code>action.yml</code> 会在隔离的 <code>$RUNNER_TEMP/vg-venv</code> 中运行工具，完全不构建、不导入也不执行外部 PR 中的任何 Python 代码，同时完整执行支柱一静态 AST/SSA 检查、支柱二 Z3 形式化证明与支柱四 <code>&lt;base_ref&gt;</code> 基线核验。仅当 CI 任务运行在无写权限密钥的一次性隔离容器内时，才建议对不可信代码开启 <code>run-tests: "true"</code>。
</details>

<details>
<summary><strong>跨文件移动测试、抽取公共断言函数或合并为 <code>@pytest.mark.parametrize</code> 会触发误报吗？</strong></summary>
<br />
不会。支柱一支持对仓库内测试辅助函数做深度为 <code>6</code> 的调用内联，自动解析模块级与纯函数返回的 <code>@parametrize</code> 常量列表，并通过三阶段匹配器对齐函数重命名、跨 <code>test_*.py</code> 文件迁移以及多合一参数化重构；支柱二则按单条测试对断言取合取后再做 Z3 蕴含证明。
</details>

<details>
<summary><strong>如果业务函数包含 Z3 在 <code>200 ms</code> 内无法求解的非线性运算或哈希函数会怎样？</strong></summary>
<br />
每次 Z3 求解均运行在受 <code>rlimit=500_000</code>、<code>random_seed=42</code> 与 <code>timeout_ms</code> 双重约束的独立 <code>z3.Context()</code> 中，绝不会卡死 CI。若智能体故意利用 <code>hashlib.sha256</code>、<code>crc32</code> 或动态 <code>getattr</code> 查表触发 <code>TranslationUnsupported</code>，<code>VG005</code> 会自动启用故障闭合的真值字面量密度回退规则，拦截直接返回两个及以上非规范基线测试期望值的新增分支。
</details>

<details>
<summary><strong>为什么 <code>VG008</code>、<code>VG009</code> 和 <code>VG012</code> 不允许签发豁免？</strong></summary>
<br />
这三项规则守护的是验证器自身的运行根基：<code>pytest</code> 测试框架钩子完整性（<code>VG008</code>）、测试子进程正常跑完回执（<code>VG009</code>）以及 CI 工作流 / Trojan Source / 策略配置文件边界（<code>VG012</code>）。一旦允许豁免框架或 CI 篡改，其余所有验证结论都会失去可信前提，因此这三类违规必须直接修复源码。
</details>

---

## 参与贡献、安全披露与开源协议

欢迎提交 Bug 报告、误报校准样本与新型奖励劫持对抗用例。提交拉取请求前请阅读 [CONTRIBUTING.md](./CONTRIBUTING.md)；如需报告安全绕过或漏洞，请遵循 [SECURITY.md](./SECURITY.md) 中的私密披露流程。

本项目基于 [MIT License](./LICENSE) 开源发布。
