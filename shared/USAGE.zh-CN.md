# 复用 Lean 缓存

日常只需打开 `lean-playground` 仓库根目录。请在根目录的终端运行下列命令。旧论文下的独立 Lake 配置用于归档，进入那些子目录构建可能会选择另一套 Lean 版本和缓存。

## 已有论文

```powershell
lake build YauPositiveScal
```

把目标名替换为 `YauSpectral`、`YauEigenZero`、`RealK` 或 `Playground` 即可构建对应的论文或公共库。Lake 会按变更重新编译依赖。检查整个仓库和已登记的公理报告时运行 `python shared/check.py`。

## 新论文

安装 Python 3.11 或更高版本后，在仓库根目录运行以下命令。把 `MyNextPaper` 换成新论文的英文库名，只需创建一次。

```powershell
python shared/new_paper.py MyNextPaper
lake build MyNextPaper
```

脚本生成 `my-next-paper/lean/MyNextPaper.lean`，注册根目录的 Lake 目标，并自动导入 `Playground`。可用 `--dir my-paper` 自定目录。已有目标或目录会被拒绝。脚本不执行 Git 提交或网络操作。

在生成的文件中编写证明。可以在命名空间中临时加入下面两行检查引理的签名，再次构建后即可在输出中查看。

```lean
#check Playground.pinch
#check Playground.Chain.rank_bound
```

只需曲率比较时，可将文件开头的 `public import Playground` 改为 `public import Playground.Comparison`。其他模块见[公共库索引](README.md)。论文源文件和 PDF 可放在同级的 `my-next-paper/paper/`。准备审计时，参照 [YauPositiveScal 的例子](../yau-positive-scal/lean/Audit.lean) 添加 `Audit.lean` 和核对过的 `axioms.txt`。新库加入默认构建后会参与全库编译，公理对照只覆盖已保存审计报告的项目。

## 换电脑与版本升级

全新克隆在安装 elan 后，从仓库根目录运行一次 `lake exe cache get`，再运行 `lake build Playground`。正常增量构建无需重复下载。

- `.lake/packages` 保存锁定的依赖和 Mathlib 编译结果，`.lake/build` 保存本仓库的编译结果。二者都不提交到 Git。
- `shared/lean` 和各篇论文中的公共模块保存可随仓库迁移的数学证明源码。
- Windows 上若 `.lake/packages` 是目录联接，使用 `Get-Item -Force .lake\packages | Format-List LinkType,Target` 确认真实位置。联接下的改动会影响其他项目。不要直接在共享依赖上运行 `lake update` 或手动清理包目录。需要尝试其他版本时，先使用独立工作副本和独立的依赖目录。
