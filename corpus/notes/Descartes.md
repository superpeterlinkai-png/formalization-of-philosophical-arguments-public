# 笛卡尔　两道虹弧的细表与内接三角形

## 四行差数

[《气象学》第八讲，Cousin 第五卷第 277 页](<https://fr.wikisource.org/wiki/Page:%C5%92uvres_de_Descartes,_%C3%A9d._Cousin,_tome_V.djvu/281>)所举弧 FG 为 73°44′，[次页](<https://fr.wikisource.org/wiki/Page:%C5%92uvres_de_Descartes,_%C3%A9d._Cousin,_tome_V.djvu/282>)开头仍指 FG。法维基[连续录文](<https://fr.wikisource.org/wiki/Les_M%C3%A9t%C3%A9ores_(%C3%A9d._Cousin)#277>)分别作 75°44′、EG。这里依页图及第八讲所附两表。度和分之间的点号或逗号，以下都换写成角度记号。

对读[第 279 页的细表](<https://fr.wikisource.org/wiki/Page:%C5%92uvres_de_Descartes,_%C3%A9d._Cousin,_tome_V.djvu/283>)和[亚当、塔纳里编本第六卷第 339 页](<https://fr.wikisource.org/wiki/Page:Descartes_-_%C5%92uvres,_%C3%A9d._Adam_et_Tannery,_VI.djvu/361>)，从 HF 取 8000 起，每百一行，共十九行。[printedResiduals](checks/Descartes.lean#L40)把角度换成角分，先核 ONP = FG + 180° − 2 × FK。再从 FK 减 ONP。四行的 SQR 同所得的差不符，两版同样如此。

| HF | FK | ONP | SQR 印数 | 依减法所得 | 印数多出 |
|---|---|---|---|---|---|
| 8100 | 105°25′ | 40°58′ | 64°37′ | 64°27′ | 10′ |
| 8300 | 103°14′ | 41°20′ | 62°54′ | 61°54′ | 1° |
| 8400 | 102°09′ | 41°26′ | 61°43′ | 60°43′ | 1° |
| 8500 | 101°02′ | 41°30′ | 60°32′ | 59°32′ | 1° |

Cousin 本 9500 一行的 ONP 中间字迹残缺。亚当、塔纳里编本印作 37°32′。[fadedEntry](checks/Descartes.lean#L49)另从两个方向核算。36°24′ 加 180° 再减两次 89°26′，得到 37°32′。单用另两栏，89°26′ 减 51°54′，也得到同一个值。

## 主弧角度的上界与副弧角度的下界

[两道虹弧对折射的约束](../systems/Descartes.md#两道虹弧对折射的约束)从水瓶观察读到折射的估计。[endpoints](checks/Descartes.lean#L59)在表中找到主弧角度的上界 2490′ 和副弧角度的下界 3114′。两者都能达到，8500 一行给出前者，9500 一行给出后者。任意一行的 SQR 用印数还是差数，都不影响这两个端点。

取太阳的视半径 r 和欲保证的间距 g，均按非负整角分计。两弧各向间隙内移 r 后，任取两行仍至少相距 g，恰好当 2r + g ≤ 624。[gapCriterion](checks/Descartes.lean#L67)从端点取到和每行的界分别推出两个方向。[sharpGap](checks/Descartes.lean#L89)再取 r 为 17′，间距至少 590′，再加 1′ 就不再能保证。这里从已给的弧 FG、FK 算起，略去了从线段求圆弧的过程，行与行之间可能出现的极值也未纳入。

## 三角形与方形的面积

[《第一答辩》，Cousin 第一卷第 391–394 页](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/R%C3%A9ponses_de_l%E2%80%99auteur_aux_premi%C3%A8res_objections#391>)用方形同内接三角形之间固定的面积限制，说明复合图形也有不可随意更改的性质。

[inscribedTriangle](checks/Descartes.lean#L102)用整数格点作计算。把边长记为 n，三顶点依横坐标排序，相邻横距 p、q 非负且和不超过 n，三点纵坐标 a、b、c 都在 0 与 n 之间。以 p(c − b) + q(a − b) 表示两倍有向面积，绝对值至多为 n²。证明只用到了顶点都在方形之内或边上。[cornerTriangle](checks/Descartes.lean#L118)取其中三个角，得到等号。面积的坐标表示在此直接给定，计算所核的是界与取等的例子。
