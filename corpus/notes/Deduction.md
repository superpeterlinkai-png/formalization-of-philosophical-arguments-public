# 罗素的蕴涵推理与尼科德的单一原始命题

[罗素章](../systems/Russell.md) · [第十四章原有证明](../PhilosophyLean/FregeRussellBooks.lean#L12373) · [尼科德的推导](checks/Nicod.lean) · [蕴涵与情形](checks/Implication.lean)

刘易斯在《严格蕴涵的演算》末尾写了一段教师对学生的答话。教师说定理是真的，自己已经证明过它。既然任何命题都蕴涵一个真的命题，学生的公设当然也就蕴涵他的定理。

[1914 年第 247 页](<https://archive.org/download/sim_mind_1914-04_23_90/sim_mind_1914-04_23_90.pdf#page=79>)上，刘易斯提出这番答话时问，照这样教学生算不算一次成功的演绎。他要追究的是从这组公设推出定理的过程。罗素在[《数学哲学导论》第 153 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=165>)也说，若凭后件已真才知道整个蕴涵为真，拿它来推出后件就没有用处。此前他已把一条蕴涵的推导逐步写了出来。

## 用析取调换前提的次序

写 p ⊃ q 代替 ¬p ∨ q。给定 p ⊃ q 和 q ⊃ r，把后一项的两端各添一个相同的析取支 ¬p，就有 (¬p ∨ q) ⊃ (¬p ∨ r)。恰好前一项就是它的前件，可以分离出 ¬p ∨ r。见 [implicationChain](../PhilosophyLean/FregeRussellBooks.lean#L1173)。

[第 150 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=162>)交给读者的任务再多一层。要把两次用到的蕴涵都留在结论里，按指定次序放好。记 p₁ = p ⊃ q，p₂ = q ⊃ r，p₃ = p ⊃ r。要得 p₁ ⊃ (p₂ ⊃ p₃)。

1. 第五条 (q ⊃ r) ⊃ ((p ∨ q) ⊃ (p ∨ r))。拿 ¬p 代 p，得到 A，即 **p₂ ⊃ (p₁ ⊃ p₃)**。
2. 第四条 (x ∨ (y ∨ z)) ⊃ (y ∨ (x ∨ z))。给 x、y、z 分别代入 ¬p₂、¬p₁、p₃，得到 B，即 **A ⊃ (p₁ ⊃ (p₂ ⊃ p₃))**。
3. [ordered_chain](../PhilosophyLean/FregeRussellBooks.lean#L12385)以第五条所得的 A 当作断定了的前提，把第四条所得的 B 用于从 A 到所需式的过渡。这里既检验结论的内容，也可以核对哪一式在这一步作什么用。

[《数学原理》卷一第 100–101 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_100>)的号数是 ∗1·2 至 ∗1·6。∗1·5 叫 *Assoc.*，是上面这种把第一、二项对调的式子，光移动括号还拿不到它。这里引用的是原来列为原始命题的五条，未声称互相独立。

## 先让式子保留它的形状

[舍费尔 1913 年第 487 页](<https://archive.org/download/jstor-1988701/1988701.pdf#page=8>)在逻辑常项的应用中，先用 *neither … nor* 解释他的运算，两个都假时为真。第 488 页脚注还给出对偶的解释。[尼科德第 32 页](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=46>)比较两种。取「至少有一个不真」，蕴涵的写法较短。他接着请读者试把这一笔本身当作简单的结构，看通常几个联结词怎样从它产生。[罗素第 148 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=160>)也取了这一种。

下面用 ∣ 表示这一笔，括号全写。N、O、I、C 是缩写。

| 写法 | 展开 | 二值解释 |
|---|---|---|
| Np | p ∣ p | 非 p |
| O(p,q) | Np ∣ Nq | p 或 q |
| I(p,q) | p ∣ Nq | p 蕴涵 q |
| C(p,q) | N(p ∣ q) | p 且 q |

同一真假用法下，I(p,q) 和 O(Np,q) 对应相同的真值函数。把它们照定义写开，一个是 p ∣ Nq，另一个是 N(Np) ∣ Nq。要按符号规则推演，可不能直接把双重否定抹去。[第 39–40 页](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=53>)专门要求补证，`definingI`、`definingBar`、`definingC` 各给出两边的蕴涵式。

[第 35 页](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=49>)列三条。先有两个初等命题就准把它们用笔画接合，这是成式的条件 I。再有两式 p ∣ (r ∣ q) 和 p，可以断定 q，这是规则 II。最后有可直接用的一种式子 III。

> P = p ∣ (q ∣ r)  
> π = t ∣ (t ∣ t)  
> Q = (s ∣ q) ∣ N(p ∣ s)  
> III = P ∣ (π ∣ Q)

注意 P 里 q 靠前，规则 II 里 q 在最后。已知 P，照规则能从 III 取得 Q。即使看得出 π 是自身蕴涵，这时尚不能径自取出 π。这时 π、Q 在同一式中出现，尚未取得把二者各自断定的许可。

[原表里的 nicod 和 nicod_step](../PhilosophyLean/FregeRussellBooks.lean#L12391)验了 III 在 32 种真假组合下都真，也验了规则 II 保真。要做[第 36 页](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=50>)开头的推导，另设 `Form` 和 `Ded`。前一个生成树形的公式。后一个只许用 III 的代入例和规则 II 生成推导。`sound` 说明所有这样推得的式子在二值下都真。下面从头演绎不调用这个方向的逆命题。

## 从代入和分离第一次得到 π

[第 36 页脚注](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=50>)说，为找出证明，作者暂用了一些尚未定下具体值的字母，要能在最终证明里撤去这种提前借用。下列推导把最后要填的式子列出来。读者可以逐行跟 [movePi、swing、identity](checks/Nicod.lean#L56)核对。

* 如果手头已有 x ∣ (y ∣ z)，把它放到 III 的 P 所在位置，用一次 II，得 I(s ∣ y, x ∣ s)。任意 s 都行。这一步在代码里叫 `twist`。
* 先把 III 中 p、q、r 都取 t，得 π ∣ (π ∣ Q₁)，其中 Q₁ = I(s ∣ t, t ∣ s)。记整式为 T。
* 连用上一步的办法，第一次得 I(s ∣ π, π ∣ s)，第二次得 I(u ∣ (π ∣ s), (s ∣ π) ∣ u)。这里可以先重新指定 s，再指定 u。取 s = Q、u = P，以 III 作前件，就有 **(Q ∣ π) ∣ P**。
* 把刚才含 u 的结果改取 u = π、s = Q₁，得到 I(T, (Q₁ ∣ π) ∣ π)。把 (Q₁ ∣ π) ∣ π 选作上一步的 P 是合法的，因为最右边的 π 可以拆成 t ∣ (t ∣ t)。把相应的 Q 一起定下。代码中连 Q 的自由位置也填了 t。
* 对 I(T,P) 用 `twist`，取新加的项为 Q ∣ π，便有 I((Q ∣ π) ∣ P, T ∣ (Q ∣ π))。用黑体那一式分离，得到 T ∣ (Q ∣ π)。再用 T 及规则 II，终于单独得到 **π**。

现在有了 I(t,t)，用 `twist` 得 I(s ∣ t, t ∣ s)，翻转笔画不再困难。第 37 页往后的证明[逐条见此](checks/Nicod.lean#L81)。恢复第五条还要从 III 取得 I(P,Q)，把 Q 里的 s ∣ q 倒回 q ∣ s。`twisted`、`straight`、`syll` 对应[第 38 页](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=52>)的三步。

| 《原理》编号 | 在笔画系统中要推得的式子 | 增补证明 |
|---|---|---|
| ∗1·2 | I(O(p,p),p) | `contraction` |
| ∗1·3 | I(q,O(p,q)) | `second` |
| ∗1·4 | I(O(p,q),O(q,p)) | `third` |
| ∗1·5 | I(O(p,O(q,r)),O(q,O(p,r))) | `fourth` |
| ∗1·6 | I(I(q,r),I(O(p,q),O(p,r))) | `fifth` |

这给了从尼科德的起点到五条原始命题的路。文章里关于成式的要求由初等公式类型体现。量化、不同阶的命题函数和任一语言的完备性都没有由这五项一并验过。

### 原始命题中代入的依据

[第 151 页脚注，电子本注 36](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=163>)说作者未在《原理》和尼科德一文中找到明确宣布的代入原则。这跟说他们的实际证明中没有代入相去很远。看尼科德[第 33 页脚注](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=47>)怎样记代入，再看第 36 页第一步就明白了。

[三种小演算](checks/Nicod.lean#L201)共用规则 II。第一种 `Literal` 只给固定的一条印式，不准代入。想第一次用 II，得既有整式又有它的左边，根本起不了步。`justOne` 证明它只能得到自己。第二种 `Explicit` 加上统一代入规则。第三种 `Ded` 开始就可用 III 的任意统一代入例。`explicitIff` 说明后两种演算可以相互模拟。从最后一次推断往回看，只要把一次代入分给上一步的两个前提，两个位置的 p 仍是同一个式子。由此得到 `substitute`，反向逐个生成初始实例即可。

### 提纲里换了一个字母

[第 36 页顶行的第 4 项](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=50>)预告 Association。左边是 I(p,q ∣ r)，右边印作 I(q,p ∣ s)。[第 38–39 页推导](<https://upload.wikimedia.org/wikipedia/commons/1/18/Proceedings_of_the_Cambridge_Philosophical_Society%2C_Mathematical_and_physical_sciences_%28IA_proceedingsofcam1920191721camb%29.pdf#page=52>)用的却是 I(q,p ∣ r)。当 p、q、s 真而 r 假时，提纲里的左边真，右边假。`outline` 用保真性排除了这个四变量式。`association` 按正文重复 r，给出正面的推导。两种读法并陈，读者可以自己判定哪处像是误植。

## 刘易斯的天气预报与罗素的析取式

刘易斯在 [1912 年第 522 页](<https://www.filosoficas.unam.mx/~morado/Cursos/17Modal/Lewis1912.pdf#page=2>)请人先想想代数中的两个结果。假命题蕴涵任何命题，真命题受任何命题蕴涵。两个结果明白显示了采用哪种定义。他更关心这种定义在推理、检验假设的工作中能做什么。他在[第 526 页](<https://www.filosoficas.unam.mx/~morado/Cursos/17Modal/Lewis1912.pdf#page=6>)设定有完全可靠的预报，说十六号暖。即使不知道今天是哪一天，病得忽冷忽热，也可据此知道「今天非十六号，或天气暖」。撤去可靠预报，眼前这句话碰巧是真的，跟它在预报的条件下保证成立有差别。

罗素在[第 153–154 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=165>)承认实际运用需要一条另外的路。由 r 蕴涵 ¬s，可知 s 蕴涵 ¬r。只把 ¬r ∨ ¬s 调换顺序就行，见 `exchange`。无须先发现 r、s 各自的真假。罗素关心数学的基本概念需不需要再列一项严格蕴涵。他认为能从形式关系认识到所需析取为真，已经够数学用。刘易斯在 [1914 年第 240、246–247 页](<https://archive.org/download/sim_mind_1914-04_23_90/sim_mind_1914-04_23_90.pdf#page=72>)把两种演算比作两种几何，问用哪个说日常的推理和证明才合适。回到教师的答话，知道定理真已足以断定相应的实质蕴涵成立。换一套公设，教师这一步照样讲得通。[第 246 页](<https://archive.org/download/sim_mind_1914-04_23_90/sim_mind_1914-04_23_90.pdf#page=78>)也保留了不可能情形、必然真理各自的极端推论。

[Implication.lean](checks/Implication.lean)分开作三个实验。

1. 取一组情形，在每处都能肯定 ¬p ∨ q。可以既没有「处处 ¬p」又没有「处处 q」。`unknownSide` 只用两个位置，前后件同取在第一个位置为真、另一个位置为假的命题。它说明全称量词不能分给两个析取支。没有把一个人的无知定义成量词分配失败。
2. 单在当前情形 p、q 都真，就能断言这里的实质蕴涵。另有情形 p 真 q 假，便排除了「凡 p 真之处 q 都真」。`oneCase` 给出这对结果。若以「每个容许情形」限定，`allCases` 说明在经典逻辑里逐处成立的实质蕴涵与后一个要求等价。关键还在于能取哪些情形。
3. 试让内涵的「或」在每个容许情形都至少有一支真，外延的「或」只问眼下这一处。这里始终取同一批情形，允许命题取遍其上的谓词。借这个模型试读[刘易斯 1914 年第 243 页](<https://archive.org/download/sim_mind_1914-04_23_90/sim_mind_1914-04_23_90.pdf#page=75>) S8 和 S9 嵌套的「或」。下面专说第三项。

## 星期二的例子与三个命题的共同相容性

[1918 年《符号逻辑概观》第 291 页注 1](<https://archive.org/download/asurveyofsymboli00lewiuoft/asurveyofsymboli00lewiuoft.pdf#page=305>)说此处订正早先论文的一些问题，特别提到三元的严格关系。[第 300 页](<https://archive.org/download/asurveyofsymboli00lewiuoft/asurveyofsymboli00lewiuoft.pdf#page=314>)的例子给出了读法。令 p 是今天星期二，q 是今天星期四，r 是明天星期五。取今天确是星期二。另一天能同时满足 q 和 r，所以「q 与 r 相容」也真。p 跟这个相容性判断可以同真。p、q、r 三个却没有一天能同时真。

把「相容」写成 ∘，把「且」写成 ·。三者相容可写 p ∘ (q · r)。把里面也换成相容，得 p ∘ (q ∘ r)，里面一次和外面一次可以换日子。`calendar` 用两个日子复现这件事。`joint` 对应[第 301 页 3·14](<https://archive.org/download/asurveyofsymboli00lewiuoft/asurveyofsymboli00lewiuoft.pdf#page=315>)，若 p ∘ (q · r)，则 q ∘ (p · r)。只需把同一天作见证。

回看 1914 年的两行。暂用 ∨ 表内涵析取，+ 表外延析取。

* S9 从 p ∨ (q + r) 到 q ∨ (p + r)。在同一个位置上交换两个析取项，逐处能做到。
* S8 从 p ∨ (q ∨ r) 到 q ∨ (p ∨ r)。取 p 总是假，q 只在第一个情形真，r 只在第二个情形真。q ∨ r 成立，故左式成立。p ∨ r 不成立，且 q 并非处处真，故右式不成立。

`s8Test` 还说明，在这个解释中要对所有谓词保留 S8，情形就至多一个。取 p 处处假，q 表「正是情形 a」，r 表「不是情形 a」。应用换位后，在任意 b 处都得是 a，否则内层将要求连 a 也不是 a。若所有情形本就相同，换位则无碍。

这个检验的解释取材于[第 333 页](<https://archive.org/download/asurveyofsymboli00lewiuoft/asurveyofsymboli00lewiuoft.pdf#page=347>)对可能情形的说明。它只检验上述两式在一批固定情形下的表现。不能据此声称刘易斯本人给了这种模型，或已在他 1914 年原演算内部推出某条坍缩定理。第 291 页的脚注也没有逐条点名 S8。版本差异还能直接核到一处较小的错位。1914 年第 244 页把添加律称 M6，上一页表里 p ⊃ (p + q) 列在 M5，M6 是调换头两项的那一条。

## 复查

在语料目录构建后运行。五条推导及代入比较不依赖额外公理。有关经典情形的条件在各定理参数中单列。

```sh
{
  cat notes/checks/Nicod.lean
  for t in contraction second third fourth fifth definingI definingC explicitIff outline; do
    echo "#print axioms Recheck.Nicod.$t"
  done
} | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
lake env lean -DautoImplicit=false -DwarningAsError=true notes/checks/Implication.lean
```
