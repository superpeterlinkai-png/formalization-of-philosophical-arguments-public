# 韦瑟森　内在性质的组合与真度的次序

[《内在性质与组合原则》§3](<https://brian.weatherson.org/quarto/posts/ipacp/intrinsic-properties-and-combinatorial-principles.html#the-set-of-intrinsic-properties>)同时限制一组性质的构成及这些性质可在什么样的物体上实现。下文只保留 B 和 T 在 n＝1 时的要求，假定有可由两件物构成的世界。X 收入各可能世界的对象，R(a,b) 表示 a、b 是同一个世界里符合该要求的两件物，容许另有它们的部分。性质取真、假两值。[Family](checks/WeathersonStudy.lean#L6) 写明对否定、合取、析取封闭，又要求同组内任意两项各有实例的性质都可在这样的一对上分别实现。两项允许相同。将 F、G 一起收入某个符合条件的集合，记作 [Together](checks/WeathersonStudy.lean#L13)。

## 任取两件作为样本

把 F、G 在某物上各自的取值并排记下。两项能进同一组，等价于任从各世界取 x、y，能找到 R(a,b)，使得 a 上的两项和 x 的两项逐一相同，b 上的两项和 y 的两项逐一相同。[criterion](checks/WeathersonStudy.lean#L32) 证明这个双向判断。

- 从同组出发。[literal](checks/WeathersonStudy.lean#L20) 在 F 和非 F 中取 x 满足的那项，对 G 也这样做，再把两项合取。若 x 是立方体却没有 LCS，就取「立方体且无 LCS」。由于 B，这个合取也在组里。对 y 同样处理，T 就保证所需的 a、b。
- 从可以重现任意两份取值出发。收进所有只由 F、G 的取值决定的性质。否定、合取、析取仍只由这两项决定。任取其中两种各有实例的性质，在第一种的实例 x 和第二种的实例 y 上分别记录 F、G 的取值。把两份记录重现在 a、b 上，第一种在 a 成立，第二种在 b 成立。这个集合就满足所保留的两条。

[§4](<https://brian.weatherson.org/quarto/posts/ipacp/intrinsic-properties-and-combinatorial-principles.html#responding-to-counterexamples>) 的「所在世界有立方体」一旦在 x 成立、在 y 不成立，就无法把两份记录放在同一世界。取 F、G 均为这个性质，即得 [uniform](checks/WeathersonStudy.lean#L68)。另一用法是让 x、y 是同一件物。若每对构成物的第一件上 F、G 总相同，共同入选便要求 F、G 在任一物上都相同，见 [agreement](checks/WeathersonStudy.lean#L78)。

## 独处时换一个取值

[§5](<https://brian.weatherson.org/quarto/posts/ipacp/intrinsic-properties-and-combinatorial-principles.html#sec-problem>) 用 C 表示立方体，L 表示独处，M 表示简单，H 表示球体。LCS 的第一支是 C ∧ ¬(L ∧ M)。[文字定义](checks/WeathersonStudy.lean#L85)与[网页排式](checks/WeathersonStudy.lean#L86)的第二支不同。[readings](checks/WeathersonStudy.lean#L89) 先按任意四个布尔值检查，排式使 LCS 蕴涵 C。再分别代入独处的简单球体、独处的简单立方体。

| 物体 | C | 第二支按文字取 L ∧ M ∧ H 时的 LCS | 第二支按排式取 L ∧ C ∧ H 时的 LCS |
| --- | --- | --- | --- |
| 独处的简单球体 | 假 | 真 | 假 |
| 独处的简单立方体 | 真 | 假 | 假 |
| 有同伴的简单球体 | 假 | 假 | 假 |
| 有同伴的简单立方体 | 真 | 真 | 真 |

[例模](checks/WeathersonStudy.lean#L99)只放简单立方体和简单球体。两者都可以独处，也都能以任一种形状作伴。左、右两个位置分别选出同一对里的两件物。即使形状相同，这两件也不同。

[aloneAllowed](checks/WeathersonStudy.lean#L120) 让 P 在成对时和 C 一致。无论 P 在独处时取什么值，任取 x、y，都可以拿形状分别对应 P(x)、P(y) 的两物作证。因此 P 单独可以入选。[jointTest](checks/WeathersonStudy.lean#L130) 随即给出 P 与 C 一同入选的充要条件，即独处的两种物上 P 也都和 C 一致。[blocking](checks/WeathersonStudy.lean#L154) 代入上表。按文字读，取球体能得到 LCS 且非 C。按排式读，改取立方体可得 C 且非 LCS。两种读法各自容许单独入选，也都会被共同入选的要求排除。

韦瑟森所说的 I 集还要满足 M 所涉及的部分与整体条件、S 所涉及的区域形状与位置条件，以及 T 的其他数目情形。在他给的独处实例和二物可能性下，不能通过上述检验已经足以排除同属一个 I 集。通过检验则只保证能同属这里限定的集合。尤其不能据此认定 LCS 属于某个完整的 I 集，作者在该节另给了理由。

## 析取的上界

[《真、更真、最真》§3](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html#constraints-on-truer-and-classical-logic>) 把 ≥ 读成「至少同样真」。A1 要求自反、传递。A3 开头说 A ∨ B 是最小上界。令 J 记 A ∨ B，网页紧接着列出的两行各是一个双向条件。

| 位置 | 左边 | 右边 |
| --- | --- | --- |
| [第一行](checks/WeathersonStudy.lean#L177) | J ≥ C | 任何同时不低于 A、B 的 S 都满足 S ≥ C |
| 第二行 | C ≥ J | C ≥ A 且 B ≥ C |

[asPrinted](checks/WeathersonStudy.lean#L181) 把第二行的 C 取作 J。自反给出 J ≥ J，右边便给出 J ≥ A 和 B ≥ J，传递就有 B ≥ A。A、B 是任意两句，换一下位置又有 A ≥ B。这一步用不到第一行，也用不到否定。按照作者用相互不低于规定的等真关系，所有句子都一样真。

[fromFirst](checks/WeathersonStudy.lean#L189) 只取第一行和 A1。让第一行的 C 依次是 A、B，得 J ≥ A 和 J ≥ B。于是任取 C，若 C ≥ J，必有 C ≥ A 且 C ≥ B。反过来，第一行的 C 取 J，凭 J ≥ J 可知所有共同上界都不低于 J，特取眼前这个 C 即得 C ≥ J。这样复原的末项是 C ≥ B。

[twoLines](checks/WeathersonStudy.lean#L206) 在任意一组点上，把「A 至少和 B 一样真」读作「B 成立的每一点 A 也成立」，析取逐点取或。这样就满足第一行和按第一行复原的第二行。[incomparable](checks/WeathersonStudy.lean#L229) 只取两点，A 恰在第一点真，否定恰在第二点真，两句便不可比。这个例子只检验上界条件能否容纳这样的比较，未重建 §4 的整个模态语义。正文章节所用 [orderOnly](../systems/arguments/Weatherson.lean#L469) 根本不取 A3。
