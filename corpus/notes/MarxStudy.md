# 马克思　再生产表的前后两年与利润的计算基数

## 两种产品的补偿

[扩大再生产的第二年](../systems/Marx.md#扩大再生产的第二年)接续《资本论》第二卷第二十一章。页码据《马克思恩格斯著作集》德文版（MEW）第 24 卷。下文用大写罗马数字 I、II 指生产资料和消费资料两部类。两部类各列一行，追加额从本年剩余价值中分出。为了看清两次交换的关系，表中给两部类用了不同字母。

| 部类 | 原不变资本 | 原工资 | 剩余价值 | 追加不变资本 | 追加工资 | 资本家消费 |
| --- | --- | --- | --- | --- | --- | --- |
| I | c | v | m | a | b | h |
| II | d | w | n | x | y | k |

[第 505–506 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band24.pdf#page=505>)把工人领钱与用钱买消费资料先后写出。以下只核对产品去向的年额。设 m = a + b + h，n = x + y + k。I 的产品一共 c + v + m，给自己留下 c + a，余下要补给 II 的 d + x。II 的产品一共 d + w + n，本部类要用 w + y + k，余下供 I 的 v + b + h。[additions](checks/MarxStudy.lean#L13) 证明两表同时配平恰好归到一式 d + x = v + h + b。由此 x 和 b 谁大，取决于 v + h 与 d 谁大。这里把金额记成非负整数，另按原文假设产品的种类足以满足相应需要，未考察货币能不能及时回流。

[schemeB](checks/MarxStudy.lean#L23) 逐次代入[第 506–508 页的三组数字](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band24.pdf#page=506>)，每次都按 II 的追加资本构成二比一，再解 x、y、k。三组解依次为 100、50、600，160、80、560 和 176、88、616。[第 507 页印本](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band24.pdf#page=507>)第二部类的式子中，1600 + 50 + 110 = 1760，800 + 25 + 55 = 880。若照[网页](<https://e-und-p.org/mlwerke.de/me/me24/me24_485.htm#S507>)末行的 88 去加，得 1848，无法复成同页的 2640。第 508 页接用 880 算下年度的工资。该年两笔追加工资是 27½ 和 60½，核对的是合数 88。

[第 516 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band24.pdf#page=516>)说 II 的资本家总有一部分必须自行消费。[feasible](checks/MarxStudy.lean#L36) 保留最低消费额 r 和新增工资 y，放开 x = 2y。供 I 购买的总额 v + h + b 必须至少为 d，至多在 d 之外再动用 n 里扣除 y 和 r 的部分。两条件合起来也够用。取 I 购买额超出 d 的数作 x，II 剩余价值扣除 x 和 y，余下作 k，必不低于 r。

## 第 508 页的「更快」

[页首第一段](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band24.pdf#page=508>)说，为使过程正常进行，II 的积累必须比 I 更快（rascher）。下半句点出要相互交换的两笔，其中一笔是 I 的工资和剩余价值中需要换成消费资料的那部分。上页算出的 II 新增不变资本相对于 I 的新增工资多出五十，正好补上第一笔交换已有的差额。把这句读成两部类资本逐年增长率的不等式，需要另核分母。

[growthBases](checks/MarxStudy.lean#L83) 直接按页上数目比较。第一轮 I 在原有 5000 上加 500，II 在 2250 上加 150。第二轮 I 在 5500 上加 550，II 在 2400 上加 240，各增长十分之一。若问本轮追加额比上轮多出几成，I 从 500 到 550，增加一成，II 从 150 到 240，增加六成。再过一轮，两项又都各增一成，成为 605 与 264。原文指明两部类的交换额必须相配，未在这一句里指定用哪一年哪一项作分母。

[nextProportion](checks/MarxStudy.lean#L70) 说明两部类增长率相同的来由。照例一，I 的剩余价值和工资相等，一半积累，追加不变资本与追加工资是四比一，于是 v = 10b，h = 5b。交换完成后，II 的不变资本 d + x 就等于 16b，而 I 的工资 v + b 为 11b。下一轮若仍这样分配，起初已有 11d = 16v，便有 10x = d。反过来，10x = d 也要求这个起始比例。两部类若继续维持各自的资本构成，资本总额便各增十分之一。

到第 508 页末，原文已明说将分数取整（Abrundung der Brüche）。取整前 11 × 1936 正好等于 16 × 1331。后面两行分别用 2129 和 1464、2342 和 1610，按相同次序交叉相乘，前一对少五，后一对多二。把取整后的数重新代回精确的比例式，会把表的记数办法带进对积累的判断。

## 耗用、预付与地租

[第三卷第 168 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band25.pdf#page=168>)用一百固定资本，周转期内只耗用十，另有四百流动资本。平均利润按预付的五百算，十个百分点是五十，合成本四百一十得四百六十。[第 175 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band25.pdf#page=175>)写 k + kp′，就近的例子以三百、百分之十五算出三百四十五。[profitBase](checks/MarxStudy.lean#L50) 把同一时期的利润率用正整数个百分点表示。用成本代替预付额来乘，算出的价格会相同，当且仅当两个基数相同。照前一例的成本去乘，只得四百五十一。

[第 655 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band25.pdf#page=655>)按九十的成本、百分之十五算出用瀑布的厂的个别生产价格一百零三镑半。一般生产价格一百一十五，两者差十一镑半。[第 659 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band25.pdf#page=659>)让厂主付十镑租，把成本写成一百，租后利润为十五。[waterfallBases](checks/MarxStudy.lean#L60) 用半镑计数，售价为 230，未计租的成本为 180。要在连租的支出上赚百分之十五，租额解为二十个半镑。若先给原成本算百分之十五，剩下的是二十三个半镑。相差的一镑半，恰是十镑按百分之十五计的利润。
