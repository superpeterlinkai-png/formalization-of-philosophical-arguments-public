# 马克思　再生产表的前后两年与利润的计算基数　·　MarxStudy

[校记与原典位置](../MarxStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/MarxStudy.lean)

## S1

`Recheck.MarxStudy.additions`　[Lean 声明与证明](../checks/MarxStudy.lean#L13)

设 I 的剩余价值 m=a+b+h，II 的 n=x+y+k。两种产品年额配平当且仅当 d+x=v+h+b。配平时 x 等于、大于、小于 b，分别当且仅当 d 等于、小于、大于 v+h。

**范围**　x 是 II 追加的不变资本，b 是 I 追加工资。比较两笔追加额，须连同 II 原不变资本 d 与 I 原工资 v、资本家消费 h 来算。

~~~text
∀ (c v m d w n a b h x y k : Nat), m = a + b + h → n = x + y + k → (Recheck.MarxStudy.clears c v m d w n a b h x y k ↔ d + x = v + h + b) ∧ (Recheck.MarxStudy.clears c v m d w n a b h x y k → (x = b ↔ d = v + h) ∧ (b < x ↔ d < v + h) ∧ (x < b ↔ v + h < d))
~~~

## S2

`Recheck.MarxStudy.schemeB`　[Lean 声明与证明](../checks/MarxStudy.lean#L23)

按式中三组年额，配平且 II 的追加构成为 x=2y，分别当且仅当 II 的追加不变资本、追加工资、资本家消费依次为 (100,50,600)、(160,80,560)、(176,88,616)。另有 1600+50+110=1760，800+25+55=880，1760+88 不等于 2640。

**范围**　末三式核对第 507 页。880 是接用的工资总数，下一年的两笔追加工资合为 88。

~~~text
∀ (x y k : Nat), (Recheck.MarxStudy.clears 4000 1000 1000 1500 750 750 400 100 500 x y k ∧ x = 2 * y ↔ x = 100 ∧ y = 50 ∧ k = 600) ∧ (Recheck.MarxStudy.clears 4400 1100 1100 1600 800 800 440 110 550 x y k ∧ x = 2 * y ↔ x = 160 ∧ y = 80 ∧ k = 560) ∧ (Recheck.MarxStudy.clears 4840 1210 1210 1760 880 880 484 121 605 x y k ∧ x = 2 * y ↔ x = 176 ∧ y = 88 ∧ k = 616) ∧ 1600 + 50 + 110 = 1760 ∧ 800 + 25 + 55 = 880 ∧ 1760 + 88 ≠ 2640
~~~

## S3

`Recheck.MarxStudy.feasible`　[Lean 声明与证明](../checks/MarxStudy.lean#L36)

若 m=a+b+h，给定 II 的追加工资 y 和资本家最低消费 r，可以选 x、k 使两种产品配平且 k 至少为 r，当且仅当 d 不超过 v+h+b，且 v+h+b+y+r 不超过 d+n。

**范围**　金额取非负整数。II 的追加构成在此放开，仍须留足规定消费额。

~~~text
∀ (c v m d w n a b h y reserve : Nat), m = a + b + h → ((∃ (x : Nat), ∃ (k : Nat), Recheck.MarxStudy.clears c v m d w n a b h x y k ∧ reserve ≤ k) ↔ d ≤ v + h + b ∧ v + h + b + y + reserve ≤ d + n)
~~~

## S4

`Recheck.MarxStudy.profitBase`　[Lean 声明与证明](../checks/MarxStudy.lean#L50)

给定同一正利润率，把利润加回耗用成本，按预付资本计算和按耗用成本计算得到同一价格，当且仅当两个基数相等。成本 410、预付 500、利润率 10% 时，前者是 460，后者是 451。

**范围**　式中各价格乘以 100，使用同一期间的百分率。

~~~text
∀ (cost advance rate : Nat), 0 < rate → (100 * cost + rate * advance = 100 * cost + rate * cost ↔ advance = cost) ∧ 100 * 410 + 10 * 500 = 100 * 460 ∧ 100 * 410 + 10 * 410 = 100 * 451
~~~

## S5

`Recheck.MarxStudy.waterfallBases`　[Lean 声明与证明](../checks/MarxStudy.lean#L60)

以半镑为单位，售价 230、个别成本 180、平均利润率 15%。若把租金也纳入计利基数，配出售价恰须租金 20。若只对 180 计利，恰须租金 23。180 加利润得 207，再加 23 得 230，20 与 23 不等。

**范围**　瀑布例同章两处计算对租金的处理有别，金额需按同一单位比较。

~~~text
∀ (r : Nat), (100 * 230 = 100 * (180 + r) + 15 * (180 + r) ↔ r = 20) ∧ (100 * 230 = 100 * (180 + r) + 15 * 180 ↔ r = 23) ∧ 100 * 207 = 115 * 180 ∧ 207 + 23 = 230 ∧ 20 ≠ 23
~~~

## S6

`Recheck.MarxStudy.nextProportion`　[Lean 声明与证明](../checks/MarxStudy.lean#L70)

若 m=v、h=a+b、a=4b 且两部类配平，则 10b=v，11(d+x)=16(v+b)，并且 10x=d 当且仅当 11d=16v。在这个起始比例下，若再有 c=4v、d=2w、x=2y，则 10(a+b)=c+v，10(x+y)=d+w。

**范围**　前两式先由 I 的分配和交换额得到。两部类资本总额各增一成还用到原资本和追加资本的构成。

~~~text
∀ (c v m d w n a b h x y k : Nat), m = v → h = a + b → a = 4 * b → Recheck.MarxStudy.clears c v m d w n a b h x y k → 10 * b = v ∧ 11 * (d + x) = 16 * (v + b) ∧ (10 * x = d ↔ 11 * d = 16 * v) ∧ (11 * d = 16 * v → c = 4 * v → d = 2 * w → x = 2 * y → 10 * (a + b) = c + v ∧ 10 * (x + y) = d + w)
~~~

## S7

`Recheck.MarxStudy.growthBases`　[Lean 声明与证明](../checks/MarxStudy.lean#L83)

第一轮 I 在 5000 上加 500，恰为一成，II 在 2250 上加 150，不足一成。第二轮 550 比 5500、240 比 2400 都是一成。追加额的前后比有 240/150 大于 550/500，264/240 等于 605/550。以 11d 和 16v 对比，(1936,1331) 相等，(2129,1464) 前项少 5，(2342,1610) 前项多 2。

**范围**　前后两年追加额的比较和按期初资本计算的增长率各有分母。末两组是取整以后的数。

~~~text
10 * 500 = 5000 ∧ 10 * 150 < 2250 ∧ 10 * 550 = 5500 ∧ 10 * 240 = 2400 ∧ 240 * 500 > 550 * 150 ∧ 264 * 550 = 605 * 240 ∧ 11 * 1936 = 16 * 1331 ∧ 11 * 2129 + 5 = 16 * 1464 ∧ 11 * 2342 = 16 * 1610 + 2
~~~
