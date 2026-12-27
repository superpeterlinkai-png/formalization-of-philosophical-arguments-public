# 麦克法兰　预言中的历史、身高的门槛与说话的人　·　MacFarlaneStudy

[校记与原典位置](../MacFarlaneStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/MacFarlaneStudy.lean)

## S1

`Recheck.MacFarlaneStudy.comparable`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L12)

使用处范围 u 与评估处范围 a 按选域规则所得恰是两者的交，当且仅当 a 包含于 u 或 u 包含于 a。

**范围**　a 严格缩小时取 a，其余取 u。两域不可按包含比较时，这与逐点取交有差别。

~~~text
∀ {W : Type} (u a : W → Prop), (∀ (w : W), PhilosophyLean.Assessment.horizons u a w ↔ u w ∧ a w) ↔ (∀ (w : W), a w → u w) ∨ ∀ (w : W), u w → a w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (u a : W → Prop), Iff (∀ (w : W), Iff (@PhilosophyLean.Assessment.horizons W u a w) (And (u w) (a w))) (Or (∀ (w : W), a w → u w) (∀ (w : W), u w → a w))
~~~

</details>

## S2

`Recheck.MacFarlaneStudy.commonHistory`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L37)

若存在一条历史，既与 x 至时刻 s 为止的记录相同，又与 y 至时刻 t 为止的记录相同，那么每条历史进入选出的范围，恰好都以满足这两项要求为条件。

**范围**　两个时刻可以比较。借共同历史，较长记录在较短记录以内的部分可以对齐。

~~~text
∀ {W X : Type} (trace : W → Nat → X) (s t : Nat) (x y : W), (∃ (z : W), PhilosophyLean.Assessment.Applications.access trace s x z ∧ PhilosophyLean.Assessment.Applications.access trace t y z) → ∀ (w : W), PhilosophyLean.Assessment.horizons (PhilosophyLean.Assessment.Applications.access trace s x) (PhilosophyLean.Assessment.Applications.access trace t y) w ↔ PhilosophyLean.Assessment.Applications.access trace s x w ∧ PhilosophyLean.Assessment.Applications.access trace t y w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W X : Type} (trace : W → Nat → X) (s t : Nat) (x y : W), (@Exists W fun (z : W) => And (@PhilosophyLean.Assessment.Applications.access W X trace s x z) (@PhilosophyLean.Assessment.Applications.access W X trace t y z)) → ∀ (w : W), Iff (@PhilosophyLean.Assessment.horizons W (@PhilosophyLean.Assessment.Applications.access W X trace s x) (@PhilosophyLean.Assessment.Applications.access W X trace t y) w) (And (@PhilosophyLean.Assessment.Applications.access W X trace s x w) (@PhilosophyLean.Assessment.Applications.access W X trace t y w))
~~~

</details>

## S3

`Recheck.MacFarlaneStudy.beforeMeasurement`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L61)

身高 h 在原范围内且达到所有门槛，恰当 h 为 195。h 能配到某道合格门槛恰当它在 190 至 195 之间。门槛 t 能配到某个合格身高恰当它在 185 至 195 之间。

**范围**　范围含端点，按整数厘米计算。「高」容许恰好达到门槛。

~~~text
∀ (h t : Nat), (Recheck.MacFarlaneStudy.everyReading h ↔ h = 195) ∧ ((∃ (r : Nat), Recheck.MacFarlaneStudy.together h r) ↔ Recheck.MacFarlaneStudy.height h) ∧ ((∃ (x : Nat), Recheck.MacFarlaneStudy.together x t) ↔ Recheck.MacFarlaneStudy.threshold t)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (h t : Nat), And (Iff (Recheck.MacFarlaneStudy.everyReading h) (@Eq Nat h 195)) (And (Iff (@Exists Nat fun (r : Nat) => Recheck.MacFarlaneStudy.together h r) (Recheck.MacFarlaneStudy.height h)) (Iff (@Exists Nat fun (x : Nat) => Recheck.MacFarlaneStudy.together x t) (Recheck.MacFarlaneStudy.threshold t)))
~~~

</details>

## S4

`Recheck.MacFarlaneStudy.afterMeasurement`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L75)

测得 m 在 190 至 195 之间，则可与 m 配对的门槛恰为 185 至 m。按两边各自可能的值任意重新组合，对每个门槛都与原配对判定相同，当且仅当 m=195。若把门槛定为 194，可配的身高恰为 194 至 195。

**范围**　配对记着门槛不高于实际身高。任取两项重新组合就略去了这层限制。

~~~text
∀ (m : Nat), Recheck.MacFarlaneStudy.height m → (∀ (t : Nat), Recheck.MacFarlaneStudy.together m t ↔ 185 ≤ t ∧ t ≤ m) ∧ ((∀ (t : Nat), Recheck.MacFarlaneStudy.recombine m t ↔ Recheck.MacFarlaneStudy.together m t) ↔ m = 195) ∧ ∀ (h : Nat), Recheck.MacFarlaneStudy.together h 194 ↔ 194 ≤ h ∧ h ≤ 195
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (m : Nat), Recheck.MacFarlaneStudy.height m → And (∀ (t : Nat), Iff (Recheck.MacFarlaneStudy.together m t) (And (@LE.le Nat instLENat 185 t) (@LE.le Nat instLENat t m))) (And (Iff (∀ (t : Nat), Iff (Recheck.MacFarlaneStudy.recombine m t) (Recheck.MacFarlaneStudy.together m t)) (@Eq Nat m 195)) (∀ (h : Nat), Iff (Recheck.MacFarlaneStudy.together h 194) (And (@LE.le Nat instLENat 194 h) (@LE.le Nat instLENat h 195))))
~~~

</details>

## S5

`Recheck.MacFarlaneStudy.measured193`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L93)

身高 193 未达到所有门槛，能配到的门槛恰为 185 至 193。分别从原有搭配中抽身高和门槛再组合，能得到 (193,195)，这一对在原搭配中却不成立。

**范围**　身高 193 和门槛 195 各在某一可行组合中出现过，见证可以不同。

~~~text
¬Recheck.MacFarlaneStudy.everyReading 193 ∧ (∀ (t : Nat), Recheck.MacFarlaneStudy.together 193 t ↔ 185 ≤ t ∧ t ≤ 193) ∧ Recheck.MacFarlaneStudy.recombine 193 195 ∧ ¬Recheck.MacFarlaneStudy.together 193 195
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Not (Recheck.MacFarlaneStudy.everyReading 193)) (And (∀ (t : Nat), Iff (Recheck.MacFarlaneStudy.together 193 t) (And (@LE.le Nat instLENat 185 t) (@LE.le Nat instLENat t 193))) (And (Recheck.MacFarlaneStudy.recombine 193 195) (Not (Recheck.MacFarlaneStudy.together 193 195))))
~~~

</details>

## S6

`Recheck.MacFarlaneStudy.permittedCuts`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L116)

给一低一高两道不同门槛。从两份各留一道的计划中待选，和只用一份兼容两道的计划，逐一问可用门槛时答案完全相同。但只留低门槛的计划在前一种选项中，在后一种选项外。

**范围**　把可用门槛列在一起，会略去它们分属哪些计划。

~~~text
∀ (lo hi : Nat), lo < hi → (∀ (t : Nat), Recheck.MacFarlaneStudy.available (Recheck.MacFarlaneStudy.undecided lo hi) t ↔ Recheck.MacFarlaneStudy.available (Recheck.MacFarlaneStudy.indifferent lo hi) t) ∧ Recheck.MacFarlaneStudy.undecided lo hi (Recheck.MacFarlaneStudy.precise lo) ∧ ¬Recheck.MacFarlaneStudy.indifferent lo hi (Recheck.MacFarlaneStudy.precise lo)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (lo hi : Nat), @LT.lt Nat instLTNat lo hi → And (∀ (t : Nat), Iff (Recheck.MacFarlaneStudy.available (Recheck.MacFarlaneStudy.undecided lo hi) t) (Recheck.MacFarlaneStudy.available (Recheck.MacFarlaneStudy.indifferent lo hi) t)) (And (Recheck.MacFarlaneStudy.undecided lo hi (Recheck.MacFarlaneStudy.precise lo)) (Not (Recheck.MacFarlaneStudy.indifferent lo hi (Recheck.MacFarlaneStudy.precise lo))))
~~~

</details>

## S7

`Recheck.MacFarlaneStudy.levelOfChoice`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L134)

若身高达到低门槛而未达高门槛，两份各留一道的计划没有共同的肯定，也没有共同的否定，但每份都能肯定或否定。只用一份兼容两道的计划，连这个析取也不获接受。

**范围**　每份计划须对它容许的所有门槛判断，同一个析取要在该计划内检验。

~~~text
∀ (lo h hi : Nat), lo ≤ h → h < hi → ¬Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.undecided lo hi) (Recheck.MacFarlaneStudy.positive h) ∧ ¬Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.undecided lo hi) (Recheck.MacFarlaneStudy.negative h) ∧ (Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.undecided lo hi) fun (p : Recheck.MacFarlaneStudy.Plan) => Recheck.MacFarlaneStudy.positive h p ∨ Recheck.MacFarlaneStudy.negative h p) ∧ ¬Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.indifferent lo hi) fun (p : Recheck.MacFarlaneStudy.Plan) => Recheck.MacFarlaneStudy.positive h p ∨ Recheck.MacFarlaneStudy.negative h p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (lo h hi : Nat), @LE.le Nat instLENat lo h → @LT.lt Nat instLTNat h hi → And (Not (Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.undecided lo hi) (Recheck.MacFarlaneStudy.positive h))) (And (Not (Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.undecided lo hi) (Recheck.MacFarlaneStudy.negative h))) (And (Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.undecided lo hi) fun (p : Recheck.MacFarlaneStudy.Plan) => Or (Recheck.MacFarlaneStudy.positive h p) (Recheck.MacFarlaneStudy.negative h p)) (Not (Recheck.MacFarlaneStudy.accepts (Recheck.MacFarlaneStudy.indifferent lo hi) fun (p : Recheck.MacFarlaneStudy.Plan) => Or (Recheck.MacFarlaneStudy.positive h p) (Recheck.MacFarlaneStudy.negative h p)))))
~~~

</details>

## S8

`Recheck.MacFarlaneStudy.sixFeet`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L151)

只容许把门槛定为 73 英寸的精确计划时，身高 72 英寸获否定，未获肯定。

**范围**　以六英尺换成 72 英寸，按给定计划逐项检验。

~~~text
let g := fun (p : Recheck.MacFarlaneStudy.Plan) => p = Recheck.MacFarlaneStudy.precise 73; Recheck.MacFarlaneStudy.accepts g (Recheck.MacFarlaneStudy.negative 72) ∧ ¬Recheck.MacFarlaneStudy.accepts g (Recheck.MacFarlaneStudy.positive 72)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let g := fun (p : Recheck.MacFarlaneStudy.Plan) => @Eq Recheck.MacFarlaneStudy.Plan p (Recheck.MacFarlaneStudy.precise 73); And (Recheck.MacFarlaneStudy.accepts g (Recheck.MacFarlaneStudy.negative 72)) (Not (Recheck.MacFarlaneStudy.accepts g (Recheck.MacFarlaneStudy.positive 72)))
~~~

</details>

## S9

`Recheck.MacFarlaneStudy.nextRoom`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L170)

令 w 为隔壁说话人，v 为「那位」的赋值。嘉宝或安斯康姆这个条件有可取的赋值。v=w 且 v 满足该条件，恰余两对同名搭配。存在合条件且等于 w 的赋值当且仅当 w 本身合条件。另有合条件且异于考克斯的赋值。

**范围**　两对分别是嘉宝与嘉宝、安斯康姆与安斯康姆。理解指示要求赋值与说话人相同。

~~~text
∀ (w v : Recheck.MacFarlaneStudy.Person), (∃ (a : Recheck.MacFarlaneStudy.Person), Recheck.MacFarlaneStudy.eitherName a) ∧ (v = w ∧ Recheck.MacFarlaneStudy.eitherName v ↔ w = Recheck.MacFarlaneStudy.Person.gabor ∧ v = Recheck.MacFarlaneStudy.Person.gabor ∨ w = Recheck.MacFarlaneStudy.Person.anscombe ∧ v = Recheck.MacFarlaneStudy.Person.anscombe) ∧ ((∃ (a : Recheck.MacFarlaneStudy.Person), a = w ∧ Recheck.MacFarlaneStudy.eitherName a) ↔ Recheck.MacFarlaneStudy.eitherName w) ∧ ∃ (a : Recheck.MacFarlaneStudy.Person), Recheck.MacFarlaneStudy.Person.cox ≠ a ∧ Recheck.MacFarlaneStudy.eitherName a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (w v : Recheck.MacFarlaneStudy.Person), And (@Exists Recheck.MacFarlaneStudy.Person fun (a : Recheck.MacFarlaneStudy.Person) => Recheck.MacFarlaneStudy.eitherName a) (And (Iff (And (@Eq Recheck.MacFarlaneStudy.Person v w) (Recheck.MacFarlaneStudy.eitherName v)) (Or (And (@Eq Recheck.MacFarlaneStudy.Person w Recheck.MacFarlaneStudy.Person.gabor) (@Eq Recheck.MacFarlaneStudy.Person v Recheck.MacFarlaneStudy.Person.gabor)) (And (@Eq Recheck.MacFarlaneStudy.Person w Recheck.MacFarlaneStudy.Person.anscombe) (@Eq Recheck.MacFarlaneStudy.Person v Recheck.MacFarlaneStudy.Person.anscombe)))) (And (Iff (@Exists Recheck.MacFarlaneStudy.Person fun (a : Recheck.MacFarlaneStudy.Person) => And (@Eq Recheck.MacFarlaneStudy.Person a w) (Recheck.MacFarlaneStudy.eitherName a)) (Recheck.MacFarlaneStudy.eitherName w)) (@Exists Recheck.MacFarlaneStudy.Person fun (a : Recheck.MacFarlaneStudy.Person) => And (@Ne Recheck.MacFarlaneStudy.Person Recheck.MacFarlaneStudy.Person.cox a) (Recheck.MacFarlaneStudy.eitherName a))))
~~~

</details>

## S10

`Recheck.MacFarlaneStudy.stakes`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L183)

在 n 份中有 x 份赢且 x≤n。赢额乘 x 大于、等于、小于输额乘余下份数，分别当且仅当赢输两额之和乘 x 大于、等于、小于输额乘 n。

**范围**　用交叉相乘比较总额。要再读作每份的期望，须取 n 为正。

~~~text
∀ (gain loss x n : Nat), x ≤ n → (gain * x > loss * (n - x) ↔ loss * n < (gain + loss) * x) ∧ (gain * x = loss * (n - x) ↔ loss * n = (gain + loss) * x) ∧ (gain * x < loss * (n - x) ↔ (gain + loss) * x < loss * n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (gain loss x n : Nat), @LE.le Nat instLENat x n → And (Iff (@GT.gt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) gain x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) loss (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n x))) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) loss n) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) gain loss) x))) (And (Iff (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) gain x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) loss (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n x))) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) loss n) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) gain loss) x))) (Iff (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) gain x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) loss (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n x))) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) gain loss) x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) loss n))))
~~~

</details>

## S11

`Recheck.MacFarlaneStudy.familyScale`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L193)

给定 x≤n，赢一输一百时，总赢额超过总输额恰当 101x\>100n，打平恰当 101x=100n。若 100x≤99n，则把金额换算为美分后，总赢额再加 n 美分仍不超过总输额。

**范围**　n 为正且各份等权时，临界赢面是 100/101。最后一项在赢面不超过 0.99 时给出每份至少一美分的期望净损失。

~~~text
∀ (x n : Nat), x ≤ n → (x > 100 * (n - x) ↔ 100 * n < 101 * x) ∧ (x = 100 * (n - x) ↔ 100 * n = 101 * x) ∧ (100 * x ≤ 99 * n → 100 * x + n ≤ 100 * (100 * (n - x)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x n : Nat), @LE.le Nat instLENat x n → And (Iff (@GT.gt Nat instLTNat x (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n x))) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 n) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 101 x))) (And (Iff (@Eq Nat x (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n x))) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 n) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 101 x))) (@LE.le Nat instLENat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 99 n) → @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 x) n) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n x)))))
~~~

</details>

## S12

`Recheck.MacFarlaneStudy.aboutTheLimit`　[Lean 声明与证明](../checks/MacFarlaneStudy.lean#L200)

赢一输一百，三个算例都输一份。99 胜共 100 份时输额比赢额多 1，100 胜共 101 份时两额相等，101 胜共 102 份时赢额比输额多 1。

**范围**　三项比较的是各自整批的金额。每份期望另须除以各自的总份数。

~~~text
100 * (100 - 99) = 99 + 1 ∧ 100 * (101 - 100) = 100 ∧ 100 * (102 - 101) + 1 = 101
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 100 99)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 99 1)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 101 100)) 100) (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 102 101)) 1) 101))
~~~

</details>
