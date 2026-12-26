# 康德的版本异文、转录与推理条件　·　KrV

[校记与原典位置](../Kant-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/KrV.lean)

## S1

`Recheck.KrV.predictionWithoutSeeing`　[Lean 声明与证明](../checks/KrV.lean#L17) · [原条 0014](../entries/01-KrV.md#0014)

预见倒塌可依赖经验，同时每个观察叶都与本次倒塌这个命题有真值上的分别。

**范围**　失去支撑和经验规则各有一个可与结论区分的情形。检验追到每一片观察叶，未要求整组前提不蕴涵结论。

~~~text
∃ (t : PhilosophyLean.KantCritiques.KrV.Ground (true, true) (fun (x : Bool × Bool → Prop) => False) fun (b : Bool × Bool) => b.snd = true), ¬t.Direct ∧ ¬t.Independent ∧ Recheck.KrV.avoids (fun (b : Bool × Bool) => b.snd = true) t
~~~

## S2

`Recheck.KrV.rootOnly`　[Lean 声明与证明](../checks/KrV.lean#L29) · [原条 0014](../entries/01-KrV.md#0014)

仅要求根节点是推论且证明依赖经验，仍能在叶端直接观察到同一个结论。

**范围**　沿用前一条的情形域和空许可域。把已见倒塌从叶端引入，先推回失去支撑再推出倒塌。反向条件句是专设的反例前提。

~~~text
∃ (t : PhilosophyLean.KantCritiques.KrV.Ground (true, true) (fun (x : Bool × Bool → Prop) => False) fun (b : Bool × Bool) => b.snd = true), ¬t.Direct ∧ ¬t.Independent ∧ ¬Recheck.KrV.avoids (fun (b : Bool × Bool) => b.snd = true) t
~~~

## S3

`Recheck.KrV.reachesIntuition`　[Lean 声明与证明](../checks/KrV.lean#L44) · [原条 0033](../entries/01-KrV.md#0033)

从尚未指定终点的一般思维项开始，若每项已是直观或能沿中介到达等级更低的项，就有一条长度不超过起点等级的路径通向直观。

**范围**　把自然数等级的下降和不会停在非直观上两项明列。这里给出一条可行路径，未断言任意绕道也终止。

~~~text
∀ {X : Type} (immediate : X → Prop) (link : X → X → Prop) (rank : X → Nat), (∀ (x : X), immediate x ∨ ∃ (y : X), link x y ∧ rank y < rank x) → ∀ (x : X), ∃ (n : Nat), ∃ (y : X), n ≤ rank x ∧ PhilosophyLean.KantCritiques.KrV.Steps link x n y ∧ immediate y
~~~

## S4

`Recheck.KrV.endlesslyMediated`　[Lean 声明与证明](../checks/KrV.lean#L69) · [原条 0033](../entries/01-KrV.md#0033)

若只给每一中介都另有所指，整条路可以处处可续却始终碰不到直观。

**范围**　用自然数后继作反例。若容许的路径另有终止理由，必须另行说明。

~~~text
∃ (link : Nat → Nat → Prop), ∃ (immediate : Nat → Prop), (∀ (x : Nat), ∃ (y : Nat), link x y) ∧ (∃ (y : Nat), immediate y) ∧ ¬∃ (n : Nat), ∃ (y : Nat), PhilosophyLean.KantCritiques.KrV.Steps link 1 n y ∧ immediate y
~~~

## S5

`Recheck.KrV.fourthTerm`　[Lean 声明与证明](../checks/KrV.lean#L81) · [原条 0160](../entries/01-KrV.md#0160)

按学院版的给三求四，若第一项为正且能整除中间两项之积，交叉乘积式给出唯一自然数第四项。

**范围**　整除使第四项留在自然数内。若用比值读法，还要检查分母。纸本给二求三的连比例是其中一例。

~~~text
∀ (a b c : Nat), 0 < a → a ∣ b * c → ∃ (d : Nat), a * d = b * c ∧ ∀ (e : Nat), a * e = b * c → e = d
~~~

## S6

`Recheck.KrV.sunlight`　[Lean 声明与证明](../checks/KrV.lean#L90) · [原条 0297](../entries/01-KrV.md#0297)

给出日照和材料名称，尚可有两套各自单值的反应规则。一套使蜡熔、泥硬，另一套给蜡不同的结果，故仅凭蜡受照判不定蜡会熔。

**范围**　方向从已知受照与材料到将来的变化。反应规律尚未作为已知项，第二套仅是逻辑替代，未主张符合实测。

~~~text
∃ (law : Bool → Recheck.KrV.Material → Recheck.KrV.Change), law true Recheck.KrV.Material.wax = Recheck.KrV.Change.melts ∧ law true Recheck.KrV.Material.clay = Recheck.KrV.Change.hardens ∧ law false Recheck.KrV.Material.wax ≠ Recheck.KrV.Change.melts ∧ ¬PhilosophyLean.KantCritiques.KrV.APath1781.FormCriterion (fun (x : Bool) => (true, Recheck.KrV.Material.wax)) fun (w : Bool) => law w Recheck.KrV.Material.wax = Recheck.KrV.Change.melts
~~~

## S7

`Recheck.KrV.awareBelief`　[Lean 声明与证明](../checks/KrV.lean#L103) · [原条 0306](../entries/01-KrV.md#0306)

若意识到客观不足就确有不足，那么加强后的信恰好要求主观充分并自知客观不足。反过来，凡简式信都达到加强式，当且仅当主观充分时客观不足就能被意识到。

**范围**　自知的可靠性与能否觉察分开假定，避免把信者的自我判断悄悄当成客观状况。

~~~text
∀ (s o a : Prop), (a → ¬o) → (PhilosophyLean.KantCritiques.KrV.CriticalUse.acknowledged s o a ↔ s ∧ a) ∧ (PhilosophyLean.KantCritiques.KrV.Faith s o → PhilosophyLean.KantCritiques.KrV.CriticalUse.acknowledged s o a ↔ s → ¬o → a)
~~~

## S8

`Recheck.KrV.mistakenAssessment`　[Lean 声明与证明](../checks/KrV.lean#L110) · [原条 0306](../entries/01-KrV.md#0306)

若只按主体是否自认根据不足来分类，即使主观充分且自认不足，也还容许根据其实充分。

**范围**　这个例子只比较两种读取“看作”的方式。若要求自我判断可靠，上一项便说明怎样回到加强式。

~~~text
∃ (s : Prop), ∃ (o : Prop), ∃ (a : Prop), (s ∧ a) ∧ PhilosophyLean.KantCritiques.KrV.Knowledge s o ∧ ¬PhilosophyLean.KantCritiques.KrV.CriticalUse.acknowledged s o a
~~~

## S9

`Recheck.KrV.replayCounter`　[Lean 声明与证明](../checks/KrV.lean#L115) · [原条 0123](../entries/01-KrV.md#0123)

即使没有保留任何中间的计数记录，给出规则、已走步数和总步数，仍可重建任一前段并继续到相同的末态。

**范围**　把读取旧值和从零重算写成同一操作的两支，证明两支一致所需的条件是每个实际保存的值都正确。未解释人怎样记住已走的步数。

~~~text
∀ (n : Nat) (saved : Nat → Option (Nat × Nat)), (∀ (i : Nat) (v : Nat × Nat), saved i = some v → v = PhilosophyLean.KantCritiques.KrV.APath1781.countFrom (0, 0) i) → ∀ (i : Nat), i ≤ n → PhilosophyLean.KantCritiques.KrV.APath1781.countFrom ((saved i).getD (PhilosophyLean.KantCritiques.KrV.APath1781.countFrom (0, 0) i)) (n - i) = PhilosophyLean.KantCritiques.KrV.APath1781.countFrom (0, 0) n
~~~

## S10

`Recheck.KrV.allMediations`　[Lean 声明与证明](../checks/KrV.lean#L129) · [原条 0033](../entries/01-KrV.md#0033)

若所有中介都降低自然数等级，且任何没有后继的项都是直观，则每条既有中介链都不长于起点等级，停住时必达直观。

**范围**　检验任一给定路径。与前一个存在结论相比，等级下降在这里适用于所有边。

~~~text
∀ {X : Type} (immediate : X → Prop) (link : X → X → Prop) (rank : X → Nat), (∀ (x y : X), link x y → rank y < rank x) → (∀ (y : X), (∀ (z : X), ¬link y z) → immediate y) → ∀ {x y : X} {n : Nat}, PhilosophyLean.KantCritiques.KrV.Steps link x n y → n + rank y ≤ rank x ∧ ((∀ (z : X), ¬link y z) → immediate y)
~~~

## S11

`Recheck.KrV.regroup`　[Lean 声明与证明](../checks/KrV.lean#L142) · [原条 0145](../entries/01-KrV.md#0145)

逐一加单位的计数法若起初和末尾的零头都不满十，它给出某个末态，恰当总量等于初量加步数。

**范围**　把十个一归作一十。这里还用到了零头范围可保证同量的表示唯一。

~~~text
∀ (p q : Nat × Nat), p.snd < 10 → q.snd < 10 → ∀ (n : Nat), PhilosophyLean.KantCritiques.KrV.APath1781.countFrom p n = q ↔ PhilosophyLean.KantCritiques.KrV.APath1781.amount q = PhilosophyLean.KantCritiques.KrV.APath1781.amount p + n
~~~

## S12

`Recheck.KrV.twoSizes`　[Lean 声明与证明](../checks/KrV.lean#L153) · [原条 0145](../entries/01-KrV.md#0145)

同一计数法既给出七加五得十二，也给出弗雷格所举十三万五千六百六十四加三万七千八百六十三得十七万三千五百二十七。

**范围**　前一式见 B15–16，后一式见《算术基础》第 6 页。运算可统一，证明根据属于哪一类仍须分别讨论。

~~~text
PhilosophyLean.KantCritiques.KrV.APath1781.countFrom (0, 7) 5 = (1, 2) ∧ PhilosophyLean.KantCritiques.KrV.APath1781.countFrom (13566, 4) 37863 = (17352, 7)
~~~

## S13

`Recheck.KrV.repeatedMark`　[Lean 声明与证明](../checks/KrV.lean#L163)

可在两个记号上取关系 r，使假在真之下。凡在假之上的 d，都有 c 使假在 c 之下且 c 在 d 之下。从真出发任意有限步的下降都能做出，假和真之间却找不出异于真的中间记号。

**范围**　没有要求关系非对称，故同一个正记号可以重复充作中间项。

~~~text
∃ (r : Bool → Bool → Prop), r false true ∧ (∀ (d : Bool), r false d → ∃ (c : Bool), r false c ∧ r c d) ∧ (∀ (n : Nat), PhilosophyLean.KantCritiques.KrV.Principles1781.Descent r false true n) ∧ ¬∃ (c : Bool), r false c ∧ r c true ∧ c ≠ true
~~~

## S14

`Recheck.KrV.distinctDegrees`　[Lean 声明与证明](../checks/KrV.lean#L176)

设强弱关系传递且非对称，每个在零以上的度之下还有零以上的度。任给正度 d 和自然数 n，就有以 d 为第 0 项的序列，到第 n 项为止全为正。其中任一较晚项都严格弱于较早项，且两者不同。

**范围**　每给 n 构造一段，约束只到第 n 项。

~~~text
∀ {D : Type} (r : D → D → Prop) (z : D), (∀ (a b c : D), r a b → r b c → r a c) → (∀ (a b : D), r a b → ¬r b a) → (∀ (d : D), r z d → ∃ (c : D), r z c ∧ r c d) → ∀ (n : Nat) (d : D), r z d → ∃ (f : Nat → D), f 0 = d ∧ (∀ (i : Nat), i ≤ n → r z (f i)) ∧ ∀ (i j : Nat), i < j → j ≤ n → r (f j) (f i) ∧ f i ≠ f j
~~~

## S15

`Recheck.KrV.oneEarlierMatch`　[Lean 声明与证明](../checks/KrV.lean#L216)

若在每个假定的世界开端都能找到一个条件相同的更早时刻，而每个开端又都有依据该条件足以保证世界在场的根据，则世界没有开端。

**范围**　只需在假定开端之前找到一个相同条件。开端的定义已排除更早时刻有世界。

~~~text
∀ {T K : Type} (prior : T → T → Prop) (world : T → Prop) (c : T → K), (∀ (t : T), PhilosophyLean.KantCritiques.KrV.FirstConflict.Begins prior world t → ∃ (u : T), prior u t ∧ c t = c u) → (∀ (t : T), PhilosophyLean.KantCritiques.KrV.FirstConflict.Begins prior world t → PhilosophyLean.KantCritiques.KrV.Analogies1781.HasGround c world t) → ¬∃ (t : T), PhilosophyLean.KantCritiques.KrV.FirstConflict.Begins prior world t
~~~

## S16

`Recheck.KrV.emptyPrefix`　[Lean 声明与证明](../checks/KrV.lean#L227)

设任两时刻相等或有先后，且先后关系传递。给定世界的开端 b，b 的条件同任一更早时刻相同，恰在每个此前没有世界的时刻 t 都同任一早于 t 的时刻条件相同时成立。

**范围**　这里的“此前”均按给定先后关系判断，比较端点时包括开端本身。

~~~text
∀ {T K : Type} (prior : T → T → Prop) (world : T → Prop) (c : T → K), (∀ (x y : T), x = y ∨ prior x y ∨ prior y x) → (∀ (x y z : T), prior x y → prior y z → prior x z) → ∀ (b : T), PhilosophyLean.KantCritiques.KrV.FirstConflict.Begins prior world b → ((∀ (u : T), prior u b → c b = c u) ↔ ∀ (u t : T), prior u t → (∀ (v : T), prior v t → ¬world v) → c t = c u)
~~~
