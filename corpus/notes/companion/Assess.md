# 麦克法兰的评估语境、撤回与态度内容　·　Assess

[校记与原典位置](../Assess.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Assess.lean)

## S1

`Recheck.Assess.Raisins.noSharedReport`　[Lean 声明与证明](../checks/Assess.lean#L27)

a 尚容许 b 不喜欢的情形，b 也尚容许 a 不喜欢的情形。于是「a 喜欢」「b 喜欢」「两人都喜欢」这三项中，没有一项是二人各自都相信的。

**范围**　每一方只须留有一个反例，两种情形可以不同。这里把相信 p 读成 p 在自己未排除的所有情形中成立。

~~~text
∀ {A W : Type} (live : A → W → Prop) (a b : A) (likes : W → A → Prop), (∃ (w : W), live a w ∧ ¬likes w b) → (∃ (w : W), live b w ∧ ¬likes w a) → (¬Recheck.Assess.Raisins.share live a b fun (w : W) => likes w a) ∧ (¬Recheck.Assess.Raisins.share live a b fun (w : W) => likes w b) ∧ ¬Recheck.Assess.Raisins.share live a b fun (w : W) => likes w a ∧ likes w b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A W : Type} (live : A → W → Prop) (a b : A) (likes : W → A → Prop), (@Exists W fun (w : W) => And (live a w) (Not (likes w b))) → (@Exists W fun (w : W) => And (live b w) (Not (likes w a))) → And (Not (@Recheck.Assess.Raisins.share A W live a b fun (w : W) => likes w a)) (And (Not (@Recheck.Assess.Raisins.share A W live a b fun (w : W) => likes w b)) (Not (@Recheck.Assess.Raisins.share A W live a b fun (w : W) => And (likes w a) (likes w b))))
~~~

</details>

## S2

`Recheck.Assess.Raisins.openBothWays`　[Lean 声明与证明](../checks/Assess.lean#L41)

两人各自只保留自己喜欢的情形。任取其中不同的 a、b，a 相信自己喜欢，既不相信 b 喜欢也不相信 b 不喜欢。有一种双方都保留的情形使二人都喜欢。

**范围**　最后一项给出相容的情形。要断定二人实际上都喜欢还得指定实际情形。

~~~text
∀ (a b : Bool), a ≠ b → (Recheck.Assess.Raisins.believes Recheck.Assess.Raisins.live a fun (v : Bool → Prop) => v a) ∧ (¬Recheck.Assess.Raisins.believes Recheck.Assess.Raisins.live a fun (v : Bool → Prop) => v b) ∧ (¬Recheck.Assess.Raisins.believes Recheck.Assess.Raisins.live a fun (v : Bool → Prop) => ¬v b) ∧ ∃ (v : Bool → Prop), Recheck.Assess.Raisins.live a v ∧ Recheck.Assess.Raisins.live b v ∧ v a ∧ v b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b : Bool), @Ne Bool a b → And (@Recheck.Assess.Raisins.believes Bool (Bool → Prop) Recheck.Assess.Raisins.live a fun (v : Bool → Prop) => v a) (And (Not (@Recheck.Assess.Raisins.believes Bool (Bool → Prop) Recheck.Assess.Raisins.live a fun (v : Bool → Prop) => v b)) (And (Not (@Recheck.Assess.Raisins.believes Bool (Bool → Prop) Recheck.Assess.Raisins.live a fun (v : Bool → Prop) => Not (v b))) (@Exists (Bool → Prop) fun (v : Bool → Prop) => And (Recheck.Assess.Raisins.live a v) (And (Recheck.Assess.Raisins.live b v) (And (v a) (v b))))))
~~~

</details>

## S3

`Recheck.Assess.Raisins.bothObservers`　[Lean 声明与证明](../checks/Assess.lean#L50)

任给关于口味分布的命题 p，按每人保留自己喜欢的情形来解释相信，「每人都相信 p」等价于其中两位各自相信 p。

**范围**　模型中观察者恰是两个布尔值。增加第三位时，右边须一并扩充。

~~~text
∀ (p : (Bool → Prop) → Prop), PhilosophyLean.Assessment.eachBelieves p ↔ Recheck.Assess.Raisins.share Recheck.Assess.Raisins.live true false p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : (Bool → Prop) → Prop), Iff (PhilosophyLean.Assessment.eachBelieves p) (@Recheck.Assess.Raisins.share Bool (Bool → Prop) Recheck.Assess.Raisins.live true false p)
~~~

</details>

## S4

`Recheck.Assess.Here.useAndIndex`　[Lean 声明与证明](../checks/Assess.lean#L76)

任给发言语境，固定发言世界，随求值时刻怎样移动，「我现在在这里」都真。加上实际性算子后，求值世界和时刻都可以任取。原句在所有世界、时刻都真，当且仅当说话人在发言时刻于每一世界都在发言地点。

**范围**　语境自带一次在场事实。「现在」取发言时刻，「实际上」再把世界也取回发言世界。

~~~text
∀ {A L T W : Type} {present : A → L → W → T → Prop} (u : Recheck.Assess.Here.Context present), (∀ (t : T), Recheck.Assess.Here.hereNow u u.world t) ∧ (∀ (w : W) (t : T), Recheck.Assess.Here.actuallyNow u w t) ∧ ((∀ (w : W) (t : T), Recheck.Assess.Here.hereNow u w t) ↔ ∀ (w : W), present u.speaker u.place w u.time)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A L T W : Type} {present : A → L → W → T → Prop} (u : @Recheck.Assess.Here.Context A L T W present), And (∀ (t : T), @Recheck.Assess.Here.hereNow A L T W present u (@Recheck.Assess.Here.Context.world A L T W present u) t) (And (∀ (w : W) (t : T), @Recheck.Assess.Here.actuallyNow A L T W present u w t) (Iff (∀ (w : W) (t : T), @Recheck.Assess.Here.hereNow A L T W present u w t) (∀ (w : W), present (@Recheck.Assess.Here.Context.speaker A L T W present u) (@Recheck.Assess.Here.Context.place A L T W present u) w (@Recheck.Assess.Here.Context.time A L T W present u))))
~~~

</details>

## S5

`Recheck.Assess.Here.worldShift`　[Lean 声明与证明](../checks/Assess.lean#L88)

例中只在世界 true 的 0 时在场。在此世界任一求值时刻，「我现在在这里」都真，尽管 1 时已不在场。在世界 false 的 0 时，原句假，加「实际上」的句子真。

**范围**　换求值点时仍用最初的发言语境。对时刻的恒真不能推出持续在场。

~~~text
(∀ (t : Nat), Recheck.Assess.Here.hereNow Recheck.Assess.Here.utterance true t) ∧ ¬Recheck.Assess.Here.onSite () () true 1 ∧ ¬Recheck.Assess.Here.hereNow Recheck.Assess.Here.utterance false 0 ∧ Recheck.Assess.Here.actuallyNow Recheck.Assess.Here.utterance false 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (t : Nat), @Recheck.Assess.Here.hereNow Unit Unit Nat Bool Recheck.Assess.Here.onSite Recheck.Assess.Here.utterance true t) (And (Not (Recheck.Assess.Here.onSite Unit.unit Unit.unit true 1)) (And (Not (@Recheck.Assess.Here.hereNow Unit Unit Nat Bool Recheck.Assess.Here.onSite Recheck.Assess.Here.utterance false 0)) (@Recheck.Assess.Here.actuallyNow Unit Unit Nat Bool Recheck.Assess.Here.onSite Recheck.Assess.Here.utterance false 0)))
~~~

</details>

## S6

`Recheck.Assess.Occurrences.acrossContexts`　[Lean 声明与证明](../checks/Assess.lean#L104)

任给从使用处和评估处选世界的函数，所有逐世界等值的内涵在任意两次使用各自的自评点也等值，当且仅当所有自评点选到同一世界。

**范围**　量化及于所有世界谓词，因而可以取只在某一指定世界为真的谓词来辨认所选世界。

~~~text
∀ {C W : Type} (pick : C → C → W), (∀ (p q : PhilosophyLean.Assessment.TruthNorms.Intension W), PhilosophyLean.Assessment.TruthNorms.sameIntension p q → ∀ (u v : C), Recheck.Assess.Occurrences.value pick p u u ↔ Recheck.Assess.Occurrences.value pick q v v) ↔ ∀ (u v : C), pick u u = pick v v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C W : Type} (pick : C → C → W), Iff (∀ (p q : PhilosophyLean.Assessment.TruthNorms.Intension W), @PhilosophyLean.Assessment.TruthNorms.sameIntension W p q → ∀ (u v : C), Iff (@Recheck.Assess.Occurrences.value C W pick p u u) (@Recheck.Assess.Occurrences.value C W pick q v v)) (∀ (u v : C), @Eq W (pick u u) (pick v v))
~~~

</details>

## S7

`Recheck.Assess.Occurrences.fixedUse`　[Lean 声明与证明](../checks/Assess.lean#L116)

任给选世界的方法，所有内涵都在固定使用后不随评估处改值，当且仅当每次使用 u 配任意评估处 a 所选的世界都等于 u 自评时的世界。

**范围**　允许不同的使用选到不同世界。

~~~text
∀ {C W : Type} (pick : C → C → W), (∀ (p : PhilosophyLean.Assessment.TruthNorms.Intension W), PhilosophyLean.Assessment.fixedExtension (Recheck.Assess.Occurrences.value pick p)) ↔ ∀ (u a : C), pick u u = pick u a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C W : Type} (pick : C → C → W), Iff (∀ (p : PhilosophyLean.Assessment.TruthNorms.Intension W), @PhilosophyLean.Assessment.fixedExtension C (@Recheck.Assess.Occurrences.value C W pick p)) (∀ (u a : C), @Eq W (pick u u) (pick u a))
~~~

</details>

## S8

`Recheck.Assess.Occurrences.twoTests`　[Lean 声明与证明](../checks/Assess.lean#L128)

取布尔世界，p 只在 true 真。只看使用处来选世界时，p 在 true 自评为真、在 false 自评为假，所有内涵固定使用后均不改值。按两处是否重合选世界时，p 在每个自评点都真，在使用 true、评估 false 处假，故随评估变化。

**范围**　两种选取都用同一个 p，可以分别检查自评点之间和固定一次使用后的差异。

~~~text
let useOnly := fun (u x : Bool) => u; let coincident := fun (u a : Bool) => u == a; let p := fun (x : Bool) => x = true; (Recheck.Assess.Occurrences.value useOnly p true true ∧ ¬Recheck.Assess.Occurrences.value useOnly p false false ∧ ∀ (q : PhilosophyLean.Assessment.TruthNorms.Intension Bool), PhilosophyLean.Assessment.fixedExtension (Recheck.Assess.Occurrences.value useOnly q)) ∧ (∀ (u : Bool), Recheck.Assess.Occurrences.value coincident p u u) ∧ ¬Recheck.Assess.Occurrences.value coincident p true false ∧ PhilosophyLean.Assessment.varies (Recheck.Assess.Occurrences.value coincident p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let useOnly := fun (u x : Bool) => u; let coincident := fun (u a : Bool) => @BEq.beq Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) u a; let p := fun (x : Bool) => @Eq Bool x true; And (And (@Recheck.Assess.Occurrences.value Bool Bool useOnly p true true) (And (Not (@Recheck.Assess.Occurrences.value Bool Bool useOnly p false false)) (∀ (q : PhilosophyLean.Assessment.TruthNorms.Intension Bool), @PhilosophyLean.Assessment.fixedExtension Bool (@Recheck.Assess.Occurrences.value Bool Bool useOnly q)))) (And (∀ (u : Bool), @Recheck.Assess.Occurrences.value Bool Bool coincident p u u) (And (Not (@Recheck.Assess.Occurrences.value Bool Bool coincident p true false)) (@PhilosophyLean.Assessment.varies Bool (@Recheck.Assess.Occurrences.value Bool Bool coincident p))))
~~~

</details>

## S9

`Recheck.Assess.Norms.projectionPreserves`　[Lean 声明与证明](../checks/Assess.lean#L156)

若每项内容固定使用后不随评估改值，把它的值一律取成该次使用的自评值，则对任意使用、在效状况及许可与义务安排，各项是否满足真值规则、全体是否满足拒斥规则、是否满足撤回规则分别保持。

**范围**　比较各条规则在投影前后是否成立。许可、在效和义务记录在比较时原样保留。

~~~text
∀ {C I : Type} (p : I → PhilosophyLean.Assessment.Claim C), (∀ (i : I), PhilosophyLean.Assessment.fixedExtension (p i)) → ∀ (use : I → C) (live : I → Prop) (permit may owe : I → C → Prop), let q := fun (i : I) => PhilosophyLean.Assessment.TruthNorms.reflexiveProjection (p i); (∀ (i : I), PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule (p i) (permit i) ↔ PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule (q i) (permit i)) ∧ (Recheck.Assess.Norms.rejectionRule p use may ↔ Recheck.Assess.Norms.rejectionRule q use may) ∧ (Recheck.Assess.Norms.retractionRule p use live owe ↔ Recheck.Assess.Norms.retractionRule q use live owe)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C I : Type} (p : I → PhilosophyLean.Assessment.Claim C), (∀ (i : I), @PhilosophyLean.Assessment.fixedExtension C (p i)) → ∀ (use : I → C) (live : I → Prop) (permit may owe : I → C → Prop), let q := fun (i : I) => @PhilosophyLean.Assessment.TruthNorms.reflexiveProjection C (p i); And (∀ (i : I), Iff (@PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule C (p i) (permit i)) (@PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule C (q i) (permit i))) (And (Iff (@Recheck.Assess.Norms.rejectionRule C I p use may) (@Recheck.Assess.Norms.rejectionRule C I q use may)) (Iff (@Recheck.Assess.Norms.retractionRule C I p use live owe) (@Recheck.Assess.Norms.retractionRule C I q use live owe)))
~~~

</details>

## S10

`Recheck.Assess.Norms.allTriggers`　[Lean 声明与证明](../checks/Assess.lean#L171)

让断言始终在效。任一对使用处与评估处上，原内容与其自评投影触发撤回的条件都相互等价，当且仅当固定使用后内容不随评估处改值。

**范围**　触发条件是在效且在该处不真。实际义务另可有其他根据。

~~~text
∀ {C : Type} (p : PhilosophyLean.Assessment.Claim C), (∀ (u a : C), PhilosophyLean.Assessment.Retraction.Required p True u a ↔ PhilosophyLean.Assessment.Retraction.Required (PhilosophyLean.Assessment.TruthNorms.reflexiveProjection p) True u a) ↔ PhilosophyLean.Assessment.fixedExtension p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C : Type} (p : PhilosophyLean.Assessment.Claim C), Iff (∀ (u a : C), Iff (@PhilosophyLean.Assessment.Retraction.Required C p True u a) (@PhilosophyLean.Assessment.Retraction.Required C (@PhilosophyLean.Assessment.TruthNorms.reflexiveProjection C p) True u a)) (@PhilosophyLean.Assessment.fixedExtension C p)
~~~

</details>

## S11

`Recheck.Assess.Norms.rejectionIsInsufficient`　[Lean 声明与证明](../checks/Assess.lean#L186)

设先前喜欢、后来不喜欢。用评估处口味定真值，按喜欢许可断言，先前作出且仍在效。凡不真便许可拒斥、处处无撤回义务的安排满足真值规则和拒斥规则，后来允许拒斥，却不满足撤回规则。任何满足撤回规则的义务安排都须在后来要求撤回。

**范围**　单次断言的例子固定内容与使用处，后一次评估正好触发在效断言的撤回条件。

~~~text
∀ {C : Type} (likes : C → Prop) (early late : C), likes early → ¬likes late → let p := fun (x : Unit) => PhilosophyLean.Assessment.assessed likes; let use := fun (x : Unit) => early; let standing := fun (x : Unit) => True; let may := fun (i : Unit) (a : C) => ¬p i (use i) a; let owe := fun (x : Unit) (x : C) => False; PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule (p ()) likes ∧ likes early ∧ Recheck.Assess.Norms.rejectionRule p use may ∧ may () late ∧ ¬Recheck.Assess.Norms.retractionRule p use standing owe ∧ ∀ (obligation : Unit → C → Prop), Recheck.Assess.Norms.retractionRule p use standing obligation → obligation () late
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C : Type} (likes : C → Prop) (early late : C), likes early → Not (likes late) → let p := fun (x : Unit) => @PhilosophyLean.Assessment.assessed C likes; let use := fun (x : Unit) => early; let standing := fun (x : Unit) => True; let may := fun (i : Unit) (a : C) => Not (p i (use i) a); let owe := fun (x : Unit) (x : C) => False; And (@PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule C (p Unit.unit) likes) (And (likes early) (And (@Recheck.Assess.Norms.rejectionRule C Unit p use may) (And (may Unit.unit late) (And (Not (@Recheck.Assess.Norms.retractionRule C Unit p use standing owe)) (∀ (obligation : Unit → C → Prop), @Recheck.Assess.Norms.retractionRule C Unit p use standing obligation → obligation Unit.unit late)))))
~~~

</details>

## S12

`Recheck.Assess.Norms.specificAct`　[Lean 声明与证明](../checks/Assess.lean#L218)

两次不同断言 i、j 内容相同，i 曾经作出，j 在效且保有应答责任和可供依赖性。撤回 i 后，i 仍在历史中，其两项效力都消失，二者内容仍同，j 仍在效并保有两项效力。此后任一评估处都不再触发 i 的撤回条件。

**范围**　撤回操作按断言编号修改记录，因而可以保留同一内容的另一次断言。

~~~text
∀ {C I : Type} (r : Recheck.Assess.Norms.Record I C) (i j : I), j ≠ i → r.what i = r.what j → r.past i → r.live j → r.answer j → r.reliance j → let s := Recheck.Assess.Norms.withdraw r i; s.past i ∧ PhilosophyLean.Assessment.Retraction.EffectsUndone (s.answer i) (s.reliance i) ∧ s.what i = s.what j ∧ s.live j ∧ s.answer j ∧ s.reliance j ∧ ∀ (a : C), ¬PhilosophyLean.Assessment.Retraction.Required (s.what i) (s.live i) (s.use i) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C I : Type} (r : Recheck.Assess.Norms.Record I C) (i j : I), @Ne I j i → @Eq (PhilosophyLean.Assessment.Claim C) (@Recheck.Assess.Norms.Record.what I C r i) (@Recheck.Assess.Norms.Record.what I C r j) → @Recheck.Assess.Norms.Record.past I C r i → @Recheck.Assess.Norms.Record.live I C r j → @Recheck.Assess.Norms.Record.answer I C r j → @Recheck.Assess.Norms.Record.reliance I C r j → let s := @Recheck.Assess.Norms.withdraw C I r i; And (@Recheck.Assess.Norms.Record.past I C s i) (And (PhilosophyLean.Assessment.Retraction.EffectsUndone (@Recheck.Assess.Norms.Record.answer I C s i) (@Recheck.Assess.Norms.Record.reliance I C s i)) (And (@Eq (PhilosophyLean.Assessment.Claim C) (@Recheck.Assess.Norms.Record.what I C s i) (@Recheck.Assess.Norms.Record.what I C s j)) (And (@Recheck.Assess.Norms.Record.live I C s j) (And (@Recheck.Assess.Norms.Record.answer I C s j) (And (@Recheck.Assess.Norms.Record.reliance I C s j) (∀ (a : C), Not (@PhilosophyLean.Assessment.Retraction.Required C (@Recheck.Assess.Norms.Record.what I C s i) (@Recheck.Assess.Norms.Record.live I C s i) (@Recheck.Assess.Norms.Record.use I C s i) a)))))))
~~~

</details>

## S13

`Recheck.Assess.Norms.lottery`　[Lean 声明与证明](../checks/Assess.lean#L231)

持有的票仍可能中奖，实际开奖结果却与票号不同。对「我的票没中」，按自评为真给许可的安排满足真值规则，并许可在实际结果处断言。任何满足真值规则的安排都不会在全部尚开放的结果处许可断言。

**范围**　中奖这一尚未排除的情形限制了依据现有证据可相信的许可范围。

~~~text
∀ {W : Type} (ticket result : W) (openResult : W → Prop), openResult ticket → result ≠ ticket → let p := fun (u x : W) => u ≠ ticket; PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule p (PhilosophyLean.Assessment.TruthNorms.reflexivePermission p) ∧ PhilosophyLean.Assessment.TruthNorms.reflexivePermission p result ∧ ∀ (permit : W → Prop), PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule p permit → ¬∀ (w : W), openResult w → permit w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (ticket result : W) (openResult : W → Prop), openResult ticket → @Ne W result ticket → let p := fun (u x : W) => @Ne W u ticket; And (@PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule W p (@PhilosophyLean.Assessment.TruthNorms.reflexivePermission W p)) (And (@PhilosophyLean.Assessment.TruthNorms.reflexivePermission W p result) (∀ (permit : W → Prop), @PhilosophyLean.Assessment.TruthNorms.satisfiesTruthRule W p permit → Not (∀ (w : W), openResult w → permit w)))
~~~

</details>

## S14

`Recheck.Assess.Cupcake.bothWhole`　[Lean 声明与证明](../checks/Assess.lean#L265)

有一种分配能让 i 和 j 都吃到整只蛋糕，当且仅当 i 和 j 是同一位。

**范围**　糖霜与糕底各至多给一位。两项愿望可以指向同一次食用。

~~~text
∀ {A : Type} (i j : A), Recheck.Assess.Cupcake.together Recheck.Assess.Cupcake.whole Recheck.Assess.Cupcake.whole i j ↔ i = j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (i j : A), Iff (@Recheck.Assess.Cupcake.together A (@Recheck.Assess.Cupcake.whole A) (@Recheck.Assess.Cupcake.whole A) i j) (@Eq A i j)
~~~

</details>

## S15

`Recheck.Assess.Cupcake.separateParts`　[Lean 声明与证明](../checks/Assess.lean#L273)

能同时让 i 只吃糖霜、j 只吃糕底，当且仅当 i 和 j 不同。

**范围**　「只」对另一部分有排除条件。若 i 也吃糕底，他的愿望就未满足。

~~~text
∀ {A : Type} (i j : A), Recheck.Assess.Cupcake.together Recheck.Assess.Cupcake.toppingOnly Recheck.Assess.Cupcake.baseOnly i j ↔ i ≠ j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (i j : A), Iff (@Recheck.Assess.Cupcake.together A (@Recheck.Assess.Cupcake.toppingOnly A) (@Recheck.Assess.Cupcake.baseOnly A) i j) (@Ne A i j)
~~~

</details>

## S16

`Recheck.Assess.Cupcake.twoPairs`　[Lean 声明与证明](../checks/Assess.lean#L282)

Alvin 与 Melvin 不同，Meg 与 Peg 不同。两项想吃整只的愿望在同一主体处可同满，分给 Alvin 和 Melvin 却不能同满。只吃糖霜与只吃糕底在同一主体处不能同满，分别给 Meg 和 Peg 却能同满。

**范围**　这里分两组核对姓名，只用到每组内部的相异。

~~~text
∀ {A : Type} (alvin melvin meg peg : A), alvin ≠ melvin → meg ≠ peg → (Recheck.Assess.Cupcake.sameCenter Recheck.Assess.Cupcake.whole Recheck.Assess.Cupcake.whole ∧ ¬Recheck.Assess.Cupcake.together Recheck.Assess.Cupcake.whole Recheck.Assess.Cupcake.whole alvin melvin) ∧ ¬Recheck.Assess.Cupcake.sameCenter Recheck.Assess.Cupcake.toppingOnly Recheck.Assess.Cupcake.baseOnly ∧ Recheck.Assess.Cupcake.together Recheck.Assess.Cupcake.toppingOnly Recheck.Assess.Cupcake.baseOnly meg peg
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (alvin melvin meg peg : A), @Ne A alvin melvin → @Ne A meg peg → And (And (@Recheck.Assess.Cupcake.sameCenter A (@Recheck.Assess.Cupcake.whole A) (@Recheck.Assess.Cupcake.whole A)) (Not (@Recheck.Assess.Cupcake.together A (@Recheck.Assess.Cupcake.whole A) (@Recheck.Assess.Cupcake.whole A) alvin melvin))) (And (Not (@Recheck.Assess.Cupcake.sameCenter A (@Recheck.Assess.Cupcake.toppingOnly A) (@Recheck.Assess.Cupcake.baseOnly A))) (@Recheck.Assess.Cupcake.together A (@Recheck.Assess.Cupcake.toppingOnly A) (@Recheck.Assess.Cupcake.baseOnly A) meg peg))
~~~

</details>

## S17

`Recheck.Assess.Cupcake.namingChangesTest`　[Lean 声明与证明](../checks/Assess.lean#L292)

把 i 和 j 的姓名分别写入愿望 p、q 后，两项内容在某个共同中心可同时满足，当且仅当某种分配能分别满足 i 的 p 与 j 的 q。

**范围**　姓名固定了食用者。改变中心不再改变每项愿望指向谁。

~~~text
∀ {A : Type} (p q : Recheck.Assess.Cupcake.Desire A) (i j : A), Recheck.Assess.Cupcake.sameCenter (Recheck.Assess.Cupcake.named i p) (Recheck.Assess.Cupcake.named j q) ↔ Recheck.Assess.Cupcake.together p q i j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (p q : Recheck.Assess.Cupcake.Desire A) (i j : A), Iff (@Recheck.Assess.Cupcake.sameCenter A (@Recheck.Assess.Cupcake.named A i p) (@Recheck.Assess.Cupcake.named A j q)) (@Recheck.Assess.Cupcake.together A p q i j)
~~~

</details>

## S18

`Recheck.Assess.Beliefs.oldConflict`　[Lean 声明与证明](../checks/Assess.lean#L308)

p 和 q 是不同原子。旧表收了关于 p 的一切肯否项。无论再添哪一项都不能让全表有共同赋值，但每一旧项单独与肯定 q 放在一起都有共同赋值。

**范围**　局部检验时可随旧项另取赋值。全表早已同时收有肯定 p 和否定 p。

~~~text
∀ {A : Type} (p q : A), p ≠ q → let old := fun (l : Recheck.Assess.Beliefs.Literal A) => l.fst = p; (∀ (r : Recheck.Assess.Beliefs.Literal A), ¬Recheck.Assess.Beliefs.coherent fun (l : Recheck.Assess.Beliefs.Literal A) => old l ∨ l = r) ∧ ∀ (l : Recheck.Assess.Beliefs.Literal A), old l → ∃ (v : A → Bool), Recheck.Assess.Beliefs.holds v l ∧ Recheck.Assess.Beliefs.holds v (q, true)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (p q : A), @Ne A p q → let old := fun (l : Recheck.Assess.Beliefs.Literal A) => @Eq A (@Prod.fst A Bool l) p; And (∀ (r : Recheck.Assess.Beliefs.Literal A), Not (@Recheck.Assess.Beliefs.coherent A fun (l : Recheck.Assess.Beliefs.Literal A) => Or (old l) (@Eq (Recheck.Assess.Beliefs.Literal A) l r))) (∀ (l : Recheck.Assess.Beliefs.Literal A), old l → @Exists (A → Bool) fun (v : A → Bool) => And (@Recheck.Assess.Beliefs.holds A v l) (@Recheck.Assess.Beliefs.holds A v (@Prod.mk A Bool q true)))
~~~

</details>

## S19

`Recheck.Assess.Beliefs.oppositeCenters`　[Lean 声明与证明](../checks/Assess.lean#L340)

Andy 与 David 不同。任一时刻，「正在吃」与「没有在吃」不可能在同一世界、时刻和人身上同真，却可分别给二人作准确判断。有一个场景让 Andy 在吃而 David 没在吃。

**范围**　两次判断仍可同世界、同时刻。相异的主体足以容纳这两种情况。

~~~text
∀ {A : Type} (andy david : A), andy ≠ david → ∀ (t : Nat), ¬Recheck.Assess.Beliefs.together Recheck.Assess.Beliefs.eating Recheck.Assess.Beliefs.notEating ∧ Recheck.Assess.Beliefs.bothAccurate Recheck.Assess.Beliefs.eating Recheck.Assess.Beliefs.notEating t t andy david ∧ ∃ (w : Recheck.Assess.Beliefs.Scene A), Recheck.Assess.Beliefs.eating w t andy ∧ ¬Recheck.Assess.Beliefs.eating w t david
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (andy david : A), @Ne A andy david → ∀ (t : Nat), And (Not (@Recheck.Assess.Beliefs.together A (@Recheck.Assess.Beliefs.eating A) (@Recheck.Assess.Beliefs.notEating A))) (And (@Recheck.Assess.Beliefs.bothAccurate A (@Recheck.Assess.Beliefs.eating A) (@Recheck.Assess.Beliefs.notEating A) t t andy david) (@Exists (Recheck.Assess.Beliefs.Scene A) fun (w : Recheck.Assess.Beliefs.Scene A) => And (@Recheck.Assess.Beliefs.eating A w t andy) (Not (@Recheck.Assess.Beliefs.eating A w t david))))
~~~

</details>

## S20

`Recheck.Assess.Beliefs.differentHours`　[Lean 声明与证明](../checks/Assess.lean#L348)

「正在吃」和「一小时前没人吃」能在同一世界、时刻和主体处同真。但若前句用于 14 时的 Andy，后句用于 15 时的 David，没有世界能使两次判断都准确。

**范围**　后句的回溯时刻正好落在前一次使用时刻。「没人」也包括 Andy。

~~~text
∀ {A : Type} (andy david : A), Recheck.Assess.Beliefs.together Recheck.Assess.Beliefs.eating Recheck.Assess.Beliefs.nobodyBefore ∧ ¬Recheck.Assess.Beliefs.bothAccurate Recheck.Assess.Beliefs.eating Recheck.Assess.Beliefs.nobodyBefore 14 15 andy david
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (andy david : A), And (@Recheck.Assess.Beliefs.together A (@Recheck.Assess.Beliefs.eating A) (@Recheck.Assess.Beliefs.nobodyBefore A)) (Not (@Recheck.Assess.Beliefs.bothAccurate A (@Recheck.Assess.Beliefs.eating A) (@Recheck.Assess.Beliefs.nobodyBefore A) 14 15 andy david))
~~~

</details>

## S21

`Recheck.Assess.Beliefs.impossibleTest`　[Lean 声明与证明](../checks/Assess.lean#L358)

若 q 在每个世界都不真，则任一 p 都不能和 q 同真，q 也不能和自身同真。因此「不能同真」并不对所有内容都满足反自反性。

**范围**　q 就给出了后一性质的反例。此处只检查同真可能性。

~~~text
∀ {W : Type} (q : W → Prop), (∀ (w : W), ¬q w) → (∀ (p : W → Prop), Recheck.Assess.Beliefs.noJointTruth p q) ∧ Recheck.Assess.Beliefs.noJointTruth q q ∧ ¬∀ (p : W → Prop), ¬Recheck.Assess.Beliefs.noJointTruth p p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (q : W → Prop), (∀ (w : W), Not (q w)) → And (∀ (p : W → Prop), @Recheck.Assess.Beliefs.noJointTruth W p q) (And (@Recheck.Assess.Beliefs.noJointTruth W q q) (Not (∀ (p : W → Prop), Not (@Recheck.Assess.Beliefs.noJointTruth W p p))))
~~~

</details>

## S22

`Recheck.Assess.Beliefs.dogFood`　[Lean 声明与证明](../checks/Assess.lean#L366)

若琼不喜欢而狗喜欢这食物，就能安排一种每位相信的内容在其自身处都真的信念关系，使琼相信「对狗可口」，却不相信随评估者取口味的「可口」。

**范围**　见证把在自己处为真的内容全部收进信念表。结论只需有这样一种关系。

~~~text
∀ {A : Type} (likes : A → Prop) (joan dog : A), ¬likes joan → likes dog → ∃ (believes : A → (A → Prop) → Prop), (∀ (i : A) (p : A → Prop), believes i p → p i) ∧ believes joan (PhilosophyLean.Assessment.personal likes dog) ∧ ¬believes joan (PhilosophyLean.Assessment.assessed likes joan)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (likes : A → Prop) (joan dog : A), Not (likes joan) → likes dog → @Exists (A → (A → Prop) → Prop) fun (believes : A → (A → Prop) → Prop) => And (∀ (i : A) (p : A → Prop), believes i p → p i) (And (believes joan (@PhilosophyLean.Assessment.personal A likes dog)) (Not (believes joan (@PhilosophyLean.Assessment.assessed A likes joan))))
~~~

</details>

## S23

`Recheck.Assess.Branches.laterSettlement`　[Lean 声明与证明](../checks/Assess.lean#L381)

后来范围含于原范围、非空且其中 p 一概为真，原范围还容许 p 不真。于是原范围中正反两种延续俱有，后来范围严格缩小。依选域规则得出的范围内 p 处处真，原范围中却非处处真。选出的范围仍容许 p，已不容许 p 不真。

**范围**　后来范围中的一条延续同时给出原范围的正例与新范围的可能性。严格缩小时选域规则取后来范围。

~~~text
∀ {W : Type} (base later p : W → Prop), (∀ (w : W), later w → base w) → (∃ (w : W), later w) → (PhilosophyLean.Assessment.might base fun (w : W) => ¬p w) → (∀ (w : W), later w → p w) → Recheck.Assess.Branches.split base p ∧ PhilosophyLean.Assessment.narrows base later ∧ (∀ (w : W), PhilosophyLean.Assessment.horizons base later w → p w) ∧ (¬∀ (w : W), base w → p w) ∧ PhilosophyLean.Assessment.might (PhilosophyLean.Assessment.horizons base later) p ∧ ¬PhilosophyLean.Assessment.might (PhilosophyLean.Assessment.horizons base later) fun (w : W) => ¬p w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (base later p : W → Prop), (∀ (w : W), later w → base w) → (@Exists W fun (w : W) => later w) → (@PhilosophyLean.Assessment.might W base fun (w : W) => Not (p w)) → (∀ (w : W), later w → p w) → And (@Recheck.Assess.Branches.split W base p) (And (@PhilosophyLean.Assessment.narrows W base later) (And (∀ (w : W), @PhilosophyLean.Assessment.horizons W base later w → p w) (And (Not (∀ (w : W), base w → p w)) (And (@PhilosophyLean.Assessment.might W (@PhilosophyLean.Assessment.horizons W base later) p) (Not (@PhilosophyLean.Assessment.might W (@PhilosophyLean.Assessment.horizons W base later) fun (w : W) => Not (p w)))))))
~~~

</details>

## S24

`Recheck.Assess.Branches.emptyLater`　[Lean 声明与证明](../checks/Assess.lean#L398)

原范围含唯一的点，后来范围为空，p 处处假。后来范围严格缩小，p 在其中全真，原范围容许 p 不真。选出范围中 p 全真，原范围中非全真。但原范围没有正反分支，选出范围也不容许 p。

**范围**　空范围上的全称式成立。要从后来全真推出曾有正例，仍须后来至少有一条延续。

~~~text
let s := fun (x : Unit) => True; let l := fun (x : Unit) => False; let p := fun (x : Unit) => False; PhilosophyLean.Assessment.narrows s l ∧ (∀ (w : Unit), l w → p w) ∧ (PhilosophyLean.Assessment.might s fun (w : Unit) => ¬p w) ∧ (∀ (w : Unit), PhilosophyLean.Assessment.horizons s l w → p w) ∧ (¬∀ (w : Unit), s w → p w) ∧ ¬Recheck.Assess.Branches.split s p ∧ ¬PhilosophyLean.Assessment.might (PhilosophyLean.Assessment.horizons s l) p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let s := fun (x : Unit) => True; let l := fun (x : Unit) => False; let p := fun (x : Unit) => False; And (@PhilosophyLean.Assessment.narrows Unit s l) (And (∀ (w : Unit), l w → p w) (And (@PhilosophyLean.Assessment.might Unit s fun (w : Unit) => Not (p w)) (And (∀ (w : Unit), @PhilosophyLean.Assessment.horizons Unit s l w → p w) (And (Not (∀ (w : Unit), s w → p w)) (And (Not (@Recheck.Assess.Branches.split Unit s p)) (Not (@PhilosophyLean.Assessment.might Unit (@PhilosophyLean.Assessment.horizons Unit s l) p)))))))
~~~

</details>
