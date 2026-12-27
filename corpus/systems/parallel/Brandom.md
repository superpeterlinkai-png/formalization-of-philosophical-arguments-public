# 布兰顿　逐项对读与反例

[回到本章](../Brandom.md) · [总目](../README.md) · [定义与证明](../arguments/Brandom.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 可断言性与规范带来的表达自由

### foresee

[〈真与可断言性〉页 142–143，F4、例 5–8](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=7>) · [正文第 15 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L15) · [Lean 第 532 行](../arguments/Brandom.lean#L532)

> foresee

预见

作者依特意放宽的预见用法让两个单句的可断言条件相同，再试条件句环境。

~~~lean
∀ {S A B : Type} (a : S → A) (b : S → B) (f : S → S) (x y : S), a x = a y → a (f x) ≠ a (f y) → (¬∃ g : A → A, ∀ z, a (f z) = g (a z)) ∧ ((∃ h : A → B → A, ∀ z, a (f z) = h (a z) (b z)) → b x ≠ b y)
~~~

**回译**　若两句可断言条件相同，嵌入同一构造后却有别，单靠原条件便算不出新条件。多给一项若够用，那一项就得能区分两句。

**范围**　必要条件不决定那一项只能是真值条件。也没有证明辅助项自身怎样递归算出。

### superposition

[雷舍尔与布兰顿《不一致的逻辑》§4 页 10，参 §5 页 18–19](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=20>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L21) · [Lean 第 7 行](../arguments/Brandom.lean#L7)

> World-disjunction

世界的析取，亦称叠加

合成世界中，分句各有成立的成分世界。要使合取成立，还须在同一个成分世界中同时找到两项。

~~~lean
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ ¬Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

**回译**　成分中有正例也有反例。叠加后正句、负句各有成立根据，它们的合取没有，恒假句也没有。

**范围**　对象语言否定在每个成分里解释。未在 Lean 里同时肯定与否定同一个命题，也未处理全书所有世界构造。

**编者另设的条件检验**　保留肯定与否定各有一个成分世界支持，把第三项改成还存在同一成分世界同时支持二者。

~~~lean
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

[反例与反证](../arguments/Brandom.lean#L650)　两个不同的布尔位置分别使原项和否定成立。没有一个位置可同时支持它们。

## 早期两篇哲学史论文里的表象

### repeated

[〈莱布尼茨与知觉的程度〉页 468、470，知觉的来源与内容](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L29) · [Lean 第 629 行](../arguments/Brandom.lean#L629)

> memory

记忆

比较有来源但漏失内容和内容全同却来源不对的两种情形。

~~~lean
∀ {P C : Type} (G : P → P → Prop) (c : P → Batch C) (x y z : P), (∃ a, c x a ∧ ¬c y a) → (∀ p, c x p ↔ c z p) → G x y → ¬G x z → G x y ∧ ¬ Develops G c x y ∧ Sub (c x) (c z) ∧ ¬ Develops G c x z
~~~

**回译**　设乙由甲产生却漏掉甲的某项内容，丙与甲的内容逐项相同，丙又非由甲产生。则乙虽由甲产生仍未承接甲，丙虽包含甲的全部内容也未承接甲。

**范围**　这是对布兰顿解释中两个条件的检验。没有把由乙漏掉一项推出乙完全无意识。

### carried

[布兰顿〈莱布尼茨与知觉的程度〉页 468–470](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L29) · [Lean 第 623 行](../arguments/Brandom.lean#L623)

> production

产生

依布兰顿的解释，后来的知觉既要由先前的产生，又要把原有内容重现或分得更细。

~~~lean
∀ {P C : Type} (G : P → P → Prop) (c : P → Batch C) (x y z : P), Develops G c x y → Develops G c y z → Sub (c x) (c z) ∧ (Develops G c x z ↔ G x z)
~~~

**回译**　若中项承接首项、末项承接中项，末项已含首项的内容。末项算不算直接承接首项，恰好取决于前后两项间是否也有指定的产生关系。

**范围**　这里特取直接产生。布兰顿在原刊页 469 明说产生可传递，容许中间几代未有发展，后来才察觉原来的知觉。依他所用的产生关系，前两次发展也保证首尾发展。

## 规范的应用与实质推论

### novel

[〈推论、表达与归纳〉页 275–277，温度概念](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=22>) · [正文第 39 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L39) · [Lean 第 548 行](../arguments/Brandom.lean#L548)

> temperature

温度

检验引入新词后从其适用根据到应用后果是否添了新推论。

~~~lean
∀ {S : Type} (R : S → S → Prop) (G C : S → Prop), Conserves R (fun a b => R a b ∨ G a ∧ C b) ↔ ∀ a b, G a → C b → R a b
~~~

**回译**　若新关系只给旧关系增添每个根据到每个后果的直接过渡，没有新增旧句间的过渡恰在这些配对原已全数认可时。

**范围**　未取传递闭包，也未断言需要多个根据时单个根据就够。保守性本身不给出实质推断值不值得采纳的判断。

## 断言的援用与资格的传递

### window

[《使之明晰》第三章页 192，布料的颜色](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L51) · [Lean 第 68 行](../arguments/Brandom.lean#L68)

> tinted window

有色玻璃窗

甲认为玻璃无色，也认为丙把它当成有色的。依甲的评定，丙的这项承诺会妨碍他援引隔窗看布料的乙来为颜色判断作保。

~~~lean
glass.entitled .judge .source .colour ∧ glass.endorse .judge .plain ∧ Clears glass conflicts .judge .listener .colour ∧ ¬ Route glass conflicts (fun x => x = .plain) .judge .source .listener .colour ∧ Route glass conflicts (fun _ => False) .judge .source .listener .colour
~~~

**回译**　甲承认乙报色有资格，自己承认玻璃无色，归给丙的说法同颜色本身相容。列入无色这一必要条件时援引受阻，漏列时放行。

**范围**　只是三个人、三种内容的局部记录。漏列的对照用来发现简化模型可能犯的错，不是另给丙授权。

### obstruction

[《使之明晰》第三章页 192，丙援引乙](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L51) · [Lean 第 42 行](../arguments/Brandom.lean#L42)

> incompatible with q

同根据 q 不相容

甲还要检查丙自己的承诺同乙所据的理由或观察条件是否冲突。

~~~lean
∀ {A S : Type} (book : Score A S) (opp : S → S → Prop) (presupp : S → Prop) (i j k : A) (x : S), book.entitled i j x → Clears book opp i k x → (¬ Route book opp presupp i j k x ↔ ∃ q u, presupp q ∧ book.commit i k u ∧ opp u q)
~~~

**回译**　在原报告有资格、听者同报告内容无直接冲突时，这条转授路径失败恰好能找出一个依赖条件和一个被归给听者的承诺相冲突。

**范围**　用经典逻辑从检验失败提取反例。只有一条候选路径，未将这三项当作现实中资格的充分条件。

### provenance

[《使之明晰》第三章页 175–177](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=199>) · [正文第 53 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L53) · [Lean 第 86 行](../arguments/Brandom.lean#L86)

> inheritance of entitlement

资格的承接

听者用发言人的话作理由，遇到质疑可以把答辩转请原发言人承担。沿有限的转请记录可以回查最初的根据。

~~~lean
∀ {A : Type} {base : A → Prop} {step : A → A → Prop} {x : A} {n : Nat}, Credit base step x n → ∃ y, base y
~~~

**回译**　只准从起点获得资格或沿链接传递，任一有限的转授证明都能找回至少一处起点。

**范围**　起点可以只是眼下未受有效质疑的地位。不是说一切知识有绝对不可错的基础，也未讨论无限链。

### twoAssessors

[《使之明晰》卷一，第四章页 202](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=226>) · [正文第 55 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L55) · [Lean 第 22 行](../arguments/Brandom.lean#L22)

> taking someone to be a knower

把某人看作知者

说你知道 p，我既把相信 p 及其资格归给你，也亲自认可 p。前两项归属一致，评定人仍可在第三项上有分歧。

~~~lean
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse j x) ∧ (¬book.endorse j x → i ≠ j)
~~~

**回译**　两位记分人对某人的承诺及资格看法相同，第一位作了知识归属。第二位是否也这样归属取决于其本人是否承接同一内容。若不承接，两人有别。

**范围**　跟踪的是如何归属。记在账上不等于真的知道，承接也不等于获得资格。

**编者另设的条件检验**　两位记分人都把相同的承诺和资格归给报告者，据此把第二位自己的认同换成第一位的认同。

~~~lean
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse i x) ∧ (¬book.endorse j x → i ≠ j)
~~~

[反例与反证](../arguments/Brandom.lean#L642)　两人都承认报告者有承诺、有资格，只有第一位认同报告内容。第二位的知识归属就与第一位不同。

## 可靠的辨认与事后的辩护

### barns

[〈可靠论的洞见和盲点〉作者存本页 9–11、13](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=11>) · [正文第 79 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L79) · [Lean 第 560 行](../arguments/Brandom.lean#L560)

> reference class

参照类

同一个真谷仓，在四重相套的参照类下考察相应报告的可靠性。

~~~lean
∀ k : Nat, 0 < k → Enough k 1 0 ∧ ¬ Enough k 1 2 ∧ Enough k (k*2) 2 ∧ ¬ Enough k (k*2) 3 ∧ 1 < k*2
~~~

**回译**　取正整数 k，让真例数至少为假例的 k 倍才算通过。从一真零假，到一真两假，再到2k 真两假、2k 真三假，判定依次通过、不过、通过、不过，并且第三次确有真例增添。

**范围**　数字与门槛由本章另配，重现书中的地点次序。并未声称有这样一条可以直接界定知道的比率。

## 从物与从言的归属、替代和回指

### counsel

[《使之明晰》第八章页 505–506](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=241>) · [正文第 85 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L85) · [Lean 第 96 行](../arguments/Brandom.lean#L96)

> a trustworthy witness

一位可信的证人

检察官选用的描述和他归给辩护人的那一项判断责任有别。

~~~lean
∀ {A : Type} (prosecutor defence trust : A → Prop), (∃ x, prosecutor x ∧ trust x) → (∀ x, defence x → ¬trust x) → About prosecutor trust ∧ ¬ About defence trust ∧ ∃ x, prosecutor x ∧ ¬defence x
~~~

**回译**　若检方称作惯说谎者的一人正被辩方当作可信证人，而辩方所称惯说谎者都不被它信任，改用辩方自己的描述就得不到原归属。

**范围**　第二条件是为分开两种读法所设的一种情形。只按所涉之人与两方分类记录，未编码信念句的全部内涵。

### walking

[《使之明晰》第六章页 371–372](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=107>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L87) · [Lean 第 219 行](../arguments/Brandom.lean#L219)

> Benjamin Franklin walked

富兰克林走了路

原文先把富兰克林换成美国首任邮政总长，再以双焦眼镜发明者说明单称词项的双向互换。走路推出移动，移动却还有走路以外的方式。

~~~lean
∀ {X : Type} (a b : X), a = b → ∀ walk move : X → Prop, (∀ x, walk x → move x) → (∃ x, move x ∧ ¬walk x) → (∀ f : X → Prop, f a ↔ f b) ∧ (∀ x, walk x → move x) ∧ ¬ (∀ x, move x → walk x)
~~~

**回译**　若两名已经给定同一对象，在外延框架里可正反替换。若走路必移动且有不靠走路移动者，谓词推论没有普遍逆向。

**范围**　从严格同一出发，未从替代行为中定义名称或证明有唯一指称。动而未走的见证是外加条件。

## 共同赞同、自我归属与客观性

### outside

[《使之明晰》第八章页 605，条件 iii](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=341>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L97) · [Lean 第 568 行](../arguments/Brandom.lean#L568)

> Moore

摩尔

把某人有资格说事情如此、又有资格说我没这样主张，同我自己一口气这么说分开。

~~~lean
∀ {P C : Type} (s : Score P C) (m x : P) (p n : C), (∀ j, s.entitled j m p → ¬s.entitled j m n) → (s.entitled m x p ∧ s.entitled m x n) → x ≠ m ∧ ¬ (∀ j z, s.entitled j z p → ¬s.entitled j z n)
~~~

**回译**　若各评判人都不把这两资格同时归给我，而我能同时归给某人，则此人有别于我，并且普遍排斥两项同归任何人的规则不成立。

**范围**　模型预设这份可容的他人记录，n 的人称始终指我。只是归属资格上的差别，没有化约语用悖论。

### selfReport

[《使之明晰》第八章页 606，条件 iv](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=342>) · [正文第 99 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L99) · [Lean 第 577 行](../arguments/Brandom.lean#L577)

> entitlements

承担承诺的资格

本人所负两项承诺互相冲突，却能如实报告其中一项承诺。

~~~lean
∀ {P C : Type} (s : Score P C) (a b : P) (p q u : C), (s.commit a b p ↔ s.commit a b u) → (s.commit a b p ∧ s.commit a b q) → (s.commit a b q → ¬s.entitled a b p) → (s.commit a b p → ¬s.entitled a b q) → s.entitled a b u → s.commit a b u ∧ ¬s.entitled a b p ∧ ¬s.entitled a b q ∧ ¬(s.entitled a b u → s.entitled a b p)
~~~

**回译**　按甲的记分，乙承担 p 当且仅当乙承担自述 u。若乙兼负 p、q 两项承诺，任一承诺都使乙失去另一项的资格，且乙有资格作此自述，那么乙承担 u，却既无 p 的资格也无 q 的资格。有资格自述不足以保证有资格承担 p。

**范围**　允许甲乙同人。自述的资格另作条件，未从实际有所承诺就给自知以保证。

## 实践推理、意图与偏好

### lecture

[《在说与做之间》第二讲附论页 61–63，开讲](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=89>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L107) · [Lean 第 109 行](../arguments/Brandom.lean#L109)

> The clock reads 5:05 now

钟现在指着五点零五分

讲课时间早已订好，认出钟现在指着五点零五分，才把原先的打算接到「我现在就讲」的意图上。

~~~lean
∀ read : Nat → Nat, (∀ t, Activated (fun n => n = 305) read t ↔ t = 305) ↔ read 305 = 305 ∧ ∀ t, read t = 305 → t = 305
~~~

**回译**　把五点零五记为第 305 分。若只靠这个读数激活打算，恰在规定时刻激活，等价于那时读对且别时不误报这个读数。

**范围**　固定一次日程的单向计时，略去日期、场所和说话人的辨认。激活仍不保证行动成功。

### cycle

[〈偏好的表达表达什么？〉2011 年稿页 10–11](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=10>) · [正文第 109 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L109) · [Lean 第 591 行](../arguments/Brandom.lean#L591)

> cyclical

循环的

三次选择形成严格循环，给各选项都配一个固定的效用数就要能同时满足三个严格不等式。

~~~lean
∀ {X : Type} (a b c : X), ¬∃ u : X → Nat, u b < u a ∧ u c < u b ∧ u a < u c
~~~

**回译**　固定同一背景，不能用一份自然数效用表同时严格排列甲胜乙、乙胜丙、丙胜甲。

**范围**　排除的是用同一标量表示这个严格循环。实际选择仍可能随场合出现这种循环。

### ten

[〈偏好的表达表达什么？〉页 36–37](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=36>) · [正文第 111 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L111) · [Lean 第 598 行](../arguments/Brandom.lean#L598)

> airport

机场

我许诺明早十点送你去机场，仍能再许诺同一时刻送儿子去河边练赛艇。两处相距很远，两项各能履行却不能同履。许下第一项就没有资格再许第二项。

~~~lean
∀ {S : Type} (p q : S → Prop) (x y : S), p x → q y → (∀ z, p z → ¬q z) → x ≠ y ∧ (∃ s, p s) ∧ (∃ s, q s) ∧ ¬ Performable p q
~~~

**回译**　若有去机场的安排和去河边的安排而任何安排都不能同做两事，这两份安排不同，两事各可做到却不可同做。

**范围**　不可同做在这里由距离和时间概括成前提。公式没有说诺言本身不能同时许下，也没有解除其中任一项。

## 三角性、点引号和表达式的功能

### german

[〈塞拉斯、康德与独立于心灵的世界的结构〉2026 年 5 月 14 日稿，页 27](<https://sites.pitt.edu/~rbrandom/Texts/SKSMIW%2026-5-14%20d.pdf#page=27>) · [正文第 163 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L163) · [Lean 第 120 行](../arguments/Brandom.lean#L120)

> monoglot German speakers

只讲德语的说话者

布兰顿重述塞拉斯的点引号，区分我们用来示范的标记和被描述世界里的标记。

~~~lean
∀ {T R : Type} (role : T → R) (there en : T → Prop) (e g : T), en e → (∀ x, there x → ¬en x) → there g → role g = role e → ¬there e ∧ (∃ x, there x ∧ role x = role e) ∧ ¬∃ x, there x ∧ en x
~~~

**回译**　被谈的世界没有英语标记，那里却有和我们用的英语样本担当同一作用的标记。示范样本本身不在那个世界中。

**范围**　角色相同是检验条件，R 便于索引。它是否需要作为另一个抽象对象存在，证明没有裁定。

## 同一指示对象上的相容与排斥

### triangle

[《对象和属性的形而上学三论》第一篇第 IV–V 节，页 17–21](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=18>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L171) · [Lean 第 610 行](../arguments/Brandom.lean#L610)

> unit of account

判定不相容时所用的同一单位

先后的两个指示词可以指回同一项。若各自所指确实具有相互排斥的性质，所指的单位就要分开。

~~~lean
∀ {T U : Type} (k : T → U) (a b : T), TwoFeatures (k a) (k b) ↔ k a ≠ k b
~~~

**回译**　只问是否能选出两个处处互斥的谓词，分别适用于两次指示所依的单位，恰在两个单位有别时能选出。

**范围**　反向取单点谓词。若已有指定的三角和圆两个性质，分属不同单位只让这项排斥不生效，并不保证形状属实。

## 相互承认、先例的重述与宽恕

### precedent

[〈法律概念确定的黑格尔式模型〉页 33–36](<https://sites.pitt.edu/~rbrandom/Texts/A_Hegelian_Model_of_Legal_Concept_Determ.pdf#page=17>) · [正文第 177 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L177) · [Lean 第 232 行](../arguments/Brandom.lean#L232)

> prior uses

先前的应用

两种裁决都能保留全部旧案的结果，仍可对新案作出不同判断。法官还须说明新旧案件的哪些相似之处足以支持沿用先例。

~~~lean
∀ {X : Type} (record decide : X → Prop) (n : X), ¬record n → ∃ f g : X → Prop, Answerable record decide f ∧ Answerable record decide g ∧ f n ∧ ¬g n
~~~

**回译**　一个案子从未收在记录中，就有两种分类在旧案上都照原判，在此案却相反。

**范围**　这是最弱的逐案符合，没给相似性、先例权重、可辩护性。不能据此说两个裁决都合理。

## 不相容语义学中的持续性与切规则

### spread

[《在说与做之间》第五讲，附录一 2.1，页 143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=170>) · [正文第 185 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L185) · [Lean 第 254 行](../arguments/Brandom.lean#L254)

> Weakening

弱化

布兰顿与阿尔普·阿克尔合作的附录，按右方多公式的定义重作证明。

~~~lean
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V, Consequence I X Y → Consequence I (Join X U) (Join Y V)
~~~

**回译**　若不融贯在所有有关扩充下都保留，那么一条成立的后承，任给前提或结论添项仍成立。

**范围**　书中右侧限于有限集，这里证明推广到任意右集的同一条款。左侧添项用到持续性，右侧添项只减少检验对象。

### mixing

[《在说与做之间》第五讲，附录一 2.2，页 143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=170>) · [正文第 185 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L185) · [Lean 第 261 行](../arguments/Brandom.lean#L261)

> Cut

切

中间句在第一条后承的结论位置和第二条的前提位置出现。

~~~lean
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V p, Consequence I X (Add Y p) → Consequence I (Add U p) V → Consequence I (Join X U) (Join Y V)
~~~

**回译**　若不融贯向上保持，由 X 得 Y 或 p，且由 U 和 p 得 V，就能合用 X 和 U，得到 Y 或 V。

**范围**　这里的或读作右侧各项一并列出。两份背景允许不同，合并用集合并，不能直接套给后来讨论的任意理由关系。

### finiteCaveat

[《在说与做之间》页 141–143，持续性公式与 2.1](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=168>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L189) · [Lean 第 293 行](../arguments/Brandom.lean#L293)

> Persistence

持续性

附录第 141 页给持续性公理写出的量词只管有限集。让不融贯另及一类无限原子集，可检验前提弱化是否仍成立。

~~~lean
FiniteUp Unusual ∧ Unusual (One 0) ∧ Consequence Unusual (One 2) (One 2) ∧ ¬ Consequence Unusual (Add (One 2) 1) (One 2)
~~~

**回译**　给定的不融贯判准满足任意两有限集间的持续性，单含零已不融贯。从二得二成立，添一为前提却不成立。

**范围**　前提和结论都有限，区分它们的是一个无限检验集。若检验也限于有限，或持续性遍及任意扩充，此反例就被挡住。

### witnessExtension

[《在说与做之间》页 142，后承定义前后](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L189) · [Lean 第 314 行](../arguments/Brandom.lean#L314)

> incoherent

不融贯

另约定一批句子不融贯，当且仅当其中有一批有限的句子已不融贯。由此可得任意扩充都保持不融贯。

~~~lean
∀ {F : Type} (small I : Batch F → Prop), (∀ X, I X ↔ ∃ Y, small Y ∧ Sub Y X ∧ I Y) → Persists I
~~~

**回译**　若任一集不融贯恰在它含某个小而不融贯的子集，那么所有扩充都保持不融贯。

**范围**　小可以限为有限。这里需要双向条件，且在同一个框架内说。附录三跨框架的紧致性问题另论。

### collapseBox

[《在说与做之间》页 142–144，LI 与 3.1–3.3](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L191) · [Lean 第 328 行](../arguments/Brandom.lean#L328)

> L Introduction

必然算子的引入

第 142 页关于必然的子句中，第二项要求有一份相容的材料推不出 p。后承符号上的斜划影响这项要求的方向。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ X p, I (Add X (L p)) ↔ I X ∨ ¬ Forces I NoItems p
~~~

**回译**　若不融贯在扩充时保留，且对任一 x 和 p，x 添入必然 p 后不融贯，当且仅当 x 本就不融贯，或有某组 y 与 x 合起来融贯却推不出 p，那么对每一组和每一命题，加必然 p 后不融贯，恰在原组已不融贯或空前提推不出 p 时。

**范围**　分情况用了经典逻辑。空前提推不出 p 就可拿空集作一次选择。该结论涉及指定框架内的有效性。

### modalT

[《在说与做之间》第五讲，附录一 3.5，页 144](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=171>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L191) · [Lean 第 353 行](../arguments/Brandom.lean#L353)

> T axiom

模态公理 T

将「必然 p」放进检验集时，不融贯的定义已容纳与 p 冲突的情形。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I (One (L p)) p
~~~

**回译**　若不融贯在扩充时保留，且对任一 x 和 p，x 添入必然 p 后不融贯，当且仅当 x 本就不融贯，或有某组 y 与 x 合起来融贯却推不出 p，那么凡添入 p 就不融贯的检验集，添入必然 p 也不融贯。

**范围**　单一结论，证明不要求有可能世界间的可达关系。没有从 p 得到必然 p。

### necessitate

[《在说与做之间》第五讲，附录一 3.4，页 144](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=171>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L191) · [Lean 第 366 行](../arguments/Brandom.lean#L366)

> Necessitation

必然化

与公理 T 对读，把前提项和空前提下的有效性分开。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I NoItems p → Forces I NoItems (L p)
~~~

**回译**　若不融贯在扩充时保留，且对任一 x 和 p，x 添入必然 p 后不融贯，当且仅当 x 本就不融贯，或有某组 y 与 x 合起来融贯却推不出 p，那么凡由空前提可推出的 p，空前提也可推出必然 p。

**范围**　没有把前提下的一次推出提升为必然。这里未重证整套 S5 的完备性。

## 可撤销的理由、不相容的对称性与弱化

### asymmetry

[赫洛比尔、布兰顿《逻辑的理由，理由的逻辑》第一章布兰顿执笔，页 50](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=22>) · [正文第 197 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L197) · [Lean 第 132 行](../arguments/Brandom.lean#L132)

> This argument is not decisive

到这里论证还没有决定性

从承诺 A 排斥对 B 的资格，不能仅靠没有共同资格就推出逆向。

~~~lean
∃ a b ea eb : Bool → Prop, (∀ k, ea k → a k) ∧ (∀ k, eb k → b k) ∧ (∃ k, ea k) ∧ (∃ k, eb k) ∧ Bars a eb ∧ (∀ k, ¬ (ea k ∧ eb k)) ∧ ¬ Bars b ea
~~~

**回译**　有两种记分状态，各项资格都连着相应承诺且各有实例。承担 A 时无 B 的资格，两资格从未并存，承担 B 却仍可有 A 的资格。

**范围**　构造最低限度的关系反例，没有赋予它合格的对话制度。作者随后补充了实践论证。

### reassertion

[同书第一章页 51，撤回后重说的论证](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=23>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L199) · [Lean 第 146 行](../arguments/Brandom.lean#L146)

> immediately reassert A

随即重作 A 断言

先收回 A，保留 B，再重说 A。若只准用留下的 B 挑战刚说的 A，重现原先的反对就需要从 B 到 A 的排斥。

~~~lean
∀ {X : Type} (f : X → X → Prop), (∀ x y, f x y → Blocks f (fun u => u = y) x) ↔ ∀ x y, f x y → f y x
~~~

**回译**　若曾可凭 x 反对 y，留下 y 单独反对重提的 x 总能奏效，恰当且仅当排斥关系对称。

**范围**　只看重提是否合法，未断定每个对话都只查新的一项，未把配对扩大到任意多前提。

### reconsider

[同书第一章页 52，检查全部承诺](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=24>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L199) · [Lean 第 199 行](../arguments/Brandom.lean#L199)

> whole set of commitments

整套承诺

依作者提出的整套检查，若 A 排斥 B，先说谁都能查出 B 无资格。这个结果还没有判定重说的 A 自己无资格。

~~~lean
∀ {A : Type} (f : A → A → Prop) (x y : A), f x y → Objection f (fun z => z = x ∨ z = y) ∧ Objection f (fun z => z = y ∨ z = x)
~~~

**回译**　只要有 x 指向 y 的一项排斥，每次在全部承诺中重新寻找有向冲突，先后两种次序都能报告有问题。

**范围**　检出某处有错与确定最新一项无资格作出是两个判决。未推出原作者要的每项资格对称。

### weakening

[同书第二章布兰顿执笔，页 79，转引 Hlobil 2016 的推演](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=25>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L203) · [Lean 第 166 行](../arguments/Brandom.lean#L166)

> forces MO

迫使单调性成立

条件句若能把加前提后的推论双向明说，再许直接取用已列前提和累积传递，便能把任意新增的一项送入原有前提。

~~~lean
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → CT R → ∀ g a b, R g a → R (Add g b) a
~~~

**回译**　包含、双向条件式规则和共用背景的单项切同时成立，那么任意添加一条前提不会丢掉原结论。

**范围**　只证明加一项。有限次可反复用，任意无限次的极限还要条件。R 为对象层关系，不用 Lean 自己的蕴涵替换。

### definiteCost

[同书第二章页 80，保守扩充的代价](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=26>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L203) · [Lean 第 174 行](../arguments/Brandom.lean#L174)

> forego CT

放弃全局累积传递

以企鹅使通常的飞行推断失效为例。保留反例、前提包含规则及能明说推论的条件式，便须限制累积传递的适用。

~~~lean
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → ∀ (g : S → Prop) (a b : S), R g a → ¬R (Add g b) a → ¬ CT R
~~~

**回译**　原推论在添加某项后失效，在包含与条件式双向规则下，就不能再对这套关系无条件使用累积传递。

**范围**　给定扩充后确实保留成功和失败两件事。未证明书中具体演算的整个保守扩充定理。

### downward

[同书第四章 Hlobil 执笔，页 201，命题 53](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=44>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L205) · [Lean 第 207 行](../arguments/Brandom.lean#L207)

> Downward-Closure

可能状态向下封闭

合并事态若已不可能，在任何可能事态的部分也均可能这一假设下，再合并新事态仍不可能。

~~~lean
∀ {X : Type} (p : X → Prop) (join : X → X → X), (∀ a b, p (join a b) → p a) ↔ ∀ s : X → Prop, (∀ a, s a → ¬p a) → ∀ a b, s a → ¬p (join a b)
~~~

**回译**　合并后可能就要求原状态可能，等价于任取一批不可能的状态，它们各自再合并任何状态都仍不可能。

**范围**　用任意单点试验才得反向。仅还原命题里关乎弱化的集合论步骤，不担保每个试验都能用实际语言表达。

### transport

[同书第五章 Hlobil 执笔，页 213–215，定义 63–65](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=6>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L207) · [Lean 第 184 行](../arguments/Brandom.lean#L184)

> parallel additions

对两边作相应添加

考察候选推论在怎样的前提和结论扩展后仍好或变好。

~~~lean
∀ {F : Type} (good : (F → Prop) → (F → Prop) → Prop) (p q u v : F → Prop), (∀ a b, Robust good p q a b ↔ Robust good u v a b) → ∀ i j a b, Robust good (Join p i) (Join q j) a b ↔ Robust good (Join u i) (Join v j) a b
~~~

**回译**　两项在每种前提和结论的添加下同成同败，先给它们添上同一对材料，以后仍同成同败。

**范围**　一次添加能改变成败，只要求两边同变。用集合并的结合律，不需要单调性。未穷尽书中对候选推论集合的运算。

## 佩德罗例中的前提替换和结论替换

### roles

[赫洛比尔、布兰顿合著《逻辑的理由，理由的逻辑》第五章，赫洛比尔主笔，页 278 注 16，参布兰顿 2025 年讲稿注 50](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=69>) · [正文第 211 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L211) · [Lean 第 388 行](../arguments/Brandom.lean#L388)

> context-mixing

合并两处推理背景

由可混合背景的切和自反，导出直接后承与两种保推论替换的等价。

~~~lean
∀ {F : Type} (R : Seq F), (∀ x, Internal R x x) → MixCut R → ∀ a b, (PreRole R a b ↔ Internal R a b) ∧ (EndRole R a b ↔ Internal R a b)
~~~

**回译**　若每句支持自身又允许合并背景来切，从甲到乙，恰在任何用乙作前提的好推论都能换上甲，也恰在任何得甲为结论的好推论都能换成得乙。

**范围**　单句自反已够，不必要求一般包含。合并背景的切强于只在同一背景内转接的规则。

### pedro

[布兰顿 2025 年普芬道夫讲座第三讲，页 97 注 50，对照页 73](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L213) · [Lean 第 419 行](../arguments/Brandom.lean#L419)

> donkey

驴

让佩德罗是驴，另有一只哺乳动物并非驴，可用来回查讲义第 73 页和第 97 页注 50 所列的替换方向。

~~~lean
let D := fun x : Bool => x = true; let M := fun _ : Bool => True; PreRole Animals D M ∧ EndRole Animals D M ∧ ¬PreRole Animals M D ∧ ¬EndRole Animals M D
~~~

**回译**　在只有驴和另一只非驴哺乳动物的保真解释里，哺乳动物前提可换作驴，驴结论可放宽为哺乳动物。两个反方向都有反例。

**范围**　这检验结构封闭时的方向。若另有驴特有的推翻条件，第一项也可能失去。

### three

[第五章命题 95 页 243，参 2025 年讲稿页 97–98](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=34>) · [正文第 215 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L215) · [Lean 第 461 行](../arguments/Brandom.lean#L461)

> conic

锥形的

在一份三值赋值下，分别把待换句放在前提位置和结论位置，检验替换后哪些后承得以保存。

~~~lean
∀ {a b : Val}, (Internal ST a b ↔ (Strict a → Tolerant b)) ∧ (PreRole ST a b ↔ (Strict a → Strict b)) ∧ (EndRole ST a b ↔ (Tolerant a → Tolerant b))
~~~

**回译**　把前提全取高值时有一项结论不取低值记为好。单句后承从高保到非低。前提替换要求从高保到高，结论替换要求从非低保到非低。

**范围**　只在单份赋值上量化所有附加位置。专著命题还要跨锥形模型处理公式集及其角色运算，不能据这条宣布证明了原命题。

### gap

[普芬道夫讲座第三讲，页 97，注 50 前](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>) · [正文第 215 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L215) · [Lean 第 496 行](../arguments/Brandom.lean#L496)

> come apart

分开

在严格至宽容后承中，高到中、中到低两段都能通过，高到低却失效。前提替换和结论替换各在其中一段受阻。

~~~lean
(∀ a, Internal ST a a) ∧ ¬ MixCut ST ∧ Internal ST .high .mid ∧ ¬ PreRole ST .high .mid ∧ EndRole ST .high .mid ∧ Internal ST .mid .low ∧ PreRole ST .mid .low ∧ ¬ EndRole ST .mid .low
~~~

**回译**　每值自反，合并背景切失败。高到中是内部后承，只过结论替换。中到低也是内部后承，只过前提替换。

**范围**　这里使用三种值本身作可添加的项。未断言每一对象语言都有三个常值句。

### noncontradiction

[普芬道夫讲座页 73、98，对照合著书页 244](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=73>) · [正文第 217 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L217) · [Lean 第 522 行](../arguments/Brandom.lean#L522)

> Noncontradiction

不矛盾

LP 允许 A 和非 A 都取中值。此处查不矛盾公式本身的取值和相反前提能否推出任意结论。合著书第 244 页 另用结论列的删除规则表述后一原则的一个版本。

~~~lean
(∀ x, Tolerant (inverse (both x (inverse x)))) ∧ (∃ x, Tolerant x ∧ Tolerant (inverse x) ∧ ¬ Tolerant .low) ∧ ¬ Strict (eitherV .mid (inverse .mid))
~~~

**回译**　用强克莱尼三值表，公式 ¬(A ∧ ¬A) 在 LP 下总有指定值。却有一项与其否定同获指定值而低值结论未获指定值。在 K3 下中值的排中式未获指定值。

**范围**　LP 下公式有指定值不等于禁止同取两边，也不能推出爆炸规则。讲稿写不矛盾时须辨明所指。
