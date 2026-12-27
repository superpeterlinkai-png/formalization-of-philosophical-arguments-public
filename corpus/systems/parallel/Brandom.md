# 布兰顿　逐项对读与反例

[回到本章](../Brandom.md) · [总目](../README.md) · [定义与证明](../arguments/Brandom.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 真值条件在说明语言使用时的作用

### foresee

[〈真与可断言性〉第 141–144 页，F4、F5 与例 5–8](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=7>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L17) · [Lean 第 532 行](../arguments/Brandom.lean#L532)

> I foresee that I will marry Jane.

我预见我将同简结婚。

作者约定把凡是能支持「我将同简结婚」的根据都算作支持预见句的根据，使两句的可断言条件相同。再把它们分别放到同一条件句的前件上。

~~~lean
∀ {S A B : Type} (a : S → A) (b : S → B) (f : S → S) (x y : S), a x = a y → a (f x) ≠ a (f y) → (¬∃ g : A → A, ∀ z, a (f z) = g (a z)) ∧ ((∃ h : A → B → A, ∀ z, a (f z) = h (a z) (b z)) → b x ≠ b y)
~~~

**回译**　若两句可断言条件相同，嵌入同一构造后却有别，单靠原条件便算不出新条件。多给一项若够用，那一项就得能区分两句。

**范围**　F4 和 F5 还有怎样递归计算复合句两种条件的要求。即使某项差别能解释这一个条件句，能否把它当作真值条件还要看它能解释哪些构造。

## 《不一致的逻辑》中的世界叠加与合取

### superposition

[雷舍尔与布兰顿《不一致的逻辑》§4 页 10，参 §5 页 18–19](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=20>) · [正文第 33 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L33) · [Lean 第 7 行](../arguments/Brandom.lean#L7)

> World-disjunction (superposition)

世界的析取，亦称叠加

雷舍尔和布兰顿把两个世界叠加。一个命题只要在其中一个世界里成立，在叠加世界里就成立。这个条件也逐一适用于合取句和否定句。

~~~lean
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ ¬Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

**回译**　取两个通常的一致世界，正句在一个世界成立，否定句在另一个世界成立。合取句在两处都不成立，叠加以后正句、负句各自成立，合取句和恒假句仍不成立。

**范围**　在这个构造中，要让合取句也成立，两项得有同一个成分世界作根据。结论限于这种叠加及所取的成分。

**编者另设的条件检验**　保留肯定与否定各有一个成分世界支持，把第三项改成还存在同一成分世界同时支持二者。

~~~lean
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

[反例与反证](../arguments/Brandom.lean#L650)　两个不同的布尔位置分别使原项和否定成立。没有一个位置可同时支持它们。

## 斯宾诺莎的个体化与莱布尼茨的知觉程度

### repeated

[〈莱布尼茨与知觉的程度〉页 468、470，知觉的来源与内容](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L43) · [Lean 第 629 行](../arguments/Brandom.lean#L629)

> Mere repetition of representative content

仅仅重复表象内容

我今天见到桌子，与你昨天所见可以内容相同，却没有因此在回忆你的经验。另有些后来知觉虽由先前知觉产生，却漏掉了原有内容。

~~~lean
∀ {P C : Type} (G : P → P → Prop) (c : P → Batch C) (x y z : P), (∃ a, c x a ∧ ¬c y a) → (∀ p, c x p ↔ c z p) → G x y → ¬G x z → G x y ∧ ¬ Develops G c x y ∧ Sub (c x) (c z) ∧ ¬ Develops G c x z
~~~

**回译**　设乙由甲产生却漏掉甲的某项内容，丙与甲的内容逐项相同，丙又非由甲产生。则乙虽由甲产生仍未承接甲，丙虽包含甲的全部内容也未承接甲。

**范围**　这里只检验对某一先前知觉的察觉是否成立。后来知觉还可能发展了别的知觉。

### carried

[布兰顿〈莱布尼茨与知觉的程度〉页 468–470](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L43) · [Lean 第 623 行](../arguments/Brandom.lean#L623)

> metaphysical production

形而上学意义的产生

在布兰顿对莱布尼茨的解读中，后来的知觉既要由先前的知觉产生，又要重现或进一步规定先前的内容。

~~~lean
∀ {P C : Type} (G : P → P → Prop) (c : P → Batch C) (x y z : P), Develops G c x y → Develops G c y z → Sub (c x) (c z) ∧ (Develops G c x z ↔ G x z)
~~~

**回译**　若乙承接甲、丙承接乙，丙已包含甲的内容。此时丙承接甲，当且仅当所给的产生关系也从甲连到丙。

**范围**　公式把产生关系留作参数。布兰顿在第 469 页明说产生可传递，依这个条件，两次承接就能保证首尾承接。

## 规范的应用与实质推论

### novel

[〈推论、表达与归纳〉页 275–277，温度概念](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=22>) · [正文第 53 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L53) · [Lean 第 548 行](../arguments/Brandom.lean#L548)

> As new ways of measuring temperature are introduced

随着测量温度的新方法出现

测量温度的方法和由读数可推出的后果都会变化。作者由此说明，采用经验概念所认可的某些推论可能是原来没有的。

~~~lean
∀ {S : Type} (R : S → S → Prop) (G C : S → Prop), Conserves R (fun a b => R a b ∨ G a ∧ C b) ↔ ∀ a b, G a → C b → R a b
~~~

**回译**　若新关系只给旧关系增添每个根据到每个后果的直接过渡，没有新增旧句间的过渡恰在这些配对原已全数认可时。

**范围**　只比较直接的过渡，每一项根据视为已经给足。要评价新推论是否应当认可，还得考察测量方法和据此所作的判断。

## 断言的援用与资格的传递

### window

[《使之明晰》第三章页 192，布料的颜色](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) · [正文第 67 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L67) · [Lean 第 68 行](../arguments/Brandom.lean#L68)

> looking through a tinted window

隔着有色玻璃窗看

甲认为玻璃无色，也认为丙把它当成有色的。依甲的评定，丙的这项承诺会妨碍他援引隔窗看布料的乙来为颜色判断作保。

~~~lean
glass.entitled .judge .source .colour ∧ glass.endorse .judge .plain ∧ Clears glass conflicts .judge .listener .colour ∧ ¬ Route glass conflicts (fun x => x = .plain) .judge .source .listener .colour ∧ Route glass conflicts (fun _ => False) .judge .source .listener .colour
~~~

**回译**　甲承认乙报色有资格，自己承认玻璃无色，归给丙的说法同颜色本身相容。列入无色这一必要条件时援引受阻，漏列时放行。

**范围**　去掉观察条件以后，模型漏报了甲所看到的冲突。甲自己怎样看玻璃，和甲认为丙怎样看玻璃，记在两处。

### obstruction

[《使之明晰》第三章页 192，丙援引乙](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) · [正文第 67 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L67) · [Lean 第 42 行](../arguments/Brandom.lean#L42)

> some claim incompatible with q

某项同 q 不相容的主张

乙的报告要靠理由 q 才有根据。依甲看来，若丙已经承诺了同 q 冲突的内容，丙援引乙来为同一句话作保就遇到了阻碍。

~~~lean
∀ {A S : Type} (book : Score A S) (opp : S → S → Prop) (presupp : S → Prop) (i j k : A) (x : S), book.entitled i j x → Clears book opp i k x → (¬ Route book opp presupp i j k x ↔ ∃ q u, presupp q ∧ book.commit i k u ∧ opp u q)
~~~

**回译**　在原报告有资格、听者同报告内容无直接冲突时，这条转授路径失败恰好能找出一个依赖条件和一个被归给听者的承诺相冲突。

**范围**　证明按经典逻辑，从一条指定路径上的检验失败找出冲突。其他根据仍须逐一另查。

### provenance

[《使之明晰》第三章页 175–177](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=199>) · [正文第 69 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L69) · [Lean 第 86 行](../arguments/Brandom.lean#L86)

> inheritance of entitlement by communication

通过交流承接资格

交流可把为同一内容作保的责任转请原发言人承担。追问下去，答辩还可能转而援引别的内容为理由。布兰顿以默认资格和有根据的质疑说明实际的追问怎样开始、怎样停下来。

~~~lean
∀ {A : Type} {base : A → Prop} {step : A → A → Prop} {x : A} {n : Nat}, Credit base step x n → ∃ y, base y
~~~

**回译**　只准从起点获得资格或沿链接传递，任一有限的转授证明都能找回至少一处起点。

**范围**　证明只检查给定的有限转授记录。起点可以是尚未受到有效质疑、因而默认有资格的发言。

### twoAssessors

[《使之明晰》第四章第 202 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=226>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L73) · [Lean 第 22 行](../arguments/Brandom.lean#L22)

> taking someone to be a knower

把某人看作知者

说你知道 p，我把相信 p 及其资格归给你，还亲自认可 p。两位记分人可以对前两项作同样的归属。

~~~lean
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse j x) ∧ (¬book.endorse j x → i ≠ j)
~~~

**回译**　两位记分人对某人的承诺及资格看法相同，第一位作了知识归属。第二位是否也这样归属取决于其本人是否承接同一内容。若不承接，两人有别。

**范围**　“知道”在这里按记分人作知识归属所承担的三项责任来分析。其中亲自认可 p 仍与亲自取得说 p 的资格有别。

**编者另设的条件检验**　两位记分人都把相同的承诺和资格归给报告者，据此把第二位自己的认同换成第一位的认同。

~~~lean
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse i x) ∧ (¬book.endorse j x → i ≠ j)
~~~

[反例与反证](../arguments/Brandom.lean#L642)　两人都承认报告者有承诺、有资格，只有第一位认同报告内容。第二位的知识归属就与第一位不同。

## 可靠的辨认与事后的辩护

### barns

[〈可靠论的洞见和盲点〉作者存本页 9–11、13](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=11>) · [正文第 99 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L99) · [Lean 第 560 行](../arguments/Brandom.lean#L560)

> Which is the correct reference class?

哪一个才是正确的参照类？

眼前这座谷仓始终是真的。把其他真假谷仓算进来，按此处、全县、全州、全国考察，辨认的可靠性会怎样变化，取决于各地布景的分布。

~~~lean
∀ k : Nat, 0 < k → Enough k 1 0 ∧ ¬ Enough k 1 2 ∧ Enough k (k*2) 2 ∧ ¬ Enough k (k*2) 3 ∧ 1 < k*2
~~~

**回译**　取正整数 k，让真例数至少为假例的 k 倍才算通过。从一真零假，到一真两假，再到2k 真两假、2k 真三假，判定依次通过、不过、通过、不过，并且第三次确有真例增添。

**范围**　模型另配数目和门槛，记录四批总数，未给每座谷仓编号。原文还把参照类扩到全世界。

## 从物与从言的归属、替代和回指

### counsel

[《使之明晰》第八章页 505–506](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=241>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L105) · [Lean 第 96 行](../arguments/Brandom.lean#L96)

> a trustworthy witness

一位可信的证人

作证者被检察官称为惯于说谎的人。辩护人愿意承认自己信任刚才作证的那个人。检察官作从物归属时要自己为前一种称呼负责。

~~~lean
∀ {A : Type} (prosecutor defence trust : A → Prop), (∃ x, prosecutor x ∧ trust x) → (∀ x, defence x → ¬trust x) → About prosecutor trust ∧ ¬ About defence trust ∧ ∃ x, prosecutor x ∧ ¬defence x
~~~

**回译**　检方列作惯于说谎者的一人正被辩方当作可信证人。再设辩方不信任任何自己列作惯于说谎的人。依检方的描述可以作出的这项归属，换成辩方自己的分类便得不到。

**范围**　第二项条件是本例为分开两种读法而加的。记录中只涉及证人和双方对人的分类。

### walking

[《使之明晰》第六章页 371–372](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=107>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L107) · [Lean 第 219 行](../arguments/Brandom.lean#L219)

> Benjamin Franklin walked

富兰克林走了路

原文先把富兰克林换成美国首任邮政总长，再以双焦眼镜发明者说明单称词项的双向互换。从走路推到移动，替换谓词的推论却有方向。

~~~lean
∀ {X : Type} (a b : X), a = b → ∀ walk move : X → Prop, (∀ x, walk x → move x) → (∃ x, move x ∧ ¬walk x) → (∀ f : X → Prop, f a ↔ f b) ∧ (∀ x, walk x → move x) ∧ ¬ (∀ x, move x → walk x)
~~~

**回译**　若两名已经给定同一对象，在外延框架里可正反替换。若走路必移动且有不靠走路移动者，谓词推论没有普遍逆向。

**范围**　这里把名称同指和确有动而未走者作为条件。布兰顿借替换方式来刻画两类表达式，证明从给定的同指出发。

## 众人的一致、自我归属与客观性

### outside

[《使之明晰》第八章页 605，条件 iii](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=341>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L123) · [Lean 第 568 行](../arguments/Brandom.lean#L568)

> Moore's paradox

摩尔悖论

我没有资格一并说 p 和「我没这样主张」。布兰顿提醒读者，别人可以对事情如此和我没有这样主张这两项同时有资格。

~~~lean
∀ {P C : Type} (s : Score P C) (m x : P) (p n : C), (∀ j, s.entitled j m p → ¬s.entitled j m n) → (s.entitled m x p ∧ s.entitled m x n) → x ≠ m ∧ ¬ (∀ j z, s.entitled j z p → ¬s.entitled j z n)
~~~

**回译**　若各评判人都不把这两资格同时归给我，而我能同时归给某人，则此人有别于我，并且普遍排斥两项同归任何人的规则不成立。

**范围**　模型把我能将两项资格一同归给某人列作前提。无论谁在作判断，第二句话中的「我」都指同一人。

### selfReport

[《使之明晰》第八章页 606，条件 iv](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=342>) · [正文第 125 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L125) · [Lean 第 577 行](../arguments/Brandom.lean#L577)

> the same does not go for entitlements

资格却并不随之这样传递

第 606 页区分由 p 到「我主张 p」的承诺联系和相应的资格联系。一个人兼负两项不相容的承诺，仍可以如实报告其中一项。

~~~lean
∀ {P C : Type} (s : Score P C) (a b : P) (p q u : C), (s.commit a b p ↔ s.commit a b u) → (s.commit a b p ∧ s.commit a b q) → (s.commit a b q → ¬s.entitled a b p) → (s.commit a b p → ¬s.entitled a b q) → s.entitled a b u → s.commit a b u ∧ ¬s.entitled a b p ∧ ¬s.entitled a b q ∧ ¬(s.entitled a b u → s.entitled a b p)
~~~

**回译**　按甲的记分，乙承担 p 当且仅当乙承担自述 u。若乙兼负 p、q 两项承诺，任一承诺都使乙失去另一项的资格，且乙有资格作此自述，那么乙承担 u，却既无 p 的资格也无 q 的资格。有资格自述不足以保证有资格承担 p。

**范围**　甲和乙可以是同一人。能够有资格作出自述是这个例子的条件。

## 实践推理、意图与偏好

### lecture

[《在说与做之间》第二讲附论页 61–63，开讲](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=89>) · [正文第 135 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L135) · [Lean 第 109 行](../arguments/Brandom.lean#L109)

> The clock reads 5:05 now

钟现在指着五点零五分

讲课时间早已订好，认出钟现在指着五点零五分，才把原先的打算接到「我现在就讲」的意图上。

~~~lean
∀ read : Nat → Nat, (∀ t, Activated (fun n => n = 305) read t ↔ t = 305) ↔ read 305 = 305 ∧ ∀ t, read t = 305 → t = 305
~~~

**回译**　把五点零五记为第 305 分。若只靠这个读数激活打算，恰在规定时刻激活，等价于那时读对且别时不误报这个读数。

**范围**　这里把日期、地点和说话人固定下来。证明检验凭一次读数辨认时刻的办法，后续行动能否成功另有条件。

### cycle

[〈偏好的表达表达什么？〉2011 年稿页 10–11](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=10>) · [正文第 137 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L137) · [Lean 第 591 行](../arguments/Brandom.lean#L591)

> cyclical, intransitive choices

循环而不传递的选择

若三次选择形成严格循环，给各选项都配一个固定的效用数就得满足三个首尾相接的严格不等式。布兰顿由此转向选择行为同认可一种偏好的关系。

~~~lean
∀ {X : Type} (a b c : X), ¬∃ u : X → Nat, u b < u a ∧ u c < u b ∧ u a < u c
~~~

**回译**　固定同一背景，不能用一份自然数效用表同时严格排列甲胜乙、乙胜丙、丙胜甲。

**范围**　反例限制的是以同一组数值表示三次严格偏好的办法。要看说出偏好有什么后果，还得追踪当事人就后来的选择承担了什么。

### ten

[〈偏好的表达表达什么？〉页 36–37](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=36>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L139) · [Lean 第 598 行](../arguments/Brandom.lean#L598)

> the airport tomorrow morning at ten

明天上午十点到机场

我许诺明早十点送你去机场，仍能再许诺同一时刻送儿子去河边练赛艇。两处相距很远，两项各能履行却不能同履。许下第一项就没有资格再许第二项。

~~~lean
∀ {S : Type} (p q : S → Prop) (x y : S), p x → q y → (∀ z, p z → ¬q z) → x ≠ y ∧ (∃ s, p s) ∧ (∃ s, q s) ∧ ¬ Performable p q
~~~

**回译**　若有去机场的安排和去河边的安排而任何安排都不能同做两事，这两份安排不同，两事各可做到却不可同做。

**范围**　时间和距离在证明中合成不能同时履行的条件。原文借这个例子区分能许下两个诺言与对两个诺言同时有资格。

## 三角性、点引号和表达式的功能

### german

[〈塞拉斯、康德与独立于心灵的世界的结构〉2026 年 5 月 14 日稿，页 27](<https://sites.pitt.edu/~rbrandom/Texts/SKSMIW%2026-5-14%20d.pdf#page=27>) · [正文第 245 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L245) · [Lean 第 120 行](../arguments/Brandom.lean#L120)

> obligate monoglot German speakers

只能说德语的人

布兰顿解释塞拉斯的分配式单称词时，区分我们用来示范的英语词，和所谈世界中起相应作用的一次次德语用例。

~~~lean
∀ {T R : Type} (role : T → R) (there en : T → Prop) (e g : T), en e → (∀ x, there x → ¬en x) → there g → role g = role e → ¬there e ∧ (∃ x, there x ∧ role x = role e) ∧ ¬∃ x, there x ∧ en x
~~~

**回译**　被谈的世界没有英语标记，那里却有和我们用的英语样本担当同一作用的标记。示范样本本身不在那个世界中。

**范围**　证明把角色当作归类的依据。若所谈世界中从未有过说话者，就需另行说明能否算入仅仅可能的语言。

## 同一指示对象上的相容与排斥

### triangle

[《对象和属性的形而上学三论》第一篇第 IV–V 节，页 17–21](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=18>) · [正文第 255 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L255) · [Lean 第 610 行](../arguments/Brandom.lean#L610)

> unit of account

判定不相容时所用的同一单位

「那」若回指第一次说的「这」，最初的指示便能在另一次判断中继续起作用。三角与圆的排斥要落实到这同一项上。

~~~lean
∀ {T U : Type} (k : T → U) (a b : T), TwoFeatures (k a) (k b) ↔ k a ≠ k b
~~~

**回译**　两个单位有别，当且仅当能选出一对处处互斥的谓词，分别适用于这两次指示所依的单位。

**范围**　反向取单点谓词。若已有指定的三角和圆两个性质，分属不同单位只让这项排斥不生效，并不保证形状属实。

## 相互承认、先例的重述与宽恕

### precedent

[〈法律概念确定的黑格尔式模型〉页 33–36](<https://sites.pitt.edu/~rbrandom/Texts/A_Hegelian_Model_of_Legal_Concept_Determ.pdf#page=17>) · [正文第 261 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L261) · [Lean 第 232 行](../arguments/Brandom.lean#L232)

> Prior uses do not determine

先前的用法并不决定……

没有预先规定的成文法或定义时，法官须选出哪些判决是先例，说明新旧案件的哪些相似之处足以支持沿用先例。

~~~lean
∀ {X : Type} (record decide : X → Prop) (n : X), ¬record n → ∃ f g : X → Prop, Answerable record decide f ∧ Answerable record decide g ∧ f n ∧ ¬g n
~~~

**回译**　一个案子从未收在记录中，就有两种分类在旧案上都照原判，在此案却相反。

**范围**　模型只保留旧案判决的结果。要评价判决的理由，还得考察法官如何重述旧案、后人怎样援引这次判决。

## 不相容语义学中的持续性与切规则

### spread

[《在说与做之间》第五讲，附录一 2.1，页 143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=170>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L271) · [Lean 第 254 行](../arguments/Brandom.lean#L254)

> Weakening

弱化

一批句子若能同结论列中的每句话分别冲突，就拿来同前提合并，考察合并后是否总不融贯。这种读法把右侧多项当作析取。

~~~lean
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V, Consequence I X Y → Consequence I (Join X U) (Join Y V)
~~~

**回译**　若不融贯在所有有关扩充下都保留，那么一条成立的后承，任给前提或结论添项仍成立。

**范围**　书中右侧限于有限集，这里证明推广到任意右集的同一条款。左侧添项用到持续性，右侧添项只减少检验对象。

### mixing

[《在说与做之间》第五讲，附录一 2.2，页 143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=170>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L271) · [Lean 第 261 行](../arguments/Brandom.lean#L261)

> Cut

切

第一条后承把 p 列为候选结论之一，第二条用 p 作前提。检验时把第二条的其余前提并到原来的检验集中。

~~~lean
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V p, Consequence I X (Add Y p) → Consequence I (Add U p) V → Consequence I (Join X U) (Join Y V)
~~~

**回译**　若不融贯向上保持，由 X 得 Y 或 p，且由 U 和 p 得 V，就能合用 X 和 U，得到 Y 或 V。

**范围**　两处背景可以不同。合并前提后，还要保留检验集与第一条其余候选结论的每一项冲突，这里用到了持续性。

### finiteCaveat

[《在说与做之间》页 141–143，持续性公式与 2.1](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=168>) · [正文第 275 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L275) · [Lean 第 293 行](../arguments/Brandom.lean#L293)

> For ﬁnite X, Y

对有限的 X、Y

第 141 页把持续性的量词写在有限集上，第 142 页用整个幂集来定义后承。此处用一个只含原子句的例子检验两条合用的结果。

~~~lean
FiniteUp Unusual ∧ Unusual (One 0) ∧ Consequence Unusual (One 2) (One 2) ∧ ¬ Consequence Unusual (Add (One 2) 1) (One 2)
~~~

**回译**　给定的不融贯判准满足任意两有限集间的持续性，单含零已不融贯。从二得二成立，添一为前提却不成立。

**范围**　前提和结论都有限，区分它们的是一个无限检验集。若检验也限于有限，或持续性遍及任意扩充，此反例就被挡住。

### witnessExtension

[《在说与做之间》页 142，后承定义前后](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>) · [正文第 275 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L275) · [Lean 第 314 行](../arguments/Brandom.lean#L314)

> X can be an inﬁnite set

X 可以是无限集

第 142 页允许无限前提。为把有限部分上的检验延伸到全体，这里另约定，一组句子不融贯当且仅当其中一组有限的句子已不融贯。

~~~lean
∀ {F : Type} (small I : Batch F → Prop), (∀ X, I X ↔ ∃ Y, small Y ∧ Sub Y X ∧ I Y) → Persists I
~~~

**回译**　若任一集不融贯恰在它含某个小而不融贯的子集，那么所有扩充都保持不融贯。

**范围**　小可以取作有限。双向条件说的是同一框架中哪些集合不融贯。附录三的紧致性还涉及选取框架。

### collapseBox

[《在说与做之间》页 142–144，LI 与 3.1–3.3](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L277) · [Lean 第 328 行](../arguments/Brandom.lean#L328)

> L Introduction

必然算子的引入

第 142 页关于必然的子句中，第二项要求有一份相容的材料推不出 p。后承符号上的斜划影响这项要求的方向。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ X p, I (Add X (L p)) ↔ I X ∨ ¬ Forces I NoItems p
~~~

**回译**　依 LI 和一般持续性，给 X 添入「必然 p」后不融贯，恰在 X 本已不融贯，或者空前提推不出 p 时。空前提若能推出 p，任一候选材料都能推出 p。若推不出，在 X 融贯时空集自己就是所需的相容材料。

**范围**　分情况时用了经典逻辑。有效性始终相对于给定的不相容框架。

### modalT

[《在说与做之间》第五讲，附录一 3.5，页 144](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=171>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L277) · [Lean 第 353 行](../arguments/Brandom.lean#L353)

> T axiom

模态公理 T

若 X 本来融贯，添 p 却会冲突，空前提就推不出 p。用空集作与 X 相容的材料，LI 也使 X 与「必然 p」冲突。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I (One (L p)) p
~~~

**回译**　以 LI 和一般持续性为条件，凡添入 p 就不融贯的检验集，添入「必然 p」也不融贯，故由「必然 p」可得 p。

**范围**　这是单一结论后承。用到的检验项是同一框架中的句子集。

### necessitate

[《在说与做之间》第五讲，附录一 3.4，页 144](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=171>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L277) · [Lean 第 366 行](../arguments/Brandom.lean#L366)

> Necessitation

必然化

若空前提可推出 p，扩大前提以后也能推出 p。于是 LI 中找得到相容材料却推不出 p 的条件不可能满足。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I NoItems p → Forces I NoItems (L p)
~~~

**回译**　给定一般持续性和 LI，凡由空前提可推出的 p，空前提也可推出「必然 p」。

**范围**　前一项的前提必须为空。若给定某些特定前提才能推出 p，就不能据此排除别的材料推不出 p。

## 可撤销的理由、不相容的对称性与弱化

### asymmetry

[赫洛比尔、布兰顿《逻辑的理由，理由的逻辑》第一章布兰顿执笔，页 50](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=22>) · [正文第 285 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L285) · [Lean 第 132 行](../arguments/Brandom.lean#L132)

> This argument is not decisive

到这里论证还没有决定性

第 50 页指出，从承诺 A 排除对 B 的资格，可以得出两项资格不能并存。若要从承诺 B 排除对 A 的资格，还得另给理由。

~~~lean
∃ a b ea eb : Bool → Prop, (∀ k, ea k → a k) ∧ (∀ k, eb k → b k) ∧ (∃ k, ea k) ∧ (∃ k, eb k) ∧ Bars a eb ∧ (∀ k, ¬ (ea k ∧ eb k)) ∧ ¬ Bars b ea
~~~

**回译**　有两种记分状态，各项资格都连着相应承诺且各有实例。承担 A 时无 B 的资格，两资格从未并存，承担 B 却仍可有 A 的资格。

**范围**　这个例子检验由资格不能并存到承诺反向排斥资格的一步。作者在第 51–52 页转而考察对话中怎样提出反对。

### reassertion

[同书第一章页 51，撤回后重说的论证](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=23>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L287) · [Lean 第 146 行](../arguments/Brandom.lean#L146)

> immediately reassert A

随即重新断言 A

先收回 A，保留 B，再重说 A。若只准用留下的 B 挑战刚说的 A，重现原先的反对就需要从 B 到 A 的排斥。

~~~lean
∀ {X : Type} (f : X → X → Prop), (∀ x y, f x y → Blocks f (fun u => u = y) x) ↔ ∀ x y, f x y → f y x
~~~

**回译**　若曾可凭 x 反对 y，留下 y 单独反对重提的 x 总能奏效，恰当且仅当排斥关系对称。

**范围**　这里每次只许从留下的一项出发，质疑刚重提的一项。这一限制决定了为何需要反向排斥。

### reconsider

[同书第一章页 52，检查全部承诺](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=24>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L287) · [Lean 第 199 行](../arguments/Brandom.lean#L199)

> whole set of commitments

整套承诺

依作者提出的整套检查，若 A 排斥 B，先说谁都能查出 B 无资格。这个结果还没有判定重说的 A 自己无资格。

~~~lean
∀ {A : Type} (f : A → A → Prop) (x y : A), f x y → Objection f (fun z => z = x ∨ z = y) ∧ Objection f (fun z => z = y ∨ z = x)
~~~

**回译**　只要有 x 指向 y 的一项排斥，每次在全部承诺中重新寻找有向冲突，先后两种次序都能报告有问题。

**范围**　重查整套承诺能发现同一项 B 失去资格。若反对的对象限定为刚重说的 A，就还需要排斥关系指向 A。

### weakening

[同书第二章布兰顿执笔，页 79，转引 Hlobil 2016 的推演](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=25>) · [正文第 293 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L293) · [Lean 第 166 行](../arguments/Brandom.lean#L166)

> forces MO (Hlobil, 2016)

使单调性成为推论结果（赫洛比尔，2016）

条件句若能把加前提后的推论双向明说，再许直接取用已列前提和累积传递，便能把任意新增的一项送入原有前提。

~~~lean
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → CT R → ∀ g a b, R g a → R (Add g b) a
~~~

**回译**　包含、双向条件式规则和共用背景的单项切同时成立，那么任意添加一条前提不会丢掉原结论。

**范围**　条件句是所研究语言中的表达式。证明每次增加一条前提，重复有限次即可增加有限项。对任意无限扩充还须另给理由。

### definiteCost

[同书第二章页 80，保守扩充的代价](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=26>) · [正文第 293 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L293) · [Lean 第 174 行](../arguments/Brandom.lean#L174)

> forego CT as a global principle

放弃把累积传递当作全局原则

以企鹅使通常的飞行推断失效为例。保留反例、前提包含规则及能明说推论的条件式，便须限制累积传递的适用。

~~~lean
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → ∀ (g : S → Prop) (a b : S), R g a → ¬R (Add g b) a → ¬ CT R
~~~

**回译**　原推论在添加某项后失效，在包含与条件式双向规则下，就不能再对这套关系无条件使用累积传递。

**范围**　这里以扩充后仍保留旧推论的成败为条件。第三章第 114 页的事实 3 另就 NMMS 给出保守扩充的结果。

### downward

[同书第四章 Hlobil 执笔，页 201，命题 53](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=44>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L297) · [Lean 第 207 行](../arguments/Brandom.lean#L207)

> Downward-Closure

可能状态向下封闭

原先使前提真、使结论假的事态合在一起已不可能。若可能性向所有部分传递，再添别的事态也无法使这个整体变得可能。

~~~lean
∀ {X : Type} (p : X → Prop) (join : X → X → X), (∀ a b, p (join a b) → p a) ↔ ∀ s : X → Prop, (∀ a, s a → ¬p a) → ∀ a b, s a → ¬p (join a b)
~~~

**回译**　合并后可能就要求原状态可能，等价于任取一批不可能的状态，它们各自再合并任何状态都仍不可能。

**范围**　反向证明要用单个事态作检验。第 177 页假设 39 保证可以给这样的事态配一句话，使它成为该句话唯一的使真者。

### transport

[同书第五章 Hlobil 执笔，页 213–215，定义 63–65](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=6>) · [正文第 299 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L299) · [Lean 第 184 行](../arguments/Brandom.lean#L184)

> parallel additions of premises or conclusions

平行地添加前提或结论

第五章以可使候选推论成立的附加背景的范围来规定角色。在各对背景下同成同败的候选推论，算起同一种作用。

~~~lean
∀ {F : Type} (good : (F → Prop) → (F → Prop) → Prop) (p q u v : F → Prop), (∀ a b, Robust good p q a b ↔ Robust good u v a b) → ∀ i j a b, Robust good (Join p i) (Join q j) a b ↔ Robust good (Join u i) (Join v j) a b
~~~

**回译**　两项在每种前提和结论的添加下同成同败，先给它们添上同一对材料，以后仍同成同败。

**范围**　集合并的结合律让两次添加可以合成一次。每项推论自身的成败仍能改变。这里先取单个候选，书中还处理候选推论的集合。

## 佩德罗例中的前提替换和结论替换

### roles

[赫洛比尔、布兰顿合著《逻辑的理由，理由的逻辑》第五章，赫洛比尔主笔，页 278 注 16，参布兰顿 2025 年讲稿注 50](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=69>) · [正文第 303 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L303) · [Lean 第 388 行](../arguments/Brandom.lean#L388)

> context-mixing Cut

允许合并背景的切规则

合著书注 16 从前提替换推到反向的结论替换。把中间用到的单句后承也列出来，就可以核对三种检验。

~~~lean
∀ {F : Type} (R : Seq F), (∀ x, Internal R x x) → MixCut R → ∀ a b, (PreRole R a b ↔ Internal R a b) ∧ (EndRole R a b ↔ Internal R a b)
~~~

**回译**　若每句支持自身又允许合并背景来切，从甲到乙，恰在任何用乙作前提的好推论都能换上甲，也恰在任何得甲为结论的好推论都能换成得乙。

**范围**　单句自反已够，不必要求一般包含。合并背景的切强于只在同一背景内转接的规则。

### pedro

[布兰顿 2025 年普芬道夫讲座第三讲，页 97 注 50，对照页 73](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>) · [正文第 305 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L305) · [Lean 第 419 行](../arguments/Brandom.lean#L419)

> ‘Pedro is a donkey’ implies ‘Pedro is a mammal,’

「佩德罗是驴」推出「佩德罗是哺乳动物」

把佩德罗可能是驴或是另一种哺乳动物作为两种情况，核对讲义第 73 页、第 97 页首段和注 50 所列的替换方向。

~~~lean
let D := fun x : Bool => x = true; let M := fun _ : Bool => True; PreRole Animals D M ∧ EndRole Animals D M ∧ ¬PreRole Animals M D ∧ ¬EndRole Animals M D
~~~

**回译**　在只有驴和另一只非驴哺乳动物的保真解释里，哺乳动物前提可换作驴，驴结论可放宽为哺乳动物。两个反方向都有反例。

**范围**　讲义注 50 所用的方向与此一致。第 73 页两处范围包含及第 97 页首段的真子集说法方向相反。

### three

[第五章命题 95 页 243，参 2025 年讲稿页 97–98](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=34>) · [正文第 309 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L309) · [Lean 第 461 行](../arguments/Brandom.lean#L461)

> all conic implication-space models

所有锥形推论空间模型

在一份三值赋值下，分别把待换句放在前提位置和结论位置，检验替换后哪些后承得以保存。

~~~lean
∀ {a b : Val}, (Internal ST a b ↔ (Strict a → Tolerant b)) ∧ (PreRole ST a b ↔ (Strict a → Strict b)) ∧ (EndRole ST a b ↔ (Tolerant a → Tolerant b))
~~~

**回译**　把前提全取高值时有一项结论不取低值记为好。单句后承从高保到非低。前提替换要求从高保到高，结论替换要求从非低保到非低。

**范围**　这里在一份赋值下遍取附加的前提和结论。命题 95 还要在所有锥形模型上解释成组公式的角色怎样合成。

### gap

[普芬道夫讲座第三讲，页 97，注 50 前](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>) · [正文第 309 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L309) · [Lean 第 496 行](../arguments/Brandom.lean#L496)

> where transitivity fails, these notions can come apart

传递性失效时，这些概念可以分离

在严格至宽容后承中，高到中、中到低两段都能通过，高到低却失效。前提替换和结论替换各在其中一段受阻。

~~~lean
(∀ a, Internal ST a a) ∧ ¬ MixCut ST ∧ Internal ST .high .mid ∧ ¬ PreRole ST .high .mid ∧ EndRole ST .high .mid ∧ Internal ST .mid .low ∧ PreRole ST .mid .low ∧ ¬ EndRole ST .mid .low
~~~

**回译**　每值自反，合并背景切失败。高到中是内部后承，只过结论替换。中到低也是内部后承，只过前提替换。

**范围**　这里直接用三个值作可添加的项。在特定语言中使用这个例子，还要有能取相应值的语句。

### noncontradiction

[普芬道夫讲座页 73、98，对照合著书页 244](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=73>) · [正文第 313 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L313) · [Lean 第 522 行](../arguments/Brandom.lean#L522)

> LP invalidates Noncontradiction

LP 中不矛盾失效

讲义用「不矛盾」概括 LP 的特点。有必要分清公式 ¬(A ∧ ¬A) 能否恒取指定值，A 与非 A 能否同获指定值，以及从这两项能否推出任意结论。

~~~lean
(∀ x, Tolerant (inverse (both x (inverse x)))) ∧ (∃ x, Tolerant x ∧ Tolerant (inverse x) ∧ ¬ Tolerant .low) ∧ ¬ Strict (eitherV .mid (inverse .mid))
~~~

**回译**　用强克莱尼三值表，公式 ¬(A ∧ ¬A) 在 LP 下总有指定值。却有一项与其否定同获指定值而低值结论未获指定值。在 K3 下中值的排中式未获指定值。

**范围**　合著书第 244 页另外把爆炸原则的一个版本写成从结论列中删去「A 且非 A」的规则。
