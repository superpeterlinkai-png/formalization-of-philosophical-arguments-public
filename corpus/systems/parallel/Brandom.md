# 布兰顿　逐项对读与反例

[回到本章](../Brandom.md) · [总目](../README.md) · [定义与证明](../arguments/Brandom.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 真值条件在说明语言使用时的作用

### foresee

[〈真与可断言性〉第 141–145 页，F4、F5 与例 5–8](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=7>) · [正文第 19 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L19) · [Lean 第 638 行](../arguments/Brandom.lean#L638)

> I foresee that I will marry Jane.

我预见我将同简结婚。

作者约定「我将和简结婚」与「我预见自己将和简结婚」单说时所需根据相同。放在「如果……我将不再是单身汉」的前件位置，用到的根据便有不同。

~~~lean
∀ {S I A B : Type} (license : S → A) (aux : S → B) (form : I → S → S) (i : I) (x y : S), license x = license y → license (form i x) ≠ license (form i y) → (¬ ∃ g : A → A, ∀ s, license (form i s) = g (license s)) ∧ ((∀ j, ∃ g : A → B → A, ∀ s, license (form j s) = g (license s) (aux s)) → aux x ≠ aux y ∧ ((∀ j, ∃ f : B → A → B, ∀ s, aux (form j s) = f (aux s) (license s)) → ∀ frames u v, license u = license v → aux u = aux v → license (Nest form frames u) = license (Nest form frames v) ∧ aux (Nest form frames u) = aux (Nest form frames v)))
~~~

**回译**　若两句的可断言条件相同，嵌入后却不同，单靠原条件便算不出新条件。若能依 F4 用原条件和一项辅助条件来算，这两句的辅助条件便须有别。若再有 F5，凡两项条件都相同的句子，经相同的有限次嵌入，两项仍都相同。

**范围**　把每次嵌入看作只留一个空位的句框。F5 用原来两项计算复句的辅助条件。真值条件何以能担当这个角色，还要看文章随后讨论的表达与陈述。

## 《不一致的逻辑》中的世界叠加与合取

### superposition

[雷舍尔、布兰顿《不一致的逻辑》§4 第 10 页，§5 第 18–19 页，肯定前件的两种写法](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=20>) · [正文第 39 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L39) · [Lean 第 10 行](../arguments/Brandom.lean#L10)

> World-disjunction (superposition)

世界的析取，亦称叠加

雷舍尔与布兰顿先在每个成分世界里判定整句话成立与否。只要有一个成分支持这句话，它就在叠加世界成立。第 19 页用两个都没有 q 的世界考察肯定前件。

~~~lean
∀ (p q : World → Prop), (p .first ∧ ¬ q .first) → (¬ p .second ∧ ¬ q .second) → Plus p ∧ Plus (fun w => ¬ p w) ∧ ¬ Plus (fun w => p w ∧ ¬ p w) ∧ Plus (fun w => p w → q w) ∧ ¬ Plus q ∧ (∀ a b : World → Prop, Plus (fun w => a w ∧ (a w → b w)) → Plus b)
~~~

**回译**　第一世界有 p 而没有 q，第二世界既没有 p 也没有 q。叠加中 p 和非 p 各自成立，合取不成立。p → q 也成立，q 却不成立。若 a 与 a → b 的合取成立，b 一定成立。

**范围**　两个成分里各用通常的实质条件句。最后一步能用，是因同一成分已经给齐了两项前提。第 18 页区分的是世界中的成立、演绎规则和由定理得到定理的规则。

**编者另设的条件检验**　把前件和条件句在同一个成分世界成立，改为它们分别在叠加世界里成立。

~~~lean
∀ (p q : World → Prop), (p .first ∧ ¬ q .first) → (¬ p .second ∧ ¬ q .second) → Plus p ∧ Plus (fun w => ¬ p w) ∧ ¬ Plus (fun w => p w ∧ ¬ p w) ∧ Plus (fun w => p w → q w) ∧ ¬ Plus q ∧ (∀ a b : World → Prop, Plus a → Plus (fun w => a w → b w) → Plus b)
~~~

[反例与反证](../arguments/Brandom.lean#L816)　照第 19 页的例子，第一世界有 p 而没有 q。第二世界既没有 p 也没有 q，实质条件句 p → q 在那里成立。叠加得到 p 与条件句，仍得不到 q。

## 斯宾诺莎的个体化与莱布尼茨的知觉程度

### repeated

[〈莱布尼茨与知觉的程度〉原刊第 468–470 页，桌子与事后记起](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>) · [正文第 49 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L49) · [Lean 第 788 行](../arguments/Brandom.lean#L788)

> Mere repetition of representative content

仅仅重复表象内容

我今天看桌子的知觉即便重现你昨天所见，也不是我记起了你的经验。反过来，我自己一度未曾留意的事却能在事后想起。布兰顿分两处说明这两项判断。

~~~lean
∀ {P C : Type} (gen : P → P → Prop) (c : P → Batch C), (∀ x y z, gen x y → gen y z → gen x z) → ∀ (x y z other : P), gen x y → gen y z → (∃ p, c x p ∧ ¬ c y p) → Sub (c x) (c z) → (∀ p, c x p ↔ c other p) → ¬ gen x other → ¬ Develops gen c x y ∧ Develops gen c x z ∧ Sub (c x) (c other) ∧ ¬ Develops gen c x other
~~~

**回译**　若甲产生乙、乙产生丙，乙漏去甲的一项内容，丙却包有甲的全部内容，那么乙没有承接甲，丙却承接了甲。另一知觉若同甲内容全同却非甲所生，就虽包含甲的范围，仍没有承接甲。

**范围**　第一处用产生的传递性。第二处用的是两人的来历不同。两种情形都只问后来的知觉与指定的先前知觉有什么关系。

### carried

[布兰顿〈莱布尼茨与知觉的程度〉原刊第 468–469 页，产生与发展](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L51) · [Lean 第 779 行](../arguments/Brandom.lean#L779)

> metaphysical production

形而上学意义的产生

布兰顿重构莱布尼茨所说的察觉。后一知觉由前一知觉产生，还须重现或详述其内容。第 469 页明说这种产生可以传递。

~~~lean
∀ {P C : Type} (gen : P → P → Prop) (c : P → Batch C), (∀ x y z, gen x y → gen y z → gen x z) → ∀ (x y z : P), gen x y → gen y z → ((Develops gen c x z ↔ Sub (c x) (c z)) ∧ (Develops gen c x y → Develops gen c y z → Develops gen c x z))
~~~

**回译**　若甲产生乙、乙产生丙，依产生的传递性，丙承接甲恰在丙的表达范围包含甲的范围时。若乙已经承接甲，丙又承接乙，首尾也就必有这样的承接。

**范围**　包含容许两者范围相同。这里说的产生是依同一单子的法则而有的产生。承接指在此读法下后一知觉使前一知觉本身得到察觉。

## 规范的应用与实质推论

### novel

[〈推论、表达与归纳〉页 275–277，温度概念](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=22>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L65) · [Lean 第 672 行](../arguments/Brandom.lean#L672)

> As new ways of measuring temperature are introduced

随着测量温度的新方法出现

引入一个词，同时认可使用它的根据和由它引出的后果，就可能让两句原来都能说的话有了新的推论联系。布兰顿以贬称和新测温方法说明新联系还须受评价。

~~~lean
∀ {S : Type} (old : S → Prop) (before after : S → S → Prop) (ground use result : S), old ground → old result → after ground use → after use result → (after ground use → after use result → after ground result) → ¬ before ground result → after ground result ∧ ¬ Conserves old before after
~~~

**回译**　设根据与后果都是旧语句。现在允许从根据用上这个概念，又从用上这个概念得到后果。若这两步在此处可合用，所得过渡原来又未被认可，现有用法就许可了这一过渡，因而不保守。

**范围**　只把两步在这一处能接通列为条件。新颖与否相对于给定的旧推论实践。温度的例子说明，应否接受还须另看理由。

## 断言的援用与资格的传递

### window

[《使之明晰》第三章第 192 页，布料颜色与玻璃窗](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) · [正文第 79 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L79) · [Lean 第 64 行](../arguments/Brandom.lean#L64)

> looking through a tinted window

隔着有色玻璃窗看

甲自己认为玻璃无色，却认为丙把它当成有色的。依甲看，乙能凭观察报告布料的颜色，正用到了无色这一条件。

~~~lean
∀ {P C : Type} (s : Score P C) (clash : C → C → Prop) (needs : C → Prop) (judge source listener : P) (colour plain tinted : C), s.entitled judge source colour → Clears s clash judge listener colour → needs plain → clash tinted plain → s.endorse judge plain → Clears s clash judge judge plain → s.commit judge listener tinted → s.endorse judge plain ∧ ¬ s.commit judge judge tinted ∧ s.entitled judge source colour ∧ Clears s clash judge listener colour ∧ ¬ Route s clash needs judge source listener colour
~~~

**回译**　设甲认为乙有资格报色，丙的承诺也与颜色本身相容。甲认玻璃无色，对自己也没有记入与无色冲突的承诺。甲没有把有色记在自己名下，却把它记在丙名下，丙就不能凭乙这次观察为报色作保。

**范围**　有色与无色互不相容。只需凭有色排斥无色这个方向。甲的判断涉及丙对观察条件的看法，玻璃实际怎样仍待查考。

### obstruction

[《使之明晰》第三章页 192，丙援引乙](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L81) · [Lean 第 57 行](../arguments/Brandom.lean#L57)

> some claim incompatible with q

某项同 q 不相容的主张

甲评定丙能否援引乙对 p 的断言。依甲看，乙的资格要靠 q 来辩护，而丙承担了与 q 冲突的 u。直接比对丙的承诺与 p，还看不出这一层冲突。

~~~lean
∀ {P C : Type} (s : Score P C) (clash : C → C → Prop) (needs : C → Prop) (a b c : P) (p q u : C), s.entitled a b p → Clears s clash a c p → needs q → s.commit a c u → clash u q → s.entitled a b p ∧ Clears s clash a c p ∧ ¬ Route s clash needs a b c p
~~~

**回译**　即使甲认为乙有资格说 p，也没把任何同 p 冲突的承诺归给丙，只要 q 是这条辩护必需的根据、丙的承诺 u 同 q 冲突，丙便无法经此承接乙的资格。

**范围**　只说依赖 q 的这一条辩护。若尚有其他理由，须分别考察。甲对乙的资格评定与丙能否凭乙的话辩护同时保留。

### provenance

[《使之明晰》第三章第 175–177 页，转请、辩护与默认资格](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=199>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L87) · [Lean 第 89 行](../arguments/Brandom.lean#L89)

> inheritance of entitlement by communication

通过交流承接资格

转请原发言人作保，变了说话人，内容仍是原来的一项。自己援引另一项理由，内容变了，说话人还是自己。两种做法都能接续已有的资格。

~~~lean
∀ {P C : Type} (initial challenged : P → C → Prop) (defer : P → P → C → Prop) (infer : P → C → C → Prop) (a : P) (p : C) (n m : Nat), Credit initial challenged defer infer a p n m → ∃ b q, initial b q ∧ ¬ challenged b q ∧ (n = 0 → a = b) ∧ (m = 0 → p = q)
~~~

**回译**　若一份有限记录起于尚未遭有效质疑的默认资格，此后有 n 次转请、m 次另举理由，就能指出这样的起点。没有转请，起点仍属同一人。没有另举理由，起点仍是同一内容。

**范围**　记录把一次另举理由写作由一项到另一项的推论。默认资格按发言人和具体主张分别记载。两种承接能交替使用，循环援引本身提供不了起点。

### twoAssessors

[《使之明晰》第四章第 202–204 页，知识归属的三项与混合态度](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=226>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L89) · [Lean 第 34 行](../arguments/Brandom.lean#L34)

> acknowledges commitment to the same content oneself

自己承认对同一内容的承诺

称报告者知道 p，须将对 p 的承诺和相应资格归给他，还须自己承认 p。布兰顿把这一态度称为混合的态度，因它既有归给别人的部分，也有自己承担的部分。

~~~lean
∀ {P C : Type} (s : Score P C) (a d b : P) (p : C), (s.commit a b p ∧ s.entitled a b p) → (s.commit d b p ∧ s.entitled d b p) → ((TakesToKnow s a b p ↔ TakesToKnow s d b p) ↔ (s.endorse a p ↔ s.endorse d p))
~~~

**回译**　若两位记分人都把对 p 的承诺和相应资格归给报告者，他们在是否称报告者知道 p 上一致，当且仅当他们在自己是否承认 p 上一致。

**范围**　承认 p 是自己承担这项承诺。自己有资格说 p，仍须另外评定。证明把两位记分人代入同一归属条件。

**编者另设的条件检验**　在归属承诺和资格已经一致时，把两位记分人本人是否赞同，换成他们是否同意报告者有资格。

~~~lean
∀ {P C : Type} (s : Score P C) (a d b : P) (p : C), (s.commit a b p ∧ s.entitled a b p) → (s.commit d b p ∧ s.entitled d b p) → ((TakesToKnow s a b p ↔ TakesToKnow s d b p) ↔ (s.entitled a b p ↔ s.entitled d b p))
~~~

[反例与反证](../arguments/Brandom.lean#L805)　两人都承认报告者已承担 p，也有资格这样做。甲自己认可 p，乙没有认可 p。两人对报告者资格的判断相同，所作的知识归属却有别。

## 可靠的辨认与事后的辩护

### barns

[〈可靠论的洞见和盲点〉作者存本第 9–13 页，第 11 页的参照类问题与第 13 页答复](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=11>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L123) · [Lean 第 686 行](../arguments/Brandom.lean#L686)

> Which is the correct reference class?

哪一个才是正确的参照类？

眼前同一次观察，所在地既是布景县，又在该州、该国。布兰顿最后把这三项真实的地点描述分别当作从报告推断真有红谷仓时所用的附加前提。

~~~lean
∀ {X : Type} (licensed : (X → Prop) → Prop) (county state country : X → Prop) (here : X), county here → Stronger county state → Stronger state country → ¬ licensed county → licensed state → ¬ licensed country → (county here ∧ state here ∧ country here) ∧ ¬ (∀ u v, u here → Stronger u v → licensed v → licensed u) ∧ ¬ (∀ u v, u here → Stronger u v → licensed u → licensed v)
~~~

**回译**　所在地在县内，县属该州，州在该国，三项判断都真。若报告配州的条件能支持结论，配县或配国家的条件都不能，那么把已用的真实附加前提收窄或放宽，都没有一般的保留保证。

**范围**　licensed 只记从这一报告连同一项地点描述到同一结论的推论是否获认可。县、州、国三项的评定取自第 13 页。

## 从物与从言的归属、替代和回指

### counsel

[《使之明晰》第八章第 505–507 页，检方的从物归属与同一式](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=241>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L129) · [Lean 第 108 行](../arguments/Brandom.lean#L108)

> a trustworthy witness

一位可信的证人

辩护律师认刚才作证的那位可信。检察官自己认定这位证人说谎成性。第 507 页用归属者承认的同一式说明从物指述里何以能换一个说法。

~~~lean
∀ {T : Type} (trust : T → Prop) (own attributed : T → T → Prop) (witness liar : T), trust witness → own witness liar → (About trust own liar ∧ (attributed witness liar → About trust attributed liar) ∧ (¬ About trust attributed liar ↔ ∀ t, trust t → ¬ attributed t liar))
~~~

**回译**　依检察官的同一认定，可以说辩方就这个说谎成性的人主张他是可信的证人。若检方也把这个同一式归给辩方，便能照此作从言的转述。要说没有一条这样的从言转述可用，须逐一查看辩方称为可信的各人，确认没有一位能依辩方自己的认定换称为这个说谎成性的人。

**范围**　每一条换称只用一个同一式。归给辩方的前提，指依检察官看辩方自己也肯承认的那些。末项说明如何排查这类换称，原书只就刚才作证的那人说明认定的来历。

### walking

[《使之明晰》第六章第 371–372 页，单称词项与谓词的替代推论](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=107>) · [正文第 133 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L133) · [Lean 第 288 行](../arguments/Brandom.lean#L288)

> Benjamin Franklin walked

富兰克林走了路

在同样的附带条件下，富兰克林、美国首任邮政总长和双焦眼镜发明者能互相替换。走路与移动的适用情形则有包含的方向。

~~~lean
∀ {T F : Type} (allowed : F → T → Prop) (postmaster franklin inventor : T) (walk move : F), Interchange allowed postmaster franklin → Interchange allowed franklin inventor → (∀ t, allowed walk t → allowed move t) → (∃ t, allowed move t ∧ ¬ allowed walk t) → Interchange allowed postmaster inventor ∧ (allowed walk inventor → allowed move postmaster) ∧ ¬ (∀ t, allowed move t → allowed walk t)
~~~

**回译**　若首任邮政总长同富兰克林、富兰克林同双焦眼镜发明者各自在所论句框中可以互换，首尾也可互换。若走路都算移动，却有移动而未走路的情形，就能从发明者走了路推出邮政总长移动了，不能普遍从移动反推走路。

**范围**　句框限于承认这些替代推论的范围。走路的适用情形真包含于移动的适用情形，依第 372 页的明文。

## 众人的一致、自我归属与客观性

### outside

[《使之明晰》第八章第 604–605 页，条件 iii 与摩尔悖论](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=341>) · [正文第 151 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L151) · [Lean 第 707 行](../arguments/Brandom.lean#L707)

> Moore's paradox

摩尔悖论

布兰顿用「我没有主张 p」考察条件 iii。这句否认排斥「我主张 p」。旁人却可以自己主张 p，又说我没有主张 p。

~~~lean
∀ {P C : Type} (s : Score P C) (me witness : P) (p avow silent : C), Excludes s silent avow → (s.entitled me me p → ¬ s.entitled me me silent) → (s.commit me witness silent ∧ s.entitled me witness silent ∧ s.entitled me witness p) → witness ≠ me ∧ ¬ Excludes s silent p ∧ ¬ Inherits s p avow
~~~

**回译**　设我不能同时对 p 和这句否认有资格，却可将这句否认的承诺和资格连同对 p 的资格归给另一位发言人。他便有别于我。这句否认没有普遍排斥对 p 的资格，因而 p 没有继承「我主张 p」的全部不相容项。

**范围**　「我」的所指一直不变。这里按承担一项就排除另一项资格来写不相容。要排除这种不相容，找出一次承担前项而仍能对后项有资格的归属就够了。

### selfReport

[《使之明晰》第八章页 606，条件 iv](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=342>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L155) · [Lean 第 717 行](../arguments/Brandom.lean#L717)

> the same does not go for entitlements

资格却并不随之这样传递

条件 iv 从「我主张 p」推到 p。当事人兼负不相容的承诺 p、q，仍可能有资格据实报告他承担了 p。

~~~lean
∀ {P C : Type} (s : Score P C) (a b : P) (p q avow : C), (s.commit a b p ↔ s.commit a b avow) → (s.commit a b p ∧ s.commit a b q) → Excludes s q p → Excludes s p q → s.entitled a b avow → s.commit a b avow ∧ ¬ s.entitled a b p ∧ ¬ s.entitled a b q ∧ ¬ Excludes s q avow ∧ ¬ Inherits s avow p
~~~

**回译**　设承担 p 同承担自述相随，p、q 又各排除对另一项的资格。当事人既承担 p 也承担 q，且有资格自述。于是他承担自述，对 p 和 q 都无资格。q 不普遍排斥对自述的资格，自述就未继承 p 的全部不相容项。

**范围**　归给他自述的资格是本例的条件。自述中「我」指承担 p 的人。公式区分了作出这项归属的记分人和被归属者。

## 实践推理、意图与偏好

### lecture

[《在说与做之间》第二讲附论页 61–63，开讲](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=89>) · [正文第 169 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L169) · [Lean 第 119 行](../arguments/Brandom.lean#L119)

> The clock reads 5:05 now

钟现在指着五点零五分

讲者打算五点零五分开讲。他认出现在是五点零五分，原有打算便在此时成为立即开讲的意图。两处「现在」同属讲者眼下的处境。

~~~lean
∀ {Context : Type} (observed intended : Context → Context), (∀ c, observed c = c) → (∀ c, intended c = c) → ∀ (plan notice intend act : Context → Prop), (∀ c, plan c → notice c → intend c) → ∀ (here : Context), plan here → observed here = intended here ∧ (notice (observed here) → intend (intended here)) ∧ ((intend here → act here) → ¬ act here → ¬ notice (observed here)) ∧ (notice (observed here) → ¬ act here → intend (intended here) ∧ ¬ (intend here → act here))
~~~

**回译**　所见和所要做的都指向说话时的本人、此刻和此地，因而两处所指相同。若依原定计划，认出时刻就有了当下开讲的意图，那么意图能立即带出行动而仍错过开讲，可见时刻没有认出。若认出了仍未行动，意图便没能带出行动。

**范围**　Context 兼记人、时、地。没认出时刻，在理性行动者身上也会发生。认出了时刻却仍未行动，是布兰顿所说指示词使用中的意志薄弱，限于讲者已承认当下的要求却仍不为所动的情形。

### cycle

[〈偏好的表达表达什么？〉2011 年稿第 10–11、35–37、41–43 页](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=10>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L175) · [Lean 第 731 行](../arguments/Brandom.lean#L731)

> cyclical, intransitive choices

循环而不传递的选择

若用效用最大化来定义偏好，见到甲胜乙、乙胜丙、丙胜甲，就只好说这里没有一套偏好。布兰顿要说明，仍可承认这几项选择倾向，考察哪些能一同作为行动的理由。

~~~lean
∀ {X : Type} (raw considered : X → X → Prop) (a b c : X), raw a b → raw b c → raw c a → (∀ x y z, considered x y → considered y z → considered x z) → (∀ x y, considered x y → ¬ considered y x) → (considered a b → considered b c → ¬ considered c a) ∧ ¬ (∀ x y, raw x y → considered x y)
~~~

**回译**　设甲胜乙、乙胜丙、丙胜甲都在初步偏好中。若经审思保留的严格偏好可传递且不对称，保留前两项便不能再保留第三项，于是不能原样保留每一项初步偏好。

**范围**　以可传递而不对称的严格次序表达此例所需的相容要求。证明没有指定应改哪一项。第 42–43 页还区分了经审思的偏好和在约束下最大化所得的最终理由。

### ten

[〈偏好的表达表达什么？〉2011 年稿第 36–37 页，机场与河边](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=36>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L179) · [Lean 第 743 行](../arguments/Brandom.lean#L743)

> the airport tomorrow morning at ten

明天上午十点到机场

明早十点既要送朋友去机场，又要送儿子去河边练赛艇。两处相距太远。已经许下的一个诺言会影响再许另一个诺言的资格。

~~~lean
∀ {X Plan : Type} (undertaken entitled : X → Prop) (fulfil : Plan → X → Prop) (airport river : X), undertaken airport → undertaken river → (∀ p, fulfil p airport → ¬ fulfil p river) → (∀ x y, undertaken x → entitled y → Together fulfil x y) → undertaken airport ∧ undertaken river ∧ ¬ Together fulfil airport river ∧ ¬ entitled river ∧ ¬ entitled airport
~~~

**回译**　设两项诺言都已许下，没有一种安排能同时履行。若有资格作出的许诺须能同已许的诺言一并履行，就得出两诺仍都在身，却各自受另一诺所阻，不能对其中任何一个有资格。

**范围**　限于同一人、同一时刻和所述距离。用能否一并履行作此例中资格的必要条件。作者由此转向有资格的实践承诺怎样提供行动理由。

## 三角性、点引号和表达式的功能

### german

[〈塞拉斯、康德与独立于心灵的世界的结构〉2026 年 5 月 14 日稿，页 27](<https://sites.pitt.edu/~rbrandom/Texts/SKSMIW%2026-5-14%20d.pdf#page=27>) · [正文第 299 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L299) · [Lean 第 136 行](../arguments/Brandom.lean#L136)

> obligate monoglot German speakers

只能说德语的人

说英语的描述者可以把自己的表达式放进点引号，指明一个只有德语使用者的世界里担当相同推论作用的用例。

~~~lean
∀ {Token Role : Type} (job : Token → Role) (inside english : Token → Prop) (sample word : Token), english sample → (∀ t, inside t → ¬ english t) → inside word → job word = job sample → (¬ inside sample ∧ (∃ x, inside x ∧ job x = job sample) ∧ (∀ x, inside x → (job x = job sample ↔ job x = job word)))
~~~

**回译**　设所说的世界没有英语用例，那里有一个德语用例同我们展示的英语样本作用相同。英语样本本身在该世界之外。在那里依它找得到相应的用例，改以这个德语用例为样本，依作用挑出的仍是同一批。

**范围**　作用相同是解释中给出的归类条件。布兰顿这里说的是已有言语活动的世界。完全没有这种活动的世界留到下文另论。

## 同一指示对象上的相容与排斥

### triangle

[《对象和属性的形而上学三论》第一篇第 IV 节，第 17–18 页](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=18>) · [正文第 311 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L311) · [Lean 第 761 行](../arguments/Brandom.lean#L761)

> an anaphoric dependent recollecting the original tokening

回指最初那次使用的后续表达

「那是圆的」里的「那」如果回指先前说「这是三角的」时所指的那一项，前后所说的形状就落在同一处。布兰顿把整条回指链称为计算不相容的单位。

~~~lean
∀ {T U : Type} (anchor : T → U) (refersBack : T → T → Prop) (triangular circular : U → Prop), (∀ u t, refersBack u t → anchor u = anchor t) → (∀ x, triangular x → ¬ circular x) → ∀ (here that : T), Recollect refersBack here that → triangular (anchor here) → anchor that = anchor here ∧ ¬ circular (anchor that)
~~~

**回译**　若每一回指都保留前项所指，三角和圆又不能同属一个单位，那么最初所指是三角的，沿这条链回指所得的仍是原来那一项，也就不是圆的。

**范围**　只涉及相连的各次指示。另起一次指示时，是否仍指同一项要另行辨明。

## 相互承认、先例的重述与宽恕

### precedent

[〈法律概念确定的黑格尔式模型〉第 32–36 页，先例的选取与回顾性的重述](<https://sites.pitt.edu/~rbrandom/Texts/A_Hegelian_Model_of_Legal_Concept_Determ.pdf#page=17>) · [正文第 321 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L321) · [Lean 第 309 行](../arguments/Brandom.lean#L309)

> a retrospective notion of rationally reconstructing

回顾既往而加以理性重构的观念

法官挑出旧案中可以援引的先例和要紧的事实，在判决理由中说明新判如何同这些先例相合。后任也要决定哪些判决及理由仍应沿用。

~~~lean
∀ {Case Reason : Type} (fits : Reason → Case → Prop) (cited : Case → Prop) (present : Case) (later : Case → Prop), later present → ((∀ r, Account fits (Add cited present) r ↔ Account fits cited r ∧ fits r present) ∧ (∀ r, Account fits later r → fits r present ∧ Account fits (fun c => cited c ∧ later c) r))
~~~

**回译**　一种理由能说明本案与选作先例的各案，恰在它既说得通所选的旧判，又说得通本案。后任若将本案列为先例，能说明其所选各案的理由就须也说明本案，以及前后两次都选中的旧案。

**范围**　这里逐案检查同一种理由所能说明的判决。哪些事实相关、说明是否令人信服仍待判断。后任所举理由可以有别于本案所用的理由。

## 不相容语义学中的持续性与切规则

### spread

[《在说与做之间》第五讲，附录一 2.1，页 143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=170>) · [正文第 333 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L333) · [Lean 第 337 行](../arguments/Brandom.lean#L337)

> Weakening

弱化

给结论列添项后，能同每个候选结论分别冲突的检验集也一定同旧的各项分别冲突。由原后承，它与旧前提合在一起就不融贯。

~~~lean
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V, Consequence I X Y → Consequence I (Join X U) (Join Y V)
~~~

**回译**　若不融贯在所有扩充下都保持，一条已经成立的后承任给前提或结论添项仍成立。

**范围**　第 142 页把右侧限为有限集。这里同一条款也可用于任意右集。左侧添项要用到持续性，右侧添项只会缩小须检查的范围。

### mixing

[《在说与做之间》第五讲，附录一 2.2，页 143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=170>) · [正文第 335 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L335) · [Lean 第 344 行](../arguments/Brandom.lean#L344)

> Cut

切

第一条后承把 p 列为候选结论之一，第二条用 p 作前提。先就第二条把它的其余前提 U 并入检验集，得到同 p 的冲突。

~~~lean
∀ {F : Type} (I : Batch F → Prop), Persists I → ∀ X Y U V p, Consequence I X (Add Y p) → Consequence I (Add U p) V → Consequence I (Join X U) (Join Y V)
~~~

**回译**　若不融贯向上保持，由 X 得 Y 中某项或 p，又由 U 和 p 得 V 中某项，就能合用 X 和 U，得到 Y 或 V 中某项。

**范围**　两处背景可以不同。添入 U 后，检验集与 Y 中每一项的冲突还须保留，这里用到了持续性。

### finiteCaveat

[《在说与做之间》第五讲技术附录一，第 141–143 页，持续性、后承与弱化](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=168>) · [正文第 339 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L339) · [Lean 第 378 行](../arguments/Brandom.lean#L378)

> For ﬁnite X, Y

对有限的 X、Y

附录第 141 页在持续性公理里明写有限，第 142 页后承定义所用的检验集则取自整个幂集。从 p 得 p 只须原样用回同一个冲突。

~~~lean
∀ {F : Type} (bad : Batch F → Prop), FiniteUp bad → ∀ (p q : F), Consequence bad (One p) (One p) ∧ (¬ Consequence bad (Add (One p) q) (One p) ↔ ∃ z, ¬ FiniteBatch z ∧ bad (Add z p) ∧ ¬ bad (Join z (Add (One p) q)))
~~~

**回译**　若不融贯在有限集间向上保持，则从 p 得 p 成立。添 q 为前提后这条后承失效，恰在能找到一个无限检验集，添 p 时不融贯，添 p 和 q 时却融贯。

**范围**　有限集以空集、单集和有限次并集生成。由后承失效取得见证时用经典逻辑。这条等价只说明失效需要怎样的见证。

### witnessExtension

[《在说与做之间》第 142 页后承定义，参第 141 页持续性公理。有限见证为本项目所加](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>) · [正文第 341 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L341) · [Lean 第 408 行](../arguments/Brandom.lean#L408)

> X can be an inﬁnite set

X 可以是无限集

第 142 页允许无限前提。本项目从第 141 页给出的有限持续性出发，考察把一组句子中已有有限部分不融贯作为全组不融贯的判准。

~~~lean
∀ {F : Type} (bad : Batch F → Prop), FiniteUp bad → ((∀ x, FiniteBatch x → (ByWitness bad x ↔ bad x)) ∧ Persists (ByWitness bad) ∧ (∀ other, Persists other → (∀ x, FiniteBatch x → bad x → other x) → ∀ x, ByWitness bad x → other x))
~~~

**回译**　这样延伸，在有限集上恰好保留原判，对一切扩充都保持不融贯。一切保留有限集原有不融贯判断且在扩充下保持的判准，都得承认这个延伸所判的不融贯。

**范围**　这是使原先有限不融贯判断都保持下去的最小延伸。只说同一个框架内的扩充。附录三谈紧致性，还涉及可否找到框架。

### collapseBox

[《在说与做之间》页 142–144，LI 与 3.1–3.3](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>) · [正文第 345 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L345) · [Lean 第 431 行](../arguments/Brandom.lean#L431)

> L Introduction

必然算子的引入

依第 142 页 LI，若 X 本来融贯，添入「必然 p」后不融贯，就有一组与 X 相容的材料推不出 p。后承符号上有一斜划。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ X p, I (Add X (L p)) ↔ I X ∨ ¬ Forces I NoItems p
~~~

**回译**　依 LI 和一般持续性，给 X 添入「必然 p」后不融贯，恰在 X 本已不融贯，或者空前提推不出 p 时。

**范围**　空前提若能推出 p，任何材料都能推出 p。若推不出，在 X 融贯时空集自己就是所需的相容材料。分情况时用了经典逻辑。

### modalT

[《在说与做之间》第五讲，附录一 3.5，页 144](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=171>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L347) · [Lean 第 456 行](../arguments/Brandom.lean#L456)

> T axiom

模态公理 T

若 X 本来融贯，添 p 却冲突，空前提就推不出 p。取空集作与 X 相容的材料，LI 也使 X 与「必然 p」冲突。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I (One (L p)) p
~~~

**回译**　以 LI 和一般持续性为条件，凡添入 p 就不融贯的检验集，添入「必然 p」也不融贯。因而由「必然 p」能得 p。

**范围**　这是单一结论的后承。检验集取同一框架中的句子集。

### necessitate

[《在说与做之间》第五讲，附录一 3.4，页 144](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=171>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L347) · [Lean 第 469 行](../arguments/Brandom.lean#L469)

> Necessitation

必然化

若空前提可推出 p，扩大前提以后也能推出 p。于是 LI 中有相容材料却推不出 p 的条件不能满足。

~~~lean
∀ {F : Type} (I : Batch F → Prop) (L : F → F), Persists I → LI I L → ∀ p, Forces I NoItems p → Forces I NoItems (L p)
~~~

**回译**　给定一般持续性和 LI，凡由空前提可推出的 p，空前提也可推出「必然 p」。

**范围**　第一步的前提须为空。若给定某些特定前提才能推出 p，就不能据此排除别的材料推不出 p。

## 可撤销的理由、不相容的对称性与弱化

### asymmetry

[赫洛比尔、布兰顿《逻辑的理由，理由的逻辑》第一章，布兰顿执笔，第 50 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=22>) · [正文第 355 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L355) · [Lean 第 150 行](../arguments/Brandom.lean#L150)

> mere commitment to B precludes entitlement to A

仅仅承担 B 就排除对 A 的资格

布兰顿区分了不能同时有两项资格和承担一项就排除另一项资格。后者在当事人没有资格承担头一项时仍然起作用。

~~~lean
∀ {S : Type} (a b ea eb : S → Prop), Bars a eb → (((∀ s, ea s → a s) → ∀ s, ¬ (ea s ∧ eb s)) ∧ ((∀ s, ¬ (ea s ∧ eb s)) → (Bars b ea ↔ ∀ s, b s → ¬ eb s → ¬ ea s)))
~~~

**回译**　若承担 A 排除对 B 的资格，且只计已承担的 A 的资格，两项资格便不能并存。既知不能并存，要得到承担 B 也排除对 A 的资格，余下恰须说明，已承担 B 却无 B 的资格时，也不能对 A 有资格。

**范围**　a、b 表承担承诺，ea、eb 表有相应的资格。由 ea 得 a 是这里第一步明加的读法。第二步只用到两项资格不能并存，分出反向排斥还须涵盖的情形。

### reassertion

[同书第一章页 51，撤回后重说的论证](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=23>) · [正文第 357 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L357) · [Lean 第 161 行](../arguments/Brandom.lean#L161)

> immediately reassert A

随即重新断言 A

西蒙内利的论证从先说 A 后说 B 讲起。A 排除对 B 的资格，发言人因而受到质疑。他收回 A，留下 B，随即再说 A。

~~~lean
∀ {A : Type} (conflict : A → A → Prop) (x y : A), conflict x y → (Blocks conflict (fun z => z = x) y ∧ (Blocks conflict (fun z => z = y) x ↔ conflict y x) ∧ ((∀ u v, Blocks conflict (fun z => z = u) v → Blocks conflict (fun z => z = v) u) ↔ ∀ u v, conflict u v → conflict v u))
~~~

**回译**　原先凭 A 可反对 B。只凭留下的 B 反对刚重说的 A，恰以 B 排除对 A 的资格为条件。要求对每一对这样的承诺都能在重说时反过来提出异议，就等于要求排斥关系对称。

**范围**　每次只用一项已经承担的承诺反对刚说的那一句。按整套承诺重新指出问题，见下一条。

### reconsider

[同书第一章页 52，检查全部承诺](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=24>) · [正文第 361 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L361) · [Lean 第 236 行](../arguments/Brandom.lean#L236)

> whole set of commitments

整套承诺

布兰顿要求就整套承诺评定资格，两人所承担的完全相同，不能只因承诺的取得次序不同便作出不同评定。

~~~lean
∀ {X : Type} (bar : X → X → Prop) (g d : X → Prop), (∀ a, g a ↔ d a) → ((∀ a, Blocks bar g a ↔ Blocks bar d a) ∧ (Objection bar g ↔ Objection bar d) ∧ (∀ x y, g x → g y → bar x y → Objection bar g ∧ Objection bar d ∧ (¬ bar y x → ¬ Blocks bar (fun z => z = y) x)))
~~~

**回译**　给定同一排斥关系，两份记录若逐项包含同样的承诺，那么任取一项，两份记录中都有或都没有能排斥其资格的承诺。整套记录有没有内部冲突，结果也相同。若两项都在，A 排斥 B，两次都有冲突。若 B 不排斥 A，就仍不能单凭 B 反对 A。

**范围**　逐项比较用不到排斥关系对称。最后一步调用上一条，回到西蒙内利所说的异议。两次都能指出 B 的问题，与第二次可以指出 A 本身的问题，条件各有不同。

### weakening

[同书第二章布兰顿执笔，页 79，转引 Hlobil 2016 的推演](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=25>) · [正文第 367 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L367) · [Lean 第 186 行](../arguments/Brandom.lean#L186)

> forces MO (Hlobil, 2016)

使单调性成为推论结果（赫洛比尔，2016）

从 Γ、A、B 取出 A，再把 B 写进条件句前件。用 Γ 能推出 A 和累积传递，便可删去用作前提的 A，随后把 B 放回前提。

~~~lean
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → CT R → ∀ g a b, R g a → R (Add g b) a
~~~

**回译**　若前提中的每句都能推出，添前提与引入条件句可双向换写，又可在相同背景下切去已得的一项结论，则由 Γ 得 A 后，任添一句 B 仍得 A。

**范围**　只需单项累积传递和一次一项的包含。可以重复有限次。对任意无限扩充还须另给理由。

### definiteCost

[同书第二章页 80，保守扩充的代价](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=26>) · [正文第 369 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L369) · [Lean 第 194 行](../arguments/Brandom.lean#L194)

> forego CT as a global principle

放弃把累积传递当作全局原则

从崔弟是鸟通常可推出它会飞。若再添它是企鹅，原来的推论就不成立。用条件句说出原有推论的工作还须保留这种差别。

~~~lean
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → ∀ (g : S → Prop) (a b : S), R g a → ¬R (Add g b) a → ¬ CT R
~~~

**回译**　若原来能推出 A，添 B 后却推不出 A，同时保留包含和条件句的双向规则，累积传递就不能通用于这套推论。

**范围**　由上一条，若累积传递通用，添 B 后仍可推出 A。第三章第 114 页的事实 3 另就 NMMS 给出保守扩充的结果。

### downward

[同书第四章，赫洛比尔执笔，第 201 页命题 53，参第 177 页假设 39 和第 178–179 页的后承定义](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=44>) · [正文第 375 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L375) · [Lean 第 265 行](../arguments/Brandom.lean#L265)

> Downward-Closure

可能状态向下封闭

赫洛比尔用前提的使真者同结论的使假者融合成事态。所得全部事态都不可能，便有相应的后承。第 201 页用假设 39 给所取的事态各配一句话。

~~~lean
∀ {S C : Type} (possible : S → Prop) (fuse : S → S → S) (states : C → S → Prop) (append : C → C → C), (∀ c d v, states (append c d) v → ∃ s t, states c s ∧ v = fuse s t) → (∀ s t, ∃ c d, (∀ v, states c v ↔ v = s) ∧ (∀ v, states d v ↔ v = t) ∧ states (append c d) (fuse s t)) → ((∀ s t, possible (fuse s t) → possible s) ↔ (∀ c d, TMValid possible states c → TMValid possible states (append c d)))
~~~

**回译**　若加上材料后每个所得事态都含有原来的某个事态作部分，任意两个事态又都能分别单独表示，合用时得到二者的融合，那么，融合为可能就要求部分也可能，恰好等价于后承在添加材料后仍成立。

**范围**　states 给出每组前提、结论所对应的事态。正向只用到增添材料后仍能找出原来的部分。反向要能表示所取的两个事态。第 201 页以假设 39 和使真者的融合来保证后者。

### transport

[同书第五章，赫洛比尔执笔，第 213–215 页，定义 63–65](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=6>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L379) · [Lean 第 213 行](../arguments/Brandom.lean#L213)

> parallel additions of premises or conclusions

平行地添加前提或结论

一组候选推论的范围由各自的范围取交集而成。只有给组中每项平行添入同样的前提和结论都能得到好推论，这一对添项才算在内。

~~~lean
∀ {F : Type} (ok h k : (F → Prop) → (F → Prop) → Prop), (∀ x y, Range ok h x y ↔ Range ok k x y) → ∀ (a b x y : F → Prop), Range ok (Extend h a b) x y ↔ Range ok (Extend k a b) x y
~~~

**回译**　两组候选推论若有相同的反事实稳定范围，给两组里的每一项先添入同样的前提和结论，再检验任意一对添项，仍会同时通过或同时不通过。

**范围**　把两次添项按前提、结论分别合并，便可使用原有的范围相等。成组比较允许每组内部有多项，单项代换是其中的特例。

## 佩德罗例中的前提替换和结论替换

### roles

[《逻辑的理由，理由的逻辑》第五章，赫洛比尔主笔，第 278 页注 16，参布兰顿 2025 年讲稿第 97 页注 50](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=69>) · [正文第 385 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L385) · [Lean 第 491 行](../arguments/Brandom.lean#L491)

> context-mixing Cut

允许合并背景的切规则

赫洛比尔从前提位置的替换推出结论位置的反向替换，布兰顿在讲稿注 50 又把这两项同原来的单句推论并列。

~~~lean
∀ {F : Type} (R : Seq F), (∀ x, Internal R x x) → MixCut R → ∀ a b, (PreRole R a b ↔ Internal R a b) ∧ (EndRole R a b ↔ Internal R a b)
~~~

**回译**　若每句都推出自身，又允许合并两段背景来切，从甲能推出乙，恰在凡用乙作前提的好推论都能换上甲，也恰在凡得甲为结论的好推论都能换成得乙。

**范围**　证明只用单句自反。合并背景的切允许两段各有其余前提和结论，强于只在同一背景下转接。

### pedro

[2025 年普芬道夫讲座第三讲第 97 页及注 50，对读第 73 页和合著书第一章第 50 页](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>) · [正文第 389 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L389) · [Lean 第 520 行](../arguments/Brandom.lean#L520)

> ‘Pedro is a donkey’ implies ‘Pedro is a mammal,’

「佩德罗是驴」推出「佩德罗是哺乳动物」

讲稿第 97 页说前提处以驴替哺乳动物，结论处以哺乳动物替驴。合著书第一章举水豚说明，承认佩德罗是哺乳动物仍可否认它是驴。

~~~lean
∀ {F : Type} (r : Seq F), (∀ p, Internal r p p) → MixCut r → ∀ (donkey mammal capybara : F), Internal r donkey mammal → Internal r capybara mammal → ¬ Internal r capybara donkey → PreRole r donkey mammal ∧ EndRole r donkey mammal ∧ ¬ PreRole r mammal donkey ∧ ¬ EndRole r mammal donkey
~~~

**回译**　若每句都推出自身又可合并背景来切，从驴得哺乳动物，从水豚也得哺乳动物却不能得驴，那么以前提驴替哺乳动物、以结论哺乳动物替驴都保留原推论。两个反方向都不通。

**范围**　以「佩德罗是水豚」来试反向替换。这里说的是一种可能。依附加背景范围的定义和第 97 页注 50 取替换方向。第 73 页两处包含式和第 97 页首段所述的方向另见正文。

### three

[《逻辑的理由，理由的逻辑》第五章第 243 页命题 95，参普芬道夫讲座第 97–98 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=34>) · [正文第 395 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L395) · [Lean 第 545 行](../arguments/Brandom.lean#L545)

> all conic implication-space models

所有锥形推论空间模型

严格至宽容后承要求，前提全取高值时至少有一个结论不取低值。考察单句之间的推论，也可以把它们放进任意前提或结论背景考察替换。

~~~lean
∀ {F : Type} (v : F → Val) (a b : F), (Internal (ST v) a b ↔ (Strict (v a) → Tolerant (v b))) ∧ (PreRole (ST v) a b ↔ (Strict (v a) → Strict (v b))) ∧ (EndRole (ST v) a b ↔ (Tolerant (v a) → Tolerant (v b)))
~~~

**回译**　任给一个赋值。甲推出乙当且仅当甲高则乙不低。以前提甲替乙保留好推论，当且仅当甲高则乙高。以结论乙替甲保留好推论，当且仅当甲不低则乙不低。

**范围**　每次替换都在同一赋值下遍取其余前提和结论。合著书命题 95 还涉及所有锥形模型和多句所成的角色，这里取单句的真值条件。

### gap

[普芬道夫讲座第三讲第 97–98 页，内部后承、前提与结论角色](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>) · [正文第 395 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L395) · [Lean 第 580 行](../arguments/Brandom.lean#L580)

> where transitivity fails, these notions can come apart

传递性失效时，这些概念可以分离

在同一赋值下，依次看取高、中、低的三句话。中值可以满足结论一边的要求，却不满足前提一边的要求。

~~~lean
∀ {F : Type} (v : F → Val) (a b c : F), v a = .high → v b = .mid → v c = .low → (∀ x, Internal (ST v) x x) ∧ ¬ MixCut (ST v) ∧ Internal (ST v) a b ∧ ¬ PreRole (ST v) a b ∧ EndRole (ST v) a b ∧ Internal (ST v) b c ∧ PreRole (ST v) b c ∧ ¬ EndRole (ST v) b c ∧ ¬ Internal (ST v) a c
~~~

**回译**　若甲高、乙中、丙低，每句仍推出自身，合并背景的切却失败。甲到乙是内部后承，可在结论处替换，前提处却不行。乙到丙也是内部后承，可在前提处替换，结论处却不行。甲推不出丙。

**范围**　取有这三种值的同一赋值，沿用上一条的替换方向。全称的切若成立，自反就会迫使两种替换与内部后承一致。

### noncontradiction

[普芬道夫讲座页 73、98，对照合著书页 244](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=73>) · [正文第 399 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Brandom.md?plain=1#L399) · [Lean 第 610 行](../arguments/Brandom.lean#L610)

> LP invalidates Noncontradiction

LP 中不矛盾失效

讲座说 LP 不守不矛盾。合著书第 244 页又从结论列删去矛盾式、从前提列删去排中式，分别说明爆炸和排中的推论意义。

~~~lean
(∀ x, Tolerant (inverse (both x (inverse x)))) ∧ ¬ (∀ x y, Tolerant x → Tolerant (inverse x) → Tolerant y) ∧ ¬ (∀ x, Strict (eitherV x (inverse x))) ∧ ¬ (∀ x g d, ST id g (Add d (both x (inverse x))) → ST id g d) ∧ ¬ (∀ x g d, ST id (Add g (eitherV x (inverse x))) d → ST id g d)
~~~

**回译**　在强克莱尼三值表上，¬(甲 ∧ ¬甲) 总取非低值。由甲和非甲同取非低值推不出任意乙也不低。排中式不总取高值。在严格至宽容的局部检验中，不能普遍从结论列删去甲 ∧ ¬甲，也不能普遍从前提列删去甲 ∨ ¬甲。

**范围**　前两项按 LP 的非低值判准，第三项按 K3 的高值判准。末两项取甲为中、其余前提和结论皆空。矛盾式作结论不低，排中式作前提不高，删去以后都成了两边皆空的序列。
