# 康德　逐项对读与反例

[回到本章](../Kant.md) · [总目](../README.md) · [定义与证明](../arguments/Kant.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 从星云、镜中的手到致赫尔茨的信

### opposed

[《试将负量概念引入哲学》第一节，AA II 171.3–25、172.1–6](<https://www.korpora.org/Kant/aa02/171.html>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L11) · [Lean 第 105 行](../arguments/Kant.lean#L105)

> beide Tendenzen sind wahrhafte Prädicate

两种趋向都是实在具有的谓词。

康德把方向相反的等大趋力同一物一面在动一面又在同一意义下不动并置。

~~~lean
∀ m : Int, 0 < m → m ≠ 0 ∧ -m ≠ 0 ∧ m + (-m) = (0:Int)+0 ∧ ¬ (∀ a b : Int, a+b = 0 → a = 0 ∧ b = 0) ∧ ¬ (∃ P : Prop, P ∧ ¬ P)
~~~

**回译**　正量与它的负值都不为零，和却同两零之和一样。和为零推不出两项都为零。一个命题与它的否定则不能同真。

**范围**　正负记相反方向。只有合力为零也容许匀速运动，把书中的静止读成实际运动结论还要给出初态。

### mirror

[《未来形而上学导论》§13，AA IV 286.9–20、25–31](<https://www.korpora.org/Kant/aa04/286.html>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L17) · [Lean 第 26 行](../arguments/Kant.lean#L26)

> im Spiegel eine linke

在镜中就是一只左手。

康德让右手同它的镜像各据同一空间试试看。讨论的对象是相似、相等和不能重合怎样共存，所要说明的是空间直观的地位。

~~~lean
(∀ a b, distances (frame 3) a b = distances (frame (-3)) a b) ∧ oriented (frame 3) = 6 ∧ oriented (frame (-3)) = -6 ∧ ¬ ∃ f : (Mark → Mark → Int) → Int, ∀ s, f (distances s) = oriented s
~~~

**回译**　两组各有四个标记的点，两两距离的平方全相同，三个向量的行列式分别为六和负六。不存在只据这张表就能对一切配置给出该行列式的函数。

**范围**　此处固定了标记的对应，选用三维整数坐标，以行列式的正负记录取向。要把例子接到重合问题，还要说明容许的刚体运动何以保持取向。它没有裁决空间是否独立存在。

### markedReflection

[《导论》§13，AA IV 286，手与镜像](<https://www.korpora.org/Kant/aa04/286.html>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L17) · [Lean 第 375 行](../arguments/Kant.lean#L375)

> ihr Bild im Spiegel

它在镜中的影像。

康德说右手的镜像是左手，右耳的镜像是左耳。给四点加上标记，可以逐一核对反射保留的关系。

~~~lean
∀ s : Mark → Point, distances (reflected s) = distances s ∧ oriented (reflected s) = -oriented s ∧ (oriented s ≠ 0 → ¬ ∃ motion : Point → Point, (∀ t, oriented (motion ∘ t) = oriented t) ∧ motion ∘ s = reflected s)
~~~

**回译**　任取四个有标记的整点。将第三坐标取相反数，所有距离的平方都不变，六倍有向体积则换号。若原数非零，不存在保持每组标记有向体积的变换把这一组逐点送到镜像。

**范围**　变换的保向性在这里列为条件。四点共面时本证明用不到反号的冲突。

## 从判断的机能到范畴的先验演绎

### sun

[《未来形而上学导论》§20，AA IV 301 脚注](<https://www.korpora.org/Kant/aa04/301.html>) · [正文第 33 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L33) · [Lean 第 40 行](../arguments/Kant.lean#L40)

> wenn die Sonne den Stein bescheint, so wird er warm

阳光照在石头上，石头就热起来。

康德让观察者多次见到这样的相随，再改说太阳使石头变热。后一说法把联结置于原因概念之下。

~~~lean
∀ n : Nat, ∃ L W V : Nat → Prop, (∀ i, i ≤ n → L i ∧ W i ∧ V i) ∧ (∀ i, L i → W i) ∧ ¬ (∀ i, L i → V i)
~~~

**回译**　任给截止编号 n，都能造出两种续法。两者从第 0 次到第 n 次都有光照、有升温。一种以后也逢光就升温，另一种至少有一次未如此。

**范围**　两种续法都只谈实然序列。即使第一条在一切时刻为真，还没有给康德所说的必然联结，也没有确立日照的物理条件。

## 两份同样大小的物质

### filling

[《纯粹理性批判》知觉的预料，AA III 156–157](<https://www.korpora.org/Kant/aa03/156.html>) · [正文第 39 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L39) · [Lean 第 118 行](../arguments/Kant.lean#L118)

> bei unveränderter extensiven Größe

外延量保持不变时。

康德用同体积的物质在重量、阻力上的差异说明，凭多寡来断定空隙多少，已经假定充实空间的实在处处同度。

~~~lean
∀ n : Nat, 0 < n → ∃ u v w : Bool → Nat, (∀ i, u i = n ∧ 0 < u i ∧ u i < v i) ∧ (∃ i, w i = 0) ∧ load w = load u ∧ load u < load v ∧ ¬ (∀ z : Bool → Nat, load z < load v → ∃ i, z i = 0)
~~~

**回译**　对任一正整数 n，可安排三份两格的读数。第一份每格都为 n。第二份每格都更大，总量也更大。第三份至少有一格为零，总量却等于第一份。因而总量小于第二份的读数中，有的没有空格。

**范围**　用等体积两格和可加的示数来试推理，未给连续场的物理学。

## 经验思维的公设与对象的可能性

### filings

[《纯粹理性批判》经验思维的公设，AA III 189–190](<https://www.korpora.org/Kant/aa03/190.html>) · [正文第 55 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L55) · [Lean 第 132 行](../arguments/Kant.lean#L132)

> Wahrnehmung des gezogenen Eisenfeiligs

知觉到受吸引的铁屑。

以铁屑运动为迹象，解释尚未直接知觉的对象何以能被认作现实。

~~~lean
∀ {W : Type} (S C : W → Prop), (∀ i, C i → S i) → ∀ u, S u → ((∀ i, S i → C i) → C u) ∧ ((∀ i, S i ↔ C i) ↔ ¬ ∃ i, S i ∧ ¬ C i) ∧ (∃ s c : Bool → Prop, (∀ i, c i → s i) ∧ s true ∧ ¬ c true ∧ c false)
~~~

**回译**　若有该物便有迹象，任一见到迹象的场合，补上反向规则就可断定有该物。在原有规则下，双向成立等价于排除一切有迹象而无该物的情形。另可造两个场合，有该物必有迹象，其中一处有迹象却无该物，另一处确有该物。

**范围**　要在限定场合中排除有这种迹象却没有该物质的可能。康德在说依经验法则如何越出直接知觉，书中假定的磁性物质没有由此得到物理学证明。

### noumenon

[《纯粹理性批判》现象与本体的区分，AA III 209.32–210.13](<https://www.korpora.org/Kant/aa03/209.html>) · [正文第 57 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L57) · [Lean 第 146 行](../arguments/Kant.lean#L146)

> von unserer Anschauungsart desselben abstrahiren

撇开我们直观它的方式。

撇开感性直观方式来思及对象，尚待区别于认定有另一种直观给出这种对象。

~~~lean
∃ S G T : Bool → Prop, (∀ x, G x → ¬ S x) ∧ (∀ x, G x → T x) ∧ (∃ x, T x ∧ ¬ S x) ∧ (∃ x, S x) ∧ ¬ (∃ x, G x)
~~~

**回译**　可以安排两个例子，使凡以另一方式给出的都可想且未按感性规定。其中一例可想而未按感性规定，另一例按感性规定，两例都没有以另一方式给出。

**范围**　域是描述。不能将存在量词直接移到超感性对象上。排斥条件限于描述所取的方式，同一物能否从两面考察仍然开放。

## 从镜后的一点，到一门科学的全图

### species

[《纯粹理性批判》先验辩证论附录，AA III 434–436](<https://www.korpora.org/Kant/aa03/434.html>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L73) · [Lean 第 154 行](../arguments/Kant.lean#L154)

> keine Art als die unterste an sich selbst

任何一个种都不当作本身已是最低的种。

分类尚在进行时，已观察的个体在某些方面全相同，理性仍要求在较低的属种中寻求差异。

~~~lean
∀ {X : Type} (K S : X → Prop) (a b : X), S a → K a → ¬ S b → K b → ∃ P : X → Prop, (∀ x, P x → K x) ∧ P a ∧ (∀ x, S x → (K x ↔ P x)) ∧ ¬ P b ∧ ¬ (∀ x, K x → P x)
~~~

**回译**　若一类中有已查的甲和未查的乙，能取一真子类含甲而不含乙，在已查范围内外延却不变。

**范围**　人为地只剔除乙足以造出真子类。是否有自然研究上有意义的种差、是否处处还能再分，不能从集合构造取得。

### assent

[《纯粹理性批判》纯粹理性的法规第三节，AA III 532–533](<https://www.korpora.org/Kant/aa03/533.html>) · [正文第 79 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L79) · [Lean 第 168 行](../arguments/Kant.lean#L168)

> mit Bewußtsein

带着自觉。

意见与信念的说明都涉及主体怎样看待根据的不足。这里将有关不足被本人意识到这一点另记。

~~~lean
∀ S O A : Prop, ¬ (opines S O A ∧ believes S O A) ∧ ¬ ((opines S O A ∨ believes S O A) ∧ knows S O) ∧ ((opines S O A ∨ believes S O A ∨ knows S O) ↔ (¬ O ∧ A) ∨ (S ∧ O)) ∧ ¬ (opines True False False ∨ believes True False False ∨ knows True False)
~~~

**回译**　意见、信念与知识互斥。落在其中一类，恰好是客观不足而意识到相关不足，或主观客观都充足。主观充足、客观不足且未意识到这一点的情形不在这三类里。

**范围**　已在持真的语境中。A 省写意识到本项所说的不足，信念处还要求客观上确实不足。第 533 页对意见用「自觉」，对信念说「被认为客观上不足」。《什么叫在思维中定向？》AA VIII 141.1–4 也明说信念带有对客观不足的自觉。

### missing

[《纯粹理性批判》纯粹理性的建筑术，AA III 539.1–15](<https://www.korpora.org/Kant/aa03/539.html>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L81) · [Lean 第 193 行](../arguments/Kant.lean#L193)

> ein jeder Theil bei der Kenntniß der übrigen vermißt werden kann

知道别的各部分时，可以察觉少了其中任一部分。

在理念下安排各部分，目的预定它们的范围与位置，缺去其中一项便有了可辨的空处。

~~~lean
∀ {X : Type} (Q P : X → Prop) (i : X), Q i → ¬ P i → (∀ j, j ≠ i → (Q j ↔ P j)) → ¬ fitsPlan Q P ∧ (∀ j, Q j ∧ ¬ P j ↔ j = i) ∧ (∀ k, fitsPlan Q (fun j => P j ∨ j = k) ↔ k = i)
~~~

**回译**　先知全图，规定的位置只有一处空缺，其余逐项正合。现有部分不合全图，缺项恰为该处，添一项能补全也只可能添这一项。

**范围**　这里的全图是给定的。何以由一个目的取得这样的全图、怎样从现有材料发现它，仍是建筑术的困难。

## 伪证的威胁和拒绝的可能

### typus

[《实践理性批判》纯粹实践判断力的范型，AA V 69.20–37、70.1–18](<https://www.korpora.org/Kant/aa05/069.html>) · [正文第 93 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L93) · [Lean 第 219 行](../arguments/Kant.lean#L219)

> du gehörtest mit zu einer solchen Ordnung

你自己也属于这样的秩序。

把对别人的困境漠然以待的准则按自然法则的形式来想，自己将来求助的情形也在其中。

~~~lean
∀ {A : Type} (i j : A), i ≠ j → ∃ d : A → Prop, d i ∧ ¬ d j ∧ spared j d ∧ ¬ spared j (fun _ => True) ∧ (∀ p : A → Prop, spared j p → (∀ a, p a) → False)
~~~

**回译**　有别于乙的甲可以遇到拒助，乙却没有。普遍拒助不能使乙幸免，凡使乙幸免的安排均非处处拒助。

**范围**　甲乙是两次求助，乙是我自己的场合。愿意得到援助同能否意愿一项法则有别。实际一次拒助未必引起别人的报复。

### portion

[《实践理性批判》最高善，AA V 110、125](<https://www.korpora.org/Kant/aa05/125.html>) · [正文第 99 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L99) · [Lean 第 229 行](../arguments/Kant.lean#L229)

> genauen Übereinstimmung der Glückseligkeit mit der Sittlichkeit

幸福与道德性的精确配合。

把应得与实得按自然数逐项列下去，区分排序相同与各项按同一比例相配。两列数值均由模型给出。

~~~lean
∃ d g : Nat → Nat, (∀ a b, d a < d b ↔ g a < g b) ∧ d 0 = g 0 ∧ d 1 = g 1 ∧ (∀ i, 1 < i → d i ≠ g i) ∧ ¬ (∃ k : Nat, ∀ i, g i = k * d i)
~~~

**回译**　应得与实得的序完全相同，前两项也对得上。此后可以项项不同，且没有统一的自然数倍数可换算。

**范围**　模型另设了自然数刻度。论证没有预先许诺德性可精确量化，也没有从次序的不足唯一推出配称必须由何者实现。

## 再看房屋，再看一棵树

### mechanism

[《判断力批判》§70，AA V 387.3–388.14](<https://www.korpora.org/Kant/aa05/387.html>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L121) · [Lean 第 247 行](../arguments/Kant.lean#L247)

> soweit ich kann, nachforschen

尽我所能追查下去。

康德重述有关机械作用的准则时，把判断力在研究中应采用的办法同断定事物怎样产生区别开来。

~~~lean
∀ {X : Type} (M S F : X → Prop), (∀ x, M x) → (∃ x, ¬ S x) → (∀ x, ¬ S x → F x) → (∃ x, M x ∧ F x ∧ ¬ S x) ∧ ¬ (∀ x, M x → S x) ∧ ¬ (∃ p : X → Prop, (∀ x, p x) ∧ ∃ x, ¬ p x)
~~~

**回译**　处处应追查机械作用，有产物单靠这种考察对我们不够，凡有这种不足需借目的反思。则至少一例同需两种考察。若把两句都改成对同一谓词的全称肯定与特称否定，就不能同立。

**范围**　前提里的不足专指对自然目的特性的评判。没有断言某物本身不可能依机械法则产生。

## 借款的承诺在三种考察中的作用

### loan

[《道德形而上学奠基》第二章第二例，AA IV 422.15–36](<https://www.korpora.org/Kant/aa04/422.html>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L139) · [Lean 第 52 行](../arguments/Kant.lean#L52)

> niemand glauben würde, daß ihm was versprochen sei

将没有人相信有人向他许了诺。

借款人明知不能偿还却打算以还款的承诺取得借款。康德在准则普遍化之后引入听者会怎样理解这类话的判断。

~~~lean
∀ {X : Type} (T G : X → Prop), (∀ x, G x → T x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

**回译**　若凭此话取得借款需要对方信以为诺，听者全不信便不能借此取得借款。若已经这样借到，便非无人信。仅靠这一必要条件还容许有人相信而出借。

**范围**　信任的瓦解须另据准则普遍化的情景说明。这里没有断言无人再借款，更没有从失效直接给出义务。

**编者另设的条件检验**　把凭这句话借得款才可断定有人信以为诺，倒转为听者信以为诺便能借得款。

~~~lean
∀ {X : Type} (T G : X → Prop), (∀ x, T x → G x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

[反例与反证](../arguments/Kant.lean#L396)　设听者都不信以为诺，仍有人凭这句话借到款项。倒转后的条件因前件为假而满足，首项结论却失败。这个例子只检验倒置后的前提能否保住原结论。

## 一只苹果，两个法庭

### apple

[《道德形而上学》法权论私法，AA VI 245–248](<https://www.korpora.org/Kant/aa06/248.html>) · [正文第 149 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L149) · [Lean 第 258 行](../arguments/Kant.lean#L258)

> den Apfel aus der Hand

把苹果从我手中拧走。

康德考察外在物归我所有的含义。即使眼下未持有，对它的使用仍可能侵害我的权利。

~~~lean
∀ {T : Type} (H M U P W : T → Prop) (a b : T), H a → ¬ H b → M a → (M a → M b) → U b → ¬ P b → (∀ i, M i → U i → ¬ P i → W i) → a ≠ b ∧ W b ∧ ¬ (∀ i, M i ↔ H i) ∧ ¬ (∀ i, W i → H i)
~~~

**回译**　甲时在手，乙时不在手。给定原有权利延续、乙时他人未经同意使用，依侵害标准两时有别，乙时已有侵害。权利与持有不同延，受此侵害也不以当下持有为必要。

**范围**　权利延续是明列的条件。这个论证不能用来取得最初的所有权，也没有把从手中硬夺时对自由的侵害抹去。

### claims

[《道德形而上学》法权论私法，AA VI 256–257](<https://www.korpora.org/Kant/aa06/257.html>) · [正文第 151 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L151) · [Lean 第 270 行](../arguments/Kant.lean#L270)

> ein provisorisch rechtlicher Besitz

暂时在法权上成立的占有。

每项主张各有一个支持它的可能裁定，仍须另查能否有一个裁定同时支持两项。

~~~lean
∃ R : Bool → Bool → Prop, (∀ x, ∃ d, R x d) ∧ (∀ d, ∃ x, R x d) ∧ (∀ d x y, R x d → R y d → x = y) ∧ ¬ (∃ d, ∀ x, R x d)
~~~

**回译**　有两项竞争的主张，每项各有相符的可能裁定，每一裁定只容一项，没有兼容两项的裁定。

**范围**　这是对“可以相合”的一种薄弱读法。康德对暂时占有另有先占及愿进入公共状态等要求，例子未赋给双方同等权利。

### answer

[《论出于人类之爱而说谎的所谓权利》，AA VIII 426–428](<https://www.korpora.org/Kant/aa08/427.html>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L155) · [Lean 第 291 行](../arguments/Kant.lean#L291)

> die Wahrheit, so gut du sie wußtest

按你所知的实情。

朋友悄然出门，答话的人仍信他在家。康德让声明既可与信念比较，也可与朋友此时的所在比较。

~~~lean
sincere true true ∧ ¬ accurate false true ∧ ¬ sincere true false ∧ accurate false false ∧ (∀ a b : Bool, (∃ u, sincere b u ∧ accurate a u) ↔ b = a) ∧ (∃ R : Bool → Bool → Prop, R false true ∧ ¬ R true true ∧ R true false ∧ ¬ R false false)
~~~

**回译**　信朋友在家而他实际已离开，答「在」合乎所信却不合实情，答「不在」合乎实情却不合所信。在任一组信念和事实下，有兼合的答复当且仅当信念与事实相符。还可构造两种事态，各只有一种答复有坏结果，两次有坏结果的答复相反。

**范围**　最后一项 R 的两列是另外设想的事态，只示后果可变。没有把说错话都定为有意骗人，未从结果直接判定谁负法律责任。

### tribunal

[《道德形而上学》德性论 §13，AA VI 438–439](<https://www.korpora.org/Kant/aa06/438.html>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L157) · [Lean 第 281 行](../arguments/Kant.lean#L281)

> vor Gericht

在法庭上。

良心的审判发生在同一主体之内。康德要求把审判者表象为另一人格，因而要分清承担活动的主体与审判中的位置。

~~~lean
∀ {H : Type} (h : H), ∃ a : Office → H, a .judge = h ∧ a .defendant = h ∧ Office.judge ≠ Office.defendant ∧ ¬ (∀ r s, a r = a s → r = s)
~~~

**回译**　可由同一人表象法官和被告两个位置，主持这场内在活动的是同一人，推不出所表象的位置相同。

**范围**　函数记谁心中有该位置。法官必须洞察内心且具有何种立法权，康德另有论证。没有按位置数计算人或神的数目。

## 《宗教》中的准则、改过与伦理共同体

### priority

[《单纯理性限度内的宗教》第一篇，AA VI 36.13–37、37.1–7](<https://www.korpora.org/Kant/aa06/036.html>) · [正文第 161 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L161) · [Lean 第 69 行](../arguments/Kant.lean#L69)

> der Unterordnung (der Form derselben)

所取决的是从属的次序，也就是准则的形式。

两种动因都在场。就所取的有利行为，看一个人是否以合乎法则为追求利益的条件。康德随即注意到外在举止也可能合乎法则。

~~~lean
∀ {X : Type} (S L G : X → Prop), (∀ x, S x → G x → L x) → (∀ x, S x → (preferred (L x) (G x) true ↔ preferred (L x) (G x) false)) ∧ ((∀ x, preferred (L x) (G x) true ↔ preferred (L x) (G x) false) ↔ ∀ x, G x → L x)
~~~

**回译**　在逐利选择中，一条规则要求有利可图且合乎道德法则，另一条只要求有利可图。若所见的有利行为都合乎法则，两规则在所见范围内判断相同。两条规则在所有场合都相同，当且仅当凡有利的行为都合乎法则。

**范围**　仅建模追逐利益时的许可门槛，未描述积极义务及无利时的抉择。两条规则由重建者规定。未由此诊断任何人的心术或根本恶。

### arrears

[《单纯理性限度内的宗教》第二篇，AA VI 72.5–22](<https://www.korpora.org/Kant/aa06/072.html>) · [正文第 165 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L165) · [Lean 第 357 行](../arguments/Kant.lean#L357)

> keinen Überschuß

没有结余。

改过以后做足分内的善行，每期履行的仍是当期所欠。康德以偿债说明旧日罪责给更新心术者留下的困难。

~~~lean
∀ f g : Nat → Nat, ∀ q : Nat, 0 < q → (∀ i, f i ≤ g i) → (∀ n, extra f g n = 0) ∧ ¬ (∃ n, q ≤ extra f g n) ∧ (∀ n, extra f g n < q)
~~~

**回译**　每期所做都不超过当期所当做的，把各期超出部分相加，到任何有限期都为零。给定正数的旧欠，没有哪一期结余够用。

**范围**　沿用文中随即受到限制的债务类比。罪责不能交给无辜者代偿，另有其理由。第 75 页说因恩典而归算的那一份超出行为的功绩，未计入按期累加的 extra。

## 伦理共同体与教会信仰

### membership

[《单纯理性限度内的宗教》第三篇，AA VI 96–98](<https://www.korpora.org/Kant/aa06/096.html>) · [正文第 183 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L183) · [Lean 第 303 行](../arguments/Kant.lean#L303)

> völlig frei

完全自由。

相对于国家的立法，是否加入伦理联合留给公民。另有一项向伦理共同体努力的义务。

~~~lean
∀ {C : Type} (D F K : C → Prop), (∀ x, K x → ¬ F x) → ∀ u, K u → D u → (∃ c, D c ∧ ¬ F c) ∧ ¬ (∀ c, D c → F c) ∧ ¬ (∀ c, ¬ F c → ¬ D c)
~~~

**回译**　在不抵触公民义务的这些场合中，政治权力无权强制此种伦理参与。若其中有一项确属伦理义务，便不能从义务推出可强制，也不能从不可强制推出没有义务。

**范围**　域限于此种参与。义务针对为共同体而努力，未把加入某个现存教会列为每个人的义务。团体活动仍受外在法权约束。

## 公开运用理性与公民资格

### franchise

[《道德形而上学》法权论 §46，AA VI 314–315](<https://www.korpora.org/Kant/aa06/315.html>) · [正文第 201 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L201) · [Lean 第 94 行](../arguments/Kant.lean#L94)

> passiven Zustande zu dem activen empor arbeiten zu können

能从消极状态逐步取得积极的地位。

康德前页把一些人整体列为消极公民，本页讨论实定法不得抵触什么。这里试读为每个消极公民都有一条受法律允许的上升途径。

~~~lean
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∀ x y, R x y → C x → C y) → (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

**回译**　若取得资格的各条途径都保持某类身份，已有该类消极公民，且每个消极公民都有途径取得积极资格，则不可能一概排除该类人成为积极公民。

**范围**　强读把法律不得阻碍读成人人都具备一条可能的合法途径。对职业变动，保持原身份的假设可能不成立。须逐类核实，也不能把合法可能读成已经实现。

**编者另设的条件检验**　略去取得资格的路径须保持原有身份。

~~~lean
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

[反例与反证](../arguments/Kant.lean#L403)　两个位置可由消极资格转到积极资格，第二处已不属原身份。这样的通道和整类原身份者都被排除可以并存。

## 从一个世代到后来的世代

### visit

[《论永久和平》第三项正式条款，AA VIII 358.1–10](<https://www.korpora.org/Kant/aa08/358.html>) · [正文第 211 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L211) · [Lean 第 82 行](../arguments/Kant.lean#L82)

> wenn es ohne seinen Untergang geschehen kann

如果可以这样做而不致使他毁灭。

康德论和平到来的陌生人所受的待遇，分开敌意对待、遣离和暂收为同住者。此处专查把条件译作单向蕴涵会留下的空白。

~~~lean
∃ S N B H C G : Bool → Prop, (∀ x, S x → N x ∧ B x) ∧ (∀ x, ¬ H x) ∧ (∀ x, G x → C x) ∧ S true ∧ ¬ G true ∧ ¬ S false ∧ ¬ N false ∧ B false ∧ (∀ x, N x → S x)
~~~

**回译**　取两个和平来访的场合。两种解释都禁敌意，都在遣离无毁灭之险时许可遣离，都把特别约定列为取得同住请求权的必要条件。安全的一例没有该请求权。在有险的一例，窄解不许可，宽解却许可，窄解还把安全当作必要条件。

**范围**　这是对单向翻译的压力测试。宽解刻意放松原句在语境中的限制，不能作为康德许可使人陷入毁灭的引文。若将安全同时定作必要条件，宽解即被排除。

### spectators

[《学部之争》第二篇 §6，AA VII 85–86](<https://www.korpora.org/Kant/aa07/085.html>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L213) · [Lean 第 329 行](../arguments/Kant.lean#L329)

> mag gelingen oder scheitern

可能成功，也可能失败。

康德把观众公开表现的、无私而冒险的同情视作征兆。这种反应可以出现在革命成功或失败时。

~~~lean
∃ W S : Bool × Bool → Prop, (∀ w s : Bool, W (w,s) ↔ w = true) ∧ (∀ w s : Bool, S (w,s) ↔ s = true) ∧ (∀ w : Bool, ∃ i, S i ∧ (W i ↔ w = true)) ∧ ¬ (∃ f : Prop → Prop, ∀ i, S i ↔ f (W i))
~~~

**回译**　存在一个四格模型，第一位为真表示革命成功，第二位为真表示观者表现出无私的同情。革命无论成败都可伴有这种反应，也都可不伴有。给定成败仍不足以决定观者的反应。

**范围**　同一结果下没有这种反应是模型为检验充分性补入的情形。无私和普遍如何从观察得到，及如何由此预言进步，均待另证。

## 《实用人类学》中的观察与自我观察

### observed

[《实用人类学》序，AA VII 121.1–9](<https://www.korpora.org/Kant/aa07/121.html>) · [正文第 221 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L221) · [Lean 第 311 行](../arguments/Kant.lean#L311)

> wenn er sich beobachtet, die Triebfedern ruhen

他观察自己时，动机又静止了。

康德特别举情动中的自观。动因正起作用的时候，恰好顾不上观察自己。

~~~lean
∀ {T : Type} (A O : T → Prop), (∀ i, A i → ¬ O i) → ∀ t, A t → ∃ f g : T → Nat, (∀ i, O i → f i = g i) ∧ f t ≠ g t ∧ (∀ i, A i → f i < g i) ∧ ¬ (∀ i, A i → O i)
~~~

**回译**　若动机发动时无自观，且有发动的一刻，便有两种记录在所有自观时刻相同，恰在那一刻能有差别，乃至在全部发动时刻都高低有别。自观未覆盖所有发动时刻。

**范围**　按序言所举困难取无交叠的极端情形。没有否认回忆、旁人的叙述和改进观察条件可以增添知识。

### bells

[《实用人类学》§2，AA VII 129](<https://www.korpora.org/Kant/aa07/129.html>) · [正文第 227 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L227) · [Lean 第 322 行](../arguments/Kant.lean#L322)

> das Hören wirklich gezogener Glocken

听到确实有人拉响的钟声。

康德举耳鸣与钟声的例子，说明征询旁人的判断怎样帮助发现自己判断中的错误。

~~~lean
(∀ r a b : Bool, ¬ (a ∧ b) → (reports r a b = (true,true) ↔ r = true)) ∧ reports false true true = reports true false false ∧ ¬ (∀ r a b : Bool, reports r a b = (true,true) → r = true)
~~~

**回译**　设真响两人必闻，无钟声时各有可能误听。若两人不会一同误听，两人都报告听见当且仅当钟真响了。若容许一同误听，两人误听和真响而两人没误听给出相同的肯定报告，凭这份报告便不能断定钟一定响过。

**范围**　这里假定钟未响时两人的误听互斥。若两人各有正的误听概率，统计独立就会给同时误听留下正概率。康德建议多方核对，未主张只要获得附和就取得知识。

## 未写完的过渡

### physics

[《遗著》第五卷束第四张，AA XXI 524–526](<https://www.korpora.org/Kant/aa21/525.html>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L235) · [Lean 第 341 行](../arguments/Kant.lean#L341)

> gleich als a priori gegeben

仿佛先天地给定一般。

物理学家从经验中获知法则，又预先借用它来取得进一步的经验。重构分记研究的先后与法则的知识来源。

~~~lean
∀ {L : Type} (B : Nat → L → Prop) (E A : L → Prop), (∀ p, E p → ¬ A p) → ∀ n p, E p → B n p → ¬ B (n+1) p → (∃ q, B n q ∧ ¬ A q) ∧ ¬ (∀ q, B n q → A q) ∧ ¬ (∃ D : L → Prop, ∀ i q, B i q ↔ D q)
~~~

**回译**　设纯靠经验的法则不靠先天来源。一条这样的法则本轮作依据，下轮撤下。本轮作依据的有非先天者，也没有一份固定清单恰是各轮全部依据。

**范围**　撤换特为检验固定清单而设。手稿讨论一种系统上的先行性，未规定研究必须逐轮更换法则。第一项结论不需要真的撤换。
