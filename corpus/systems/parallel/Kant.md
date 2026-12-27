# 康德　逐项对读与反例

[回到本章](../Kant.md) · [总目](../README.md) · [定义与证明](../arguments/Kant.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 天体的形成、实在根据与空间中的方位

### opposed

[《试将负量概念引入哲学》第一节，AA II 171.3–25、172.1–6](<https://www.korpora.org/Kant/aa02/171.html>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L11) · [Lean 第 105 行](../arguments/Kant.lean#L105)

> beide Tendenzen sind wahrhafte Prädicate

两种趋力都是这个物体实有的谓词。

同一物体在同一意义下既动又不动，谓词彼此矛盾。等大反向的两股趋力却能同属一物，各自单独会有的效果正好相消。康德用静止说明这样的结果仍然可以表象。

~~~lean
∀ m : Int, 0 < m → m ≠ 0 ∧ -m ≠ 0 ∧ m + (-m) = (0:Int)+0 ∧ ¬ (∀ a b : Int, a+b = 0 → a = 0 ∧ b = 0) ∧ ¬ (∃ P : Prop, P ∧ ¬ P)
~~~

**回译**　一个正量和它的负值都不为零，和却等于两个零的和。于是相加得零不能推出每一项都是零。一个命题和它的否定则不能同时为真。

**范围**　正负号在这里表示同一轴上的相反方向。由合力为零要得到持续静止，须给出初始静止的条件。

### mirror

[《未来形而上学导论》§13，AA IV 286.9–20、25–31](<https://www.korpora.org/Kant/aa04/286.html>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L21) · [Lean 第 26 行](../arguments/Kant.lean#L26)

> wenn dieses eine rechte Hand war, so ist jene im Spiegel eine linke

如果原来是一只右手，镜中那一只就是左手。

右手的各部分同镜中左手的各部分具有同样的相互关系，右手的手套却戴不到左手上。康德从一部分空间同整个空间的关系说明，为什么还须诉诸直观。

~~~lean
(∀ a b, distances (frame 3) a b = distances (frame (-3)) a b) ∧ oriented (frame 3) = 6 ∧ oriented (frame (-3)) = -6 ∧ ¬ ∃ f : (Mark → Mark → Int) → Int, ∀ s, f (distances s) = oriented s
~~~

**回译**　用四个标记规定一组点。将第四点的高度从三变成负三，两两距离的平方全相同，三个向量的行列式却分别为六和负六。没有一个函数能只凭距离表对每组点都算出这个行列式。

**范围**　行列式的符号有赖于坐标的取向和标记的次序。距离表没有这些资料。若要说明哪些变换能使两组点重合，还要交代容许怎样移动。

### markedReflection

[《导论》§13，AA IV 286，手与镜像](<https://www.korpora.org/Kant/aa04/286.html>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L21) · [Lean 第 375 行](../arguments/Kant.lean#L375)

> das Bild des rechten Ohres ist ein linkes

右耳的镜像是一只左耳。

康德还说，右耳的镜像是左耳，也不能替代原来的右耳。将各点同各自的镜像对应起来，可以把前一算例推广到任意四个有标记的整点。

~~~lean
∀ s : Mark → Point, distances (reflected s) = distances s ∧ oriented (reflected s) = -oriented s ∧ (oriented s ≠ 0 → ¬ ∃ motion : Point → Point, (∀ t, oriented (motion ∘ t) = oriented t) ∧ motion ∘ s = reflected s)
~~~

**回译**　把四点的第三坐标都取反，任意两点间的距离平方不变，四面体的六倍有向体积变号。若原数非零，就没有保持每组点的有向体积的变换能把原来四点逐一送到它们的镜像。

**范围**　证明给变换的条件是保持每组点的有向体积，没有另要求等距。四点共面时这个体积为零，变号就不足以排除重合。

## 《纯粹理性批判》的总问题和先验演绎

### sun

[《未来形而上学导论》§20，AA IV 301 脚注](<https://www.korpora.org/Kant/aa04/301.html>) · [正文第 49 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L49) · [Lean 第 40 行](../arguments/Kant.lean#L40)

> wenn die Sonne den Stein bescheint, so wird er warm

阳光照在石头上，石头就热起来。

康德称这句话为知觉判断。我和旁人多次看到这两种知觉相随，仍只说出了它们通常怎样联结。改说「太阳使石头变热」，就用到原因概念。

~~~lean
∀ n : Nat, ∃ L W V : Nat → Prop, (∀ i, i ≤ n → L i ∧ W i ∧ V i) ∧ (∀ i, L i → W i) ∧ ¬ (∀ i, L i → V i)
~~~

**回译**　任取截止编号 n，都能排出两种记录。从第 0 次到第 n 次，两种记录都是有光照也有升温。一种以后仍是逢照必暖，另一种至少有一次光照时并未升温。

**范围**　三项谓词都按同一个编号取值，没有给照射和升温另定时间差。即使有一份记录始终没有例外，康德所说的因果必然性仍须另作说明。

## 直观的公理与知觉的预料

### filling

[《纯粹理性批判》知觉的预料，AA III 156–157](<https://www.korpora.org/Kant/aa03/156.html>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L65) · [Lean 第 118 行](../arguments/Kant.lean#L118)

> bei unveränderter extensiven Größe

外延量保持不变时。

同样体积的材料，重量和阻力却可以不同。从这种差别断定内有空隙，已把各处充实空间的实在假定为同度。康德请读者考虑充实的程度本身也能有差别。

~~~lean
∀ n : Nat, 0 < n → ∃ u v w : Bool → Nat, (∀ i, u i = n ∧ 0 < u i ∧ u i < v i) ∧ (∃ i, w i = 0) ∧ load w = load u ∧ load u < load v ∧ ¬ (∀ z : Bool → Nat, load z < load v → ∃ i, z i = 0)
~~~

**回译**　任取一个正整数 n。把三份材料各分两格，第一份每格读数都是 n，第二份每格都更大，总量也更大。第三份有一格为零，总量却同第一份相等。总量小于第二份时，仍能两格读数都大于零。

**范围**　这里用两格可相加的示数表示总量。一格的读数为正，尚不能确定格内每一点都得到充实。连续的程度变化见原文下一页。

## 经验思维的公设与对象的可能性

### filings

[《纯粹理性批判》经验思维的公设，AA III 189–190](<https://www.korpora.org/Kant/aa03/190.html>) · [正文第 93 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L93) · [Lean 第 132 行](../arguments/Kant.lean#L132)

> Wahrnehmung des gezogenen Eisenfeiligs

知觉到受吸引的铁屑。

康德举当时所设想的磁性物质为例。从铁屑受吸引这项实际知觉出发，若能依经验法则把这种物质同知觉联在一起，就能在未直接知觉它时判断它存在。

~~~lean
∀ {W : Type} (S C : W → Prop), (∀ i, C i → S i) → ∀ u, S u → ((∀ i, S i → C i) → C u) ∧ ((∀ i, S i ↔ C i) ↔ ¬ ∃ i, S i ∧ ¬ C i) ∧ (∃ s c : Bool → Prop, (∀ i, c i → s i) ∧ s true ∧ ¬ c true ∧ c false)
~~~

**回译**　先给出有该物就有迹象。若再有见此迹象就有该物的规则，眼下见到迹象就能判定有该物。双向规则成立恰好要求排除一切有迹象而无该物的场合。只给原来的方向，则可以一处有该物，另一处只有迹象。

**范围**　符号 C 指这里试作解释的那种物质。排除其他来源要用有关这些场合的经验规律。证明没有给这项物理学假说提供证据。

### noumenon

[《纯粹理性批判》现象与本体的区分，AA III 209.32–210.13](<https://www.korpora.org/Kant/aa03/209.html>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L97) · [Lean 第 146 行](../arguments/Kant.lean#L146)

> von unserer Anschauungsart desselben abstrahiren

撇开我们直观它的方式。

消极意义上的本体容许撇开我们的感性直观方式来想一物。积极意义上的本体还要求一种非感性的直观给出它。康德说，人没有这种直观。

~~~lean
∃ S G T : Bool → Prop, (∀ x, G x → ¬ S x) ∧ (∀ x, G x → T x) ∧ (∃ x, T x ∧ ¬ S x) ∧ (∃ x, S x) ∧ ¬ (∃ x, G x)
~~~

**回译**　可列出两种描述。一种可想而没有按感性方式规定，另一种按感性方式规定。要求凡经智性直观给出的都可想且未按感性方式规定，这些条件仍容许两种描述都没有经智性直观给出对象。

**范围**　量词所及的是描述。「有一种描述撇开感性」并不计入一个超感性对象，也还没有决定同一物能否从两个方面考察。

## 理性在研究中的运用和先验方法论

### species

[《纯粹理性批判》先验辩证论附录，AA III 434–436](<https://www.korpora.org/Kant/aa03/434.html>) · [正文第 125 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L125) · [Lean 第 154 行](../arguments/Kant.lean#L154)

> keine Art als die unterste an sich selbst

任何一个种都不当作本身已是最低的种。

理性指引研究者在已知的种以下继续寻求差异。康德举能吸收的土类为例，差异还没有显露给感官时，寻找差异已经成了研究的任务。

~~~lean
∀ {X : Type} (K S : X → Prop) (a b : X), S a → K a → ¬ S b → K b → ∃ P : X → Prop, (∀ x, P x → K x) ∧ P a ∧ (∀ x, S x → (K x ↔ P x)) ∧ ¬ P b ∧ ¬ (∀ x, K x → P x)
~~~

**回译**　若同一类中有已查的甲和未查的乙，就有一个包含甲而不含乙的真子类。对所有查过的对象，按原类和按这个子类归类得到的结果都一样。

**范围**　只从原类剔除乙就能作出这个集合。土类的研究还要找出能说明不同种的性质。这一步也没有证明自然界的每一个种都能再分。

### assent

[《纯粹理性批判》纯粹理性的法规第三节，AA III 532–533](<https://www.korpora.org/Kant/aa03/533.html>) · [正文第 135 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L135) · [Lean 第 168 行](../arguments/Kant.lean#L168)

> Meinen ist ein mit Bewußtsein sowohl subjectiv, als objectiv unzureichendes Fürwahrhalten

意见是自己明知主观上和客观上都不充分的一种持真。

第 532 页先说，人有时会把只在自己这里起作用的根据错当成客观理由。随后康德就持真与确信的关系分出意见、信和知识，提到持真者自己怎样看待根据的不足。

~~~lean
∀ S O A : Prop, ¬ (opines S O A ∧ believes S O A) ∧ ¬ ((opines S O A ∨ believes S O A) ∧ knows S O) ∧ ((opines S O A ∨ believes S O A ∨ knows S O) ↔ (¬ O ∧ A) ∨ (S ∧ O)) ∧ ¬ (opines True False False ∨ believes True False False ∨ knows True False)
~~~

**回译**　意见、信和知识互相排斥。三者能覆盖的情形，恰好是客观不足且本人意识到相应的不足，或主观和客观都充分。让三项条件自由组合，就还有一例主观充分、客观不足而本人未察觉。

**范围**　最后一例将前页已经分出的错认也放回表里。三种描述未覆盖这张表，不能据此判断原来的分等有遗漏。A 表示对相应不足的自觉。说到信，公式还要求客观上确实不足。

### missing

[《纯粹理性批判》纯粹理性的建筑术，AA III 539.1–15](<https://www.korpora.org/Kant/aa03/539.html>) · [正文第 137 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L137) · [Lean 第 193 行](../arguments/Kant.lean#L193)

> ein jeder Theil bei der Kenntniß der übrigen vermißt werden kann

知道别的各部分时，可以察觉少了其中任一部分。

体系的目的使各部分的范围和位置彼此关联，所以能从别的部分认出缺项。康德在下一页还说，人往往先积聚了许多材料，才看清原来在引导自己的理念。

~~~lean
∀ {X : Type} (Q P : X → Prop) (i : X), Q i → ¬ P i → (∀ j, j ≠ i → (Q j ↔ P j)) → ¬ fitsPlan Q P ∧ (∀ j, Q j ∧ ¬ P j ↔ j = i) ∧ (∀ k, fitsPlan Q (fun j => P j ∨ j = k) ↔ k = i)
~~~

**回译**　给定应有各项和已有各项。若应有的 i 缺失，其余各项都相合，则现有部分不合要求，缺项只有 i。只添一项要恰好补全，所添的只能是 i，添上 i 也的确能补全。

**范围**　两个谓词只记录各项是否在内。若要分辨一部分在体系中的位置，须把位置也记进项目的描述。目的如何规定全体还要看建筑术原文。

## 善恶、判断力的范型和敬重

### typus

[《实践理性批判》纯粹实践判断力的范型，AA V 69.20–37、70.1–18](<https://www.korpora.org/Kant/aa05/069.html>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L171) · [Lean 第 219 行](../arguments/Kant.lean#L219)

> du gehörtest mit zu einer solchen Ordnung

你自己也属于这样的秩序。

康德让判断者把自己也放进依准则普遍立法的自然秩序中。就拒绝帮助而言，《奠基》第二章第四例还说，自己有朝一日也可能需要援助，立这样的法会亲手断绝得到援助的一切希望。

~~~lean
∀ {A : Type} (i j : A), i ≠ j → ∃ d : A → Prop, d i ∧ ¬ d j ∧ spared j d ∧ ¬ spared j (fun _ => True) ∧ (∀ p : A → Prop, spared j p → (∀ a, p a) → False)
~~~

**回译**　取不同的两次求助，甲次受到拒绝，乙次可以没有。若处处都拒绝，乙次也躲不过去。反过来，凡在乙次没有拒绝的安排，都不能是处处拒绝。

**范围**　乙次取作我求助的场合。spared 只记未被拒绝。要说明意志何以同自己冲突，还须考虑人在可能有需要时希望得到援助。

## 最高善与实践理性的二律背反

### portion

[《实践理性批判》最高善，AA V 110、125](<https://www.korpora.org/Kant/aa05/125.html>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L189) · [Lean 第 229 行](../arguments/Kant.lean#L229)

> genauen Übereinstimmung der Glückseligkeit mit der Sittlichkeit

幸福与道德性的精确配合。

康德在第 110 页把作为至上条件的德性同完整的最高善分开。到第 125 页，所求的配称关乎人是否把法则立为自己意志的最高规定根据。

~~~lean
∃ d g : Nat → Nat, (∀ a b, d a < d b ↔ g a < g b) ∧ d 0 = g 0 ∧ d 1 = g 1 ∧ (∀ i, 1 < i → d i ≠ g i) ∧ ¬ (∃ k : Nat, ∀ i, g i = k * d i)
~~~

**回译**　可把应得和实得分别列成两列自然数。任取两项，按应得和按实得排出的严格次序都一样。头两项的数值也相等，往后却项项有差，没有一个固定的自然数倍数可以换算两列。

**范围**　自然数刻度和固定倍数是这里另给的配称办法。算例只显示次序的一致还容许哪些差别。康德所说的道德心术没有在这里得到量度。

## 自然目的与反思判断力

### mechanism

[《判断力批判》§70，AA V 387.3–388.14](<https://www.korpora.org/Kant/aa05/387.html>) · [正文第 279 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L279) · [Lean 第 247 行](../arguments/Kant.lean#L247)

> soweit ich kann, nachforschen

尽我所能追查下去。

§70 起初把两条准则都写成评判物质产物单凭机械法则能否生成。康德随后解释第一条，要在所有场合尽力追查机械作用。即便如此，单靠机械研究仍无从认识自然目的所特有的性质。

~~~lean
∀ {X : Type} (M S F : X → Prop), (∀ x, M x) → (∃ x, ¬ S x) → (∀ x, ¬ S x → F x) → (∃ x, M x ∧ F x ∧ ¬ S x) ∧ ¬ (∀ x, M x → S x) ∧ ¬ (∃ p : X → Prop, (∀ x, p x) ∧ ∃ x, ¬ p x)
~~~

**回译**　若一切产物都应从机械作用去研究，其中有些单靠这种研究不足以评判，并且遇到这样的不足便须诉诸目的因，就有同一产物需要两种考察。处处应追查机械作用，不能推出这样做处处足够。若全称肯定与特称否定针对同一个谓词，它们就不能同时成立。

**范围**　这里的不足专指无法据此评判自然目的的特性。证明把每逢这种不足就要求诉诸目的因列为前提，并未判定某物本身绝不可能依机械法则生成。

## 《道德形而上学奠基》中的虚假承诺与守信

### loan

[《道德形而上学奠基》第二章第二例，AA IV 422.15–36](<https://www.korpora.org/Kant/aa04/422.html>) · [正文第 295 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L295) · [Lean 第 52 行](../arguments/Kant.lean#L52)

> niemand glauben würde, daß ihm was versprochen sei

将没有人相信有人向他许了诺。

借款人明知不能按期偿还，仍拟以承诺还款来借钱。康德把这条准则设为普遍的自然法则，预期听者会把这样的话当作空话，许诺及借它所求的目的便一同落空。

~~~lean
∀ {X : Type} (T G : X → Prop), (∀ x, G x → T x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

**回译**　若用这句话借到钱须有人信以为诺，那么听者一概不信时，就没有人能用这个方法借到钱。若已有这样借成的例子，便不能说无人信以为诺。只给这个必要条件，仍能让一个场合既有信任又有借款。

**范围**　G 只指通过这种承诺取得借款。证明用到听者全都不信这一假设时，尚须由康德关于普遍化的说明来支持这个假设。

**编者另设的条件检验**　把凭这句话借得款才可断定有人信以为诺，倒转为听者信以为诺便能借得款。

~~~lean
∀ {X : Type} (T G : X → Prop), (∀ x, T x → G x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

[反例与反证](../arguments/Kant.lean#L396)　设听者都不信以为诺，仍有人凭这句话借到款项。倒转后的条件因前件为假而满足，首项结论却失败。这个例子只检验倒置后的前提能否保住原结论。

## 外在占有和公共裁断

### apple

[《道德形而上学》法权论私法，AA VI 245–248](<https://www.korpora.org/Kant/aa06/248.html>) · [正文第 313 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L313) · [Lean 第 258 行](../arguments/Kant.lean#L258)

> den Apfel aus der Hand winden

把苹果从我手中拧走。

从我手中硬夺苹果已经侵害我的自由。要说对方还侵害了外在地归我所有的东西，我须能主张即便苹果没有拿在手里，我仍占有它。

~~~lean
∀ {T : Type} (H M U P W : T → Prop) (a b : T), H a → ¬ H b → M a → (M a → M b) → U b → ¬ P b → (∀ i, M i → U i → ¬ P i → W i) → a ≠ b ∧ W b ∧ ¬ (∀ i, M i ↔ H i) ∧ ¬ (∀ i, W i → H i)
~~~

**回译**　甲时拿着，乙时没有拿着，两个时刻有别。若原有权利延续到乙时，且他人在乙时未经许可使用，依所给标准就有侵害。权利和手中持有的范围因而有别，受此侵害也不以当下持有为条件。

**范围**　权利在甲时已经成立并持续到乙时，是写入的两项条件。这里说明放手后仍可受侵害，尚未说明最初怎样取得这项权利。

### claims

[《道德形而上学》法权论私法，AA VI 256–257](<https://www.korpora.org/Kant/aa06/257.html>) · [正文第 317 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L317) · [Lean 第 270 行](../arguments/Kant.lean#L270)

> ein provisorisch rechtlicher Besitz

暂时在法权上成立的占有。

在公共裁断尚待建立时，较早的实占且愿意进入公共状态的一方，能抵御不愿受公共立法拘束者的干扰。康德说这种占有的效力是暂时的。

~~~lean
∃ R : Bool → Bool → Prop, (∀ x, ∃ d, R x d) ∧ (∀ d, ∃ x, R x d) ∧ (∀ d x y, R x d → R y d → x = y) ∧ ¬ (∃ d, ∀ x, R x d)
~~~

**回译**　给两项竞争的主张各配上一个支持它的可能裁定。每个裁定都有对应的主张，每个裁定又至多支持一项。这样就没有一个裁定能同时支持两项。

**范围**　公式只记哪项主张得到哪项裁定的支持。先占、同意建立公共状态，以及双方能否接受一次只支持其中一方的裁断，都没有写进这个关系。

## 不得不作的声明与法权上的归责

### answer

[《论出于人类之爱而说谎的所谓权利》，AA VIII 426–428](<https://www.korpora.org/Kant/aa08/427.html>) · [正文第 331 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L331) · [Lean 第 291 行](../arguments/Kant.lean#L291)

> die Wahrheit, so gut du sie wußtest

按你所知的实情。

朋友已出门，我却还以为他在家。追杀者问的是朋友此刻是否在家，答复与所信相合时，仍可能与朋友实际所在不符。

~~~lean
sincere true true ∧ ¬ accurate false true ∧ ¬ sincere true false ∧ accurate false false ∧ (∀ a b : Bool, (∃ u, sincere b u ∧ accurate a u) ↔ b = a) ∧ (∃ R : Bool → Bool → Prop, R false true ∧ ¬ R true true ∧ R true false ∧ ¬ R false false)
~~~

**回译**　信朋友在家而他实际已走，答「在」合乎所信却不合实情，答「不在」合乎实情却不合所信。存在一个兼合两者的答复，当且仅当信念与事实相符。另可构造两种事态，答「在」和答「不在」分别在其中一种事态下有坏结果。

**范围**　有意欺骗是例中给出的用意。公式只比较布尔值是否相等。末项 R 的两种事态另行设定，不能由其中的坏结果直接判定法律责任。

## 良心的审判

### tribunal

[《道德形而上学》德性论 §13，AA VI 438–439](<https://www.korpora.org/Kant/aa06/438.html>) · [正文第 337 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L337) · [Lean 第 281 行](../arguments/Kant.lean#L281)

> der Ankläger jederzeit verlieren

控告者就会每次都败诉。

康德说，受控告者若把自己与法官想成同一人格，控告者就会每次都败诉。因此，即使良心的审判全在一个人心中进行，也须把审判者表象为另一个人格。

~~~lean
∀ {H : Type} (h : H), ∃ a : Office → H, a .judge = h ∧ a .defendant = h ∧ Office.judge ≠ Office.defendant ∧ ¬ (∀ r s, a r = a s → r = s)
~~~

**回译**　给定主持这场内心活动的人，可以让法官和被告两个职位都在他心中得到表象。职位仍有分别，不能从主持者是同一人就推出两个职位相同。

**范围**　函数记谁在表象这两个职位。职位不同已经写在类型的定义里。康德给出的理由还涉及被表象的人格是否相同，以及控告能否成立。

## 《宗教》中的准则、改过与伦理共同体

### priority

[《单纯理性限度内的宗教》第一篇，AA VI 36.13–37、37.1–7](<https://www.korpora.org/Kant/aa06/036.html>) · [正文第 349 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L349) · [Lean 第 69 行](../arguments/Kant.lean#L69)

> welche von beiden er zur Bedingung der andern macht

他把两者中的哪一项当成另一项的条件。

自爱与法则的动因都可被收入准则。判别善恶时，康德看哪一项成了满足另一项的最高条件。即使自爱在先，外在行为仍可能合乎法则。

~~~lean
∀ {X : Type} (S L G : X → Prop), (∀ x, S x → G x → L x) → (∀ x, S x → (preferred (L x) (G x) true ↔ preferred (L x) (G x) false)) ∧ ((∀ x, preferred (L x) (G x) true ↔ preferred (L x) (G x) false) ↔ ∀ x, G x → L x)
~~~

**回译**　只考察追求利益的选择。一条规则要求有利可图且合乎道德法则，另一条只要求有利可图。若所见的有利行为都合乎法则，两规则对见过的行为判断相同。两规则在所有场合都给出相同判断，恰好要求一切有利行为都合乎法则。

**范围**　对不带利益的行动，两条规则一概不选。因此它们不能用来描述无利可图时怎样出于义务行动，也不能单凭已经观察到的举止诊断心术。

### arrears

[《单纯理性限度内的宗教》第二篇，AA VI 72.5–22](<https://www.korpora.org/Kant/aa06/072.html>) · [正文第 355 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L355) · [Lean 第 357 行](../arguments/Kant.lean#L357)

> keinen Überschuß

没有结余。

改过后每次尽力行善，履行的仍是当时应做的事。康德由此说明以将来的善行偿付过去罪责所遇的困难。

~~~lean
∀ f g : Nat → Nat, ∀ q : Nat, 0 < q → (∀ i, f i ≤ g i) → (∀ n, extra f g n = 0) ∧ ¬ (∃ n, q ≤ extra f g n) ∧ (∀ n, extra f g n < q)
~~~

**回译**　每期所做都不超过当期应做的，把各期超出部分相加，到任何有限期总和都为零。只要旧欠为正，无论到哪一期，结余都小于旧欠。

**范围**　自然数减法使每期未尽义务时的超出额也记为零。康德随即限制了钱债的类比。罪责不能交给无辜者代偿，第 75 页由恩典归算的功绩也不在逐期累加的 extra 里。

## 伦理共同体与教会信仰

### membership

[《单纯理性限度内的宗教》第三篇，AA VI 96–98](<https://www.korpora.org/Kant/aa06/096.html>) · [正文第 375 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L375) · [Lean 第 303 行](../arguments/Kant.lean#L303)

> was die gesetzgebende Befugniß des letztern betrifft, völlig frei

就后者的立法权限而言，完全自由。

国家的立法让公民自行决定是否参加伦理联合。自愿联合以后，团体的规章不得抵触公民义务。第 97 页又把向伦理共同体努力称为人类对自己的一项义务。

~~~lean
∀ {C : Type} (D F K : C → Prop), (∀ x, K x → ¬ F x) → ∀ u, K u → D u → (∃ c, D c ∧ ¬ F c) ∧ ¬ (∀ c, D c → F c) ∧ ¬ (∀ c, ¬ F c → ¬ D c)
~~~

**回译**　在不抵触公民义务的场合，设国家不得强制这种参与。其中若有一项努力确属伦理义务，那么就存在一项国家不得强制履行的伦理义务。不能从有义务就推出可强制，也不能由不可强制推出没有义务。

**范围**　这里取的是为共同目的所作的努力，未把加入某个现有教会列作义务。相容条件限定证明所用的场合。它不给国家强迫加入提供例外。

## 公开运用理性与公民资格

### franchise

[《道德形而上学》法权论 §46，AA VI 314–315](<https://www.korpora.org/Kant/aa06/315.html>) · [正文第 401 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L401) · [Lean 第 94 行](../arguments/Kant.lean#L94)

> passiven Zustande zu dem activen empor arbeiten zu können

能从消极状态逐步取得积极的地位。

康德把表决资格系于公民的独立地位，列出被排除的各类人。接着他要求实定法不违背所有人的自由和平等，须容许从消极公民的地位上升到积极公民的地位。

~~~lean
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∀ x y, R x y → C x → C y) → (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

**回译**　若某一类中已有消极公民，每个消极公民都有取得积极资格的途径，而这种途径又保留原先的类别身份，就不可能一概排除这类人成为积极公民。

**范围**　这里把实定法不得阻碍读成人人都有可能的合法途径。帮工独立开业便不再是帮工。康德列入的其他身份在取得资格时是否也会改变，须分别查考。

**编者另设的条件检验**　略去取得资格的路径须保持原有身份。

~~~lean
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

[反例与反证](../arguments/Kant.lean#L403)　两个位置可由消极资格转到积极资格，第二处已不属原身份。这样的通道和整类原身份者都被排除可以并存。

## 人类禀赋的展开与历史中的进步

### visit

[《论永久和平》第三项正式条款，AA VIII 358.1–10](<https://www.korpora.org/Kant/aa08/358.html>) · [正文第 419 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L419) · [Lean 第 82 行](../arguments/Kant.lean#L82)

> wenn es ohne seinen Untergang geschehen kann

如果可以这样做而不致使他毁灭。

和平来访者有权尝试与当地人交往。是否可以遣离，康德提到来访者有无毁灭之险。至于作为同住者受接纳，还须另有特别约定。

~~~lean
∃ S N B H C G : Bool → Prop, (∀ x, S x → N x ∧ B x) ∧ (∀ x, ¬ H x) ∧ (∀ x, G x → C x) ∧ S true ∧ ¬ G true ∧ ¬ S false ∧ ¬ N false ∧ B false ∧ (∀ x, N x → S x)
~~~

**回译**　取两个和平来访的场合。两种解释都禁止敌意，都在遣离不会使来者毁灭时许可遣离，也都要求有特别约定才能主张成为同住者。安全的一例没有这种请求权。有险的一例，一种解释不许遣离，另一种却仍许可。前一种还要求凡准许遣离就必须没有这种危险。

**范围**　若只写无险时准许遣离，有险时怎样做尚未规定。后一种解释只用来显示这条单向条件留下的余地。把无险同时写成必要条件，便排除了它。

### spectators

[《学部之争》第二篇 §6，AA VII 85–86](<https://www.korpora.org/Kant/aa07/085.html>) · [正文第 423 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L423) · [Lean 第 329 行](../arguments/Kant.lean#L329)

> mag gelingen oder scheitern

可能成功，也可能失败。

观众没有参加革命，却冒着自己受损的危险，公开表示对一方的无私同情。康德由这种反应认出人类有道德禀赋的征兆。

~~~lean
∃ W S : Bool × Bool → Prop, (∀ w s : Bool, W (w,s) ↔ w = true) ∧ (∀ w s : Bool, S (w,s) ↔ s = true) ∧ (∀ w : Bool, ∃ i, S i ∧ (W i ↔ w = true)) ∧ ¬ (∃ f : Prop → Prop, ∀ i, S i ↔ f (W i))
~~~

**回译**　用第一项记录革命成败，第二项记录观众有无这种反应。任取成功或失败，都有出现这种反应的一格。相同的成败还可配上相反的反应，因此没有只凭第一项就能决定第二项的函数。

**范围**　康德写的是已有这种同情的情形。相同结果下没有这种反应的两格是为检验充分性补入的。反应的普遍性和无私性如何支持历史预期，须看 §§5–7 的论证。

## 《实用人类学》中的观察与自我观察

### observed

[《实用人类学》序，AA VII 121.1–9](<https://www.korpora.org/Kant/aa07/121.html>) · [正文第 433 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L433) · [Lean 第 311 行](../arguments/Kant.lean#L311)

> wenn er sich beobachtet, die Triebfedern ruhen

他观察自己时，动机又静止了。

康德在讨论人类学材料的来源时说到情动中的自我观察。动因正起作用时，人顾不上观察自己。等到观察自己，动因又静了下来。

~~~lean
∀ {T : Type} (A O : T → Prop), (∀ i, A i → ¬ O i) → ∀ t, A t → ∃ f g : T → Nat, (∀ i, O i → f i = g i) ∧ f t ≠ g t ∧ (∀ i, A i → f i < g i) ∧ ¬ (∀ i, A i → O i)
~~~

**回译**　若动因发动时都没有自我观察，且至少有发动的一刻，就能构造两种记录，在所有自观时刻都相同，却在每个发动时刻有严格的高低之别。至少有一个动因起作用的时刻没有被自观覆盖。

**范围**　这里让两个时段完全错开，取的是序言里所说困难的一种极端情形。回忆和旁人的观察能补入哪些材料，还要另行考察。

### bells

[《实用人类学》§2，AA VII 129](<https://www.korpora.org/Kant/aa07/129.html>) · [正文第 445 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L445) · [Lean 第 322 行](../arguments/Kant.lean#L322)

> das Hören wirklich gezogener Glocken

听到确实有人拉响的钟声。

遇到耳边一阵响声，听者可以向别人核对，辨别是自己耳鸣还是外面敲钟。康德以此说明，别人的判断能帮助我们查出自己的错误。

~~~lean
(∀ r a b : Bool, ¬ (a ∧ b) → (reports r a b = (true,true) ↔ r = true)) ∧ reports false true true = reports true false false ∧ ¬ (∀ r a b : Bool, reports r a b = (true,true) → r = true)
~~~

**回译**　设钟真响时两人都听得见。若排除两人一同误听，两人都报告听见当且仅当钟真响。若容许一同误听，两人听错和钟确实响了都能给出相同的肯定报告。

**范围**　由两人都听见推到钟响，只须排除同时误听。由钟响推出两人都听见，才用到没有漏听。两个条件都是为检验报告能说明什么而设。

## 《遗著》中从自然科学的形而上学初始根据到物理学的过渡

### physics

[《遗著》第五卷束第四张，AA XXI 524–526](<https://www.korpora.org/Kant/aa21/525.html>) · [正文第 453 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Kant.md?plain=1#L453) · [Lean 第 341 行](../arguments/Kant.lean#L341)

> gleich als a priori gegeben

仿佛先天地给定一般。

物理学家凭经验得知运动力的规律，又得预先借用这些规律才能作进一步的经验。康德把它们在研究中的先行性同它们就对象而言的经验来源分别说出。

~~~lean
∀ {L : Type} (B : Nat → L → Prop) (E A : L → Prop), (∀ p, E p → ¬ A p) → ∀ n p, E p → B n p → ¬ B (n+1) p → (∃ q, B n q ∧ ¬ A q) ∧ ¬ (∀ q, B n q → A q) ∧ ¬ (∃ D : L → Prop, ∀ i q, B i q ↔ D q)
~~~

**回译**　设纯从经验得知的法则不具有先天来源。若其中一条在本轮研究中充作根据，就有在本轮充作根据而并非先天的法则。再设下轮撤去这一条，就没有一张固定清单恰好列尽各轮各自的根据。

**范围**　最后一项结论才用到下轮撤换。手稿所说的先行性同法则的经验来源能够并存，毋须假定有过撤换。
