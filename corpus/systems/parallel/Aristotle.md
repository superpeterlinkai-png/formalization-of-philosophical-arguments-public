# 亚里士多德　逐项对读与反例

[回到本章](../Aristotle.md) · [总目](../README.md) · [定义与证明](../arguments/Aristotle.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 从述说到演绎

### exposition

[《分析前篇》I.6，28a17–26](<https://aristotle.johnhboyer.com/APr/book/1/#L28a-23>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L17) · [Lean 第 261 行](../arguments/Aristotle.lean#L261)

> ἂν ληφθῇ τι τῶν Σ

假如取出一个属于 Σ 的。

先换位回到第一格，随后说也可归谬或取出一项。取出的 Ν 同时承受两个谓词。

~~~lean
∀ {A : Type} (M : A → Prop), (∀ P R : A → Prop, (∀ x, M x → P x) → (∀ x, M x → R x) → ∃ x, R x ∧ P x) ↔ ∃ x, M x
~~~

**回译**　固定中项。任取两个谓词，凡它们各及于全部中项就有一项兼具二者。这条规则成立恰好当中项有实例。

**范围**　逆向按原文取出一项。正向让两端都取中项，是对不限端项的现代规则所作的检查。不能由此断定作者对一切全称命题都作同样的存在承诺。

### major

[《分析前篇》I.9，30a15–32](<https://aristotle.johnhboyer.com/APr/book/1/>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L21) · [Lean 第 69 行](../arguments/Aristotle.lean#L69)

> τῆς πρὸς τὸ μεῖζον ἄκρον

那条关乎大项的前提

第一格全称肯定式中，必然性分别出现在大前提和小前提。这里取当前的主项实例，用谓词在各场合都适用于这个实例来解释“必然属于”。

~~~lean
∀ {W X : Type} (A B C : W → X → Prop) (w : W), (Across B A w → At C B w → Across C A w) ∧ (∃ a b c : Bool → Unit → Prop, At b a true ∧ Across c b true ∧ At c a true ∧ ¬ Across c a true) ∧ (∃ a b c : Bool → Unit → Prop, (∀ i, At b a i) ∧ At c b true ∧ ¬ Across c a true)
~~~

**回译**　若眼下每个 B 在所有场合都有 A，眼下的 C 又都是 B，那么眼下每个 C 在所有场合都有 A。把跨场合的要求只放在小前提上，眼下的 C 可以眼下有 A，却未必到处有 A。另有一个例子，各处的 B 都当场有 A，眼下 C 都是 B，仍有眼下的 C 在别处无 A。

**范围**　同一对象跨场合比较，另有一条当下的包含关系。此读法只重现这一格的方向差别，未为整套模态三段论提供语义。

### together

[《辨谬篇》4，166a23–30](<https://aristotle.johnhboyer.com/SE/book/1/>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L23) · [Lean 第 55 行](../arguments/Aristotle.lean#L55)

> καθήμενον βαδίζειν

坐着的人走路

“坐着的”可用来指明有行走能力的对象。若同“行走”合读后再加“能”，能力的内容就变成坐着同时还在走。

~~~lean
∃ S W : Bool → Prop, S false ∧ (∃ t, W t) ∧ ¬ ∃ t, S t ∧ W t
~~~

**回译**　可以给同一人两个时刻，他在第一个时刻坐着，有一时刻走路，却无同时坐和走的时刻。

**范围**　用另一时刻实际走路来给出能走的一种见证。没有将一切未实现的能力排除，也没有用这两个时刻穷尽可能性。

### division

[《分析前篇》I.31，46b26–37](<https://aristotle.johnhboyer.com/APr/book/1/#L46b-29>) · [正文第 25 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L25) · [Lean 第 234 行](../arguments/Aristotle.lean#L234)

> ὃ ἔδει συλλογίσασθαι λήψεται

他将取那本该推出来的东西作前提

以同一条边作参照，L 指长度，d 指对角线，C 指与这条边可通约。前提只有对角线属于长度以及长度的可通约、不可通约之分。

~~~lean
∀ {A : Type} (L : A → Prop) (d : A), L d → (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → ¬ C d ∨ C d) ∧ ¬ (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → ¬ C d) ∧ ¬ (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → C d)
~~~

**回译**　设对角线 d 是长度。无论怎样解释「同给定边可通约」这个谓词 C，只要每个长度都不可通约或可通约，就能推出 d 不可通约或可通约。可以让 d 可通约，也可以让 d 不可通约，两种解释都满足这条分类前提。单凭分类，推不出其中任何一项。

**范围**　两种常值解释只检验分类这一步，未给出可通约的几何模型。若 C 已规定为有共同量度，就要重新给出相应证明。

### diagonal

[《分析前篇》I.23，41a21–32。算术细节对照海贝格版《几何原本》卷十附录 27](<https://aristotle.johnhboyer.com/APr/book/1/#L41a-26>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L27) · [Lean 第 243 行](../arguments/Aristotle.lean#L243)

> τὰ περιττὰ ἴσα τοῖς ἀρτίοις

奇数与偶数相等

若有公度，可用互素的 m、n 表示对角线与边的比。另用平方关系把几何前提带入算术。

~~~lean
∀ m n : Nat, m*m = 2*(n*n) → (∃ p, m = 2*p) ∧ (∃ q, n = 2*q) ∧ ¬ (∀ k : Nat, k ∣ m → k ∣ n → k = 1)
~~~

**回译**　若 m 的平方是 n 的平方的两倍，两数必同为偶数，这与互素冲突。

**范围**　亚里士多德这里只点出反证的职分。最简项的选取和面积等式要在前面另证，互素下 n 本该为奇数。没有把现代算术记号归给他。

## 健康作为锻炼的目的

### recovery

[《物理学》II.5，196b33–197a5](<https://aristotle.johnhboyer.com/Phys/book/2/>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L65) · [Lean 第 100 行](../arguments/Aristotle.lean#L100)

> ἦλθε δ’ οὐ τούτου ἕνεκα

但他来并非为了此事

来这里有可能收回钱，收回钱却既非惯常结果，也非必然结果。来时是否已有收款的打算，仍会影响对这件事的判断。

~~~lean
∃ G P A : Bool → Prop, (∀ i, G i ∧ P i) ∧ (∀ i, Fortunate (P i) True False (A i) ↔ i = false) ∧ ¬ ∃ f : Prop → Prop → Prop, ∀ i, f (G i) (P i) ↔ Fortunate (P i) True False (A i)
~~~

**回译**　可以安排两次到场且收到钱的情形，两次都可以把收款作为此行的目的，收款却既不是来此通常会有的结果，也不是必然结果。只有编号为 false 的那一次未以收款为目的，因而只有这次算偶然得款。仅凭到场和得款无法逐次辨认偶然得款。

**范围**　把可选择固定为真，把通常或必然固定为假，只在这类事中检查目的所起的区别。没有给出自发事件的一般定义。

## 明天的海战

### seaBattle

[《解释篇》9，19a30–32](<https://aristotle.johnhboyer.com/Int/book/1/>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L77) · [Lean 第 8 行](../arguments/Aristotle.lean#L8)

> ἀνάγκη μὲν ἔσεσθαι ναυμαχίαν αὔριον ἢ μὴ ἔσεσθαι

明天有海战或没有海战，这个析取有必然性。

明日海战会发生或不发生，必然性先落在整个析取上。下文随即排除把必然性分别加在两项上，由此给筹划和行动保留余地。

~~~lean
∃ B : Bool → Prop, (∀ w, B w ∨ ¬ B w) ∧ ¬ ((∀ w, B w) ∨ (∀ w, ¬ B w))
~~~

**回译**　有一种只含两条后续的安排。每条中或战或不战，既非每条都战，也非每条都不战。

**范围**　把必然暂读为对两条后续全称量化。式中没有今天那句话的真值，无法裁决亚里士多德在此是否放弃了未来单称句的二值性。

**编者另设的条件检验**　把每个未来分支上的二择，读成有一项已在所有分支确定。

~~~lean
∃ B : Bool → Prop, ((∀ w, B w) ∨ (∀ w, ¬ B w)) ∧ ¬ ((∀ w, B w) ∨ (∀ w, ¬ B w))
~~~

[反例与反证](../arguments/Aristotle.lean#L324)　给同一个命题安排一个有海战的分支和一个没有海战的分支，逐支的析取都真。改写后的第一项直接与余下的未定条件冲突。

## 连续、划分和飞矢

### bisect

[《物理学》III.6，206a25–29，参 VIII.8，263a23–b3](<https://aristotle.johnhboyer.com/Phys/book/3/>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L95) · [Lean 第 122 行](../arguments/Aristotle.lean#L122)

> τὸ λαμβανόμενον μὲν

所取到的那一份

每次取得有限，仍然可以再取。令每一轮对所有现有部分作一次二分。

~~~lean
∀ n, pieces n = 2^n ∧ n < pieces n ∧ ¬ ∃ m, ∀ k, pieces k ≤ pieces m
~~~

**回译**　第 n 轮恰有二的 n 次方份，严格多于 n。没有一轮的份数能给所有轮的份数作上界。

**范围**　模型只谈有限轮次可怎样继续。没有把运动理解成依次做完这些划分，未从离散算术建立连续量理论。

## 天体的周行、地上的生灭与地貌变迁

### opposite

[《论生成和消灭》II.3–4，330a30–b6、331a23–b11](<https://aristotle.johnhboyer.com/GC/book/2/>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L105) · [Lean 第 140 行](../arguments/Aristotle.lean#L140)

> ἔχει σύμβολα πρὸς ἄλληλα

彼此有相合的规定

火与水的冷热、干湿两项规定都相反。若每次保留其中一项，中间体须分别同火和水各有一项相同。

~~~lean
∀ x y : Body, x.1 ≠ y.1 → x.2 ≠ y.2 → ¬ single x y ∧ (x.1,y.2) ≠ (y.1,x.2) ∧ ∀ z, single x z ∧ single z y ↔ z = (x.1,y.2) ∨ z = (y.1,x.2)
~~~

**回译**　两项都相反时，换一项不能到达。若分两步各换一项，可能的中间体恰有两个，分别从两端各保留一个不同的规定。

**范围**　一步只改一项是另设的比较尺度。原文说少变较易，未说同时发生两项改变在自然界绝不可能。

### recurrence

[《论生成和消灭》II.11，338b6–19](<https://aristotle.johnhboyer.com/GC/book/2/>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L107) · [Lean 第 158 行](../arguments/Aristotle.lean#L158)

> εἴδει μόνον

只在种类上

水生成气，气又生成水，他先说前后同种，数上却不相同。模型直接以每次生成的序号标明个体，略去末句对水气互变的让步。

~~~lean
∃ K : Nat → Bool, (∀ i, K (i+1) ≠ K i ∧ K (i+2) = K i) ∧ (∀ n, ∃ m, n < m ∧ K m = K n ∧ m ≠ n) ∧ ∀ i j, K i = K j ↔ i%2 = j%2
~~~

**回译**　有一串个例，两类交替，每个个例以后都有同类的另一例。两个编号同类恰在奇偶相同之时。

**范围**　每次出现取不同编号是构造选择。它显示同类循环与个体不复返相容，不能判定每一次现实的物变是否丧失数的同一性。

## 鸟类的分合与动物的种差

### scatteredKind

[《动物部分》I.2，642b10–20，参 I.3，643b1–3](<https://aristotle.johnhboyer.com/PA/book/1/#L642b-10>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L129) · [Lean 第 274 行](../arguments/Aristotle.lean#L274)

> προσήκει μὴ διασπᾶν ἕκαστον γένος

应当避免拆散每一属。

已有分类把一些鸟列入水生动物，另一些放在别处。K 指希望一起考察的动物，A 表示用来分支的规定。只在一支以内细分，新类 B 必须仍在这一支之内。

~~~lean
∀ {X : Type} (K A : X → Prop), (¬ ∃ B : X → Prop, (∀ x, K x → B x) ∧ ((∀ x, B x → A x) ∨ (∀ x, B x → ¬ A x))) ↔ ∃ x y, K x ∧ K y ∧ A x ∧ ¬ A y
~~~

**回译**　没有局限于一边又能容纳整个 K 的类，当且仅当 K 中有一项具备 A 而另一项缺少 A。

**范围**　左侧只要求在一边内容得下，不要求分到哪一层便能辨认 K。认定哪些动物本来应同属，还得有动物学上的根据。

### combinedMarks

[《动物部分》I.3，643b10–26，参 I.4，644a12–23](<https://aristotle.johnhboyer.com/PA/book/1/#L643b-12>) · [正文第 131 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L131) · [Lean 第 298 行](../arguments/Aristotle.lean#L298)

> ἕκαστον πολλαῖς ὥρισται διαφοραῖς

每一属由多项种差界定。

鸟和鱼各由多项规定共同划分。先列可选的规定 F，缺失也可另列为其中一项。K 表示要划出的那一群。

~~~lean
∀ {X I : Type} (K : X → Prop) (F : I → X → Prop), (∃ S : I → Prop, ∀ x, K x ↔ ∀ i, S i → F i x) ↔ ∀ y, ¬ K y → ∃ i, (∀ x, K x → F i x) ∧ ¬ F i y
~~~

**回译**　可以取若干规定让同时满足它们的恰是 K 中各项，当且仅当每个 K 外的项都缺少至少一条 K 所共有的规定。

**范围**　这里检验适用范围。右边允许排除不同外项时用不同规定，反推时可选全部共有规定。未限规定的数目，既未要求至少两项，也未保证有限。哪些规定能说明动物的本性，另见原文对种差的要求。

## 鸡胚内脏的显现与生成次序

### lung

[《动物的生成》II.1，734a18–25](<https://aristotle.johnhboyer.com/GA/book/2/>) · [正文第 153 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L153) · [Lean 第 174 行](../arguments/Aristotle.lean#L174)

> ὕστερον φαίνεται τῆς καρδίας

比心脏更晚显现

肺较大却比心晚显现，亚里士多德据此质疑以微小解释某些器官起初不可见的说法。这里把两者的大小和可见条件分别列出。

~~~lean
∀ h l d : Nat, h < l → ∀ H L : Prop, Visible H h d → ¬ Visible L l d → ¬ L ∧ ∃ e, Visible True h d ∧ ¬ Visible True l e
~~~

**回译**　肺比心大，两者都在已形成且大小达到同一界线时可见。现见心而未见肺，则肺尚未形成。若给肺另取界线，即使两者都已形成也能产生同样观察。

**范围**　需要大小顺序在所考察阶段就成立，并且可见性只取决于形成和同一道界线。后来的大小差和早期的观察次序本身未给出这些条件。

## 表象的时间指向和回忆的路径

### middle

[《论记忆和回忆》2，452a17–24](<https://aristotle.johnhboyer.com/Mem/book/1/>) · [正文第 163 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L163) · [Lean 第 184 行](../arguments/Aristotle.lean#L184)

> ἐπ’ ἄμφω κινηθῆναι ἐνδέχεται

有可能向两边走

借原文以字母排成的序列检验从中间起搜寻的理由。把相邻向左或向右走一格记作一步。

~~~lean
∀ p n : Nat, (Span p (2*n) n ↔ p = n) ∧ ∀ r, Span p (2*n) r → n ≤ r
~~~

**回译**　从零到二 n 的位置，唯有从 n 出发能在距起点至多 n 步的范围内包含所有位置。任何覆盖全列的半径都至少是 n。

**范围**　这里量的是每个目标分别到起点的距离。没有说一条路线能在 n 步内走遍全列，也没有说实际联想都等距、可逆。

## 德性的养成、选择和实践智慧

### jettison

[《尼各马可伦理学》III.1，1110a8–19，参 1111a22–24](<https://aristotle.johnhboyer.com/EN/book/3/>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L175) · [Lean 第 23 行](../arguments/Aristotle.lean#L23)

> αἱρεταὶ γάρ εἰσι τότε ὅτε πράττονται

这种行动在做出它的那个时候值得选取。

暴风中为了保全船上性命而抛货，行动的开端在作决定的当事者身上。离开这个关头，平白抛货便不在愿意选择之列。

~~~lean
∀ {T : Type} (I K C : T → Prop) (a b : T), ¬ C a → C b → I b → K b → a ≠ b ∧ (I b ∧ K b) ∧ ¬ (∀ t, C t)
~~~

**回译**　平时不选、遇险时选，遇险时又能自己发起动作并了解有关情形。则两个场合有别，遇险时两条件并存，不可能在任何场合都选。

**范围**　把“不加限定地看”具象成一次平常航行是重构的选择。这里保留知情与行动起点，未推出值得赞美、可获宽恕或确有其他出路。

**编者另设的条件检验**　把并非无论何时都肯抛货，换成从无一次肯抛。

~~~lean
∀ {T : Type} (I K C : T → Prop) (a b : T), ¬ C a → C b → I b → K b → a ≠ b ∧ (I b ∧ K b) ∧ (∀ t, ¬ C t)
~~~

[反例与反证](../arguments/Aristotle.lean#L330)　用两个场合，平时不选，遇险时选。后一场合已经推翻一概不选。

### voluntaryWider

[《尼各马可伦理学》III.2，1111b6–10](<https://aristotle.johnhboyer.com/EN/book/3/>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L175) · [Lean 第 33 行](../arguments/Aristotle.lean#L33)

> ἐπὶ πλέον τὸ ἑκούσιον

出于自愿的范围较广。

儿童和其他动物也有自愿的举动，仓促的行动也可自愿。选择在这里指经过考虑的决定。

~~~lean
∀ {A : Type} (V D : A → Prop), (∀ a, D a → V a) → (∃ a, V a ∧ ¬ D a) → (∀ a, D a → V a) ∧ ¬ (∀ a, V a → D a)
~~~

**回译**　若凡经选择的都自愿，并有某个自愿的举动未经选择，那么正向包含成立，反向包含失败。

**范围**　正向包含是前提。证明只用见证排除倒推，既没有证明儿童的能力界限，也没有穷尽自愿的条件。

## 在朋友和同城人之间

### redress

[《尼各马可伦理学》V.4，1132a24–30](<https://aristotle.johnhboyer.com/EN/book/5/>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L189) · [Lean 第 198 行](../arguments/Aristotle.lean#L198)

> ὁ δὲ δικαστὴς ἐπανισοῖ

法官重新使两边相等

一条线分成一长一短两段。从长的一段移走多少，短的就添多少。

~~~lean
∀ x y : Int, y ≤ x → (∀ d : Int, x-d = y+d ↔ x-y = 2*d) ∧ ((∃ d : Int, 0 ≤ d ∧ x-d = y+d) ↔ (x-y)%2 = 0) ∧ ∀ a b : Int, x-a = y+a → x-b = y+b → a = b
~~~

**回译**　较大值减 d 后等于较小值加 d，恰在差为二倍 d 时。限于整单位，差为偶数才有非负整数解，并且解唯一。

**范围**　整单位导致的奇偶限制由形式化引入。原文用线段，可以继续细分，不能把这个限制安到法官头上。

## 家庭、城邦和公民的资格

### wealthyMajority

[《政治学》III.8，1279b20–1280a6](<https://aristotle.johnhboyer.com/Pol/book/3/>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L207) · [Lean 第 43 行](../arguments/Aristotle.lean#L43)

> ὅπου ἂν ἄρχωσι διὰ πλοῦτον

凡是他们凭财富而统治的地方。

若富者恰占多数并凭财富掌权，照统治者的人数划分便会认作多数统治。原文据此把财富是掌权的根据列为判断寡头制的条件。

~~~lean
∃ (r n : Bool → Nat) (W : Bool → Prop), (∀ x, 2 * r x > n x ∧ r x < n x) ∧ W true ∧ ¬ W false ∧ ¬ ∃ f : Nat → Nat → Prop, ∀ x, f (r x) (n x) ↔ W x
~~~

**回译**　可设两城，统治者都超过一半而未及全体，一城凭财富掌权，另一城并非如此。只凭两个人数，没有一条规则能在两城都认对财富资格。

**范围**　两城各五人、三人握权是证明中的取值。财富资格独立赋值，尚未说明实际分配、共同利益或混合政体的分类。

### factions

[《政治学》V.1，1301a28–36、1301b35–1302a2](<https://aristotle.johnhboyer.com/Pol/book/5/>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L213) · [Lean 第 210 行](../arguments/Aristotle.lean#L210)

> ἴσους ὁτιοῦν ὄντας

在某一点上相等

若同两人就自由身份相等，就财产有别，分别考察从一方面推到所有方面的两种要求。

~~~lean
∀ {C X : Type} (E : C → X → X → Prop) (x y : X) (a b : C), E a x y → ¬ E b x y → ¬ (∀ i j, E i x y → E j x y) ∧ ¬ (∀ i j, ¬ E i x y → ¬ E j x y) ∧ a ≠ b
~~~

**回译**　这两人在一项相等而在另一项不等，既不能从任一相等推出其他各项相等，也不能从任一不等推出其他各项不等。两个标准有别。

**范围**　只检查两种跨标准推断。没有假设财产该不该计入公职资格，也没有预言一座城必会动乱。

### ballots

[《雅典政制》68–69，依传本末章，纸草缺字见所引文本](<https://aristotle.johnhboyer.com/AthPol/book/1/>) · [正文第 215 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L215) · [Lean 第 221 行](../arguments/Aristotle.lean#L221)

> ἂν δὲ ἴσαι, ὁ φ[εύ]γων

若票数相等，被告胜

按计票用的铜瓮中穿孔票和实心票的数目判胜负，平票被告胜。把其余票固定后，末票对结果的影响取决于原告原有的票差。

~~~lean
∀ p s : Nat, ((p+1 > s ∧ ¬ p > s+1) ↔ p = s ∨ p = s+1) ∧ (p + (s+1) = (p+1) + s) ∧ ∀ n, p+s = 2*n → ((p+1 > s ∧ ¬ p > s+1) ↔ p = s)
~~~

**回译**　其余人票数正平或原告多一票，且只在这两种情形，最后一人的两种有效投法改变胜负。总票数不变。若其余票共为偶数，只剩打平一种。

**范围**　按每人一张有效票计算，不从法庭法定人数推断实到和有效票总数。没有从程序推出审判公正或作品的个人署名。

## 法庭言说、迹象和悲剧的情节

### pittacus

[《分析前篇》II.27，70a16–20、27–34](<https://aristotle.johnhboyer.com/APr/book/2/>) · [正文第 221 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Aristotle.md?plain=1#L221) · [Lean 第 84 行](../arguments/Aristotle.lean#L84)

> Πιττακὸς γὰρ σπουδαῖος

因为皮塔科斯是个好人

皮塔科斯既有智慧又是好人，这一事实足以给出一位好的智者。亚里士多德把由此推到智者皆好的说法列入迹象的讨论。

~~~lean
∀ {X : Type} (W : X → Prop) (p : X), W p → (∀ G : X → Prop, G p → ∃ x, W x ∧ G x) ∧ ((∀ G : X → Prop, G p → ∀ x, W x → G x) ↔ ∀ x, W x → x = p)
~~~

**回译**　若此人有智慧，他具有的任一性质就至少有一个智者具备。要使每种这样的性质都可一概推广，恰须所有智者都是此人。

**范围**　为检验纯形式推断，把好人换作任意谓词，其中包括“就是此人”。没有从这一条件反推事实上智者中有人不好。
