# 宋明理学　周敦颐、张载、朱熹、王守仁的著述与讲学　·　SongMingStudy

[校记与原典位置](../SongMingStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/SongMingStudy.lean)

## S1

`Recheck.SongMingStudy.fairnessInAction`　[Lean 声明与证明](../checks/SongMingStudy.lean#L5)

若公于己便公于人，未有不公于己而能公于人者，又从已经做到推知能做到，那么公于己便能公于人。对已经公于人的，也可排除他不公于己。

**范围**　前后都说同一人。从已做到推知能做到是附证补入的一步。末项只排除不公于己。

~~~text
∀ (A B C : Prop), (A → B) → ¬(¬A ∧ C) → (B → C) → (A → C) ∧ (B → ¬¬A)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (A B C : Prop), (A → B) → Not (And (Not A) C) → (B → C) → And (A → C) (B → Not (Not A))
~~~

</details>

## S2

`Recheck.SongMingStudy.doubtAndClarity`　[Lean 声明与证明](../checks/SongMingStudy.lean#L11)

若明未至就生疑，明至则无疑，那么在所论之事上起疑，当且仅当明还未至。

**范围**　取相连两句在同一件事上说。末句反问的是把能疑当作明。

~~~text
∀ (M D : Prop), (¬M → D) → (M → ¬D) → (D ↔ ¬M)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (M D : Prop), (Not M → D) → (M → Not D) → Iff D (Not M)
~~~

</details>

## S3

`Recheck.SongMingStudy.naturalDiscernment`　[Lean 声明与证明](../checks/SongMingStudy.lean#L17)

依上条，若逆诈、亿不信都属这里的疑，又据朱注，不逆不亿而能自然先觉者为贤，那么逆诈或亿不信都见出明还未至。明至而又能自然先觉的，便可许之为贤。

**范围**　前一处朱解以逆诈、亿不信解释疑。后一处集注把不逆不亿和自然先觉放在一起说。此处据朱注读「是賢乎」。

~~~text
∀ (M D R E A G : Prop), (¬M → D) → (M → ¬D) → (R → D) → (E → D) → (¬R → ¬E → A → G) → (R ∨ E → ¬M) ∧ (M → A → G)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (M D R E A G : Prop), (Not M → D) → (M → Not D) → (R → D) → (E → D) → (Not R → Not E → A → G) → And (Or R E → Not M) (M → A → G)
~~~

</details>

## S4

`Recheck.SongMingStudy.arbitrarilyMany`　[Lean 声明与证明](../checks/SongMingStudy.lean#L40)

设从有气处可循所取的关系聚为物，成物处又可循此关系散为太虚，复散时仍有气。从任一有气的起点，任给自然数 n，都能取到走完 n 轮聚散而仍有气的终点。

**范围**　给定轮数再取一段历程，终点随之而定。零轮停在起点。

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V : T → Prop), Recheck.SongMingStudy.Change R Q F V → ∀ (start : T), Q start → ∀ (n : Nat), ∃ (t : T), Recheck.SongMingStudy.Rounds R F V start n t ∧ Q t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V : T → Prop), @Recheck.SongMingStudy.Change T R Q F V → ∀ (start : T), Q start → ∀ (n : Nat), @Exists T fun (t : T) => And (@Recheck.SongMingStudy.Rounds T R F V start n t) (Q t)
~~~

</details>

## S5

`Recheck.SongMingStudy.laterStage`　[Lean 声明与证明](../checks/SongMingStudy.lean#L51)

若每过一步，阶段的自然数序号都严格增加，那么走完 n 轮聚散，终点的序号至少等于起点序号加上 2n。

**范围**　每轮取成物、复散两步。用序号标记先后是附证所加，序号的差不表示所历时长。

~~~text
∀ {T : Type} (R : T → T → Prop) (F V : T → Prop) (start t : T) (n : Nat) (rank : T → Nat), (∀ (u v : T), R u v → rank u < rank v) → Recheck.SongMingStudy.Rounds R F V start n t → rank start + 2 * n ≤ rank t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (F V : T → Prop) (start t : T) (n : Nat) (rank : T → Nat), (∀ (u v : T), R u v → @LT.lt Nat instLTNat (rank u) (rank v)) → @Recheck.SongMingStudy.Rounds T R F V start n t → @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (rank start) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 n)) (rank t)
~~~

</details>

## S6

`Recheck.SongMingStudy.laterWithQi`　[Lean 声明与证明](../checks/SongMingStudy.lean#L62)

从有气处出发，若气聚为物、物散为太虚、复散时仍有气，且复散时无形，每步又严格增加自然数序号，则对给定的任一序号，都能指出序号更大的一次复散，此时有气而无形。

**范围**　取足轮数，再走一轮。结论指明这是成物后的一次复散。

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V H : T → Prop), Recheck.SongMingStudy.Change R Q F V → ∀ (start : T), Q start → (∀ (v : T), V v → ¬H v) → ∀ (rank : T → Nat), (∀ (u v : T), R u v → rank u < rank v) → ∀ (n : Nat), ∃ (v : T), n < rank v ∧ V v ∧ Q v ∧ ¬H v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V H : T → Prop), @Recheck.SongMingStudy.Change T R Q F V → ∀ (start : T), Q start → (∀ (v : T), V v → Not (H v)) → ∀ (rank : T → Nat), (∀ (u v : T), R u v → @LT.lt Nat instLTNat (rank u) (rank v)) → ∀ (n : Nat), @Exists T fun (v : T) => And (@LT.lt Nat instLTNat n (rank v)) (And (V v) (And (Q v) (Not (H v))))
~~~

</details>

## S7

`Recheck.SongMingStudy.formAppearsAgain`　[Lean 声明与证明](../checks/SongMingStudy.lean#L78)

沿用有气的起点、聚散的条件和递增的序号。若复散时离明不得施而无形，聚为物时离明得施而有形，则越过给定序号可先指明一次复散，气仍在而离明不得施、无形，再从此处经一步指明较后的成物，离明得施而有形。

**范围**　这里取气复聚而再有形。〈乾称〉另以聚散存亡解释游魂之变，将它同指前身后身的变化分开。

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V H L : T → Prop), Recheck.SongMingStudy.Change R Q F V → ∀ (start : T), Q start → (∀ (v : T), V v → ¬L v ∧ ¬H v) → (∀ (u : T), F u → L u ∧ H u) → ∀ (rank : T → Nat), (∀ (u v : T), R u v → rank u < rank v) → ∀ (n : Nat), ∃ (v : T), ∃ (u : T), n < rank v ∧ V v ∧ Q v ∧ ¬L v ∧ ¬H v ∧ R v u ∧ rank v < rank u ∧ F u ∧ L u ∧ H u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V H L : T → Prop), @Recheck.SongMingStudy.Change T R Q F V → ∀ (start : T), Q start → (∀ (v : T), V v → And (Not (L v)) (Not (H v))) → (∀ (u : T), F u → And (L u) (H u)) → ∀ (rank : T → Nat), (∀ (u v : T), R u v → @LT.lt Nat instLTNat (rank u) (rank v)) → ∀ (n : Nat), @Exists T fun (v : T) => @Exists T fun (u : T) => And (@LT.lt Nat instLTNat n (rank v)) (And (V v) (And (Q v) (And (Not (L v)) (And (Not (H v)) (And (R v u) (And (@LT.lt Nat instLTNat (rank v) (rank u)) (And (F u) (And (L u) (H u)))))))))
~~~

</details>

## S8

`Recheck.SongMingStudy.agreedRecords`　[Lean 声明与证明](../checks/SongMingStudy.lean#L101)

若在要核对的各界各取到一条现有记载，则按这些记载所填的图合乎所用众契，当且仅当同指一界的各条记载彼此相合。

**范围**　用共同的界址解释「比驗」。须先核定时期和所指。录文只说索众契比验，没有逐项列出实际界址。

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (deed : S → D) (entry : S → B), (∀ (s : S), m (deed s) s (entry s)) → (Recheck.SongMingStudy.fits m entry ↔ Recheck.SongMingStudy.compatible m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (deed : S → D) (entry : S → B), (∀ (s : S), m (deed s) s (entry s)) → Iff (@Recheck.SongMingStudy.fits D S B m entry) (@Recheck.SongMingStudy.compatible D S B m)
~~~

</details>

## S9

`Recheck.SongMingStudy.fixedByDeed`　[Lean 声明与证明](../checks/SongMingStudy.lean#L111)

若两份图都合乎所取的众契，且至少有一条记载涉及所查的这一界，则两图在这一界上必定相合。

**范围**　此处只须有一契记及这一界，未要求其余各界也有契可查。

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (f g : S → B), Recheck.SongMingStudy.fits m f → Recheck.SongMingStudy.fits m g → ∀ (s : S), (∃ (d : D), ∃ (b : B), m d s b) → f s = g s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (f g : S → B), @Recheck.SongMingStudy.fits D S B m f → @Recheck.SongMingStudy.fits D S B m g → ∀ (s : S), (@Exists D fun (d : D) => @Exists B fun (b : B) => m d s b) → @Eq B (f s) (g s)
~~~

</details>

## S10

`Recheck.SongMingStudy.settlementOfBoundaries`　[Lean 声明与证明](../checks/SongMingStudy.lean#L118)

若各界都已各取一条现有记载，且同指一界的各条记载彼此相合，那么照所取记载填出的图就合乎众契。其他合乎众契的图也须逐界同它相合。

**范围**　结论及于所查各界。这里比较图上的记载，实际田形对界址的限制还须另考。

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (deed : S → D) (entry : S → B), (∀ (s : S), m (deed s) s (entry s)) → Recheck.SongMingStudy.compatible m → Recheck.SongMingStudy.fits m entry ∧ ∀ (g : S → B), Recheck.SongMingStudy.fits m g → ∀ (s : S), g s = entry s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (deed : S → D) (entry : S → B), (∀ (s : S), m (deed s) s (entry s)) → @Recheck.SongMingStudy.compatible D S B m → And (@Recheck.SongMingStudy.fits D S B m entry) (∀ (g : S → B), @Recheck.SongMingStudy.fits D S B m g → ∀ (s : S), @Eq B (g s) (entry s))
~~~

</details>

## S11

`Recheck.SongMingStudy.conflictingClaim`　[Lean 声明与证明](../checks/SongMingStudy.lean#L125)

若一契在某一界有明确记载，而待核的说法在此处与该记载不合，就没有一份图既合乎所用众契，又能在这一界采纳待核的说法。

**范围**　比出抵牾只说明两说不能兼从。朱熹所述还涉及原契被藏和辨认作伪。

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (d : D) (s : S) (b c : B), m d s b → b ≠ c → ¬∃ (f : S → B), Recheck.SongMingStudy.fits m f ∧ f s = c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S B : Type} (m : D → S → B → Prop) (d : D) (s : S) (b c : B), m d s b → @Ne B b c → Not (@Exists (S → B) fun (f : S → B) => And (@Recheck.SongMingStudy.fits D S B m f) (@Eq B (f s) c))
~~~

</details>

## S12

`Recheck.SongMingStudy.finiteComparison`　[Lean 声明与证明](../checks/SongMingStudy.lean#L133)

设相关的事项只有有限多件，每件到某时都能明白，已明白的也能保留。若这些事合起来明白时，就能在当时或此后看明待察的事，那么有一个时候，所列各事和所求的这一事都已明白。

**范围**　前两项条件保证能找到共同的阶段。能由四旁看出中央所据的联系另作条件，只就这组相关事项而言。

~~~text
∀ {X : Type} (know : Nat → X → Prop) (resolved : Nat → Prop) (items : List X), (∀ (i : Nat) (x : X), know i x → know (i + 1) x) → (∀ (x : X), x ∈ items → ∃ (i : Nat), know i x) → (∀ (n : Nat), (∀ (x : X), x ∈ items → know n x) → ∃ (k : Nat), n ≤ k ∧ resolved k) → ∃ (k : Nat), (∀ (x : X), x ∈ items → know k x) ∧ resolved k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (know : Nat → X → Prop) (resolved : Nat → Prop) (items : List X), (∀ (i : Nat) (x : X), know i x → know (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) x) → (∀ (x : X), @Membership.mem X (List X) (@List.instMembership X) x items → @Exists Nat fun (i : Nat) => know i x) → (∀ (n : Nat), (∀ (x : X), @Membership.mem X (List X) (@List.instMembership X) x items → know n x) → @Exists Nat fun (k : Nat) => And (@LE.le Nat instLENat n k) (resolved k)) → @Exists Nat fun (k : Nat) => And (∀ (x : X), @Membership.mem X (List X) (@List.instMembership X) x items → know k x) (resolved k)
~~~

</details>

## S13

`Recheck.SongMingStudy.twice`　[Lean 声明与证明](../checks/SongMingStudy.lean#L171)

从上、下、前、后、左、右任一面转到相对的一面，再转一次，都回到原面。

**范围**　依六句成对记录上下、前后、左右。

~~~text
∀ (p : Recheck.SongMingStudy.Side), Recheck.SongMingStudy.across (Recheck.SongMingStudy.across p) = p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Recheck.SongMingStudy.Side), @Eq Recheck.SongMingStudy.Side (Recheck.SongMingStudy.across (Recheck.SongMingStudy.across p)) p
~~~

</details>

## S14

`Recheck.SongMingStudy.oppositeDirection`　[Lean 声明与证明](../checks/SongMingStudy.lean#L177)

若依絜矩六句，凡不愿从某一面受到的，就不可向相对的一面施行，那么要待某一方，凡是自己不愿从对面受到的，都不可施于这一方。

**范围**　固定我将要相待的一方，再回看所受的方向。这里取传文中六句带「毋」字的禁戒。

~~~text
∀ {A : Type} (bad ban : Recheck.SongMingStudy.Side → A → Prop), Recheck.SongMingStudy.measure bad ban → ∀ (q : Recheck.SongMingStudy.Side) (a : A), bad (Recheck.SongMingStudy.across q) a → ban q a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (bad ban : Recheck.SongMingStudy.Side → A → Prop), @Recheck.SongMingStudy.measure A bad ban → ∀ (q : Recheck.SongMingStudy.Side) (a : A), bad (Recheck.SongMingStudy.across q) a → ban q a
~~~

</details>

## S15

`Recheck.SongMingStudy.mannersAndLoyalty`　[Lean 声明与证明](../checks/SongMingStudy.lean#L185)

依絜矩六句，若我不愿在上者无礼待我，也不愿在下者不忠于我，就不可无礼使下，也不可不忠事上。

**范围**　无礼、不忠分别取自朱熹的两个例子。两例中所禁的方向各以相对一方所加于我者为准。

~~~text
∀ {A : Type} (bad ban : Recheck.SongMingStudy.Side → A → Prop), Recheck.SongMingStudy.measure bad ban → ∀ (rude disloyal : A), bad Recheck.SongMingStudy.Side.above rude → bad Recheck.SongMingStudy.Side.below disloyal → ban Recheck.SongMingStudy.Side.below rude ∧ ban Recheck.SongMingStudy.Side.above disloyal
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (bad ban : Recheck.SongMingStudy.Side → A → Prop), @Recheck.SongMingStudy.measure A bad ban → ∀ (rude disloyal : A), bad Recheck.SongMingStudy.Side.above rude → bad Recheck.SongMingStudy.Side.below disloyal → And (ban Recheck.SongMingStudy.Side.below rude) (ban Recheck.SongMingStudy.Side.above disloyal)
~~~

</details>

## S16

`Recheck.SongMingStudy.scopeOfRectification`　[Lean 声明与证明](../checks/SongMingStudy.lean#L201)

就所论的各念而言，逐念说其所及的各事都格了，等价于逐事说凡有这些念中任何一念指向的事都格了。

**范围**　已格与否记在事上，所论之事的范围由这些念所指的事给出。

~~~text
∀ {I X : Type} (r : I → X → Prop) (w : I → Prop) (right : X → Prop), Recheck.SongMingStudy.doneOn r w right ↔ ∀ (x : X), Recheck.SongMingStudy.inView r w x → right x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (r : I → X → Prop) (w : I → Prop) (right : X → Prop), Iff (@Recheck.SongMingStudy.doneOn I X r w right) (∀ (x : X), @Recheck.SongMingStudy.inView I X r w x → right x)
~~~

</details>

## S17

`Recheck.SongMingStudy.seasonalCare`　[Lean 声明与证明](../checks/SongMingStudy.lean#L211)

若有诚孝之心，冬天便想到父母的冷，因而要寻保暖之法，夏天便想到父母的热，因而要寻清凉之法，那么就这颗诚孝的心说，冬时兼有念寒与求温，夏时兼有念热与求凊。

**范围**　这里的求，依「便自要去求」说心中已有这样的讲求。下文还从温凊奉养时的用心说到至善。

~~~text
∀ (F W S C H P Q : Prop), (F → W → C) → (F → W → C → P) → (F → S → H) → (F → S → H → Q) → F → (W → C ∧ P) ∧ (S → H ∧ Q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (F W S C H P Q : Prop), (F → W → C) → (F → W → C → P) → (F → S → H) → (F → S → H → Q) → F → And (W → And C P) (S → And H Q)
~~~

</details>

## S18

`Recheck.SongMingStudy.everyMatter`　[Lean 声明与证明](../checks/SongMingStudy.lean#L230)

若所论各念在所指某事上未按其所向实行便不诚，而这些念都诚，又可对各项践履消去双重否定，那么对所论每一念，凡其所及之事，都已照所向实行。

**范围**　为善则察其实为，去恶则察其实去。由意诚先排除未曾实行，得到实行的肯定判断还用了附证另列的逻辑条件。

~~~text
∀ {I X : Type} (r : I → X → Prop) (w honest : I → Prop) (aim : I → Recheck.SongMingStudy.Aim) (carry remove : I → X → Prop), (∀ (i : I) (x : X), w i → r i x → ¬Recheck.SongMingStudy.enacted aim carry remove i x → ¬honest i) → (∀ (i : I), w i → honest i) → (∀ (i : I) (x : X), ¬¬Recheck.SongMingStudy.enacted aim carry remove i x → Recheck.SongMingStudy.enacted aim carry remove i x) → ∀ (i : I) (x : X), w i → r i x → Recheck.SongMingStudy.enacted aim carry remove i x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (r : I → X → Prop) (w honest : I → Prop) (aim : I → Recheck.SongMingStudy.Aim) (carry remove : I → X → Prop), (∀ (i : I) (x : X), w i → r i x → Not (@Recheck.SongMingStudy.enacted I X aim carry remove i x) → Not (honest i)) → (∀ (i : I), w i → honest i) → (∀ (i : I) (x : X), Not (Not (@Recheck.SongMingStudy.enacted I X aim carry remove i x)) → @Recheck.SongMingStudy.enacted I X aim carry remove i x) → ∀ (i : I) (x : X), w i → r i x → @Recheck.SongMingStudy.enacted I X aim carry remove i x
~~~

</details>

## S19

`Recheck.SongMingStudy.fromActsToSincerity`　[Lean 声明与证明](../checks/SongMingStudy.lean#L241)

若实为、实去无不尽则物格，物格则知至，物格知至而心中快足，知至而自慊则意所发无自欺而可谓诚，那么所论各念在各自所及的事上都实为或实去，便可说这些事无不格，良知得致，内心快足，各念皆无自欺而可谓诚。

**范围**　所取各念须尽及良知所知之善恶。为、去随意所向而定。〈大学问〉写「自謙」，自慊的读法可参〈答欧阳崇一〉，这里连「快然無復餘憾」来读。

~~~text
∀ {I X : Type} (r : I → X → Prop) (w : I → Prop) (right : X → Prop) (aim : I → Recheck.SongMingStudy.Aim) (carry remove : I → X → Prop) (Z C : Prop) (deceive honest : I → Prop), ((∀ (i : I) (x : X), w i → r i x → Recheck.SongMingStudy.enacted aim carry remove i x) → Recheck.SongMingStudy.doneOn r w right) → ((∀ (x : X), Recheck.SongMingStudy.inView r w x → right x) → Z) → ((∀ (x : X), Recheck.SongMingStudy.inView r w x → right x) → Z → C) → (Z → C → ∀ (i : I), w i → ¬deceive i ∧ honest i) → (∀ (i : I) (x : X), w i → r i x → Recheck.SongMingStudy.enacted aim carry remove i x) → (∀ (x : X), Recheck.SongMingStudy.inView r w x → right x) ∧ Z ∧ C ∧ ∀ (i : I), w i → ¬deceive i ∧ honest i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (r : I → X → Prop) (w : I → Prop) (right : X → Prop) (aim : I → Recheck.SongMingStudy.Aim) (carry remove : I → X → Prop) (Z C : Prop) (deceive honest : I → Prop), ((∀ (i : I) (x : X), w i → r i x → @Recheck.SongMingStudy.enacted I X aim carry remove i x) → @Recheck.SongMingStudy.doneOn I X r w right) → ((∀ (x : X), @Recheck.SongMingStudy.inView I X r w x → right x) → Z) → ((∀ (x : X), @Recheck.SongMingStudy.inView I X r w x → right x) → Z → C) → (Z → C → ∀ (i : I), w i → And (Not (deceive i)) (honest i)) → (∀ (i : I) (x : X), w i → r i x → @Recheck.SongMingStudy.enacted I X aim carry remove i x) → And (∀ (x : X), @Recheck.SongMingStudy.inView I X r w x → right x) (And Z (And C (∀ (i : I), w i → And (Not (deceive i)) (honest i))))
~~~

</details>
