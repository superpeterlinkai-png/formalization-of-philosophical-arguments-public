# 齐美洛的良序证明与罗素的乘法公理　·　Hartogs

[校记与原典位置](../WellOrder.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Hartogs.lean)

## S1

`Recheck.Hartogs.self`　[Lean 声明与证明](../checks/Hartogs.lean#L62) · [原条 2644](../entries/09-Russell.md#2644)

同一点与自己同位。

**范围**　为哈托格斯第 439 页第 1 条建立恒等对应。只考察前项。

~~~text
∀ {A : Type u_1} (C : Recheck.Hartogs.W A) (x : A), Recheck.Hartogs.Twin C x C x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (C : Recheck.Hartogs.W A) (x : A), @Recheck.Hartogs.Twin A A C x C x
~~~

</details>

## S2

`Recheck.Hartogs.rev`　[Lean 声明与证明](../checks/Hartogs.lean#L68) · [原条 2644](../entries/09-Russell.md#2644)

同位关系可逆。

**范围**　取对应的逆关系，两侧向前的条件交换。

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y : B}, Recheck.Hartogs.Twin C x D y → Recheck.Hartogs.Twin D y C x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y : B}, @Recheck.Hartogs.Twin A B C x D y → @Recheck.Hartogs.Twin B A D y C x
~~~

</details>

## S3

`Recheck.Hartogs.join`　[Lean 声明与证明](../checks/Hartogs.lean#L73) · [原条 2644](../entries/09-Russell.md#2644)

经同一个位置相配，两端也同位。

**范围**　合成只须追溯某个中间项，毋须提供所有中间项所成的函数。

~~~text
∀ {A B E : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {K : Recheck.Hartogs.W E} {x : A} {y : B} {z : E}, Recheck.Hartogs.Twin C x D y → Recheck.Hartogs.Twin D y K z → Recheck.Hartogs.Twin C x K z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B E : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {K : Recheck.Hartogs.W E} {x : A} {y : B} {z : E}, @Recheck.Hartogs.Twin A B C x D y → @Recheck.Hartogs.Twin B E D y K z → @Recheck.Hartogs.Twin A E C x K z
~~~

</details>

## S4

`Recheck.Hartogs.close`　[Lean 声明与证明](../checks/Hartogs.lean#L89) · [原条 2644](../entries/09-Russell.md#2644)

同位的两个点，其前项在两侧都能按同位配回。

**范围**　取见证这次同位的关系，仍可见证每一次向前的配对。

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B}, Recheck.Hartogs.Bi C D fun (p : A) (q : B) => Recheck.Hartogs.Twin C p D q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B}, @Recheck.Hartogs.Bi A B C D fun (p : A) (q : B) => @Recheck.Hartogs.Twin A B C p D q
~~~

</details>

## S5

`Recheck.Hartogs.prior`　[Lean 声明与证明](../checks/Hartogs.lean#L100) · [原条 2644](../entries/09-Russell.md#2644)

两个点同位，恰好是各自以前的真初段相似。

**范围**　向前逐次相配给出前段间的对应，反向把两个端点也配上。后面证明对应唯一。

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y : B} (cx : C.dom x) (dy : D.dom y), Recheck.Hartogs.Twin C x D y ↔ Recheck.Hartogs.Similar (Recheck.Hartogs.cut C x cx) (Recheck.Hartogs.cut D y dy)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y : B} (cx : @Recheck.Hartogs.W.dom A C x) (dy : @Recheck.Hartogs.W.dom B D y), Iff (@Recheck.Hartogs.Twin A B C x D y) (@Recheck.Hartogs.Similar A B (@Recheck.Hartogs.cut A C x cx) (@Recheck.Hartogs.cut B D y dy))
~~~

</details>

## S6

`Recheck.Hartogs.noDrop`　[Lean 声明与证明](../checks/Hartogs.lean#L120) · [原条 2644](../entries/09-Russell.md#2644)

良序中不可能有一点与自己的某个前项同位。

**范围**　取第一处这样的点，前项对应会给出更早的一处。这一步连排中律都不需要。

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {x a : A}, C.dom x → C.lt a x → Recheck.Hartogs.Twin C a C x → False
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {x a : A}, @Recheck.Hartogs.W.dom A C x → @Recheck.Hartogs.W.lt A C a x → @Recheck.Hartogs.Twin A A C a C x → False
~~~

</details>

## S7

`Recheck.Hartogs.single`　[Lean 声明与证明](../checks/Hartogs.lean#L127) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。若 y、b 都在良序代表 D 的域内，相对于 C、D，x 与 y 同位，x 也与 b 同位，则 y 等于 b。

**范围**　这里只用到 y、b 在 D 的域内。未另设 x 在 C 的域内。

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y b : B}, Recheck.Hartogs.EM → D.dom y → D.dom b → Recheck.Hartogs.Twin C x D y → Recheck.Hartogs.Twin C x D b → y = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y b : B}, Recheck.Hartogs.EM → @Recheck.Hartogs.W.dom B D y → @Recheck.Hartogs.W.dom B D b → @Recheck.Hartogs.Twin A B C x D y → @Recheck.Hartogs.Twin A B C x D b → @Eq B y b
~~~

</details>

## S8

`Recheck.Hartogs.refl`　[Lean 声明与证明](../checks/Hartogs.lean#L134) · [原条 2644](../entries/09-Russell.md#2644)

每一良序同自身相似。

**范围**　哈托格斯第 439–441 页相似类的构成。

~~~text
∀ {A : Type u_1} (C : Recheck.Hartogs.W A), Recheck.Hartogs.Similar C C
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (C : Recheck.Hartogs.W A), @Recheck.Hartogs.Similar A A C C
~~~

</details>

## S9

`Recheck.Hartogs.sym`　[Lean 声明与证明](../checks/Hartogs.lean#L138) · [原条 2644](../entries/09-Russell.md#2644)

相似可以翻转。

**范围**　两个良序可原本取自不同的背景。

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B}, Recheck.Hartogs.Similar C D → Recheck.Hartogs.Similar D C
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B}, @Recheck.Hartogs.Similar A B C D → @Recheck.Hartogs.Similar B A D C
~~~

</details>

## S10

`Recheck.Hartogs.comp`　[Lean 声明与证明](../checks/Hartogs.lean#L148) · [原条 2644](../entries/09-Russell.md#2644)

两次相似可以接起来。

**范围**　第 439 页第 1 条，接合时按需找中间项。

~~~text
∀ {A B E : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {K : Recheck.Hartogs.W E}, Recheck.Hartogs.Similar C D → Recheck.Hartogs.Similar D K → Recheck.Hartogs.Similar C K
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B E : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {K : Recheck.Hartogs.W E}, @Recheck.Hartogs.Similar A B C D → @Recheck.Hartogs.Similar B E D K → @Recheck.Hartogs.Similar A E C K
~~~

</details>

## S11

`Recheck.Hartogs.noCut`　[Lean 声明与证明](../checks/Hartogs.lean#L160) · [原条 2644](../entries/09-Russell.md#2644)

良序和它的真初段不相似。

**范围**　第 439 页第 5 条。会把截口处那一点配到它自己的前项。

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {x : A} (cx : C.dom x), ¬Recheck.Hartogs.Similar C (Recheck.Hartogs.cut C x cx)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {x : A} (cx : @Recheck.Hartogs.W.dom A C x), Not (@Recheck.Hartogs.Similar A A C (@Recheck.Hartogs.cut A C x cx))
~~~

</details>

## S12

`Recheck.Hartogs.gap`　[Lean 声明与证明](../checks/Hartogs.lean#L168) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。若左侧良序中有一点在右侧良序里找不到同位者，则左侧良序有一个真初段与整个右侧良序相似。

**范围**　第 440 页第 6 条的推演。取左序第一个落单的位置。若右序还有未配上的第一项，它正可同此位置相配。

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B}, Recheck.Hartogs.EM → (∃ (x : A), C.dom x ∧ Recheck.Hartogs.Miss C D x) → ∃ (x : A), ∃ (cx : C.dom x), Recheck.Hartogs.Similar (Recheck.Hartogs.cut C x cx) D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B}, Recheck.Hartogs.EM → (@Exists A fun (x : A) => And (@Recheck.Hartogs.W.dom A C x) (@Recheck.Hartogs.Miss A B C D x)) → @Exists A fun (x : A) => @Exists (@Recheck.Hartogs.W.dom A C x) fun (cx : @Recheck.Hartogs.W.dom A C x) => @Recheck.Hartogs.Similar A B (@Recheck.Hartogs.cut A C x cx) D
~~~

</details>

## S13

`Recheck.Hartogs.compareOrders`　[Lean 声明与证明](../checks/Hartogs.lean#L192) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。两个有指定域的良序 C 和 D 或者相似，或者 C 在某一点以前的初段与 D 相似，或者 D 在某一点以前的初段与 C 相似。

**范围**　第 440 页第 6 条。双方都没有落单项便有双向覆盖，空域不需例外。

~~~text
∀ {A B : Type u_1}, Recheck.Hartogs.EM → ∀ (C : Recheck.Hartogs.W A) (D : Recheck.Hartogs.W B), Recheck.Hartogs.Similar C D ∨ (∃ (x : A), ∃ (cx : C.dom x), Recheck.Hartogs.Similar (Recheck.Hartogs.cut C x cx) D) ∨ ∃ (y : B), ∃ (dy : D.dom y), Recheck.Hartogs.Similar (Recheck.Hartogs.cut D y dy) C
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1}, Recheck.Hartogs.EM → ∀ (C : Recheck.Hartogs.W A) (D : Recheck.Hartogs.W B), Or (@Recheck.Hartogs.Similar A B C D) (Or (@Exists A fun (x : A) => @Exists (@Recheck.Hartogs.W.dom A C x) fun (cx : @Recheck.Hartogs.W.dom A C x) => @Recheck.Hartogs.Similar A B (@Recheck.Hartogs.cut A C x cx) D) (@Exists B fun (y : B) => @Exists (@Recheck.Hartogs.W.dom B D y) fun (dy : @Recheck.Hartogs.W.dom B D y) => @Recheck.Hartogs.Similar B A (@Recheck.Hartogs.cut B D y dy) C))
~~~

</details>

## S14

`Recheck.Hartogs.present`　[Lean 声明与证明](../checks/Hartogs.lean#L215) · [原条 2644](../entries/09-Russell.md#2644)

每一相似类可由至少一个原域子集上的良序呈现。

**范围**　第 441 页。对所给的一类使用存在命题，不用整体的选代表函数。

~~~text
∀ {A : Type u_1} (l : Recheck.Hartogs.L A), ∃ (C : Recheck.Hartogs.W A), l = Recheck.Hartogs.rank C
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (l : Recheck.Hartogs.L A), @Exists (Recheck.Hartogs.W A) fun (C : Recheck.Hartogs.W A) => @Eq (Recheck.Hartogs.L A) l (@Recheck.Hartogs.rank A C)
~~~

</details>

## S15

`Recheck.Hartogs.same`　[Lean 声明与证明](../checks/Hartogs.lean#L220) · [原条 2644](../entries/09-Russell.md#2644)

在同一背景上相似，当且仅当相似类相同。

**范围**　第 441 页。按外延区分类，反身对称传递已证。

~~~text
∀ {A : Type u_1} {C F : Recheck.Hartogs.W A}, Recheck.Hartogs.rank C = Recheck.Hartogs.rank F ↔ Recheck.Hartogs.Similar C F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {C F : Recheck.Hartogs.W A}, Iff (@Eq (Recheck.Hartogs.L A) (@Recheck.Hartogs.rank A C) (@Recheck.Hartogs.rank A F)) (@Recheck.Hartogs.Similar A A C F)
~~~

</details>

## S16

`Recheck.Hartogs.segments`　[Lean 声明与证明](../checks/Hartogs.lean#L230) · [原条 2644](../entries/09-Russell.md#2644)

在某类之前的类，恰好由任意给定代表的各个真初段呈现。

**范围**　第 441 页。前项同位把截口从一个代表送到另一个，次序遂与取哪个代表无关。

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {l : Recheck.Hartogs.L A}, Recheck.Hartogs.below l (Recheck.Hartogs.rank C) ↔ ∃ (a : A), ∃ (ca : C.dom a), l = Recheck.Hartogs.rank (Recheck.Hartogs.cut C a ca)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {l : Recheck.Hartogs.L A}, Iff (@Recheck.Hartogs.below A l (@Recheck.Hartogs.rank A C)) (@Exists A fun (a : A) => @Exists (@Recheck.Hartogs.W.dom A C a) fun (ca : @Recheck.Hartogs.W.dom A C a) => @Eq (Recheck.Hartogs.L A) l (@Recheck.Hartogs.rank A (@Recheck.Hartogs.cut A C a ca)))
~~~

</details>

## S17

`Recheck.Hartogs.never`　[Lean 声明与证明](../checks/Hartogs.lean#L238) · [原条 2644](../entries/09-Russell.md#2644)

一类不先于自身。

**范围**　否则类的一位代表和它的某个真初段相似。

~~~text
∀ {A : Type u_1} (l : Recheck.Hartogs.L A), ¬Recheck.Hartogs.below l l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (l : Recheck.Hartogs.L A), Not (@Recheck.Hartogs.below A l l)
~~~

</details>

## S18

`Recheck.Hartogs.thru`　[Lean 声明与证明](../checks/Hartogs.lean#L245) · [原条 2644](../entries/09-Russell.md#2644)

相似类之间的先后可传递。

**范围**　在较晚类的同一个代表里再截一次前段，只需保留较早的截口。

~~~text
∀ {A : Type u_1} {l k j : Recheck.Hartogs.L A}, Recheck.Hartogs.below j k → Recheck.Hartogs.below k l → Recheck.Hartogs.below j l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {l k j : Recheck.Hartogs.L A}, @Recheck.Hartogs.below A j k → @Recheck.Hartogs.below A k l → @Recheck.Hartogs.below A j l
~~~

</details>

## S19

`Recheck.Hartogs.serial`　[Lean 声明与证明](../checks/Hartogs.lean#L252) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，良序子集的相似类之间以先于为序构成严格全序。

**范围**　第 441 页。这里比较的都是已经给出的良序，用不到任意集合的基数可比。

~~~text
∀ {A : Type u_1}, Recheck.Hartogs.EM → PhilosophyLean.Russell.Book.Serial Recheck.Hartogs.below
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Hartogs.EM → @PhilosophyLean.Russell.Book.Serial (Recheck.Hartogs.L A) (@Recheck.Hartogs.below A)
~~~

</details>

## S20

`Recheck.Hartogs.unique`　[Lean 声明与证明](../checks/Hartogs.lean#L263) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。若两个截口都在同一良序代表的域内，且截得的两个真初段属于同一相似类，则截口相同。

**范围**　由同位唯一性给第 441 页的“一一”。

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {x a : A}, Recheck.Hartogs.EM → ∀ (cx : C.dom x) (ca : C.dom a), Recheck.Hartogs.rank (Recheck.Hartogs.cut C x cx) = Recheck.Hartogs.rank (Recheck.Hartogs.cut C a ca) → x = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {C : Recheck.Hartogs.W A} {x a : A}, Recheck.Hartogs.EM → ∀ (cx : @Recheck.Hartogs.W.dom A C x) (ca : @Recheck.Hartogs.W.dom A C a), @Eq (Recheck.Hartogs.L A) (@Recheck.Hartogs.rank A (@Recheck.Hartogs.cut A C x cx)) (@Recheck.Hartogs.rank A (@Recheck.Hartogs.cut A C a ca)) → @Eq A x a
~~~

</details>

## S21

`Recheck.Hartogs.ordered`　[Lean 声明与证明](../checks/Hartogs.lean#L268) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，良序子集的相似类依照 below 的先后关系构成良序。

**范围**　第 441–442 页。先取待查子类中任意一类，若还有更早者，就在该类的一个代表中找满足要求的最早截口。

~~~text
∀ {A : Type u_1}, Recheck.Hartogs.EM → PhilosophyLean.Russell.Book.WellOrdered Recheck.Hartogs.below
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Hartogs.EM → @PhilosophyLean.Russell.Book.WellOrdered (Recheck.Hartogs.L A) (@Recheck.Hartogs.below A)
~~~

</details>

## S22

`Recheck.Hartogs.position`　[Lean 声明与证明](../checks/Hartogs.lean#L286) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，把良序中每一项配给它以前的初段所归的相似类。对每一对配上的项，两边任一边的每个前项都能在另一边找到同样配上的前项。

**范围**　第 442 页。对截口和相似类逐步核对。

~~~text
∀ {A : Type u_1} (em : Recheck.Hartogs.EM) (C : Recheck.Hartogs.W A), Recheck.Hartogs.Bi C (Recheck.Hartogs.full ⋯) (Recheck.Hartogs.points C)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (em : Recheck.Hartogs.EM) (C : Recheck.Hartogs.W A), @Recheck.Hartogs.Bi A (Recheck.Hartogs.L A) C (@Recheck.Hartogs.full (Recheck.Hartogs.L A) (@Recheck.Hartogs.below A) ⋯) (@Recheck.Hartogs.points A C)
~~~

</details>

⋯ 为 Lean 略写的证明项，展开见源文件。

## S23

`Recheck.Hartogs.realizes`　[Lean 声明与证明](../checks/Hartogs.lean#L297) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。原域的每个良序子集 C 都与相似类全序中严格先于 C 所属类的初段相似。

**范围**　第 442 页。空序也得到自己的位置。

~~~text
∀ {A : Type u_1} (em : Recheck.Hartogs.EM) (C : Recheck.Hartogs.W A), Recheck.Hartogs.Similar C (Recheck.Hartogs.cut (Recheck.Hartogs.full ⋯) (Recheck.Hartogs.rank C) trivial)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (em : Recheck.Hartogs.EM) (C : Recheck.Hartogs.W A), @Recheck.Hartogs.Similar A (Recheck.Hartogs.L A) C (@Recheck.Hartogs.cut (Recheck.Hartogs.L A) (@Recheck.Hartogs.full (Recheck.Hartogs.L A) (@Recheck.Hartogs.below A) ⋯) (@Recheck.Hartogs.rank A C) trivial)
~~~

</details>

⋯ 为 Lean 略写的证明项，展开见源文件。

## S24

`Recheck.Hartogs.comparable`　[Lean 声明与证明](../checks/Hartogs.lean#L316) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。两个域各有给定的良序时，至少有一个域能单射进另一个。

**范围**　第 438 页。把同位关系取到两域之一全部有像为止。等势时两个方向均可。

~~~text
∀ {A B : Type u_1} {r : A → A → Prop}, Recheck.Hartogs.EM → ∀ {s : B → B → Prop}, PhilosophyLean.Russell.Book.WellOrdered r → PhilosophyLean.Russell.Book.WellOrdered s → Recheck.Hartogs.Embeds A B ∨ Recheck.Hartogs.Embeds B A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {r : A → A → Prop}, Recheck.Hartogs.EM → ∀ {s : B → B → Prop}, @PhilosophyLean.Russell.Book.WellOrdered A r → @PhilosophyLean.Russell.Book.WellOrdered B s → Or (Recheck.Hartogs.Embeds A B) (Recheck.Hartogs.Embeds B A)
~~~

</details>

## S25

`Recheck.Hartogs.sent`　[Lean 声明与证明](../checks/Hartogs.lean#L364) · [原条 2644](../entries/09-Russell.md#2644)

给定全域上的良序，若一一配对关系给原域每项都配到另一域的一项，则原良序与像上搬得的序相似。

**范围**　第 442 页用来把类序搬回原集合。像外不补点。

~~~text
∀ {A B : Type u_1} {R : A → B → Prop} {r : A → A → Prop} (w : PhilosophyLean.Russell.Book.WellOrdered r) (h : Recheck.Hartogs.Pairing R), (∀ (x : A), ∃ (y : B), R x y) → Recheck.Hartogs.Similar (Recheck.Hartogs.full w) (Recheck.Hartogs.image w h)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {R : A → B → Prop} {r : A → A → Prop} (w : @PhilosophyLean.Russell.Book.WellOrdered A r) (h : @Recheck.Hartogs.Pairing A B R), (∀ (x : A), @Exists B fun (y : B) => R x y) → @Recheck.Hartogs.Similar A B (@Recheck.Hartogs.full A r w) (@Recheck.Hartogs.image A B R r w h)
~~~

</details>

## S26

`Recheck.Hartogs.hartogs`　[Lean 声明与证明](../checks/Hartogs.lean#L382) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。对任意域 A，A 的良序子集所成相似类的域不能单射回 A。

**范围**　第 442 页。否则像上的良序既同类序相似，又同类序的真初段相似。

~~~text
Recheck.Hartogs.EM → ∀ (A : Type u_1), ¬Recheck.Hartogs.Embeds (Recheck.Hartogs.L A) A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Hartogs.EM → ∀ (A : Type u_1), Not (Recheck.Hartogs.Embeds (Recheck.Hartogs.L A) A)
~~~

</details>

## S27

`Recheck.Hartogs.back`　[Lean 声明与证明](../checks/Hartogs.lean#L388) · [原条 2644](../entries/09-Russell.md#2644)

任意域若能一一送进某个良序域，自身便可良序。

**范围**　第 442 页末。把逆关系当部分配对，把良序限制在实际用到的那一部分。

~~~text
∀ {A B : Type u_1} {s : B → B → Prop}, PhilosophyLean.Russell.Book.WellOrdered s → Recheck.Hartogs.Embeds A B → ∃ (r : A → A → Prop), PhilosophyLean.Russell.Book.WellOrdered r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {s : B → B → Prop}, @PhilosophyLean.Russell.Book.WellOrdered B s → Recheck.Hartogs.Embeds A B → @Exists (A → A → Prop) fun (r : A → A → Prop) => @PhilosophyLean.Russell.Book.WellOrdered A r
~~~

</details>

## S28

`Recheck.Hartogs.justOne`　[Lean 声明与证明](../checks/Hartogs.lean#L401) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，任给域 A，A 与由其良序子集构成的相似类域 L(A) 至少有一方向存在单射，当且仅当 A 可以良序。

**范围**　第 438 页第一条脚注及第 442 页。任意域与所有已良序的域都可比当然够用。

~~~text
Recheck.Hartogs.EM → ∀ (A : Type u_1), Recheck.Hartogs.Embeds A (Recheck.Hartogs.L A) ∨ Recheck.Hartogs.Embeds (Recheck.Hartogs.L A) A ↔ Recheck.Hartogs.CanOrder A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Hartogs.EM → ∀ (A : Type u_1), Iff (Or (Recheck.Hartogs.Embeds A (Recheck.Hartogs.L A)) (Recheck.Hartogs.Embeds (Recheck.Hartogs.L A) A)) (Recheck.Hartogs.CanOrder A)
~~~

</details>

## S29

`Recheck.Hartogs.equivalence`　[Lean 声明与证明](../checks/Hartogs.lean#L409) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。同一类型层次中的任意两域都至少有一域能单射进另一域，当且仅当该层每个域都可以良序。

**范围**　第 124 页。包含等势情形。公理只作为两边的全称命题，未将可比性作为已知事实调用。

~~~text
Recheck.Hartogs.EM → ((∀ (A B : Type u_1), Recheck.Hartogs.Embeds A B ∨ Recheck.Hartogs.Embeds B A) ↔ ∀ (A : Type u_1), Recheck.Hartogs.CanOrder A)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Hartogs.EM → Iff (∀ (A B : Type u_1), Or (Recheck.Hartogs.Embeds A B) (Recheck.Hartogs.Embeds B A)) (∀ (A : Type u_1), Recheck.Hartogs.CanOrder A)
~~~

</details>

## S30

`Recheck.Hartogs.previous`　[Lean 声明与证明](../checks/Hartogs.lean#L428) · [原条 2644](../entries/09-Russell.md#2644)

设回程关系 S 是一一配对。若 x 在从起点依 R、S 往返生成的类里，且 S 把 y 送到 x，就有同一个生成类里的某个 a，使 R 把 a 送到 y。

**范围**　靠回程的单射性排除两个不同的前身。生成类取满足两步封闭的各类之交。

~~~text
∀ {A B : Type u_1} {x : A} {y : B} {R : A → B → Prop} {S : B → A → Prop}, Recheck.Hartogs.Pairing S → Recheck.Hartogs.Visit R S x → S y x → ∃ (a : A), Recheck.Hartogs.Visit R S a ∧ R a y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} {x : A} {y : B} {R : A → B → Prop} {S : B → A → Prop}, @Recheck.Hartogs.Pairing B A S → @Recheck.Hartogs.Visit A B R S x → S y x → @Exists A fun (a : A) => And (@Recheck.Hartogs.Visit A B R S a) (R a y)
~~~

</details>

## S31

`Recheck.Hartogs.bernstein`　[Lean 声明与证明](../checks/Hartogs.lean#L441) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。若两个域各能单射进对方，就存在一个两端都配尽且双向唯一的配对关系。

**范围**　《数学的原则》第 306 页的伯恩斯坦与施勒德定理。配尽取主库 Matching，构造不用基数可比公理。

~~~text
∀ {A B : Type u_1}, Recheck.Hartogs.EM → Recheck.Hartogs.Embeds A B → Recheck.Hartogs.Embeds B A → Nonempty (PhilosophyLean.Frege.Matching A B)
~~~

## S32

`Recheck.Hartogs.bothWays`　[Lean 声明与证明](../checks/Hartogs.lean#L473) · [原条 2644](../entries/09-Russell.md#2644)

等势给出两个方向的单射。

**范围**　不限定先选左向或右向，把原关系反过来就行。

~~~text
∀ {A B : Type u_1}, Nonempty (PhilosophyLean.Frege.Matching A B) → Recheck.Hartogs.Embeds A B ∧ Recheck.Hartogs.Embeds B A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1}, Nonempty (PhilosophyLean.Frege.Matching A B) → And (Recheck.Hartogs.Embeds A B) (Recheck.Hartogs.Embeds B A)
~~~

</details>

## S33

`Recheck.Hartogs.unequal`　[Lean 声明与证明](../checks/Hartogs.lean#L479) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。两域中至少有一域能单射进另一域，当且仅当在两域间没有双射的条件下有一域严格较小，即它能单射进另一域且不存在反向单射。

**范围**　第 124 页原句在关系写法下的回译。双向可嵌入却不能配尽的第四种情形已由前证排除。

~~~text
∀ {A B : Type u_1}, Recheck.Hartogs.EM → (Recheck.Hartogs.Embeds A B ∨ Recheck.Hartogs.Embeds B A ↔ ¬Nonempty (PhilosophyLean.Frege.Matching A B) → Recheck.Hartogs.Fewer A B ∨ Recheck.Hartogs.Fewer B A)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1}, Recheck.Hartogs.EM → Iff (Or (Recheck.Hartogs.Embeds A B) (Recheck.Hartogs.Embeds B A)) (Not (Nonempty (PhilosophyLean.Frege.Matching A B)) → Or (Recheck.Hartogs.Fewer A B) (Recheck.Hartogs.Fewer B A))
~~~

</details>
