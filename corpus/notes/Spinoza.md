# 斯宾诺莎　事物的持续、立约与表决、爱神和理解情感

## 第一次中断

[《伦理学》IIIp4、6–8](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3420>)从事物的消灭须有外因，说到每物就其自身之力努力保持存在，这种努力本身也没有限定的时间。考察同一物的持续时，两次观察必须仍以它为对象。每个时刻总有东西存在，不能代替这条要求。

[firstInterruption](checks/Spinoza.lean#L7)从初次观察时存在的这一物出发。规定它在某一步存在且到下一步没有外来毁坏，就继续存在。对任何给出的末步，或是它在此以前直到这一步都存在，或是有一个首次不在的时刻，紧接着此前最后一次在场，两次之间必有外来的毁坏作用。证明每次只多查一步。已有中断时保留原来的见证，第一次缺席时，若排除这一步的外因，又会依前提推出在场。

观察的步数是我们给的。这里没有从「有外力」反推「必定消灭」，也没有用无限多个时刻说明第五部所说的永恒。

## 两次缔约

[受托保管的银钱与自由人的守信](../systems/Spinoza.md#受托保管的银钱与自由人的守信)并读[《伦理学》IVp72 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sch7277>)和两部政治著作。附释先说危及性命时能否靠失信脱险，最后说到以诈意立约。为单看从「每个人」推到「每次缔约」的那一步，暂把失信和立约时行诈合并处理。

设当事人遇有这种死险就受劝行诈。若每次可能的缔约都有一位当事人遇险，任何满足这一条件的劝告，都会在每次缔约中至少劝一人行诈。反过来，只要把劝告取得恰好只在有此危险时才适用，就看出这一结论若对所有这些劝告成立，便保证每次都有一人遇险。这是 [adviceAtEveryPact](checks/Spinoza.lean#L36) 检查的两个方向。

[distinctOccasions](checks/Spinoza.lean#L51)取同一批非空的当事人。一次人人遇险并受劝，另一次人人安全且都未受此劝。第一条条件处处成立。这里将「理性会如此相劝」只按适用场合来记，未处理理性在本文中为何能为诸人给出共同的行为根据。IVp72 正文诉诸德性与人的本性相合的论证仍须单独读。

## 从九十九票到一百票

[《政治论》VI.25](<https://la.wikisource.org/wiki/Tractatus_Politicus#CAPUT_VI.>)要求一族一票。对某一提案来说，全族赞成才得一票，族内分歧和全体赞成别案都不使本案增票。把其中一位的意见分出来，固定其他各人和各族的表决，就可以检查[第七章第 9 节](<https://la.wikisource.org/wiki/Tractatus_Politicus#CAPUT_VII.>)所说收买一两位顾问的用处。

[oneCouncillor](checks/Spinoza.lean#L72)证明，这一位从不支持改为支持，刚好让该案从不足百票变成达到门槛，有两个同时需要且合起来足够的条件。其余各族已投九十九票，这一族其余顾问全部支持。他改口所能改变的至多是本族那一票。即使过了门槛，国王从上呈的几个意见中选择哪一个，仍由另外的考虑决定。

## 想到神的场合

[第五部命题 14](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8009>)中的 omnes 指一切身体所受的影响，证明从其中没有一件不能有所理解说起。[SPN-108](../../catalog/texts/Spinoza.md#spn-108) 逐件写成，对每个形象都能建立联系。若把这读成同一次思考中全部联系都已达成，量词就换了位置。

为看清这个变动，暂将「能」展开为有可达到的场合。设至少有一次这样的场合，每个形象有各自可同神的观念相联的场合，且任意两次所得可在一次思考中都保留。[togetherOnList](checks/Spinoza.lean#L92) 逐个加入形象，证明任给有限一列，总有一次思考可把它们全联系到神。[withoutLastImage](checks/Spinoza.lean#L110) 将形象和场合都编以自然数，在第 n 次只维持编号小于 n 的联系。任意两次所得可在较晚的一次一并得到。可是对每个 n，第 n 号形象都还缺着。这里把能力解释成可实现的场合，又加上保存历次所得的条件。原文只需说明某种身体变化也能成为理解的材料时，用不着设想同时穷尽一切形象。

[命题 15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8015>) 重复「理解自己和自己的情感」以引出程度的比较。[degreesOfLove](checks/Spinoza.lean#L130) 取两次都有这种理解、后一次理解更多的情形。假定这两次都因理解而喜悦并伴有神作原因的观念，以此界定爱神。同时沿用[第三部命题 53](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4580>)的比较，取理解更多时喜悦更大。若在同一原因观念伴随下，喜悦的强弱次序也用于爱，就能推出两次都爱神，且后一次爱得更深。这项推理只用强弱的次序。这里把理解自身和情感同更分明地看出自己的活动能力接合，是应用命题 53 时所作的解释。

[命题 16](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8023>) 还引用了[命题 11](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7984>)。先只看另一种情感所联系的事物较少的情况。取一种充分的比较条件，能滋养后者的每个形象都能滋养前者，另有形象只能滋养前者，便说前者占据心灵更多。设一切形象都能滋养爱神，[fullSupport](checks/Spinoza.lean#L147) 就能使它胜过每种漏掉至少一个形象的情感。这个读法把原来的「更多」落实为包含且有余，略去了形象被唤起的频率。[equalSupports](checks/Spinoza.lean#L157) 安排两种情感都同全部形象相联。这时比较条件仍处处成立，却没有一种凌驾于另一种之上。

## 理解悲哀的原因，求神回爱

[命题 18 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sch8051>) 的答复每次都限定「就……而言」。[sadnessAsUnderstood](checks/Spinoza.lean#L171) 因此给理解、受动、悲哀、恨和喜悦标上同一个方面。就已经理解的一面，受动停止，悲哀又必须是被动情感，所以不能仍有悲哀。恨须有悲哀，因而恨也被排除。再用理解带来喜悦这一项，才同时得到喜悦。[activeDesire](checks/Spinoza.lean#L183) 另取两面，一面已理解而有主动的欲望，另一面尚有悲哀。在这个例子中，凡主动的情感都属于喜悦或欲望，正如[第三部命题 59](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4812>)所说。仅给这个分类和理解使被动停止的条件，还能保留这个例子。

[命题 19](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8060>) 从爱神者所求之事说到他所想象的后果。若努力求神回爱，至少设想一种实现的情形。把所有所设想的实现都读成会使所爱的神不再是神，再用[第三部命题 19](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3745>)，就会在设想任一实现时感到悲哀。[reciprocalAim](checks/Spinoza.lean#L198) 还取[第三部命题 28](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3936>) 在这段证明中所需的效力，若所设想的每一种实现都引向悲哀，便不会努力去求。原来命题 28 的措辞是努力排除或消除想象会带来悲哀的东西。这里已将这一努力读得足以排除同时相反的努力。

[consequencesInView](checks/Spinoza.lean#L212) 把「可能」和「被设想为实现」分别标记。令可能的情形中没有回爱，所设想的情形有回爱而没有毁灭。毁灭仍会引出悲哀，求回爱却不受阻。这一赋值用来说明从命题 17 绎理走到第三部命题 19 时，对因果关系的理解须进入爱神者自己的设想。

## 同样多的不充分观念

[命题 20 附释](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sch8079>) 说，尽管有同样多的不充分观念，一颗心灵仍可以主要由充分观念来认识。我们试以数目解释「部分」。设充分和不充分两类不重不漏，各个观念等重，两边同有 n 个不充分观念，n 大于零，充分观念各有 a 个和 b 个。

[fixedInadequate](checks/Spinoza.lean#L229) 检查两次比较。第一边充分观念所占的份额较小，当且仅当 a 小于 b。第二边不充分观念所占的份额较小，也恰好在 a 小于 b 时成立。两处分母分别是 a 加 n 和 b 加 n，证明先交叉相乘，消去相等的项，再用 n 为正。如果没有不充分观念，各边即使都有充分观念且数目不同，份额也已同为一。

[smallShare](checks/Spinoza.lean#L240) 取任一正整数 k，保留 n 个不充分观念，再给 k 乘 n 个充分观念。不充分观念便占总数的 1/(k+1)，严格小于 1/k。由此可以把「只占很小一部分」同仍保留每一个原有不充分观念相容地读在一起。用计数来说明份额是这项检验的取法。斯宾诺莎在同一段还讲了外因的力量同我们自己力量的比较，他没有把力量规定为观念的件数。
