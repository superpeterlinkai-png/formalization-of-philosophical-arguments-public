# 布兰顿　断言、推论与概念内容的社会实践

[《从经验主义到表达主义》作者校样](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf) · [第七章的点引号检验](../READINGS.md#c48) · [逐项对读与反例](parallel/Brandom.md)

检察官说，辩护律师相信一个说谎成性的人是可信的证人。律师抗议这种转述。他相信的是刚才作证的那位是可信的证人。检察官回答，自己提出的证据已足以让大家信服，刚才作证的那位说谎成性。

[《使之明晰》第八章第 505–506 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=241>)把检方的说法改写为「辩护律师就一个说谎成性的人主张，他是可信的证人」。把「说谎成性」移到「就……」里，检察官自己便得为这个描述负责。他归给辩方的判断是那位证人可信。两人争的是这位证人是否说谎成性。只有把检察官据以认出此人的描述同他归给律师的判断分开，才能从这句转述听出他们的争执。

布兰顿在[第三章第 167–170 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=191>)提出，要用同一套实践说明，一句话怎样算作一项断言，它又怎样有了可以充当理由的内容。听者认出说话人作了什么断言，就能向他说出自己的异议，也可以援引他的话再作断言。到第八章，两人各自接受的前提又影响他们用什么话来说出对方的主张。检察官在替换指称证人的说法时所用的前提，正是辩方有理由另行审查的那一项。

## 真值条件在说明语言使用时的作用

[《分析实用主义的萌芽》目录](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=3>)收入了 1976 年的〈真与可断言性〉。布兰顿在[自序](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=6>)中说，这原是他博士论文中关键的一章。文章[开头](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=2>)就问，「研究语句的真值条件，在我们理解语言现象的努力中应起什么作用？」他把说明一种语言的使用当作出发点。若已知道说话人在什么场合有理由说出各个单句，能否依组句方式，逐层说明他们在什么场合有理由说出复合句，就是他选来考察真值条件的具体工作。

[第 142–143 页](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=7>)比较「我将和简结婚」和「我预见自己将和简结婚」。作者特意把「预见」放得很宽，凡足以给我理由说出头一句的，也足以给我理由说出第二句。接着把它们逐一放在「如果……我将不再是单身汉」里。婚姻使单身生活告终。若只知道我有此预见，还须特别了解我预见得准不准，才有理由断言第二个条件句。两句单说时可以凭同样的根据说出口，嵌进条件句以后，作出断言所需的根据变了。

用 a 记给定一句话在哪些场合可断言，f 记装进同一个前件位置。若 a(x) 与 a(y) 相同，a(f(x)) 却和 a(f(y)) 不同，就无法只由原句的可断言条件算出复合句的可断言条件。再添一项 b，若两项已够，b 在原来的两句上一定不同。[foresee](arguments/Brandom.lean#L532) 给出了对辅助条件 b 的这项要求。文中的 F4 要求从原有的两项求出复合句的可断言条件。因为整个条件句还可能嵌进另一句话，F5 又要求能求出复合句自己的辅助条件。

[第 144 页](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=9>)特意造出一种组句法，所得语句恰在词数为奇数时可断言。两句英文相差三个词，靠这个办法也能把它们分开。要说明条件句为什么会用到真值条件，还须指出它系统地区分的是什么。说「我将和简结婚」，说话人表达了某种预期。说「我预见自己将和简结婚」，他把有这种预期当作一件事说了出来。布兰顿称这样的两句话为一对「表达与陈述」。他把那类在可断言条件上能区分每一对表达与陈述的语境，称作引入真概念的语境。对于有几个空位的组句法，能找到一种填法，使剩下的位置显出差别就够了。

[第 145 页](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=10>)又用命令「沃尔多，把门打开」和陈述「我命令沃尔多把门打开」作检验。后者可以放进条件句的前件，前者放进去连合乎语法的句子也构不成。这也是表达与陈述的差别在组句时显现的一种方式。

[第 145–149 页](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=10>)以此说明，研究说话人有理由说什么，仍会用到事情如何与说话人相信、预期或希望事情如何的区分。分析条件句之类的构造时，表达这一区分的辅助条件就起真值条件的作用。即使所研究的语言没有真谓词，语义理论也可能需要这种条件。[结尾](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=14>)还容许不同的集合都能胜任这一工作。至于说话人自己说出「是真的」时能做什么，《使之明晰》第五章会从代句的用法另作说明。

## 规范给人的表达自由与断言的客观性

[〈规范所给的自由和约束〉第 193–194 页](<https://sites.pitt.edu/~rbrandom/Texts/Freedom%20and%20Constraint%20by%20Norms.pdf#page=8>)由学习语言说明表达自由。掌握语句构造和推论的规范以后，说话者须接受用词、推理是否得当的评判，也能有条理地说出教师未曾想过的事，打算去做还没人做过的事。若只统计原来准许的动作中有多少受到禁止，就会漏掉这些借着规范才成为可能的表达和行动。

在[〈《存在与时间》中的海德格尔范畴〉第二、三节](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=115>)，布兰顿从人怎样应对器具说明器具怎样有了特定用途。他引海德格尔谈[汽车的转向箭头](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=118>)。识得这个信号，表现在看见来车打出信号会让路或停下。它的意义牵连着车、人和其他用具的用途。到[第四节第 404–405 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=129>)，布兰顿换用锤子。拿它当锤子，是看它合不合用。断言这把锤子沉重，别人可以索取根据，也可以由此作推论。要评定这个判断，锤子的分量恰好有助于手头的工作还是碍事，已经无关紧要。在布兰顿的解释里，用具成为具有客观属性的对象，同人们学会独立于眼下的用具用途来评定断言的根据有关。

## 《不一致的逻辑》中的世界叠加与合取

[雷舍尔与布兰顿合著《不一致的逻辑》§§4–5](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=20>)考察把两个世界叠在一起，一个命题在其中任一世界成立就在叠加中成立。取一个下雨、一个没下雨的世界。叠加中「下雨」和「没下雨」各有着落，没有哪个成分世界同时支持「下雨且没下雨」。[superposition](arguments/Brandom.lean#L7) 先在各个成分内算合取和否定，再查有没有成分支持整个句子。两项分开有支持，合起来未必有，随便一个恒假句也不会因此有支持。这解释了为何[第 18–19 页](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=28>)把合取引入分成三条。两人保留从两个前提推出合取的演绎规则，也保留由两个定理得到合取定理的规则。失效的是由「在这个世界里 p 成立」和「在这个世界里 q 成立」断定「在这个世界里 p 且 q 成立」。若由合取的成立仍可推出任意一句，阻止任意一句都在叠加世界里成立的关键，就在于不能把分别有根据的两项当作在那里成立的合取。

## 斯宾诺莎的个体化与莱布尼茨的知觉程度

斯宾诺莎[第 32 封信](<https://la.wikisource.org/wiki/Epistolae_(Benedictus_de_Spinoza)>)的小虫看得清血中微粒的碰撞。若血液以外没有别的物体相互影响，微粒怎样配成整体，说明起来就同实际情形不同。布兰顿在[〈斯宾诺莎《伦理学》中观念的充足性与个体化〉页 153–155](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=69>)把各部分相互适应、使个体得以维持自身的关系解释为这个体的努力（conatus）。血液自身又是更大整体的部分。微粒的一次运动中，来自血液内部配合的作用同来自外面的作用混在一起。只要还没有把握较大整体的本性，逐次追查微粒的运动就还分不清这两种作用。

他据此解释第三种知识何以能把握某些有限个体的本质。直观知识从较大的整体下降到较小的整体。宇宙全体之下并没有一个紧挨着它的小一号的整体可供逐级推演，布兰顿把这种直观同[斯宾诺莎](Spinoza.md)举的算例联系起来。已知三个数，一眼看出第四比例数，不必逐步计算。[第 155 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=71>)明确把有限心灵能直观哪些个体列为自己的解释所要承担的限制，后面专论对自身心灵及其变状的认识。在[第 159–160 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=75>)，若一项变状能完全从这个心灵及其各部分的活动来说明，心灵便是它的充足原因。若足以产生它的那个个体已越出这颗心灵的范围，就这颗有限心灵而言，观念也只是不充足的。划出个体的范围，关系到哪一项变状可以算它自己的活动。

[〈莱布尼茨与知觉的程度〉页 464、468–470](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=96>)以从一项知觉可以推出的事实来界定它的表达范围。两种知觉都很丰富，其中一项却可能包含另一项没有的细节。要说后一知觉承接前一知觉，使我意识到它，布兰顿要求早先可辨出的内容在后来还保住，或有了更精细的规定。并且后来这一知觉得由前一知觉依这个单子的法则产生。我今天看桌子所得的知觉，即便同你昨天看桌子所得的知觉内容完全相同，也不会因此成为我对你那次经验的记忆。

[repeated](arguments/Brandom.lean#L629) 将一种有来历却丢了内容的情形和一种内容一致却无此来历的情形排在一起。[carried](arguments/Brandom.lean#L623) 暂把产生关系留作参数。若乙承接甲，丙又承接乙，丙的内容就已包含甲的内容。要判定丙是否也承接甲，只须再看甲是否产生了丙。布兰顿在[原刊第 469 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=101>)明说「产生」可以传递。后来的知觉即使隔了好几代才把先前的内容重新表达出来，仍可由先前的知觉产生。这就容许我事后想起当时并未注意的事。[补证中的例子](../notes/BrandomStudy.md#当时没有注意到的事) 让起初能辨出的一项细节在中间各代都辨不出，到末一代才重现。第 470 页又区分了对自己身体有极丰富的知觉和对它特别留神。某次知觉的表达范围可以很广，下一次的范围也可以一样广。若两次所及的事实已有出入，早先的一项事实在后一次丢失了，后一知觉便没有把前一知觉本身呈现给我。在[莱布尼茨本人谈海浪声](Leibniz.md)的地方，找得到许多细微知觉未引人注意的理由。把意识到知觉一般地解成上面的产生与包含，仍是布兰顿的重构。

## 规范的应用与实质推论

[《使之明晰》第一章第 18–29 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=42>)从人们实际怎样区别做对和做错入手。让一条明文规则替每次应用作主，还可以追问把这句话用在这件事上的做法怎样算对。再写下一条解释，下一次仍须会用。若把眼光移到人一向怎么做，以往那些做法又符合好多种规律。下一次他大可继续符合其中一种，同时犯错。布兰顿在[第 29–30 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=53>)把前一困难称作解释的回退，后一困难在于总能另划一条规律来容纳已有的做法。要在实践中辨认隐含的规范，须把改正、应答、默认和责难也一道看。人能用这些举动表示他把某种做法算作合适。连他的这个评定也能受到评定。说话人对一项要求采取的态度同他所处的地位因而可以错开。

[第二章第 98 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=122>)由匹兹堡在费城以西推得费城在匹兹堡以东。东、西的意思就在这样的推移中显出来。称推论为「实质的」，说的是把这对词换掉，单凭留下来的逻辑形式未必还能走这一步。说话人也许从未说过「若一城在另一城以西，后一城就在前城以东」。给他补上这一句，仍须解释他凭什么接受它，以及学会条件式以前怎样已经能用好方向词。把原来走的那一步做成一句能赞成也能驳斥的话，倒能说明引进条件式的一项用途。

[《阐明理由》第 63–66 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Brandom%20Articulating%20Reasons%20An%20Introduction%20to%20Inferentialism.pdf#page=73>)分别看一个说法的应用场合和应用后果。掌握一个词的用法，既要懂得有哪些理由或经验可以使人据以开口，又要知道说出口后随之承认了什么。人还可以把适用条件同这些后果连起来，评议用这个词便默认了的推论。[第 69–71 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Brandom%20Articulating%20Reasons%20An%20Introduction%20to%20Inferentialism.pdf#page=79>)引达米特论贬称 Boche。依这段话的约定，适用条件是有德国国籍，用了这个词便说他野蛮，比其他欧洲人更容易做出残忍的事。布兰顿接着解释，若说世上没有一个 Boche，就连有德国人也否认了。若先这样称呼别人，接着否认他残暴，又同自己刚承担的后果相抵触。在这种用法下，不肯认这一步推论就只好拒用这个词。把一步推论摆出来供人评论，才有可能从会用一个概念走到有理由改动、甚至放弃这个概念。布兰顿还提醒人留意，若只说新词带来了旧词之间原来没有的推论，科学发现带来的新概念也会有这一点。该审查的是具体添进来的联系。

[〈推论、表达与归纳〉页 275–277](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=20>)说明了这种批评同保守扩充的关系。布兰顿沿用贝尔纳普对逻辑词的要求。若引入一套逻辑词原为明说已有推理，旧词间本来推不出的结论，借新规则却能推出来，就得检查新规则改变了哪些推理。[novel](arguments/Brandom.lean#L548) 取最简单的情形。设有若干足以使用新词的根据和若干使用它便可得到的后果。凡一项根据与一项后果能借这个新词接起来，就把这一步记进旧句间的推论表。旧表保持原样的条件，是每种这样的配对都已在表中。

温度这个经验概念恰好表明，新的推论可以是科学进展的一部分。温度有了新测法，读出某个数值又有新的可检后果。从新测法到新后果的联系，可以使原先未获认可的实质推论得到根据。作者在同页还举带贬损的族称。从某人的出身直接给他的品性下判语，问题在于人拿什么来为这一步辩护。单说它添了从前没有的推论，尚不能解释为什么我们肯改进温度测量，却要拒绝这条从出身到品性的过渡。[篇末页 281–283](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=26>)把归纳也带回这里。把金属受热膨胀称作规律，就要承认，倘若摧毁特洛伊的大火烧热了阿伽门农的青铜盾，盾也会膨胀。这是运用「规律」概念的后果。归纳的证成还牵涉这概念的适用条件，须交代哪些已观察到的实例使我们有资格承担这一后果。照布兰顿对塞拉斯的重述，规律条件句使人能够明说经验概念中承认的实质推论。由此人才有办法审查，哪些观察足以支持哪一项反事实判断，哪一项概念用法应当修订。

## 断言的援用与资格的传递

在[《使之明晰》第三章第 168–170 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=192>)，作断言就是把一句话拿出来，使它可供别人当作理由。说话人说匹兹堡在费城以西，自己便承担了这项承诺。听者可以把这项承诺归给他，也可以相信他的话，自己承担同一承诺。后一种情形才有布兰顿所说的承诺在人与人之间的传递。

[第 186、194 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=210>)所说的记分，还要算进已经承担的承诺有哪些后果。即使你没有接着说费城在匹兹堡以东，我也可以把这一项记在你名下。[derivativeChallenge](../PhilosophyLean/Brandom.lean#L203) 约定每一步都传递承诺和资格，且凡所承担都要答复追问。这样，沿有限步走到最后一项，也要为它答复。这个证明用到的是承诺的传递。

[第 168–169 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=192>)的干火柴说明了另一种传递。若无相反证据，说一根火柴干燥、制作良好，就有理由说它一划便会着。火柴的温度却可能低到摩擦不足以使它点燃。即使坚持原来的两项判断，仍可能有理由否认这根火柴一划便着。这种推论传给说话人的是承担结论的资格。至于两项主张在内容上不相容，布兰顿用这两种地位之间的联系来说明。承担一项承诺，就失去了另一项的资格。

[第 166 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=190>)从愿意施加制裁说起，解释在实践中把承诺或资格归给别人是什么意思。在较复杂的实践中，作出这种反应本身是否合宜、我有没有资格这样做，也成了问题。[麦克法兰在〈实用主义与推论主义〉第 20–21 页](<https://johnmacfarlane.net/pragmatism-inferentialism.pdf#page=20>)试着据此解释我怎样把对 p 的承诺归给甲。依他的重述，我把对 p 的承诺归给甲，就是自认在甲无资格承担这项承诺时有资格制裁他。施加制裁的资格可以用行动上的许可来说明。但要判断这种许可是否适用，我仍须能认定甲有没有资格承担对 p 的承诺。[麦克法兰章](MacFarlane.md)讨论了说明这种认定时可能出现的循环。

甲以为乙报出的布料颜色有根据。丙愿意照乙所说重说一遍。依甲的判断，丙以为乙正隔着有色玻璃看布料，甲自己却认为玻璃无色。[第 192 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>)指出，即使甲没把任何与这种颜色相冲突的主张记在丙名下，丙对窗玻璃的判断仍会妨碍他援引乙。依甲的看法，丙认下的观察条件恰好同他要依靠的那项辨色条件冲突。甲可以一面说丙把玻璃弄错了，一面认为丙不能沿这条路给自己的断言作保。[window](arguments/Brandom.lean#L68) 将依赖的观察条件列进来，再拿掉一次，两次答复恰好不同。[obstruction](arguments/Brandom.lean#L42) 则说明，已经承认原报告有资格、听者的承诺同报告本身相容，只检查这条指定途径时，若受阻，能回查出哪一个必需的根据同归给听者的哪一项承诺相冲突。丙亲自去看，仍可能有自己的根据。

[第 176–178 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=200>)区分了沿两条路线追问资格的来历。让乙为他的话举出理由，他也许举出另一项主张，于是可以再问那项主张的根据。让丙说明自己为什么能依靠乙，同样可以再问乙依靠谁。[provenance](arguments/Brandom.lean#L86) 把第二种转请写成一份从起点逐步传下来的记录。这样构成的每一份有限记录，都能回查到至少一处起点。

在书中的实践里，许多承诺原本就按有资格对待，除非提出质疑的人自己有资格发出这项质疑。假如这一次丙还能拿出证据，使甲也认为玻璃可能有色，乙报出的颜色就暂时不能给别人作保，乙这时才须为自己的判断辩护。连质疑也可能要说明理由。实践者在怎样的情形下要求给出根据，什么时候可以暂时接过一句话使用，正是这句话在推论中的作用的一部分。

[第四章第 202 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=226>)追问我说「你知道这件事」究竟做了什么。把那一信念归给你，把有资格如此相信也归给你，我还得自己承认事情如此。这最后一步从谈你的态度转到了对事情表态。[twoAssessors](arguments/Brandom.lean#L22) 先设第一位评定人作了知识归属，第二位又同他一样把承诺和资格归给报告者。这时第二位是否也说报告者知道，就看他自己承不承接报告的内容。布兰顿把这种同时包含归给他人和自己承认的态度称作混合的态度。

[1983 年〈断言〉第 642 页](<https://sites.pitt.edu/~rbrandom/Texts/Asserting.pdf#page=7>)说明了听者在什么条件下可以转请原发言人答辩。断言尚未受到质疑，或质疑已得到适当答复时，旁人可以据此再作同一断言，也可以断言它的直接后果。若旁人据此重申原话，遇到质疑，可以把答辩责任转回原发言人。[麦克法兰](MacFarlane.md)在[律师签约例的结尾](<https://johnmacfarlane.net/assertion.pdf#page=22>)提出，律师答应为委托人的清白辩护，或许正缺少断言所给的这项许可。

[同文第 643 页](<https://sites.pitt.edu/~rbrandom/Texts/Asserting.pdf#page=8>)还谈到一些不附带通常辩护承诺的断言（bare assertions）。有时发言人的特殊身份使要求他辩护被视为不合宜。也有发言人明说自己的主张无从证成，仍坚持这样断言。[第 647 页](<https://sites.pitt.edu/~rbrandom/Texts/Asserting.pdf#page=12>)说，这类断言只起到准许听者把它用作推论前提的作用。若听者自己通常要为判断提供根据，才会有场合需要诉诸这项许可。正因如此，布兰顿说这种特殊断言依赖通常兼有许可和答辩责任的实践。

## 收回断言与连带的承诺

[《使之明晰》第三章第 192–193 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>)在有色玻璃窗之后，接着考察收回一项承诺。他把表明自己不承认某项承诺或放弃先前承诺的言语行为叫作 disavowal。询问、质疑和撤回都可以围绕同一个 p 展开，改变记分的方式却不同。甲请乙表明是否主张 p，单是这么问，在这个模型里还不改变任何人的承诺或资格。丙拿一项自己至少初步有资格作出的断言来质疑乙，甲若认为质疑成立，就要暂缓把主张 p 的资格归给乙。依甲看，要等乙自己给出理由，或转请原发言人答辩，成功守住了这项资格，别人才又能凭乙的话为 p 作保。质疑使人暂缓承认乙的资格，乙原来承担的那一项仍在。

若丙的质疑本身是一项同 p 冲突的断言，乙和丙也许谁都辩护不了，也许两人后来都能举出理由，各自守住资格。甲可以如此评定他们，却不会认为同一位听者可以同时从两人那里承接彼此冲突的两项资格。若乙成功地收回 p，甲就得从乙名下划去这项承诺，原先只因它而暂不承认的资格也要恢复。

甲要知道能否划去这一项，还得看乙是怎样承担 p 的。乙可以亲口说出 p，也可以只说了 q，而依甲所认可的推论，承担 q 就连带承担 p。布兰顿说，在后一种情形下，收回 p 也就间接地收回了 q。乙若坚持 q，甲便不能算他已经收回 p。拿[第 194 页的方位例](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=218>)来试。乙说匹兹堡在费城以西。现在他表示不再主张费城在匹兹堡以东，又坚持原话。甲即使相信乙确实无意再说后一句，也还有理由把它记在乙名下。

[第 189–191 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=213>)还容许一项承诺同别的前提合在一起才有某个后果。我们给两座城之间加上哈里斯堡，试着把撤回的例子多走一步。乙还承认费城在哈里斯堡以东，哈里斯堡又在匹兹堡以东。设乙把原先直接比较两座城的两句话全收了回去。只要保留后两句，依东西方位的传递关系，他仍然承担费城在匹兹堡以东。后两句中，单留哪句都行，两句却不能都留下。

[cityTest](../notes/checks/BrandomStudy.lean#L96) 只给这个结论保留上述三条来路。[撤回条件的证明](../notes/BrandomStudy.md#撤回时哪些话能留下) 把做法说得一般些。先列全哪些前提合用足以使乙承担这项结论，约定每套前提的效力不随其余前提的去留改变。只要有一套还能凑齐，收回就没有成功。要成功，每套中至少得撤掉一项。书里单独的 q 已经足够，因而非撤它不可。换到两段方位合用的例子，甲知道乙还得改口，却无从单凭这个结论替他选定改哪一句。

布兰顿在[第 195–197 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=219>)引丹尼特说明这一区别如何影响信念归属。只照乙自己愿意承认的话来归给他信念，乙既不肯承认费城在匹兹堡以东，就不该归给他这一信念。按理性要求来解释他的行动，又须把他已经相信的内容所含的后果也算进去。至于他实际会怎么做，还须知道他是否习惯于照着自己承认的实践承诺行动。丹尼特让同一个「信念」概念受这两种要求约束。布兰顿建议改用「信念承诺」一语，把本人承认的和随之承担的都记在内，且保留各自的来历。乙仍然承担 p，同时拒绝承认 p，两项都说得通。到了[第八章第 506–507 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=242>)，连推论中同用的前提也要查来历。称证人惯于说谎，检察官用的是他自己愿作保的那项认定。要说明辩方自己认了什么，就得看在检察官看来，辩方也承认哪些前提。

## 可靠的辨认与事后的辩护

[〈可靠论的洞见和盲点〉作者存本第 4–7 页](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=4>)写到按性别分拣初孵雏鸡的熟练工。她说不清所据的细节，旁人根据分拣成绩已信得过她。熟练工把雏鸡放进标着「雄」的筐，自己觉得有这样回答的倾向，进而相信手上这只是雄雏，这几件事可以分开。若她相信自己分得准，这一信念连同眼下的反应就能为刚才的判断提供事后的理由。若她还不知道自己已经学会，又不相信自己分得准，仍真诚地认定手里这只是雄雏，布兰顿承认，在这种特殊情形下她也可能知道。

布兰顿从这里转向整个共同体。若谁都不能为自己的判断举出任何理由，他们连彼此可靠这件事也不能承认。只要旁人把熟练工看作可靠，就能用她相信这只是雄雏来支持自己对这只雏鸡的判断。熟练工自己一时说不出的理由，在归给她知识的人那里有了具体的形式。

[同文第 9–13 页](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=9>)重述戈德曼的谷仓布景例。观察者面前是真正的红谷仓。光线、视力和眼前物体引起信念的因果过程都同平常一样好。戈德曼改动了观察者并不知道的周围环境。以这一次辨认为限，唯一的判断恰好为真。把范围放到这个县，真谷仓只有眼前这一座，另有九百九十九处仿造的门面，便不可靠。全州真谷仓占压倒多数，又可靠。若全国许多别州满是布景，再改判一次。放眼全世界，还能再翻转回来。判定可靠性的比率即使固定，取样范围改变也会使结论反复变动。[barns](arguments/Brandom.lean#L560) 另造一族例子，让真例至少为假例的 k 倍才通过。取任一正整数 k，先一真零假，再一真两假，再增到 2k 真两假，最后再添一假。这些数目可以排成一层包含一层的四批，眼前那座始终不动，判定重现了前四次的变化。

各地真谷仓和布景的比例都可查明，布兰顿在[第 11 页](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=11>)追问，哪一个才是正确的参照类？[第 13 页](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=13>)把「在这个县」「在这个州」还原成归给观察者知识的人在推论中使用的附加前提。从他报告看见红谷仓、他就在这个州，通常可以推到他面前有一座红谷仓。把地点说成这个专造布景的县，推论便失去根据。两个地点判断全是真的。正因为一个理由中用了州的情况，另一个理由中用了县的情况，对两条推论的评价可以不同。这是布兰顿所谓可靠性判断对描述方式的敏感。

## 从物与从言的归属、替代和回指

回到那位证人。若检察官说「对于这个我认作惯于说谎的人，辩方相信他是可信证人」，哪部分由检察官提供就清楚多了。布兰顿用从物和从言的区分来标这一界线。归属者可以把自己承担的同一认定用在从物的指述里。从言部分所用的前提，依归属者的判断，被归属者自己也会承认。[counsel](arguments/Brandom.lean#L96) 为检验这一区分，另设辩护人对自己认作惯于说谎的人一概不信任。只要有一位证人被检方认作惯于说谎、被辩方信任，检方的从物归属就有了实例，辩方认作惯于说谎的人里却找不出这样的实例。这个检验把双方各自接受的描述压缩成了两种对人的分类。

[第六章第 371–372 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=107>)从「富兰克林走了路」出发，考察把名字换成「美国的第一位邮政总长」或「双焦眼镜的发明者」的替代推论。一旦准许后一次替换，也就该准许换回来。布兰顿用「富兰克林就是双焦眼镜的发明者」明说这项替代许可。由走路到移动却只须单向通行，明说出来是「凡是走路的都在移动」。[walking](arguments/Brandom.lean#L219) 另给了一个不靠走路而移动的实例，标出返回在哪儿会失败。布兰顿想借替代许可的这些差异辨明什么在句中起单称词项的作用，什么是词项留下的框架。在这个例子中，证明先给定两种说法指称同一对象，再用同一性的替换规则，得出两者能在任一外延谓词下互换。

[第五章第 307–310 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=43>)引查斯坦的例子。一位共和党参议员扬言要用冗长辩论阻挠《荒野法案》。那位参议员的幕僚让他相信此举不智，他就离开了议场。若把「那位参议员」和两处「他」全换成「一位共和党参议员」，每处都能另起一条回指链，离开议场的就未必是扬言阻挠法案的那位。[第七章第 455 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=191>)用替代推论说明了这条链里的承接关系。后面的「他」承接先行词这一次使用所容许的替代。假如开头说的是另一位参议员，后面各处也要随之改换所指。两位听者可以同意「他」指回那位参议员，同时对能否换成某个姓名意见不一。

[第五章第 300–302 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=36>)把类似的分析用在整句话上。「那位警察说的都是真的」容许不知道警察究竟说过哪些话的人一并表示赞同。警察说的各句话内容可以彼此不同，找不出某一句警察的原话来代替这整句话。格罗弗、坎普和贝尔纳普把它展开为「无论哪句话，如果那位警察说过它，它就是真的」，其中「它是真的」起代句的作用，可以逐一接过警察说过的话。布兰顿在[第 305 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=41>)提出自己的改法。把「是真的」看作构成代句的算子，作用于指明某次言说的词组，所得的整个句子便能接过那次言说的内容。

换人时还有换词的必要。[第 536–537 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=272>)让约翰说「我糊涂了」。我对他说「你糊涂了」，别人若要我给根据，我能转请约翰用他那句话作保。我若也说「我糊涂了」，就失去了这种援引他的办法。他的「我」怎样直接进入自己的行动，我的「你」也接不过来。布兰顿在这里把是否还要细分两句话的内容暂且搁下。可以依靠对方哪一句话来答辩，已经说明了在转述中两次发言怎样相接。

## 众人的一致、自我归属与客观性

《使之明晰》第八章让马克斯相信奎宁预防疟疾。归属者把他的话接到自己认作奎宁的东西上，因而能指出要查这种相信对不对，该去查什么。即使把赞同者扩大到全体、专家全体，或理想研究条件下的全体，记分人仍可区分众人赞同这件事和奎宁是否真能预防疟疾。[第 598–601 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=334>)把以「我与你」为出发点的记分同以「我与我们」为出发点的做法分开。前一种做法中，每一位记分人都得区分自己承认什么和自己归给别人什么。即使把所有人赞同的话列在一起，这个区分仍然有用。

[第 602–604 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=338>)把「人人都相信 p」放到条件句两头去试。检验前件能否推出后件，就找同后件不相容、却能同前件并存的说法。一项事实可以同某人未曾相信它并存，所以由 p 推不到人人相信 p。反过来的检验借用了一个人的误认。设花园石板上留下划痕、重至少一百磅的东西只有一个。约翰以为它是一块滚落的石头，因而相信它没有任何信念。归属者却认定划痕是约翰自己穿着钉靴无意间留下的。

把「留下划痕的那个东西没有任何信念」记作 p。归属者就能说，「留下划痕的那位相信 p」。这句话把一个信念归给留下划痕者，因而同 p 冲突。若人人都相信 p，这一句恰好又是其中一例。布兰顿借这次从物归属说明，人人都相信 p 同 p 本身所排斥的内容可以不同。

[第 605 页条件 iii](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=341>)转到归属者自己的立场，考察由 p 能否推出「我主张 p」。沿用原书的形式，拿下雨作例子。我当众说「下雨了，可我没主张下雨」，后半句同我说出前半句时正在做的事相冲突。旁人却完全可以主张下雨，又说我没有主张下雨。他自己谈的是那场雨，同时谈到我没有作出那项表态。[outside](arguments/Brandom.lean#L568) 始终让「我」指原说话人，设我能把这两项资格同时归给旁人，而没有记分人同时把两项归给我。两项内容能在旁人那里并存，摩尔悖论中使我无法兼得两项资格的，便要从我自己作出断言的举动去找。

[第 606 页条件 iv](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=342>)考察由「我主张 p」能否推出 p。我可能刚刚发现，先前亲口作过的一项断言有这个后果，因而我已承担 p。若我还承担同 p 冲突的 q，就没有资格承担其中任何一项。我却仍可能有资格说「我主张 p」，因为这确实是我承担的一项承诺。[selfReport](arguments/Brandom.lean#L577) 令承担 p 与承担「我主张 p」同步，另给自述单列一项资格。q 排斥我主张的内容，却容得下我对自己承担了哪项承诺的准确报告。四个条件句合起来说明了布兰顿在这里给客观性提出的最低要求。说出一桩事实，同报告谁持有什么信念，两者的内容得以各有不同的推论后果。

## 实践推理、意图与偏好

[〈行动、规范与实践推理〉第 130–136 页](<https://sites.pitt.edu/~rbrandom/Texts/Action_Norms_and_Practical_Reasoning.pdf#page=4>)列出三项推理。要保持干爽只有张伞这一个办法，于是我就张伞。我是去上班的银行雇员，于是我就系领带。传这条闲话会白白伤人，于是我就不传。三句的结论都用 shall，表示承认一项实践承诺。改用 will 预测自己将做什么，承担的就是一项关于未来的判断。

按布兰顿所述的戴维森式读法，三处各可补一项前提，依次说出保持干爽的愿望、银行职员的着装义务和不该无故伤人的要求。布兰顿在[第 134–135 页](<https://sites.pitt.edu/~rbrandom/Texts/Action_Norms_and_Practical_Reasoning.pdf#page=8>)把这些说法同理论推理中的条件句相提并论。表明某人想保持干爽，是把认可一类实践推论的态度说出来。若在某一场合只有站到遮篷下才行，在另一场合非留在车里不可，记分人也会相应地认可站过去或留在车里的打算。三项行动彼此不同，算它们有理由的都是归给行动者的同一偏好。

在银行职员的例子中，记分人自己认定行动者担任这种职务，就可以照例中的着装规定说他有系领带的理由。职员本人甚至可能还没有意识到这个理由。在闲话的例子中，认可这项推论的人认为，传播闲话会无故伤人，对任何人都是不传播的理由。布兰顿称这三种规范为审慎的或工具性的、制度性的和无条件的规范。其区别表现在改变手段、偏好或身份时，记分人还会把哪项前提当作行动理由。

[《在说与做之间》第二讲附论第 61–63 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=88>)追究一个早有打算的人怎样开始讲课。他早已打算五点零五分开讲。看到钟，他说「钟现在指着五点零五分」，这才引出「我现在就讲」。把开讲的打算和据以认定时刻的工作暂分开，[lecture](arguments/Brandom.lean#L109) 检验一套只靠读数激活打算的装置。恰在规定的那一分钟激活，要当时认得对，还要在别的时刻不误认这个读数。若表慢了十分钟，到点时它还没指到那里。若表正好停在这个读数，别的时候也会误报。两句里的「现在」把看到表盘的当下同应当开讲的当下接起来。布兰顿在第 63 页特地分开两种失误。没认出已经五点零五分，完全理性的行动者也可能错过开讲时刻。承认现在就该讲却仍不为所动，才是他所谓指示词使用中的意志薄弱。

[〈偏好的表达表达什么？〉第 10–11、17–18 页](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=10>)以「我喜欢听巴赫胜过听勃拉姆斯」说明，说这句话就承担了其他条件相同时选巴赫的承诺。是否真有照此选择的倾向，另须看他的行动。只按实际选择倒求一份效用表，会碰到甲胜乙、乙胜丙、丙又胜甲的三次选择。[cycle](arguments/Brandom.lean#L591) 排除了一份固定数表能同时给这三次选择都排出严格优先的可能。可是人会作出这种选择，别人还能据此说他要重新想想。戈蒂耶区分表现在行动中的偏好和本人表明的偏好，才有了两种能分别核查的材料。要是已经承认该选巴赫，临场却一再选择勃拉姆斯，就有可能根据说话人自己的承诺来评价他的做法。

布兰顿建议把亲口表明偏好理解为承担某类实践推论。若做 X 对得到甲必要且充分，做 Y 对得到乙必要且充分，二事不能同做，又没有竞争的承诺，偏好甲便使他有理由做 X。以后可以改口，也可能有人指出另有承诺。[页 36–39](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=36>)举明早十点送你去机场和同一时刻送儿子去河边练赛艇的例子。两处相距很远，许了一个诺，就没有资格再许另一个。照样许下两项却完全可能。[ten](arguments/Brandom.lean#L598) 只把各能做到与合起来能否做到分开。每项许诺能否在此刻用作行动理由，须连同其他承诺和新消息一起检查。诺言或职务本身也能给出理由，未必要先改述成个人偏好。

[文末第 41–43 页](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=41>)把这个回答同戈蒂耶的方案放到一起检查。布兰顿以行动承诺解释说出口的偏好，以认可某项承诺可以为行动辩护解释经过审思的偏好。戈蒂耶还在审思之后另列一步，要在约束下使这些偏好的满足程度最大化，才得到最终的行动理由。布兰顿承认，自己给出的承诺与资格之分把后两步合在了一处。文章最后留下的正是怎样在这种说明里区分两种资格，保住经过审思的偏好同最终行动理由的差别。

## 实践能力与词汇的表达关系

[《在说与做之间》第一讲第 9–10 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=36>)用两种箭头记录充分性关系。从做法到词汇，某组能力足以使用这些词。从词汇到做法，某套词汇足以说明这组能力。两条箭头接起来，可以用一种词汇讲清使用另一种词汇须会些什么。布兰顿把前一套称作后一套的「语用元词汇」。中间还有从一种能力取得另一种能力的不同路子。[第 26 页的长除法](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=53>)要人按每步所得依次做乘法、减法，记下结果，再决定下一步。[第三讲第 83–87 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=110>)另举了训练的例子。假如能画好马的人经训练都能学会画人的肖像，两项本领之间就有这种联系。长除法的每步怎样用乘法、减法可以事先列明。画马的能力能让谁在何种训练下学会画肖像，要靠经验来查。

[《从经验主义到表达主义》第一章第 48–52 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=60>)把这种分析用来重述塞拉斯从康德那里接过的范畴学说。布兰顿提出两项相连的要求。能用一套经验词汇，便已掌握某些本领，可以在此基础上学会使用范畴词。反过来，范畴词能把这些本领所包含的做法明说出来。例如，认可从 p 到 q 的实质推论，就可以说「如果 p，那么 q」。已经作了这项断言，也就要照样对待从 p 到 q 的推论。

给定一批认可的推论，若写下来的句子逐条都能还原为其中一项，原有推论也一项没漏，[explicate](../PhilosophyLean/Brandom.lean#L273) 说明两边沿有限步可到达的结论一样。若清单来自一位有时判断错误、有时没作判断的人，[fallible_articulation](../PhilosophyLean/Brandom.lean#L411) 让照单明写的结果既有错收又有漏收。要核对的东西多了一层，得去看他认可的推论同站得住的推论差在哪里。

[第一章第 30–35 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=42>)还援引塞拉斯所说的「科学是尺度」，特意保留句首「在描述和解释世界的维度上」这一限定。说某件事算得上知识，是把它放进能举出理由、能答复追问的规范关系里。这样谈论一项观察，同描述观察者眼前的东西，用途不同。[第 35 页注 5](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=47>)把用途上的区分同概念的分类分开。[oneConceptTwoUses](../PhilosophyLean/Brandom.lean#L589) 让同一个概念有两种用途。到第五章，布兰顿还会论证模态词在使用中明说了一种推论，同时也能陈述事实。

## 布兰顿读塞拉斯的观察论

布兰顿在[第二章第 99–100 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=111>)提出，用塞拉斯对观察的两项要求来解释《经验主义与心灵哲学》中关于「看起来」的用法、经验概念的取得和理论概念的观察用法的三段论证。例中的鹦鹉受过训练，见到红的东西就发出「那是红的」这一串声音。它在这方面的反应可以同观察者一样可靠。[第 102–104 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=114>)把观察者所作的报告放回推论中。说红得承认有颜色，也排除了同一处通体为绿，还可以从猩红推到红。听者当然也能从鹦鹉的声音推想眼前有什么颜色，鹦鹉自身的反应却还没有进入这套给出和索取理由的活动。

在布兰顿所读的塞拉斯那里，观察报告的取得可以无须推论，这个报告作为判断仍须能在推论中使用。[ascription_requires_reasons](../PhilosophyLean/Brandom.lean#L61) 按模型的定义，从一次红色报告中取出三项条件。刺激确实是红的，报告者参与给出和索取理由的活动，并且认可这一次所说的内容。第一项来自模型把可靠性理想化为每次都辨对。[no_acoustic_test](../PhilosophyLean/Brandom.lean#L67) 让两种发言者的声音反应逐项相同，再让他们在是否参与推论、是否承认所说内容上有别。单听声音的分类器必会错判其一。

若每一项准许作出的报告都可在至少一步推论中充当前提，一门有报告的语言就还得容许推论这种动作。[noBareReporting](../PhilosophyLean/Brandom.lean#L981) 说的是在这种语言中能做什么。[第 104–105 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=116>)甚至容许一种语言里每个概念都有非推论的用法。[reportableLanguage](../PhilosophyLean/Brandom.lean#L990) 中两项内容都能直接报告，又能互相作为推论的前提。到[第三章第 124–125 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=136>)，单凭报告活动建不起独立的语言实践，原因就在于保证报告有内容的推论能力也已在其中。

[领带店的约翰](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=119)在日光下通常能分清蓝绿。店里装了电灯，原有的反应却会让他把蓝领带说成绿的。[塞拉斯《经验主义与心灵哲学》第三节 §§14–16](<https://www.ditext.com/sellars/epm3.html#sec14>)写吉姆带他到室外查验。约翰起初说，领带在店里是绿的，现在变成蓝的了。吉姆提醒他，单把领带从一处拿到另一处，颜色不会改变。后来在店里，他压下说「绿」的冲动，依据先前的经验推断「这条领带是蓝的」。再过一阵，他才答「看起来是绿的，拿到外面去看看」。[shop](../PhilosophyLean/Brandom.lean#L1033) 给出一个日光下答对、换灯后答错的实例。[限制到日光的证明](Practice.lean#L74) 沿用原谓词，把适用域缩到日光情形，再用[店内实例](Practice.lean#L84) 检查其中既有肯定也有否定的回答。日光下逐项答对依然比通常可靠更强。

[第 107–108 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=119>)把「看起来是绿的」解释成表露原有的反应倾向，同时暂不承认领带是绿的。说这句话时约翰表露了倾向，若要断言自己有这种倾向，他还得承担一项关于自己的判断。[looksTwice](../PhilosophyLean/Brandom.lean#L1025) 把同一范围的承诺挡掉两遍，倾向不变，第二遍也没有再减去别的承诺。这给出了布兰顿解释「看起来」何以不能在同一范围上反复起作用的理由。

悬置到哪一步会改变一句话能拿来做什么。按第 109–110 页的区分，「那苹果是红的」既承认有苹果又承认它是红色的。「那苹果看起来红」仍承认有苹果。「看起来那里有个红苹果」连这里有苹果也可以暂不承认。[appleScopes](../PhilosophyLean/Brandom.lean#L1062) 列出两种说法分别会同哪项否认相冲突。若把本次发言的一切承诺都撤掉，[noFoundation](../PhilosophyLean/Brandom.lean#L1053) 中说话人固然不会因作出这些承诺而犯错，别人也无法从这些承诺出发作推论。这样取得的无误性同时抽掉了据以支持其他判断的内容。

[第 110 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=122>)又讨论了看起来红却说不准是哪种红的情形。苹果在每一种可能情形中都有某个确定色调，观察者信得过自己的辨别却可能只到红色为止。[genericLook](../PhilosophyLean/Brandom.lean#L1076) 给两种候选情形各配一种确定色调。两种都在红色之内，保留这两种可能时，就没有哪一个具体色调是能一并断定的。

依[第 105–109 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=117>)和[第三章第 126 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=138>)，掌握「看起来绿」依赖于掌握「绿」。约翰得会作那项可能出错的颜色判断，才谈得上在可疑的灯光下暂缓认可它。[learningOrderGap](../PhilosophyLean/Brandom.lean#L1089) 另取两张学习时间表，说明单举出约翰这种先学其一再学其二的经历，还推不出学习次序的通则。

[第 111–112 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=123>)讨论儿童怎样取得经验概念。两岁的孩子和五岁的孩子都能说「房子着火了」。大人听到后一个孩子这样说，可能就会问她看到了什么、接下来该怎么办。肯这样追问，是因为大人认为她已懂得拿什么作证，又得为哪些后果负责。

布兰顿在[第 113 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=125>)问，「对使用一个词的恰当前提和后果，要能分辨到什么程度，才算掌握了它所表达的概念？」他说塞拉斯在《经验主义与心灵哲学》里没有明答这个问题。他自己的解释要看同伴是否把发言当作承担了一项承诺。接着他举了银行签字的例子。十七岁的人可能比二十二岁的人更明白每月还款三十年意味着什么，只有后者的签字才在这种制度中算作承诺。[recognitionNotSkill](../PhilosophyLean/Brandom.lean#L1110) 由此说明，单按熟练程度划线，无法重现这种责任分配。

在[第 114–116 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=126>)，理论概念取得观察用法的次序恰好能从推论这一端讲起。[云室里的物理学家](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=127>)可以从弯钩形雾迹推断有 μ 子。若受过相应的训练，在适当的仪器条件下，他也能直接报告有 μ 子。受到质疑时，他还能退回到雾迹来辩护。辨认这种雾迹更可靠，所需的训练也少。这里须分清报告怎么得来，和报告受到质疑后怎么辩护。[trailAndParticle](../PhilosophyLean/Brandom.lean#L1148) 让两种报告在一组场合中有完全相同的命中记录。μ 子远比手指小，单说有弯钩形雾迹却推不出这样的大小判断。推论后果使我们能分清这两种报告的内容。

[章末第 117–119 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=129>)把这两条学习途径放在一起。就某一个概念，可以先能可靠辨别，也可以先会推论，再取得另一项能力。[localIndependence](../PhilosophyLean/Brandom.lean#L1131) 始终在别处保留一项两种能力都齐备的观察。布兰顿之所以在这里限制结论的范围，是因为交谈者至少得能对别人的话作出有概念内容的回应。[conversationalAnchor](../PhilosophyLean/Brandom.lean#L1162) 把这一步中所需的假定列出来。若这种回应有直接的、无须推论的入口，交谈中就已经有某些概念能这样使用。

## 反事实条件与推论的可撤销性

[第一章第 37–38 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=49>)引入牛顿力学，想说明牵涉规律的说法怎样参与形成经验概念。在布兰顿对康德的重述中，牛顿引入的力和质量靠定律规定彼此的关系。放弃 F = ma，就已经把这两个概念的意思多少改动了一些。[accelerationRule](../PhilosophyLean/Brandom.lean#L601) 刻意只取自然数，在质量相同且大于零、力相同、两次都服从该乘法式时，约去质量得加速度相同。这个算式说明承认这条规律便承认了哪一步推论。布兰顿对康德的解释还涉及学习一种经验概念时必须学会哪些推论。

[第三章第 127–129 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=139>)回到塞拉斯的〈现象主义〉。现象主义者若要把谈论物体的话译成谈论感觉经验的话，就连眼下没看见的东西也得译出来。眼前是弯曲的红色表面。说这是个苹果，还有同样鼓起的背面和白色的果肉，就涉及把它转过来或切开时会看到什么。[unseenSide](../PhilosophyLean/Brandom.lean#L1251) 让两份实际印象的记录完全一样，对未做的观察却给出不同结果。用感觉经验来说明苹果，已经要用到反事实条件句。布兰顿特别指出，采用这条解释路线的经验主义者也须承认模态词有可理解的内容。

塞拉斯着力追究的是这些条件句的前件。若只说「我仿佛把苹果转过来了」，梦里、幻觉里也能满足，未必接着出现应有的经验。若说「我真把苹果转过来了」，前件里就已经谈到苹果和实际动作。[antecedentStillNeeded](../PhilosophyLean/Brandom.lean#L1264) 让两种场合在事前记录上无从分辨。即使事后能凭经验说清看到了什么，单靠事前记录仍未必能挑出适用这条推论的场合。

布兰顿在[第一章第 82–85 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=94>)反过来用这段论证考察塞拉斯自己对科学图景的理解。若要在科学语言中找到最能实现日常概念各项作用的东西，得先说明这些作用。把日常描述一概换成待定项，剩下的形式结构有许多不同的实现。保留能鉴别它们的反事实条件，前件里又会用到日常描述，例如要认准发生某种改变的还是原来那只猫。

[第三章第 136–140 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=148>)借塞拉斯的晴空例分出两种推论。由天晴通常可以推到没有下雨。由布兰顿断言天晴，还可以推到布兰顿相信天晴。把「天晴」放进条件句的前件，第一步还能用，第二步所需的断言行为已经不在了。[embedding](../PhilosophyLean/Brandom.lean#L1289) 按诚实断言来构造这个例子，其中有一天天晴，布兰顿却没有这样相信。同样，断言「纯铜必然导电」是在认可从纯铜到导电的推论。要说明这句话说出了怎样的事实，仍得从铜和导电的关系讲起。

掌握一项实质推论，还要能判断改变哪些条件会影响它。[第三章第 142 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=154>)和[第四章第 162–163 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=174>)都用饥饿的母狮作例子。从饥饿推到近旁看得见、够得着的猎物有危险，今天碰上星期二，推论照旧。母狮刚中了麻醉镖，就该重新考虑。布兰顿容许判断者在列出的例子上都可能出错。他所要求的是，能在某些场合分辨哪些附带前提会损害推论、哪些无妨。

[第 164–166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=176>)顺着干燥火柴的例子追到信念的修订。按书中假设，火柴处在强磁场中，从划火柴推到点燃的理由便失效。再加一项「火柴在法拉第笼里」，这一步推论又恢复效力，如 [localDefeat](../PhilosophyLean/Brandom.lean#L1471) 所示。若此时不再确信有笼子，原来足以搁下的干扰便又要考虑。只在话里添上「除非有反例」，[circularProviso](../PhilosophyLean/Brandom.lean#L1578) 就能让任何推论通过检验。实践中需要的是，面对新取得或放弃的信念，能挑出哪些原有推论值得再查。第 166 页注 18 用句长限制把涉及的非复合句限在有限范围内。把每次加入一句话可能推翻哪些推论列出来，便能倒过来按每条推论列出哪些新前提可能使它失效。取后一份名单的补集，得到的就是实践者承认这条推论经得起哪些变化。

[第四章第 162 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=174>)特意给一项偶然的概括找出它能支持的反事实。口袋里的硬币恰好全是铜币，假如随手从中取一枚，取出的就会是铜币。但把手头的一枚银币先放进口袋，它的材质不会因此改变。[coinRange](../PhilosophyLean/Brandom.lean#L1418) 和 [scope_matters](../PhilosophyLean/Brandom.lean#L92) 把这两种假设分开。只在原范围里检验，确有前件成立的实例，推论也处处成立。扩大范围，便有了使前件真而后件假的实例。

[第 166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=178>)接着用不相容来表述后承。科达是狗，就必是哺乳动物。凡同科达是哺乳动物冲突的，也同它是狗冲突。[《在说与做之间》第五讲第 125 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=152>)用这一办法再看口袋里的钱。「这枚钱是银的」排斥它是铜的，却容得下它在我口袋里，因而足以挡住从「在我口袋里」到「是铜的」的必然后承。

[incompatibilityInclusion](../PhilosophyLean/Brandom.lean#L1495) 用情形集合来解释排斥。若容许任取情形谓词作检验，后件在各情形下是否成立也可判定，就能从排斥关系倒推前件的范围包含在后件的范围内。取后件的补集来试，便挑出了全部后件不成立的场合。[restrictedTests](../PhilosophyLean/Brandom.lean#L1603) 只容许拿一个同前后件都冲突的非空集合来试，一处前件真而后件假的场合就漏掉了。

## 《从经验主义到表达主义》中的规范词与模态词

[第四章第 170–172 页](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=182)又说到「那是红的」。说话人也就承认那块色样有颜色。若有人要求他说出辨色的根据，受检验的是他有没有资格承担关于红色的那项承诺。日常交谈中，人们已会这样对待彼此的发言。学会说「他承担了对 p 的承诺」「他有资格承担这项承诺」，便能把原来见于应答的态度明说出来。反过来，若已明说「他承担了对 p 的承诺」，在实践中也得把他当作承担了这一项的人。布兰顿用这两个方向说明新增规范语句在什么场合可用，用过以后又要怎样记分。

[commitment_without_entitlement](../PhilosophyLean/Brandom.lean#L113) 安排了一份极端记录，两个内容都承担了，两个都没取得资格。此时「若对第一项有资格，对第二项也有资格」成立，原因仅在于前提落空。[breakInWarrant](../PhilosophyLean/Brandom.lean#L1615) 则要求起点确有资格，终点没有，承诺沿整条链传下去。在资格能够逐项判定的条件下，链中必有一步，前一项有资格，后一项没有。把这一步找出来，就能回头核查，说话人为前一项所举的理由够不够他承接后一项。

[第五章第 184–186 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=196>)提到塞拉斯对物理必然性的两项主张。物理必然性属于概念必然性，具体的物理规律又得通过经验确立。若再承认一切概念必然性都能先天地确立，三者就合不到一起。[triad](../PhilosophyLean/Brandom.lean#L1684) 取至少一条必须凭经验确立的物理规律，它本身便是不能单凭先天根据确立的概念联系。按布兰顿的读法，塞拉斯放弃第三项。使用「铜」已有推论上的承诺，究竟有哪些后果，却还要靠探究才能弄清。

[第 195–198 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=207>)分开模态实在论的三项主张。有些模态断言为真。真的断言所说的内容就是事实。其中有些事实即使从未有过使用概念的生物也会成立。例如，只要把坩埚加热到足以熔铜，也就足以熔铝。布兰顿认为物理学给我们理由承认这种联系独立于人的出现。他在第 196 页诉诸许多定律的时间对称性，还引到诺特定理和能量守恒。

[第 197 页注 30](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=209>)另从「在人类出现前就已有光子」说起。把「『那时有光子』为真」改写成「那时『有光子』就已为真」，要用到真谓词与时态算子可以互换次序。[timeAndTruth](../PhilosophyLean/Brandom.lean#L1749) 在每个时刻采用「p 为真」与 p 等值的条件，便能说明有内容在当时为真，虽然当时没有任何人作出断言。

第三项还要比较两段不同的可能历史。单把时间对称简化为同一规律在每段历史中始终保持一个真值，[prehistoryGap](../PhilosophyLean/Brandom.lean#L1732) 就可以让规律在后来出现了概念使用者的历史中始终成立，在从来没有概念使用者的另一段历史中始终不成立。这个差别标出了诉诸物理学时要用到的判断。布兰顿认为，删去这种生物出现的事件，仍应保留有关的物理规律。

[第 210–214 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=222>)说明这些判断怎样接受经验检验。比如我们认定样本是纯铜，就承担了关于它的导电性的推论。一项正确描述应当承认的这些后果和排斥关系，得同样本实际能怎样、不能怎样相合。事实若有变化，判断也应能随之改变。探究中，判断某一样本是否纯铜、修订所用的概念和确立规律会互相牵动。正因为模态词明说了经验描述中已在运用的推论规则，检验描述的证据也能影响模态判断。

[第 215 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=227>)把这项主张概括为语用上的模态表达主义和语义上的模态实在论。前者说明用模态词在做什么，后者说明这样说陈述了什么事实。[modal_coexistence](../PhilosophyLean/Brandom.lean#L121) 只取这两种作用的相容性，设某个范围中的联系稳定，便能为一项用法同时赋予明说推论和描述这种联系的作用。

### 跨种类的同一与倾向性质

[第六章第 219–222 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=231>)区分两种跨种类的同一。给眼前这只幼猫取名 Paws，长大以后「幼猫」不再适用，Paws 仍是这只猫。「幼猫」和「猫」的适用条件有别，数有几只、认定是不是同一只，所用的标准却相同。鲍勃从匹兹堡飞到旧金山，次日飞回，按航程可算两名旅客，按人头只算一人。布兰顿问，同一个东西能否真属两个采用不同同一性标准的种类。他把这一类同一称作强的跨种类同一。

[第 222–224 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=234>)沿用吉巴德的设定。雕像 Goliath 和泥块 Lumpl 同时成形，后来一同烧毁。把泥块揉成球是一次反事实考察。那样做，泥块会留下来，雕像会毁掉。[statueAndClay](../PhilosophyLean/Brandom.lean#L2088) 分别记录实际的位置和在另一种处置下能否存续。用严格相等解释同一性，[divergent_persistence](../PhilosophyLean/Brandom.lean#L130) 从后一项差异即可推出两者不等。主张两者碰巧同一的一方，则得说明在「同一者具有相同性质」中，哪些性质可从一个名称下转到另一个名称下。

布兰顿在[第 226–228 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=238>)诉诸上一章的模态论点。只说这枚硬币是铜的，就已承诺在一定条件下把它加热到 1085 摄氏度会熔化，用锋利的金刚石划会留下痕迹。连「猫」也有这类后果。要求两个东西在通常的经验描述上不可分辨，已经要求它们在这些描述蕴含的倾向性质上不可分辨。布兰顿据此反对把区分雕像和泥块的存续条件一概排除在同一性检验之外，因而反对承认强的跨种类同一。

这里要留心「这些描述蕴含的」能涵盖多大范围。第 228 页注 14 说，对任一倾向谓词，都能构造出一个通常意义上非倾向的谓词，适用后者就足以适用前者。[footnoteFourteen](../PhilosophyLean/Brandom.lean#L2142) 给每个倾向谓词都配了这样的充分条件，仍有个别对象具备那种倾向却不满足对应条件。若能就每一个具有该倾向的对象找出它满足的一项充分描述，[pointwiseCover](../PhilosophyLean/Brandom.lean#L2160) 便可从普通描述的一致推出倾向判断的一致。注 15 还留下一种可能，按能否在同一者之间替换来划分含模态后果的谓词，论证区分有关种类的恰好都属不可替换的一类。

[第 234–235 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=246>)把这个结果用回塞拉斯。若把常识的显明图景中的对象与科学图景中的对象认作同一个，却又让两套种类词规定不同的存续条件，就得承担强的跨种类同一。布兰顿的取舍很明确。两条思路若在这里冲突，他主张保留塞拉斯对康德范畴的理解，其中就包括模态概念对经验描述和解释的作用。

## 三角性、点引号和表达式的功能

[第七章第 239–243 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=251>)从卡尔纳普对「三角性是一种属性」的改述谈起。若把它改述成「英语的 ‘triangular’ 是个谓词」，一个会谈三角形的德语使用者就得懂得某个英语词，才能断定改述后的话。塞拉斯改用说话人自己语言中的词作样本。[第 242 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=254>)给 triangular 加点引号，所得的 •triangular• 是个普通名词，德语 dreieckig 也可归入这一类。归类要看两种表达式在各自语言里怎样同知觉、行动和别的表达式相联系。再加定冠词形成 the •triangular•，就得到一个分配式单称词。这样可以借一个样本说及同类各项，避开另给某个抽象角色取名的做法。

为看清「同类各项」和「一个样本」的关系，[quotationTest](../PhilosophyLean/Brandom.lean#L2290) 固定一批角色检验，另许对类中各项作任意全称述谓。两个样本在角色检验下一致，恰好意味着对各自同类作的全称述谓全都一致。仍让谓词任取时，[distributedOrOne](../PhilosophyLean/Brandom.lean#L2421) 证明只查一个代表就够的条件是该类只有这一个成员。

塞拉斯的分配式单称词有更细的用法。[第 248–249 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=260>)说「狮子是黄褐色的」，毛色例外的狮子无损这个概括。说「兵不能参加王车易位」，根据却在棋规。即使棋盘上的兵碰巧全是木制的，木制也不因此成为兵的规定。点引号的情形近于后者。归入一类所凭的是规定这种用法的规范。[pawnRecord](../PhilosophyLean/Brandom.lean#L2405) 让两套规则在有记录的走法上完全吻合，到一步尚未走过的棋才分开。

[第 260–262 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=272>)用塞拉斯设想的 Jumblese 说明述谓怎样依附于命名和断言。用一种特定的字体写下 Gustav，就说了古斯塔夫是奥地利人。名字指人，写法说出这个人怎样。句中找不到一个写在名字旁边的谓词，因而也无从照英语由 triangular 造出 triangularity 的办法，给它造一个名词。

布兰顿在[第 263–266 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=275>)赞成从运用「三角的」的本领来说明人怎样学会使用「三角性」，也看重借名词化表达式给语词作功能分类的发现。从说话者正在作这种分类，到判定相应的单称词没有指称，还得说明语用分析怎样限制语义解释。[pragmaticGap](../PhilosophyLean/Brandom.lean#L2811) 固定普通名字的指称，要求角色相同的表达式在语法分类和对各对象的适用上相同。两种解释对所考察的每句话给出一样的真值，却只在一种解释里容许名词化表达式有所指。

[第 269–272 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=281>)再考察由语义到本体论的一步。「游泳」由动词而来，一次游泳却很像一件个别的事。即便某个动名词不能真正指称它，也还得考虑能否另给这件事一个名字。[gerundFork](../PhilosophyLean/Brandom.lean#L2924) 让两种解释都排除动名词作真名，只在一边容许可用的别名。[limitedBridge](../PhilosophyLean/Brandom.lean#L2911) 把推出某类东西不存在所需的一组前提列明。若这类东西实在就必有真正的单称词能指称它，任何可能的指称又都得靠跨语法范畴的名词化表达式，排除这些表达式作真名才会有相应的本体论后果。

[2026 年 5 月稿〈塞拉斯、康德与独立于心灵的世界的结构〉第 27–30 页](<https://sites.pitt.edu/~rbrandom/Texts/SKSMIW%2026-5-14%20d.pdf#page=27>)请读者设想一个只有德语使用者的世界。我们这里可以展示一个英语词。在那里，分配式单称词所指的是起相应作用的德语表达式的一次次实际使用。[absentEnglish](../PhilosophyLean/Brandom.lean#L2270) 用两个世界分开样本和用例，[german](arguments/Brandom.lean#L120) 把样本放在所谈世界以外。若所谈世界从来没有说话者，按这篇稿子对塞拉斯的解释，狭义世界里没有这样的用例。

较早的[《从经验主义到表达主义》第 244 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=256>)讨论相应的反事实判断，还容许算入仅仅可能的语言中的表达式类型。[第 269 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=281>)布兰顿已指出，这些类型在什么意义上属于狭义世界有待交代。[virtualLanguages](../PhilosophyLean/Brandom.lean#L2344) 试作一种解释。若分配式判断要求有实例，同一角色保障语法分类相同，又把可能的用例解释为可及世界中的实际用例，那么每个无人说话的世界都得有一个可及世界，在那里有人用过起该作用的表达式。

[2026 年稿第 28–30 页](<https://sites.pitt.edu/~rbrandom/Texts/SKSMIW%2026-5-14%20d.pdf#page=28>)用加速度说明塞拉斯怎样把科学实在论同康德的先验观念论结合起来。就理想的自然科学要承认什么而言，加速度有经验的实在性。就抽去一切话语实践后还会有什么而言，依上述对属性、关系和事实的解释，留在狭义世界里的是个体。说这些个体怎样相互关联，已经用到话语实践赋予的概念结构。在这个意义上，加速度又是先验地观念的。布兰顿在末页注 23 指回自己的旧作。他对剥去一切关于个体的事实之后还能否理解这样一个个体世界，早已表示怀疑。

## 同一指示对象上的相容与排斥

[《对象和属性的形而上学三论》第一篇第 IV 节](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=17>)用下标表示每一次说「现在」所指的时刻。「现在₁是夜」和「现在₂是昼」可以一同说得对。同一个「现在₁」既是夜又是昼，才遇到排斥。再试「这是三角的」「那是圆的」。后一个「那」若回指先前的「这」，把最初指示所把握的那一项保留下来，就有了同一单位，三角与圆的冲突才落实到这两句话上。一次指示不可重来，回指却能把当时所指带进新的判断。布兰顿从感性确定性中读出的这种可重复性，已经含有对象与属性的分工。

[triangle](arguments/Brandom.lean#L610) 先取一条极弱的条件。若能找到两个处处相斥的性质，分别适用于这两次指示所指到的单位，两个单位必有别。若给定不同单位，取各只适用于其中一个的谓词也就够了。这个逆推要另选谓词。指定三角与圆时，两个单位有别只说明可以一个是三角的、另一个是圆的。[第五节第 20–22 页](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=20>)把盐放进来。这块盐是白的，也是立方的，还有它的味道。在同一个「这里」，白色无碍于立方形。布兰顿据此读[黑格尔](Hegel.md)知觉章的「一」和「也」。物作为「一」，把互斥的性质分隔开来。作为「也」，让相容的多种性质在同一处并存。

## 相互承认、先例的重述与宽恕

[《信任的精神》导言](<https://sites.pitt.edu/~rbrandom/Courses/Hegel%20(2021)/Texts/ST%20Intro.pdf>)把整部工作称作对[黑格尔《精神现象学》](Hegel.md)的理性重构。布兰顿在[结语第 636 页](<https://sites.pitt.edu/~rbrandom/Courses/Hegel%20(2021)/Texts/ST%20Conclusion.pdf>)用自己的术语概括贯穿全书的三条思路。他用规定的否定来说明概念内容。一项规定排除什么，从中又能推出什么，决定了这项规定的内容。在实践上，行动者彼此承认，才有了承担责任、作出评判等规范地位。使概念内容同这些实践发生历史联系的是回忆。回过头重述先前的判断和行动，可以把实践中隐含的规范逐步表达出来。

[〈法律概念确定的黑格尔式模型〉第 33–36 页](<https://sites.pitt.edu/~rbrandom/Texts/A_Hegelian_Model_of_Legal_Concept_Determ.pdf#page=15>)以普通法的判决说明这种回忆。没有成文定义可查时，法官要找出哪些旧案管得着这一案，在哪些方面相像才重要。假定只要求过去判过的今天还照那样判。[precedent](arguments/Brandom.lean#L232) 造出两种连一项旧判都不改的判法，一种把新案列进去，一种把它留在外边。这两种分类都只记结果。法官举出理由时还得说明，为什么某些旧案算先例，怎样把它们同眼下的案子讲成依一个道理判下来的。后任在说明又一桩案子时，还要选择这次判决有什么地方值得承接。前判限制后判，后判也参与决定前判究竟立了怎样的先例。

这种重述还关系到行动过后谁来承当后果。[维也纳讲演第 106–108 页](<https://sites.pitt.edu/~rbrandom/Texts/Recollection_and_Recognition_Semantic_an.pdf#page=106>)把悲剧英雄连未曾预见的后果也认在自己名下，同现代行动者诉诸自己的意图来限定责任范围相比较。在彼此信任的承认关系中，布兰顿要保留行动者可以诉诸自己意图和知识的权利，同时让整件事情的后果都有人承担。能把责任范围扩到这么远，靠的是愿意宽恕的共同体成员也来分担责任。[《信任的精神》第 745–748 页](<https://sites.pitt.edu/~rbrandom/Courses/Hegel%20(2021)/Texts/ST%20Conclusion.pdf#page=110>)又把事后评价别人的人带进来。想宽恕别人的评判者也有了两项责任。他要参与补救造成的伤害，还得从当事人走过的路中辨出自己也愿承接的规范。布兰顿明说，许多情形下人甚至不知怎样开始后一项工作，有的事在反复想过以后仍显得不可宽恕。于是想宽恕别人的人也得承认自己做不到的地方。他对后人的信任里，包含了盼他们有办法修正自己这次重述的成分。

## 不相容语义学中的持续性与切规则

[《在说与做之间》第五讲第 122–124 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=149>)用驴和哺乳动物说明不相容在推论中的作用。凡同「是哺乳动物」冲突的性质，也都同「是驴」冲突。布兰顿想用这样一组相互排斥的关系来表示一句话的内容，进而说明引入逻辑语词以后，新句子的内容怎样取决于旧句子。

[技术附录一第 141–143 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=168>)从不融贯的判准开始。给一批句子，先说它们能不能合在一起。两批不相容，就是合起来不融贯。要看 X 能不能推出 p，就把凡是同 p 放在一起会冲突的东西逐一拿来，同 X 放在一起也得冲突。若结论处排了好几项，检验时须取同每一个候选单独相加都会冲突的那一批。第 141 页注 12 把改用这种右侧析取读法的工作特别归给合作者阿尔普·阿克尔。

[spread](arguments/Brandom.lean#L254) 说明为何两头都能添项。前提处添一句，先前查出的冲突须仍在。结论处添一句，须一一冲突的名单更长，有资格拿来试的东西反倒更少。[mixing](arguments/Brandom.lean#L261) 让第一段从 X 得到 p 或 Y 中某项，第二段从 U 加 p 得到 V 中某项。找一批东西，能逐个排斥 Y、V 两组。用第二段，知道给这批东西添上 U 就能排斥 p。还须记得，它原先排斥的 Y 中各项也继续排斥。现在用第一段，添上 U 的这批东西便与 X 冲突。整理次序，得到从 X 和 U 到 Y 或 V。这是切去中间一句，同时允许两段各带自己的前后背景。

上面两次保留已有冲突，牵涉持续性公理的适用范围。第 141 页的持续性公理明写 X、Y 有限，随后的文字则一般地说增添不能治好不融贯。第 142 页容许前提集无限，右侧有限，检验集取自幂集。第 142 页又说，X 推出空结论就等于 X 不融贯。右边没有候选句，所有检验集都可以拿来试，因而前半句是说把任意一批句子加到 X 上都会冲突。[空结论所需的条件](../notes/BrandomStudy.md#空结论与不融贯) 说明，这条等价若对所有 X 成立，已经要求不融贯在任意扩充下保持。用这个一般条件，上面两段证明都走得通。若只用公式所列的有限范围，即使原来的前提只有一句，新添一句也可能使推论失效。

为检验公理中「有限」的限制，给没有连接词的无限多原子句编号，从零开始。让含零的集都不融贯。再规定不含一而含有从二往上全部句子的集也不融贯。这后一项永远碰不到有限集，有限集间的扩充当然都照办。现在拿从三往上的全体来试。加二进去就冲突，加二再加一反倒不冲突了。这样，从二推出二本来成立，添上一作前提就失效了。[finiteCaveat](arguments/Brandom.lean#L293) 的前提和结论都是有限的，只有检验用的句子集是无限的。若坚持只在有限处给初始判准，还可另约定，任一集不融贯恰在其中有一批有限项已经不融贯。[witnessExtension](arguments/Brandom.lean#L314) 说明这个约定也够。只要求不融贯集含一个有限的不融贯部分还不够。[finiteWitnessAlone](../notes/checks/BrandomStudy.lean#L147) 只把有限且含零的集判作不融贯。每个都给得出见证，扩到无限集却失效。此处说的是同一个框架中的不融贯判准。附录三页 165 的紧致性另问可否找到框架。

[第 142 页 LI](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>)给出了「必然 p」添进去会冲突的条件。原来已经冲突，或还有一份同原来放在一起不冲突的材料，而由那份材料推不出 p。后一处的后承号上有斜划，漏看便会把结果倒过来。若从空前提就能推出 p，加什么材料也都能推出 p。若空前提还推不出，当前又未冲突，选空前提就已满足后一项。[collapseBox](arguments/Brandom.lean#L328) 据此在一般持续性下把条件缩成「原来已冲突，或 p 在该框架内并非有效」。[modalT](arguments/Brandom.lean#L353) 从必然 p 取出 p，[necessitate](arguments/Brandom.lean#L366) 则由无条件有效的 p 得到无条件有效的必然 p。这里要求 p 从空前提就能推出，正好保证找不到那份推不出 p 的相容材料。

## 可撤销的理由、不相容的对称性与弱化

[《逻辑的理由，理由的逻辑》](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf>)研究怎样用逻辑语汇明说一门语言中已有的理由关系。经验推断会因新增理由而撤销，两位作者 Ulf Hlobil 和 Robert B. Brandom 也要让此类推断的成败在引入逻辑语词后保留下来。[版权页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf#page=5>)标明初版为 2025 年。[布兰顿的普芬道夫讲座第 3 页](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=3>)注 1 列作 2024 年，正文称赫洛比尔为主要作者。[合著书自序第 xii 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf#page=13>)交代了具体分工。布兰顿主笔导言和第一、二章，赫洛比尔主笔第三至五章及跋，第六章合写。

[第一章第 46–52 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=18>)有个叫佩德罗的动物。接受它是驴，便没有资格否认它是哺乳动物。接受它是哺乳动物，还可以有资格否认它是驴，它说不定是水豚。两句话在接受和拒绝位置上的分工给了推论一个方向。按第 47–49 页采纳的西蒙内利的解释，接受前提若排除了拒绝结论的资格，就隐含了接受结论的承诺。若另一些前提排除了接受它的资格，又隐含了拒绝它的承诺。这里说「隐含」，两次都还没有实际表态。布兰顿由此重述哈曼的区分。推论关系能指出哪些资格不可能同时保有，碰到这两项承诺相冲突，仍须由当事人决定怎样修改自己的判断。

第 50 页把第二句话换成「佩德罗是水豚」。这回两项都是肯定，作者要进一步说明，承诺接受其中任何一句，都排除了接受另一句的资格。若承诺 A 就没资格承诺 B，又以已有相应承诺为有资格的条件，两项资格便不能同在。[asymmetry](arguments/Brandom.lean#L132) 给双方各一次有资格的机会，又给出已承担 B、没有 B 的资格却仍有 A 的资格的状态。这便堵住了单从没有共同资格到反向排斥的一步。

[第 51 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=23>)接着用西蒙内利讨论的撤回再重说来试。先说 A 后说 B 遭到反对，收回 A，留下 B，随即再说 A。若此时只能拿留下来的 B 反对刚说的 A，要在第二次发言中也指出原先的冲突，[reassertion](arguments/Brandom.lean#L146) 给出的条件是另有从 B 到 A 的排斥。布兰顿在[第 52 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=24>)把论证推到整套承诺上。他认为，两人现在承担的完全一样，便不该因取得的次序不同而一人越界、另一人合格。他据此要求排斥对称。两种检查在这里有不同的后果。[reconsider](arguments/Brandom.lean#L199) 每次重查全部承诺，只用原方向就能在两种次序下都查出 B 那一端有问题。若要求的是对整套承诺作同一裁决，这样已足够。若还要求用 B 说明刚重说的 A 本身没有资格，才须补上反向排斥。

[第二章第 79–80 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=25>)从鸟会飞的常规推断走到一个一般结果。由崔弟是鸟，通常可推得它会飞。添上它是企鹅，这一步便失效。西蒙内利还给了累积传递失败的例子。单凭是鸟，推不出崔弟不是企鹅。把刚才推得的「它会飞」也列为前提，同「它是鸟」合用，就能推出它不是企鹅。明说刚才的结论，改变了下次可用的推论。

第 79 页还引了赫洛比尔的论证，说明引入一种能明说推论的条件句以后，累积传递对可撤销的推论有什么影响。把「由 Γ 可得 A」写作 Γ ∼ A。下文的箭头是所研究语言的条件式。要求 Γ ∼ (B → A) 和 Γ 加上 B 后可得 A 两边通用。再准许一项已列在前提里的话总可以取出。

现在已有 Γ ∼ A。在 Γ、A、B 中取出 A，按上述双向规则可得 Γ、A ∼ (B → A)。若再许无条件使用累积传递，就可拿 Γ ∼ A 去掉后一次用的 A，得到 Γ ∼ (B → A)。把 B 放回前提，得到 Γ、B ∼ A。因 B 随便取，原来的推断就永远不怕多添一句了。[weakening](arguments/Brandom.lean#L166) 逐步复原这段引自赫洛比尔的推演。[definiteCost](arguments/Brandom.lean#L174) 则保住一条遇到新增前提确实失败的推论，又保留前两项要求，于是累积传递不能在各处通用。这里一次添一句。若要一次添无穷多句，还缺少从有限步到那一步的条件。

[第三章第 114–115 页事实 3](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=12>)指出，按演算 NMMS 扩充旧语言以后，只含旧句子的推论仍然照原来那样成立或失败。新引入的条件句则可以双向换写。这让「崔弟是鸟」仍能推出「崔弟会飞」，添上「崔弟是企鹅」仍能阻断这一步，也就说明了给累积传递加上限制的用意。

[第四章第 178–179 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=21>)换用事态来做，把能使前提真的事态和能使结论假的事态合起来，问这样合成的事态是否都不可能。倘若可能事态的每个部分也都可能，一项已经不可能的事态再怎么添也不可能，刚才的弱化规则就会回来。[第 201 页命题 53](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=44>)反过来还须能单独挑出某一事态做检验。[downward](arguments/Brandom.lean#L207) 让任意单点都可用，复原了这一步所需的集合推理。原书援引[第 177 页假设 39](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=20>)，为整体和所取的部分各配一句话，让它们分别成为那两句话唯一的使真事态。把任意集合都交给逻辑使用，省去的正是这个表达能力问题。

[第五章第 213–215 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=4>)把能使一项候选推论成立的所有附加背景收集起来，称作它的反事实稳定范围（range of subjunctive robustness）。每份背景都列明另添哪些前提、哪些结论。把一句话单放在前提一边和单放在结论一边，各有一份这样的范围，分别规定它在两处的推论角色。两个候选在每一对添加下都同成同败，先共同改动一次，再试以后各种添加，依然同成同败。[transport](arguments/Brandom.lean#L184) 只需把先后添的两批并起来，一次送回原检验。保住这种对应，容得下原先各自的成败改变。

## 佩德罗例中的前提替换和结论替换

[2025 年普芬道夫讲座页 97 注 50](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>)给了一套看方向的办法。令甲为「佩德罗是驴」，乙为「佩德罗是哺乳动物」。除直接检验甲推出乙，还可到其他好推论中去试。以前提甲替换乙，或以结论乙替换甲，分别考察能否保住原推论。在每句都能推出自身、又有刚才那种合并背景的切时，[roles](arguments/Brandom.lean#L388) 证明三种检验所得相同。由直接推论走向替换，拿它在相应的位置切一次。反向从乙得乙换前提，或从甲得甲换结论。

核对[第 73 页提纲](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=73>)要留意，那里印的两处范围包含与后来这番说明方向相反，前提处展示的推移也从已有甲的推论走向已有乙的推论。依[合著书第五章页 213](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=4>)的定义，能让一项推论成立的附加背景越多，它的范围越大。要拿甲替乙作前提，得把乙当前提时所有能成功的场合包含在甲当前提时的场合里。结论处反过来。[pedro](arguments/Brandom.lean#L419) 只考虑佩德罗是驴或者是别的哺乳动物这两种情况。由驴得驴，若把前提换成哺乳动物，就被后一种情况挡住。由哺乳动物得哺乳动物，若把结论换成驴，也一样。

第 97 页首段又说，若第一项的范围是第二项范围的真子集，就能拿第一项替换第二项。这句话也把方向倒过来。依范围的定义，第一项能成功的场合更少，能保住原推论的换法是拿第二项替换第一项。下文依同页的佩德罗例、注 50 及[赫洛比尔第 278 页注 16](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=69>)的推导来理解替换。

严格至宽容后承（ST）不普遍许可上述切规则。给高、中、低三值，约定前提全高时至少得有一个结论不低。甲到乙只要甲高时乙不低。若须把作前提的乙换成甲，一切本来因乙不高而通过的场合也得保住，因而要甲高时乙也高。要把作结论的甲换成乙，须在甲不低时乙也不低。[three](arguments/Brandom.lean#L461) 用空余项和任意附加项分别证明这两个条件既不能少也已经够用。[gap](arguments/Brandom.lean#L496) 从高到中再从中到低，两段内部后承都通过，高却不能直接到低。第一段前提替换失败，第二段结论替换失败。

前一种替换要求保持高值，同 K3 的检验合拍。后一种要求保持非低值，同 LP 的检验合拍。上面只算了一份赋值。[命题 95](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=34>)还要在所有锥形模型间往返，涉及一组句子的角色怎样合起来。赫洛比尔指出，若进一步要求模型保留特定的实质推论关系，就可能容许更多替换。

[讲座第 73 页](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=73>)说 LP 不守不矛盾。强克莱尼表中若甲取中，非甲也取中，二者都在 LP 指定的值内，从二者却不能推出一个低值结论。但把不矛盾写成单独的公式 ¬(甲 ∧ ¬甲)，无论甲取何值，公式总取非低。[noncontradiction](arguments/Brandom.lean#L522) 逐值核对。

[书中第 244 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=35>)把一种从矛盾推出任意结论的原则写成结论位置的删除规则。若从 Γ 能得「甲且非甲」或 Δ 中某项，就允许删去「甲且非甲」，只留下 Δ。照前面一份赋值来试，取甲为中值，Γ 和 Δ 都空着，「甲且非甲」取中，原序列通过，删后却不通过。[删除规则的检验](../notes/BrandomStudy.md#从序列里删去哪一项) 说明，总能删去一项结论，须那项结论取低值。按强克莱尼表，「甲且非甲」取低，恰在甲取低或高。这又恰好是甲能从上一步结论转作下一步前提而普遍许可切的条件。[cutAndDeletion](../notes/checks/BrandomStudy.lean#L218) 在这份赋值上复原了该页所论删除同切的关系。

## 话语活动与事态中的概念内容

[第六章第 6.2 节，第 290–291 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%206.pdf#page=10>)提出双模态的概念实在论。两位作者把概念内容理解为某一项在理由关系中的作用。一种形式体现于话语活动中，排斥是规范性的，表现为不能对两项承诺同时有资格。体现于世界中的事态时，排斥关乎两种事态能否同时成为现实。自然规律和真的虚拟条件句所表达的必然后承和相对不可能性也属于客观世界。就这个意义而言，实在本身具有概念结构。第 291 页还引[斯宾诺莎《伦理学》第二部命题七](Spinoza.md)，把观念与事物的次序和联系相同，读作同一种形式可以有这两种体现。[第 292–293 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%206.pdf#page=12>)说得更具体。同一句话所表达的内容，在话语活动中可以被接受或拒绝，在事态中则可以被使真或使假。

把这一主张同第四章的弱化论证合读，可以看出这种对应对事态的要求。若把可能性向一切部分传递，已不可能的事态便无从靠增加别的事态变得可能。经验推论却能因添加新前提而撤销，事态一侧也须有足够细的结构来容纳这种变化。
