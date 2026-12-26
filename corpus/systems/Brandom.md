# 布兰顿　断言、推论与概念内容的社会实践

[《从经验主义到表达主义》作者校样](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf) · [第七章的点引号检验](../READINGS.md#c48) · [逐项对读与反例](parallel/Brandom.md)

检察官说，辩护律师相信一个说谎成性的人是可信的证人。律师抗议这种转述。他相信的是刚才作证的那位是可信的证人。检察官回答，自己提出的证据已足以让大家信服，刚才作证的那位说谎成性。

[《使之明晰》第八章第 505–506 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=241>)把这一转述分成辩方承担的判断和检方自己使用的描述。检察官依自己的证据认定证人惯于说谎，归给辩方的只是相信这位证人可信。这样，双方可以围绕同一证人的品行展开争执。第三章还考察听者援引发言人的话作理由，遭遇质疑时转请原发言人答辩。这些分工让布兰顿能从断言的使用说明说话人承担了怎样的内容，再由相互归属信念的方式说明他们如何谈论同一对象。

## 可断言性与规范带来的表达自由

[早期文集自序及目录](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=3>)把博士论文中的真理论文、对斯宾诺莎和莱布尼茨的解释、对海德格尔器具世界的研究放回各自的写作场合。在[1976 年的〈真与可断言性〉](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=2>)里，布兰顿问，若想从简单句出发说明复合句在什么条件下可断言，研究真值条件能帮什么忙？即使引进一层集合做真值条件能完成计算，也有不同的集合选法能完成同一任务。[第 149 页](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=14>)留下的疑问是，这样用到的技术手段能说明日常说话中“真”字的哪些用法。后来《使之明晰》又会从“那位警察说的都是真的”着手。一个个删掉真谓词的办法要先等人把警察的话一一开列，原来那句话却容许不知道他说过哪几句的人也表态。

[第 142–143 页](<https://sites.pitt.edu/~rbrandom/Texts/Truth_and_Assertibility.pdf#page=7>)比较“我将和简结婚”和“我预见自己将和简结婚”。作者特意把“预见”放得很宽，凡足以给我理由说出头一句的，也足以给我理由说出第二句。接着把它们逐一放在“如果……我将不再是单身汉”里。婚姻使单身生活告终。要由我有此预见就推得那件事，还得专问我预见得准不准。即使同意最初配给两句的可断言条件相同，在这里也不愿两句一起换。

用 a 记给定一句话在哪些场合可断言，f 记装进同一个前件位置。若 a(x) 与 a(y) 相同，a(f(x)) 却和 a(f(y)) 不同，就无法只由原句的可断言条件算出复合句的可断言条件。再添一项 b，若两项已够，b 在原来的两句上一定不同。[foresee](arguments/Brandom.lean#L532) 只证明这项必要性。照文中 F4 和 F5，理论还得分别交代怎样算出复合句的 a、怎样算出复合句的 b。由一次替换失败，离认定只有一种辅助条件能做完这两项工作还远。

[〈规范所给的自由和约束〉第 193–194 页](<https://sites.pitt.edu/~rbrandom/Texts/Freedom%20and%20Constraint%20by%20Norms.pdf#page=8>)由学习语言说明表达自由。掌握语句构造和推论的规范以后，说话者须接受用词、推理是否得当的评判，也能有条理地说出教师未曾想过的事，打算去做还没人做过的事。若只统计原来准许的动作中有多少受到禁止，就会漏掉这些借着规范才成为可能的表达和行动。

[对《存在与时间》的读法第二、三节](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=115>)把如何待一件东西看作识得它做什么用的一部分。他引海德格尔谈汽车的转向箭头。识得这个信号，表现在看见来车打出信号会让路或停下。它的意义牵连着车、人和其他用具的用途。到[第四节第 404–405 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=129>)，说出关于这件东西的判断，又使别人能接着推论、要求根据。布兰顿据此解释，怎样从日常使用的器具认出一个具有可查验的属性的对象。

同一时期也有一个范围小得多的逻辑问题。[雷舍尔与布兰顿合著《不一致的逻辑》§§4–5](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=20>)考察把两个世界叠在一起，一个命题在其中任一世界成立就在叠加中成立。取一个下雨、一个没下雨的世界。叠加中“下雨”和“没下雨”各有着落，没有哪个成分世界同时支持“下雨且没下雨”。[superposition](arguments/Brandom.lean#L7) 先在各个成分内算合取和否定，再查有没有成分支持整个句子。两项分开有支持，合起来未必有，随便一个恒假句也不会因此有支持。这解释了为何[第 18–19 页](<https://sites.pitt.edu/~rbrandom/Texts/The%20Logic%20of%20Inconsistency.%20A%20Study%20in%20Non-Standard%20Possible-World%20Semantics%20and%20Ontology%20by%20Nicholas%20Rescher,%20Robert%20Brandom.pdf#page=28>)把合取引入分成三条。两人保留从两个前提推出合取的演绎规则，也保留由两个定理得到合取定理的规则。失效的是由「在这个世界里 p 成立」和「在这个世界里 q 成立」断定「在这个世界里 p 且 q 成立」。后面谈两个发言者互相反驳时，双方还在评定各自哪些承诺有资格保留。叠加运算本身没有这种分工。

## 早期两篇哲学史论文里的表象

斯宾诺莎[第 32 信](<https://la.wikisource.org/wiki/Epistolae_(Benedictus_de_Spinoza)>)的小虫看得清血中微粒的碰撞。若血液以外没有别的物体相互影响，微粒怎样配成整体，说明起来就同实际情形不同。布兰顿在[〈斯宾诺莎《伦理学》中观念的充足性与个体化〉页 153–155](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=69>)格外在意一个困难。只凭已经观察到的运动，怎么分清哪些调整出于各部分须适合在同一整体中，哪些还受更大整体里其他物体的控制？这同问究竟是哪一些部分一起构成一个能维持自己的个体有关。他试着把第三种知识说成一条反过来走的路，先知道较大整体的本性，才好判定部分究竟怎样合成较小的整体。把这些关系移到思维属性下，他才进一步讨论心灵在多大程度上能自己作为其变动的充足原因。这个下降次序是论文给的解释。信里小虫那一段单独支持不了全部步骤，可对照[斯宾诺莎章](Spinoza.md)的个体定义、共同概念和比例数例。

[〈莱布尼茨与知觉的程度〉页 464、468–470](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=96>)先给一种知觉记下能据之辨出什么。两种知觉都很丰富，其中一项却可能包含另一项没有的细节。要说后一知觉承接前一知觉，使我意识到它，布兰顿要求早先可辨出的内容在后来还保住，或有了更精细的规定。并且后来这一知觉得由前一知觉依这个单子的法则产生。我今天看桌子所得的知觉，即便同你昨天看桌子所得的知觉内容完全相同，也不会因此成为我对你那次经验的记忆。

[repeated](arguments/Brandom.lean#L629) 将一种有来历却丢了内容的情形和一种内容一致却无此来历的情形排在一起。[carried](arguments/Brandom.lean#L623) 把产生暂限为直接产生。依这个限制，两次承接只保证首尾的内容包含。布兰顿在[原刊第 469 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=101>)明说「产生」可以传递。后来的知觉即使隔了好几代才把先前的内容重新表达出来，仍可由先前的知觉产生。这就容许我事后想起当时并未注意的事。[补证中的例子](../notes/BrandomStudy.md#当时没有注意到的事) 让起初能辨出的一项细节在中间各代都辨不出，到末一代才重现。第 470 页又区分了对自己身体有极丰富的知觉和对它特别留神。前者问每次知觉能表出多少，后者还须查随后的知觉怎样发展。在[莱布尼茨本人谈海浪声](Leibniz.md)的地方，找得到许多细微知觉未引人注意的理由。把意识到知觉一般地解成上面的产生与包含，仍是布兰顿的重构。

## 规范的应用与实质推论

[《使之明晰》第一章第 18–29 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=42>)从人们实际怎样区别做对和做错入手。让一条明文规则替每次应用作主，还可以追问把这句话用在这件事上的做法怎样算对。再写下一条解释，下一次仍须会用。若把眼光移到人一向怎么做，以往那些做法又符合好多种规律。下一次他大可继续符合其中一种，同时犯错。书中处理这两头困难的办法是连同改正、应答、默认、责难一道看。人能用这些举动表示他把某种做法算作合适。连他的这个评定也能受到评定。说话人对一项要求采取的态度同他所处的地位因而可以错开。

[第二章第 98 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=122>)由匹兹堡在费城以西推得费城在匹兹堡以东。东、西的意思就在这样的推移中显出来。称推论为“实质的”，说的是把这对词换掉，单凭留下来的逻辑形式未必还能走这一步。说话人也许从未说过“若一城在另一城以西，后一城就在前城以东”。给他补上这一句，仍须解释他凭什么接受它，以及学会条件式以前怎样已经能用好方向词。把原来走的那一步做成一句能赞成也能驳斥的话，倒能说明引进条件式的一项用途。

[《阐明理由》第 63–66 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Brandom%20Articulating%20Reasons%20An%20Introduction%20to%20Inferentialism.pdf#page=73>)分别看一个说法的应用场合和应用后果。只有前一头，精于分辨的装置也能算懂得概念。只有后一头，就说不清什么样的经历、理由使人有权这样开口。还有从场合到后果的这一步本身。[第 69–71 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Brandom%20Articulating%20Reasons%20An%20Introduction%20to%20Inferentialism.pdf#page=79>)引达米特论贬称 Boche。依这段话的约定，适用条件是有德国国籍，用了这个词便说他野蛮，比其他欧洲人更容易做出残忍的事。布兰顿接着解释，若说世上没有一个 Boche，就连有德国人也否认了。若先这样称呼别人，接着否认他残暴，又同自己刚承担的后果相抵触。在这种用法下，不肯认这一步推论就只好拒用这个词。把一步推论摆出来供人评论，才有可能从会用一个概念走到有理由改动、甚至放弃这个概念。布兰顿还提醒人留意，若只说新词带来了旧词之间原来没有的推论，科学发现带来的新概念也会有这一点。该审查的是具体添进来的联系。

[〈推论、表达与归纳〉页 275–277](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=20>)还有一层容易删掉的区别。若加进一套逻辑词原为说清已有推理，加完却能推出原先只用旧词无法推出的结论，就得查它有没有改换题目。若一个新词可在一些根据下应用，而用过它就可再得一些后果，它至少搭出了从这些根据到这些后果的路。[novel](arguments/Brandom.lean#L548) 对最简单的一进一出作检查。要让旧词间的直接推移一点也不变，每对这样连起来的句子都得在旧表里找得到。

可经验概念的变动常常正要人走新路。温度有了新测法，读出某个数值又有新的可检后果。从新测法到新后果的联系，可以使原先未获认可的实质推论得到根据。作者在同页还举带贬损的族称。从某人的出身直接给他的品性下判语，问题在于人拿什么来为这一步辩护。单说它添了从前没有的推论，尚不能解释为什么我们肯改进温度测量，却要拒绝这条从出身到品性的过渡。[篇末页 281–283](<https://sites.pitt.edu/~rbrandom/Texts/Inference%20Expression%20and%20Induction.pdf#page=26>)把归纳也带回这里。把金属受热膨胀称作规律，就要把这种联系用于未曾实际发生的情形。这是运用「规律」概念的后果。归纳的证成还牵涉这概念的适用条件，须交代哪些已观察到的实例使我们有资格承担这一后果。布兰顿照此重述塞拉斯的办法，把运用规律的推论也放回我们反省和修订经验概念的过程。

## 断言的援用与资格的传递

[第三章第 169–178 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=193>)讨论一项断言在听众中能起什么作用。说话人自己承担了一项承诺，也准许别人拿他的话再作断言、作推论。别人当真照这样用，遇上质疑，可以转请他说出根据。他须能负责的这一面同他有权让别人依靠的那一面，在同一个举动中合起来。听众是否真的相信，还另当别论。

别人还能记下说话人自己没注意到的后果。[第 186、194 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=210>)说到记分。若你说匹兹堡在费城以西，即使你没有接着说费城在匹兹堡以东，我也可以把后一项承诺记在你名下。[derivativeChallenge](../PhilosophyLean/Brandom.lean#L203) 给每一步添了守住承诺的条件，且规定凡所承担都得负责，才把末一项也列入可问责之列。[第 168–169 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=192>)另举干燥、制作良好的火柴。若无相反证据，凭这两点有理由说一划就会着。可火柴的温度也许低到摩擦不足以使它点燃。承认它干燥、制作良好，还没有像承认那两座城的位置那样，连结论也一道承担下来。

[第 166 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=190>)从愿意施加制裁说起，解释在实践中把承诺或资格归给别人是什么意思。在较复杂的实践中，作出这种反应本身是否合宜、我有没有资格这样做，也成了问题。[麦克法兰在〈实用主义与推论主义〉第 20–21 页](<https://johnmacfarlane.net/pragmatism-inferentialism.pdf#page=20>)试着据此解释我怎样把对 p 的承诺归给甲。依他的重述，我把对 p 的承诺归给甲，就是自认在甲无资格承担这项承诺时有资格制裁他。施加制裁的资格可以用行动上的许可来说明。但要判断这种许可是否适用，我仍须能认定甲有没有资格承担对 p 的承诺。[麦克法兰章](MacFarlane.md)讨论了说明这种认定时可能出现的循环。

甲以为乙报出的布料颜色有根据。丙愿意照乙所说重说一遍。依甲的判断，丙以为乙正隔着有色玻璃看布料，甲自己却认为玻璃无色。[第 192 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>)指出，即使甲没把任何与这种颜色相冲突的主张记在丙名下，丙对窗玻璃的判断仍会妨碍他援引乙。依甲的看法，丙认下的观察条件恰好同他要依靠的那项辨色条件冲突。甲可以一面说丙把玻璃弄错了，一面认为丙不能沿这条路给自己的断言作保。[window](arguments/Brandom.lean#L68) 将依赖的观察条件列进来，再拿掉一次，两次答复恰好不同。[obstruction](arguments/Brandom.lean#L42) 则说明，已经承认原报告有资格、听者的承诺同报告本身相容，只检查这条指定途径时，若受阻，能回查出哪一个必需的根据同归给听者的哪一项承诺相冲突。丙亲自去看，仍可能有自己的根据。

[第 176–178 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=200>)还处理一项比找出乙更难的疑问。每一次辩护若都得援引别人的话或另一项判断，资格最初从哪儿来？[provenance](arguments/Brandom.lean#L86) 让每一份有限的转授权记录最后都能追到一个起点。这是记录的造法所保证的，尚未替起点取得资格。书中的应答落在质疑上。许多承诺在没有合格的质疑之前本来就算有资格。若有人恰好有根据指出窗玻璃着了色，原来的担保就不能照旧通行。这时才轮到报告者为这件事答辩。连怀疑也有时要能交代缘故。能暂时充当起点的东西于是随场合而变。

[第四章第 202 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=226>)追问我说“你知道这件事”究竟做了什么。把那一信念归给你，把有资格如此相信也归给你，我还得自己承认事情如此。这最后一步从谈你的态度转到了对事情表态。[twoAssessors](arguments/Brandom.lean#L22) 先设第一位评定人作了知识归属，第二位又同他一样把承诺和资格归给报告者。这时第二位是否也说报告者知道，就看他自己承不承接报告的内容。两位评定人即使作出相同归属，报告是否为真仍须查验。

[1983 年〈断言〉第 642 页](<https://sites.pitt.edu/~rbrandom/Texts/Asserting.pdf#page=7>)说明了听者在什么条件下可以转请原发言人答辩。断言尚未受到质疑，或质疑已得到适当答复时，旁人可以据此再作同一断言，也可以断言它的直接后果。若旁人据此重申原话，遇到质疑，可以把答辩责任转回原发言人。[麦克法兰](MacFarlane.md)在[律师签约例的结尾](<https://johnmacfarlane.net/assertion.pdf#page=22>)提出，律师答应为委托人的清白辩护，或许正缺少断言所给的这项许可。

[同文第 643 页](<https://sites.pitt.edu/~rbrandom/Texts/Asserting.pdf#page=8>)还谈到一些不附带通常辩护承诺的断言（bare assertions）。有时发言人的特殊身份使要求他辩护被视为不合宜。也有发言人明说自己的主张无从证成，仍坚持这样断言。[第 647 页](<https://sites.pitt.edu/~rbrandom/Texts/Asserting.pdf#page=12>)说，这类断言只起到准许听者把它用作推论前提的作用。这种许可之所以还有意义，靠的是听者自己也作断言、作推论，通常得为自己的判断提供根据。

## 收回断言与连带的承诺

[《使之明晰》第三章第 192–193 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>)在有色玻璃窗之后，接着考察收回一项承诺。询问是否承认一项主张、质疑这项主张、收回这项主张，都可以围绕同一个 p 展开。三者怎样改变记分却很不同。甲请乙表明是否主张 p，单是这么问，在这个模型里还不改变任何人的承诺或资格。丙拿一项自己至少初步有资格作出的断言来质疑乙，甲若认为质疑成立，就要暂缓把主张 p 的资格归给乙。依甲看，要等乙自己给出理由，或转请原发言人答辩，成功守住了这项资格，别人才又能凭乙的话为 p 作保。质疑使人暂缓承认乙的资格，乙原来承担的那一项仍在。

若丙的质疑本身是一项同 p 冲突的断言，乙和丙后来也许都能举出理由，各自守住资格。甲可以如此评定他们，却不会认为同一位听者可以同时从两人那里承接彼此冲突的两项资格。若乙成功地收回 p，甲就得从乙名下划去这项承诺，原先只因它而暂不承认的资格也要恢复。

甲要知道能否划去这一项，还得看乙是怎样承担 p 的。乙可以亲口说出 p，也可以只说了 q，而依甲所认可的推论，承担 q 就连带承担 p。布兰顿说，在后一种情形下，收回 p 也就间接地收回了 q。乙若坚持 q，甲便不能算他已经收回 p。拿[第 194 页的方位例](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=218>)来试。乙说匹兹堡在费城以西。现在他表示不再主张费城在匹兹堡以东，又坚持原话。甲即使相信乙确实无意再说后一句，也还有理由把它记在乙名下。

[第 189–191 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=213>)还容许一项承诺同别的前提合在一起才有某个后果。我们给两座城之间加上哈里斯堡，试着把撤回的例子多走一步。乙还承认费城在哈里斯堡以东，哈里斯堡又在匹兹堡以东。设乙把原先直接比较两座城的两句话全收了回去。只要保留后两句，依东西方位的传递关系，他仍然承担费城在匹兹堡以东。后两句中，单留哪句都行，两句却不能都留下。

[cityTest](../notes/checks/BrandomStudy.lean#L96) 只给这个结论保留上述三条来路。[撤回条件的证明](../notes/BrandomStudy.md#撤回时哪些话能留下) 把做法说得一般些。先列全哪些前提合用足以使乙承担这项结论，约定每套前提的效力不随其余前提的去留改变。只要有一套还能凑齐，收回就没有成功。要成功，每套中至少得撤掉一项。书里单独的 q 已经足够，因而非撤它不可。换到两段方位合用的例子，甲知道乙还得改口，却无从单凭这个结论替他选定改哪一句。

布兰顿在[第 195–197 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=219>)引丹尼特说明这一区别如何影响信念归属。按乙诚心愿说的话归给他信念，乙既不肯承认费城在匹兹堡以东，就不该归给他这一信念。依理性来解释他的行动，又须算他相信自己所信之事的后果。丹尼特让同一个「信念」概念受这两种要求约束。布兰顿建议改用「信念承诺」一语，把本人承认的和随之承担的都记在内，且保留各自的来历。乙仍然承担 p，同时拒绝承认 p，两项都说得通。到了[第八章第 506–507 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=242>)，连推论中同用的前提也要查来历。称证人惯于说谎，检察官用的是他自己愿作保的那项认定。要说明辩方自己认了什么，就得看在检察官看来，辩方也承认哪些前提。

## 可靠的辨认与事后的辩护

[〈可靠论的洞见和盲点〉页 4–6](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=4>)写到按性别分拣初孵雏鸡的熟练工。她说不清所据的细节，旁人根据分拣成绩已信得过她。就算不用她先说出一条推论，也要分开手往哪个筐里放、觉得自己就想这样答、当真把这是公鸡认作一项可以坚持的判断。若她相信自己分得准，这一信念连同眼下的反应就能为刚才的判断提供事后的理由。若她还不知道自己已经学会，又不相信自己分得准，仍真诚地认定手里这只是雄雏，布兰顿承认，在这种特殊情形下她也可能知道。把这种情况推广到谁都从不给理由、也从不把自己或旁人看作可靠，就有困难。若把她的报告当成关于雏鸡性别的可靠指示，旁人已经肯从她怎样判断推到这只鸡是什么性别。这样一条推论，已经给了旁人一个理由。

[同文页 9–13](<https://sites.pitt.edu/~rbrandom/Texts/Insights%20and%20Blindspots%20of%20Reliabilism.pdf#page=9>)取戈德曼的谷仓布景。眼前是真谷仓。单看眼前这一座，看见这样就说是谷仓，恰好一次全对。把范围放到这个县，真谷仓只有眼前这一座，另有九百九十九处仿造的门面，便不可靠。全州真谷仓占压倒多数，又可靠。若全国许多别州满是布景，再改判一次。判定可靠性的比率即使固定，取样范围改变也会使结论反复变动。[barns](arguments/Brandom.lean#L560) 另造一族例子，让真例至少为假例的 k 倍才通过。取任一正整数 k，先一真零假，再一真两假，再增到 2k 真两假，最后再添一假。四批一层包一层，眼前那座从未移走，判定仍按刚才的次序翻转。

布兰顿把“在这个县”“在这个州”放回归属知识的人自己会用的附加前提里。他可以说某人如此报告、且在这个州时，通常就可以推出眼前有谷仓。知道他恰在造布景的县里，这一步就要重审。几个地点描述都真。加进去的是不同的伴随理由。这里既给本人暂时说不出的根据留了位置，又得承认何种推理足以担保报告取决于评判人眼下愿意承受的检验。

## 从物与从言的归属、替代和回指

回到那位证人。若检察官说“对于这个我认作惯于说谎的人，辩方相信他是可信证人”，哪部分由检察官提供就清楚多了。布兰顿用从物和从言的区分来标这一界线。归属者可以把自己承担的同一认定用在从物的指述里。移到从言的部分，就要问被归属者依自己的说法认了什么。[counsel](arguments/Brandom.lean#L96) 特设辩护人从不相信自己列作惯于说谎的人，这仍与检察官的从物归属相容。若两人用同一办法划出惯于说谎者，就造不出这个例子。这里记录了两套分类，信念内部更细的描述方式还未进入公式。

[第六章第 371–372 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=107>)把“富兰克林走了路”里的名字换成美国的第一位邮政总长。接着换成「双焦眼镜的发明者」。一旦准许后一次替换，也就该准许换回来。布兰顿用「富兰克林就是双焦眼镜的发明者」明说这项替代许可。由走路到移动却只须单向通行，明说出来是「凡是走路的都在移动」。[walking](arguments/Brandom.lean#L219) 另给了一个不靠走路而移动的实例，标出返回在哪儿会失败。布兰顿想借替代许可的这些差异辨明什么在句中起单称词项的作用，什么是词项留下的框架。这里的逻辑从已经承认的相等出发，只顺着他的例子走了后半截。

[第五章第 300–302 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=36>)的代句、[第 307–310 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=43>)的回指链到第七章才合上这个分析。布兰顿转述查斯坦的例子。一位共和党参议员扬言要用冗长辩论阻挠《荒野法案》。那位参议员的幕僚让他相信此举不智，他就离开了议场。若把「那位参议员」和两处「他」全换成「一位共和党参议员」，每处都能另起一条回指链，离开议场的就未必是扬言阻挠法案的那位。说「那位警察说的都是真的」，即使不知警察一共说过哪些话，也能一并表示赞同。布兰顿先介绍格罗弗、坎普和贝尔纳普的代句说，到[第 305 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=41>)又主张把「是真的」看作构成代句的算子。它作用于指明某次言说的词组，所得的整个句子便能接过那次言说的内容。

换人时还有换词的必要。[第 536–537 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=272>)让约翰说“我糊涂了”。我对他说“你糊涂了”，别人若要我给根据，我能转请约翰用他那句话作保。我若也说“我糊涂了”，就失去了这种援引他的办法。他的“我”怎样直接进入自己的行动，我的“你”也接不过来。说话人各凭各的词和根据，仍然可以共同追问那个证人是否可靠、约翰是否糊涂。[第 598–601 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=334>)于是把客观性放在这种相互传话、订正的结构中讨论。作归属时，我可以把证人的说法同我自己对事情的判断分开。即使人人都赞同同一说法，仍可对这项共同判断提出更正。

## 共同赞同、自我归属与客观性

[第八章页 598–600](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=334>)让马克斯相信奎宁预防疟疾。归属者把他的话接到自己认作奎宁的东西上，因而能指出要查这种相信对不对，该去查什么。即使把赞同者扩大到全体、专家全体，或理想研究条件下的全体，记分人仍可区分众人赞同这件事和奎宁是否真能预防疟疾。若径把全体赞同规定为真，这个区别便会消失。第 605 页以后再把考察对象转到自己的表态。

[页 605 条件 iii](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=341>)先问，若事情如此，是否我就主张事情如此？我当众说“下雨了，可我没主张下雨”，难以同时为两头负责。旁边那人却完全可以自己说下雨，又说我迄今没主张下雨。他负责的是那场雨，所谈的是我的表态。[outside](arguments/Brandom.lean#L568) 因而让“我”固定指着原说话人，只换谁能同时有这两个资格。由我难以当面并说两句，看不出这两个内容放到任何人那里都要冲突。

[页 606 条件 iv](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=342>)换到反方向。若我主张下雨，就下雨了吗？设 p 为下雨。我可能刚刚发现，先前亲口作过的一项断言有这个后果，因而我已承担 p。若我还承担同 p 冲突的 q，就没有资格承担其中任何一项。我却仍可能有资格说「我主张 p」，因为这确实是我承担的一项承诺。[selfReport](arguments/Brandom.lean#L577) 令承担 p 与承担「我主张 p」同步，另给自述单列一项资格。前一个例子须分开谁在归给谁，后一个要在同一个人名下分开承担和有权承担。

## 实践推理、意图与偏好

[〈行动、规范与实践推理〉第 130–136 页](<https://sites.pitt.edu/~rbrandom/Texts/Action_Norms_and_Practical_Reasoning.pdf#page=4>)写下三项决定。要保持干爽只有张伞这一个办法，于是我就张伞。我是去上班的银行雇员，于是我就系领带。传这条闲话会白白伤人，于是我就不传。三句的末尾都能表示一个打算。第一句可以问此人究竟想不想淋湿。第二句依例中的制度，看这个人有没有那种职务，即使他不喜欢系领带，记分人仍会认为他有这个理由。末句的理由还要求不论此人喜欢什么、占什么职位都能算数。这些是不同的评定办法。末一句声称的效力是否站得住，以及三种办法之外还有没有别种，例子都未代答。

若给每个例子各补一项欲望，就把这些差别推到了补上的话里。布兰顿另试一种次序。先看记分人在什么条件下认可这些实践推理，再把他认可的过渡写成某人想要什么、从事某种工作该怎样做、什么事本不该做。已有传播闲话的打算，仍可能没有好理由去传。核对这项打算所牵涉的资格，还须看传播会怎样伤害当事者。

[《在说与做之间》第二讲附论第 61–63 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=88>)追究一个早有打算的人怎样开始讲课。他早已打算五点零五分开讲。看到钟，他说“钟现在指着五点零五分”，这才引出“我现在就讲”。[lecture](arguments/Brandom.lean#L109) 只替这个简化的装置查时间。恰在规定的那一分钟激活，要当时认得对，还要在别的时刻不误认这个读数。全程快十分钟的表能妨碍第一项，停在这个读数的表能妨碍第二项。两句里的「现在」把看到表盘的当下同应当开讲的当下接起来。布兰顿在第 63 页特地分开两种失误。没认出已经五点零五分，完全理性的行动者也可能错过开讲时刻。承认现在就该讲却仍不为所动，才是他所谓指示词使用中的意志薄弱。

[〈偏好的表达表达什么？〉第 10–11、17–18 页](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=10>)以「我喜欢听巴赫胜过听勃拉姆斯」说明，说这句话就承担了其他条件相同时选巴赫的承诺。是否真有照此选择的倾向，另须看他的行动。只按实际选择倒求一份效用表，会碰到甲胜乙、乙胜丙、丙又胜甲的三次选择。[cycle](arguments/Brandom.lean#L591) 排除了一份固定数表能同时给这三次选择都排出严格优先的可能。可是人会作出这种选择，别人还能据此说他要重新想想。这便是戈蒂耶分开表现在行动中的偏好和本人表明的偏好的用处。

布兰顿建议把亲口表明偏好理解为承担某类实践推论。若做 X 对得到甲必要且充分，做 Y 对得到乙必要且充分，二事不能同做，又没有竞争的承诺，偏好甲便使他有理由做 X。以后可以改口，也可能有人指出另有承诺。[页 36–39](<https://sites.pitt.edu/~rbrandom/Texts/What_Do_Expressions_of_Preference_Expres.pdf#page=36>)举明早十点送你去机场和同一时刻送儿子去河边练赛艇的例子。两处相距很远，许了一个诺，就没有资格再许另一个。照样许下两项却完全可能。[ten](arguments/Brandom.lean#L598) 只把各能做到与合起来能否做到分开。每项许诺能否在此刻用作行动理由，须连同其他承诺和新消息一起检查。诺言或职务本身也能给出理由，未必要先改述成个人偏好。

## 实践能力与词汇的表达关系

[第一讲第 9–10 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=36>)用两种箭头记录充分性关系。从做法到词汇，某组能力足以使用这些词。从词汇到做法，某套词汇足以说明这组能力。两条箭头接起来，可以用一种语言讲清使用另一种语言须会些什么。中间还有从一种能力取得另一种能力的不同路子。[第 26 页的长除法](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=53>)要人按每步所得依次做乘法、减法，记下结果，再决定下一步。[第三讲第 83–87 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=110>)说训练还可以办到另一件事，原先的本领足以让人学会新本领，等到学会以后，每次运用新本领未必还能拆成旧动作的一串组合。

把已在使用的推论明说成条件句，就是这种表达关系的一例。给定一批会走的步子，若写下来的句子逐条都能还原成规定的步子，原有步子也一个没漏，[explicate](../PhilosophyLean/Brandom.lean#L273) 就能让两边连起的有限路径一一相通。可是清单若来自一位有时认可错了、有时没作判断的人，[fallible_articulation](../PhilosophyLean/Brandom.lean#L411) 让照单明写的结果既有错收又有漏收。要核对的东西多了一层，得去看他认可的推论同站得住的推论差在哪里。

## 报告所要承担的后果

第二章把鹦鹉训练到一见红的东西就发出“那是红的”这一串声音。它在这方面的反应可以同观察者一样可靠。[第 99–104 页](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=111) 把观察者所作的报告放回推论中。说红得承认有颜色，也排除了同一处通体为绿，还可以从猩红推到红。听者当然也能从鹦鹉的声音推想眼前有什么颜色，鹦鹉自身的反应却还没有进入这套给出和索取理由的活动。

在布兰顿所读的塞拉斯那里，观察报告的取得可以无须推论，这个报告作为判断仍须能在推论中使用。[ascription_requires_reasons](../PhilosophyLean/Brandom.lean#L61) 从已符合报告定义的发言中取出承担判断和进入理由关系的条件。这两项在定义中已经给了。[no_acoustic_test](../PhilosophyLean/Brandom.lean#L67) 让两种发言者的声音反应逐项相同，再给他们不同的推论地位。单听声音的分类器必会错判其一。倘若允许一次报告就须允许它在至少一步推论中充当前提，一门有报告的语言便容许报告以外的动作。[noBareReporting](../PhilosophyLean/Brandom.lean#L981) 的结论说的是可用的动作，未要求人每说一句话都实际接着推论。

[领带店的约翰，第 107–110 页](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=119)，还须把辨色的可靠性同照明条件联系起来。日光下他分得清蓝绿。店里装了电灯，原有的反应会让他把蓝领带说成绿的。知道灯光会误导以后，他仍有那样说的倾向，却改口说“看起来是绿的”。[shop](../PhilosophyLean/Brandom.lean#L1033) 给出一个日光下答对、换灯后答错的实例。先前的鹦鹉模型用每次回答都符合对象充当可靠性的理想条件。[限制到日光的证明](Practice.lean#L74) 沿用原谓词，把适用域缩到日光情形，再用[店内实例](Practice.lean#L84) 检查其中既有肯定也有否定的回答。日光下逐项答对依然比通常可靠更强。

说“看起来”让约翰保留反应，同时不再承担关于实物颜色的那一项断言。[looksTwice](../PhilosophyLean/Brandom.lean#L1025) 把同一范围的承诺挡掉两遍，倾向不变，第二遍也没有再减去别的承诺。这只是对悬置的一个读法。

悬置到哪一步会改变一句话能拿来做什么。按第 109–110 页的区分，“那苹果看起来红”仍承认有苹果。“看起来那里有个红苹果”连这里有苹果也可以暂不承认。[appleScopes](../PhilosophyLean/Brandom.lean#L1062) 列出两种说法分别会同哪项否认相冲突。若把本次发言的一切承诺都撤掉，[noFoundation](../PhilosophyLean/Brandom.lean#L1053) 中说话人固然不会因作出这些承诺而犯错，别人也无法从这些承诺出发作推论。这样取得的无误性同时抽掉了据以支持其他判断的内容。

掌握“看起来绿”需会用“绿”，这是关于概念能力的依赖。[learningOrderGap](../PhilosophyLean/Brandom.lean#L1089) 给出两张极小的学习时间表，一张表排出的先后在另一张表里不成立。确定儿童实际先学会哪个表达式，还要查学习过程。

这里可以同[塞拉斯《经验主义与心灵哲学》第三节 §§14–16](<https://www.ditext.com/sellars/epm3.html#sec14>)逐步对读。吉姆带约翰到外面查验，约翰起先学会在店里说领带是蓝的，这话是他推出来的。过了一阵，他又会说领带看起来绿，还请人拿到外面看看。讲对实色，说得出看上去怎样，各有一段学习经过。布兰顿把这点推广到实验室。[第 115–116 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=127>)说受过训练的物理学家能在云室里一眼报出一种粒子。遭人追问，他也能退回到所见的凝结径迹来辩护。事后可用的理由无须先在心里走一遍才有报告。[trailAndParticle](../PhilosophyLean/Brandom.lean#L1148) 保留两种说法在一组场合中完全同样的命中记录，另给粒子的说法一条关于大小的后果。只从这些记录，分辨不出说的是粒子还是径迹。“可观察”这道界线随仪器和训练移动，所谈的东西会有什么别的性质还要靠科学研究。

## 反事实条件与推论的可撤销性

[第一章第 37–38 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=49>)引入牛顿力学，想说明牵涉规律的说法怎样参与形成经验概念。在布兰顿对康德的重述中，牛顿引入的力和质量靠定律规定彼此的关系。放弃 F = ma，就已经把这两个概念的意思多少改动了一些。[accelerationRule](../PhilosophyLean/Brandom.lean#L601) 刻意只取自然数，在质量相同且大于零、力相同、两次都服从该乘法式时，约去质量得加速度相同。它显示若承认规律就多承认了什么。由这个算式推出概念在一切理论更迭中都要守住这条规律，走得太快。[oneConceptTwoUses](../PhilosophyLean/Brandom.lean#L589) 也提醒人，哪怕一处用语专为明说推论，另一处专为描述，两处用到的概念也可能是同一个。

[第三章第 127–129 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=139>)先讲苹果。眼下只看到弯曲的红色表面。还说它有背面和白色的果肉，就涉及把它转过来、切开时会见到什么。[unseenSide](../PhilosophyLean/Brandom.lean#L1251) 让两份实际印象的记录完全一样，对未做的观察却给出不同结果。塞拉斯在布兰顿引述的〈现象主义〉中还追究条件句的前件。若只说「我仿佛把苹果转过来了」，梦里、幻觉里也能满足，未必接着出现应有的经验。若说「我真把苹果转过来了」，前件里就已经谈到苹果和实际动作。[antecedentStillNeeded](../PhilosophyLean/Brandom.lean#L1264) 让两种场合在事前记录上无从分辨。即使事后能凭经验说清看到了什么，单靠事前记录仍未必能挑出适用这条推论的场合。

[第 142 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=154>)的母狮到了[第 162–163 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=174>)又出现了。从饥饿推到近旁看得见、够得着的猎物有危险，今天碰上星期二，推论照旧。母狮刚中了麻醉镖，就该重新考虑。布兰顿容许判断者在列出的例子上都可能出错。他所要求的是，能在某些场合分辨哪些附带前提会损害推论、哪些无妨。

[第 164–166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=176>)顺着干燥火柴的例子追到信念的修订。按书中假设，先加上强磁场，再加上在法拉第笼内，从划火柴推到点燃的理由先失效又恢复，如 [localDefeat](../PhilosophyLean/Brandom.lean#L1471) 所示。若此时不再确信有笼子，原来足以搁下的干扰便又要考虑。只在话里添上「除非有反例」，[circularProviso](../PhilosophyLean/Brandom.lean#L1578) 就能让任何推论通过检验。实践中需要的是，面对新取得或放弃的信念，能挑出哪些原有推论值得再查。注 18 把范围限成有限，从每种变化所牵动的推论，倒查每条推论会受哪些变化牵动。剩下的便是实践者拿这条推论来用时所承认的反事实稳定范围。

口袋里的硬币恰好全是铜币，随手拿出一枚便是铜币。但把手头的一枚银币放进口袋，它的材质不会因此改变。[coinRange](../PhilosophyLean/Brandom.lean#L1418) 和[《在说与做之间》第五讲第 125 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=152>)读在一起，会看见两种检验的距离。这枚钱是银的，与它是铜的在本例中不相容，与它在我口袋里却相容。若前项真能推出后项，排斥后项的情形也得排斥前项。[incompatibilityInclusion](../PhilosophyLean/Brandom.lean#L1495) 表明，若允许任取情形谓词做这种检验，且可判定后项，反过来也成立。这个证明能特地取后项的补集来试。日常语言有没有办法把所需的每个检验表达出来，证明本身没有问。

## 承诺的后果与断言的资格

[第四章第 170–172 页](https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=182)又说到「那是红的」。说话人也就承认那块色样有颜色。若有人要求他说出辨色的根据，受检验的是他有没有资格承担关于红色的那项承诺。日常交谈中，人们已会这样对待彼此的发言。学会说「他承担了对 p 的承诺」「他有资格承担这项承诺」，便能把原来见于应答的态度明说出来。

[commitment_without_entitlement](../PhilosophyLean/Brandom.lean#L113) 安排了一份极端记录，两个内容都承担了，两个都没取得资格。此时「若对第一项有资格，对第二项也有资格」成立，原因仅在于前提落空。[breakInWarrant](../PhilosophyLean/Brandom.lean#L1615) 则要求起点确有资格，终点没有，承诺沿整条链传下去。在资格能够逐项判定的条件下，链中必有一步，前一项有资格，后一项没有。要解释这一步为什么失去资格，还得考察实际推论中原有的根据能支持到哪里。

第五章由此转向模态。掌握“铜”这样的经验概念，要会处理条件改变时仍能推出什么。明说这种推论有多稳固，是模态词在实践中所做的一项工作。[scope_matters](../PhilosophyLean/Brandom.lean#L92) 保持前后件不变，把考察范围扩大一个情形，原先处处可靠的推论随即失败。较小范围里确有前件成立的实例。[modal_coexistence](../PhilosophyLean/Brandom.lean#L121) 以某个范围中已经成立的稳定联系为条件，构造既能明说规则又能描述这种联系的用法。[第 195–198 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=207>)给出布兰顿自己的理由。有语言以前还没人作过断言。物理学却告诉我们，有人类以前已有光子。说「那时有光子是真的」，把过去时移到「是真的」上，便得到「在那时，有光子就已是真的」。这一步要用真谓词与时态词可以换次序的条件。依布兰顿看，所断言的内容可以在那时就为真，即使当时还没有作断言的举动。类似地，把坩埚加热到足以熔铜，也就足以熔铝。这种联系即使从未有过使用概念的人也会成立。[第 215 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=227>)把自己的立场说得很清楚。就人使用模态词在做什么而言，他采取表达主义。就人用它说出了什么而言，他主张模态实在论。模型只查两种作用能否并存。

第六章借泥块和雕像讨论不同种类的存续条件。把泥块揉成球，泥块还在，雕像已毁。[statueAndClay](../PhilosophyLean/Brandom.lean#L2088) 可以使实际位置记录处处吻合，而在另一次改形试验中有一项无法存续。用 Lean 的严格相等解释同一性，[divergent_persistence](../PhilosophyLean/Brandom.lean#L130) 便从存续谓词取值不同推出两者不等。原书第 223–224 页恰在讨论，接受偶然的跨种类同一会怎样限制替换。直接采用严格相等，已先行选定一种答法。

## 三角性、点引号和表达式的功能

第七章重建塞拉斯怎样从“三角性”的表面语法退回到对具体表达式的讨论。[第 242 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=254>)先分两步。给英语 triangular 加点引号，所得的 •triangular• 是一个普通名词，可以用来把德语的 dreieckig 也归入这一类。归类的根据是表达式在各自语言中的作用相同。另加定冠词形成 the •triangular•，才得到下文讨论的分配式单称词。若把头一步就读成给抽象的功能角色起名字，唯名论原来要解释的东西就悄悄回来了。[quotationTest](../PhilosophyLean/Brandom.lean#L2290) 固定一批角色检验。两个样本在这些检验下相似，恰好意味着对各自同类作的所有全称述谓都一致。[distributedOrOne](../PhilosophyLean/Brandom.lean#L2421) 再问什么时候只查一个代表就够。若容许任取谓词，类中就必须恰好只有该代表。

[第 248–249 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=260>)说「兵不能参加王车易位」。这句话的根据是棋规。即使手头的兵碰巧全是木制的，木制也不因此成为兵的规定。前面两条证明容许把任意谓词逐件拿来查，这里的棋规已经限制了哪些判语算数。[pawnRecord](../PhilosophyLean/Brandom.lean#L2405) 让两套规则只在未走过的一步分开。要识别所扮演的角色，得看换个局面允许怎么走。领带店里一次准确的回答，也是在换了照明、遭到追问、发言人改口以后，才让人看清他究竟愿意承担什么。

[2026 年 5 月稿〈塞拉斯、康德与独立于心灵的世界的结构〉第 27–30 页](<https://sites.pitt.edu/~rbrandom/Texts/SKSMIW%2026-5-14%20d.pdf#page=27>)让人先设想一个只有德语使用者的世界。我们这里的英语词可供展示，那里没有这个英语样本，仍有起同样作用的德语表达式。[absentEnglish](../PhilosophyLean/Brandom.lean#L2270) 用两个世界试，[german](arguments/Brandom.lean#L120) 把说话人的样本放在所谈世界以外，考察要在那边找出什么才行。若所谈世界从来没有说话者，2026 年稿把所有语言用例排除在狭义世界以外。较早的[《从经验主义到表达主义》第 244 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=256>)讨论怎样说这种反事实时，则准许把仅仅可能的语言中的表达式类型也算入。[virtualLanguages](../PhilosophyLean/Brandom.lean#L2344) 进一步规定，要到可及的其他世界中找到相应的用例。这就还须有那样的可能世界，并有足以担当该作用的表达式。它们已超出盘点现实标记所能得到的东西。

这也触及塞拉斯的科学实在论在布兰顿笔下为何能和一种康德式主张并立。理论物理学谈到的微粒会在无人察觉时相互作用。若又把属性、关系、命题的说法全看作借样本谈表达式的工作，抽去一切这种活动之后，还剩下以概念分节的事实吗？布兰顿认为可以由后一种分析理解塞拉斯为什么只把个体留给狭义的世界。他自己在末页表明疑虑，剥净一切关于它们的事实以后，说留下这些个体究竟还有什么可懂的意思？把他的重述直接记成他本人的本体论，会把最后这个疑虑删掉。

## 同一指示对象上的相容与排斥

[《对象和属性的形而上学三论》第一篇第 IV 节](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=17>)把一个不起眼的下标写进黑格尔的“现在”。现在一是夜，和现在二是昼，可以一同说得对。同一个现在一既是夜又是昼，才遇到排斥。再试“这是三角的”“那是圆的”。若那个“那”是指回先前的“这”，两次发音相隔多久也还得算在同一项上。问题就在这一次重认。把能指回同一单位的关系去掉，只剩三角与圆两个谓词的不相容，反而说不出眼前是哪两句发生了冲突。

[triangle](arguments/Brandom.lean#L610) 先取一条极弱的条件。若能找到两个处处相斥的性质，分别适用于这两次指示所指到的单位，两个单位必有别。若给定不同单位，取各只适用于其中一个的谓词也就够了。这个回程只保证可以另找谓词。关于一个物体是否圆，关于先后两次观察中它是否变了形，它并无发言权。[第五节第 20–22 页](<https://sites.pitt.edu/~rbrandom/Texts/Three_Essays_on_the_Metaphysics_of_Objec%20(1).pdf#page=20>)把盐放进来。白、方和它的味道能相安共处，又要有一个允许它们在同一处一起出现的东西。黑格尔所写的一和也，在布兰顿读来，分别说出了判定排斥要认准同一项，容纳相容性质也要能把许多项合在一起。可同[黑格尔章](Hegel.md)知觉中物与属性的往返对看。

## 相互承认、先例的重述与宽恕

[《信任的精神》导言](<https://sites.pitt.edu/~rbrandom/Courses/Hegel%20(2021)/Texts/ST%20Intro.pdf>)把整部工作称作对《精神现象学》的理性重构。[结语第 636 页](<https://sites.pitt.edu/~rbrandom/Courses/Hegel%20(2021)/Texts/ST%20Conclusion.pdf>)更明说要用自己的术语，挑出他看得最重的三条。一个规定的内容取决于它排除什么以及由此同别的规定有什么联系。行动者能作主、须负责的地位同彼此承认的方式分不开。前两项怎样逐渐取得确定的形状，要看后来的人怎样重述一段经过。这三条是他选来贯穿全书的线索。要问原书的意识、理性、精神、宗教各段怎样自己转到下一段，应同[黑格尔章](Hegel.md)分开查。

[〈法律概念确定的黑格尔式模型〉第 33–36 页](<https://sites.pitt.edu/~rbrandom/Texts/A_Hegelian_Model_of_Legal_Concept_Determ.pdf#page=15>)允许我们拿一桩新案具体试这个想法。没有成文定义可查时，法官要找出哪些旧案管得着这一案，在哪些方面相像才重要。假定只要求过去判过的今天还照那样判。[precedent](arguments/Brandom.lean#L232) 造出两种连一项旧判都不改的判法，一种把新案列进去，一种把它留在外边。这里还没谈理由，当然得不到两个同样好的裁决。法官实际还得说明，为什么其中某些旧案算先例，怎样把它们同眼下的案子讲成依一个道理判下来的。后任在说明又一桩案子时，还要选择这次判决有什么地方值得承接。前判限制后判，后判也参与决定前判究竟立了怎样的先例。

这种重述还关系到行动过后谁来承当后果。[维也纳讲演第 106 页附近](<https://sites.pitt.edu/~rbrandom/Texts/Recollection_and_Recognition_Semantic_an.pdf#page=106>)把悲剧英雄连未曾预见的后果也认在自己名下，同现代行动者诉诸自己的意图来限定责任范围相比较。[《信任的精神》第 745–748 页](<https://sites.pitt.edu/~rbrandom/Courses/Hegel%20(2021)/Texts/ST%20Conclusion.pdf#page=110>)又把事后评价别人的人带进来。想宽恕别人的评判者也有了两项责任。他要参与补救造成的伤害，还得从当事人走过的路中辨出自己也愿承接的规范。布兰顿明说，许多情形下人甚至不知怎样开始后一项工作，有的事在反复想过以后仍显得不可宽恕。于是想宽恕别人的人也得承认自己做不到的地方。他对后人的信任里，包含了盼他们有办法修正自己这次重述的成分。

## 不相容语义学中的持续性与切规则

[《在说与做之间》第五讲技术附录一，页 141–143](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=168>)从一个判准开始。给一批句子，先说它们能不能合在一起。两批不相容，就是合起来不融贯。要看 X 能不能推出 p，就把凡是同 p 放在一起会冲突的东西逐一拿来，同 X 放在一起也得冲突。若结论处排了好几项，检验时须取同每一个候选单独相加都会冲突的那一批。第 141 页注 12 把改用这种右侧析取读法的工作特别归给合作者阿尔普·阿克尔。

[spread](arguments/Brandom.lean#L254) 说明为何两头都能添项。前提处添一句，先前查出的冲突须仍在。结论处添一句，须一一冲突的名单更长，有资格拿来试的东西反倒更少。[mixing](arguments/Brandom.lean#L261) 让第一段从 X 得到 p 或 Y 中某项，第二段从 U 加 p 得到 V 中某项。找一批东西，能逐个排斥 Y、V 两组。用第二段，知道给这批东西添上 U 就能排斥 p。还须记得，它原先排斥的 Y 中各项也继续排斥。现在用第一段，添上 U 的这批东西便与 X 冲突。整理次序，得到从 X 和 U 到 Y 或 V。这是切去中间一句，同时允许两段各带自己的前后背景。

这里有个关于无限集的条件。第 141 页的持续性公理明写 X、Y 有限，随后的文字则一般地说增添不能治好不融贯。第 142 页容许前提集无限，右侧有限，检验集取自幂集。第 142 页又说，X 推出空结论就等于 X 不融贯。右边没有候选句，所有检验集都可以拿来试，因而前半句是说把任意一批句子加到 X 上都会冲突。[空结论所需的条件](../notes/BrandomStudy.md#空结论与不融贯) 说明，这条等价若对所有 X 成立，已经要求不融贯在任意扩充下保持。用这个一般条件，上面两段证明都走得通。若只用公式所列的有限范围，即使原来的前提只有一句，新添一句也可能使推论失效。

给没有连接词的无限多原子句编号，从零开始。让含零的集都不融贯。再规定不含一而含有从二往上全部句子的集也不融贯。这后一项永远碰不到有限集，有限集间的扩充当然都照办。现在拿从三往上的全体来试。加二进去就冲突，加二再加一反倒不冲突了。[finiteCaveat](arguments/Brandom.lean#L293) 用这一批检验项分开两种读法。若坚持只在有限处给初始判准，还可另约定，任一集不融贯恰在其中有一批有限项已经不融贯。[witnessExtension](arguments/Brandom.lean#L314) 说明这个约定也够。只要求不融贯集含一个有限的不融贯部分还不够。[finiteWitnessAlone](../notes/checks/BrandomStudy.lean#L147) 只把有限且含零的集判作不融贯。每个都给得出见证，扩到无限集却失效。此处说的是同一个框架中的不融贯判准。附录三页 165 的紧致性另问可否找到框架。

[第 142 页 LI](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=169>)给出了“必然 p”添进去会冲突的条件。原来已经冲突，或还有一份同原来放在一起不冲突的材料，而由那份材料推不出 p。后一处的后承号上有斜划，漏看便会把结果倒过来。若从空前提就能推出 p，加什么材料也都能推出 p。若空前提还推不出，当前又未冲突，选空前提就已满足后一项。[collapseBox](arguments/Brandom.lean#L328) 据此在一般持续性下把条件缩成“原来已冲突，或 p 在该框架内并非有效”。[modalT](arguments/Brandom.lean#L353) 从必然 p 取出 p，[necessitate](arguments/Brandom.lean#L366) 则由无条件有效的 p 得到无条件有效的必然 p。第二步中“无条件”两字不能随手删。

## 可撤销的理由、不相容的对称性与弱化

[《逻辑的理由，理由的逻辑》](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf>)把前面分散在例子中的几件事放在一起算。书署 Ulf Hlobil 与 Robert B. Brandom 两人名。[版权页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf#page=5>)标明初版为 2025 年。[布兰顿的普芬道夫讲座第 3 页](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=3>)注 1 列作 2024 年，正文称赫洛比尔为主要作者。[合著书自序第 xii 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf#page=13>)交代了具体分工。布兰顿主笔导言和第一、二章，赫洛比尔主笔第三至五章及跋，第六章合写。

[第一章第 46–52 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=18>)有个叫佩德罗的动物。接受它是驴，便没有资格否认它是哺乳动物。接受它是哺乳动物，还可以有资格否认它是驴，它说不定是水豚。两句话在接受和拒绝位置上的分工给了推论一个方向。按第 47–49 页采纳的西蒙内利的解释，接受前提若排除了拒绝结论的资格，就隐含了接受结论的承诺。若另一些前提排除了接受它的资格，又隐含了拒绝它的承诺。这里说「隐含」，两次都还没有实际表态。布兰顿由此重述哈曼的区分。推论关系能指出哪些资格不可能同时保有，碰到这两项承诺相冲突，仍须由当事人决定怎样修改自己的判断。对于两项肯定之间的冲突，作者另要论证排斥的对称性。若承诺 A 就没资格承诺 B，先能保证的是在承担 A 时两项资格不能同在。[asymmetry](arguments/Brandom.lean#L132) 给双方各一次有资格的机会，又给出已承担 B、没有 B 的资格却仍有 A 的资格的状态。这便堵住了单从没有共同资格到反向排斥的一步。

[第 51 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=23>)接着用西蒙内利讨论的撤回再重说来试。先说 A 后说 B 遭到反对，收回 A，留下 B，随即再说 A。若此时只能拿留下来的 B 反对刚说的 A，要在第二次发言中也指出原先的冲突，[reassertion](arguments/Brandom.lean#L146) 给出的条件是另有从 B 到 A 的排斥。布兰顿在[第 52 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%201.pdf#page=24>)把论证推到整套承诺上。他认为，两人现在承担的完全一样，便不该因取得的次序不同而一人越界、另一人合格。他据此要求排斥对称。这里要看整套检查究竟判定了什么。[reconsider](arguments/Brandom.lean#L199) 每次重查全部承诺，只用原方向就能在两种次序下都查出 B 那一端有问题。若要求的是对整套承诺作同一裁决，这样已足够。若还要求用 B 说明刚重说的 A 本身没有资格，才须补上反向排斥。

[第二章第 79–80 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=25>)从鸟会飞的常规推断走到一个一般结果。由崔弟是鸟，通常可推得它会飞。添上它是企鹅，这一步便失效。西蒙内利还给了累积传递失败的例子。单凭是鸟，推不出崔弟不是企鹅。把刚才推得的「它会飞」也列为前提，同「它是鸟」合用，就能推出它不是企鹅。明说刚才的结论，改变了下次可用的推论。若添入的条件句可以原样表达推论，企鹅这个例子便能用来检验条件句的换写规则、前提的直接取用和累积传递能否一同保留。把“由 Γ 可得 A”写作 Γ ∼ A。下文的箭头是所研究语言的条件式。要求 Γ ∼ (B → A) 和 Γ 加上 B 后可得 A 两边通用。再准许一项已列在前提里的话总可以取出。

现在已有 Γ ∼ A。在 Γ、A、B 中取出 A，按上述双向规则可得 Γ、A ∼ (B → A)。若再许无条件使用累积传递，就可拿 Γ ∼ A 去掉后一次用的 A，得到 Γ ∼ (B → A)。把 B 放回前提，得到 Γ、B ∼ A。因 B 随便取，原来的推断就永远不怕多添一句了。[weakening](arguments/Brandom.lean#L166) 逐步复原这段引自赫洛比尔的推演。[definiteCost](arguments/Brandom.lean#L174) 则保住一条遇到新增前提确实失败的推论，又保留前两项要求，于是累积传递不能在各处通用。这里一次添一句。若要一次添无穷多句，还缺少从有限步到那一步的条件。

[第三章事实 3](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=12>)要表明所给演算 NMMS 扩充旧语言后，单就旧句子还能推出什么，原先的成败都保持。[第四章第 178–179 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=21>)换用事态来做，把能使前提真的事态和能使结论假的事态合起来，问这样合成的事态是否都不可能。倘若可能事态的每个部分也都可能，一块已经不可能的事态再怎么添也不可能，刚才的弱化规则就会回来。[第 201 页命题 53](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=44>)反过来还须能单独挑出某一事态做检验。[downward](arguments/Brandom.lean#L207) 让任意单点都可用，复原了这一步所需的集合推理。原书援引[第 177 页假设 39](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%204.pdf#page=20>)，为整体和所取的部分各配一句话，让它们分别成为那两句话唯一的使真事态。把任意集合都交给逻辑使用，省去的正是这个表达能力问题。

[第五章第 213–215 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=4>)因此让一个候选推论的作用还记录添上什么前提和结论时它会变好或变坏。两个候选在每一对添加下都同成同败，先共同改动一次，再试以后各种添加，依然同成同败。[transport](arguments/Brandom.lean#L184) 只需把先后添的两批并起来，一次送回原检验。保住这种对应，容得下原先各自的成败改变。

## 佩德罗例中的前提替换和结论替换

[2025 年普芬道夫讲座页 97 注 50](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=97>)给了一套看方向的办法。令甲为「佩德罗是驴」，乙为「佩德罗是哺乳动物」。除直接检验甲推出乙，还可到其他好推论中去试。以前提甲替换乙，或以结论乙替换甲，分别考察能否保住原推论。在每句都能推出自身、又有刚才那种合并背景的切时，[roles](arguments/Brandom.lean#L388) 证明三种检验所得相同。由直接推论走向替换，拿它在相应的位置切一次。反向从乙得乙换前提，或从甲得甲换结论。

核对[第 73 页提纲](<https://sites.pitt.edu/~rbrandom/Texts/Vocabularies%20of%20Reason%2025-5-23%20b.pdf#page=73>)要留意，那里印的两处范围包含与后来这番说明方向相反，前提处展示的推移也从已有甲的推论走向已有乙的推论。依[合著书第五章页 213](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=4>)的定义，能让一项推论成立的附加背景越多，它的范围越大。要拿甲替乙作前提，得把乙当前提时所有能成功的场合包含在甲当前提时的场合里。结论处反过来。[pedro](arguments/Brandom.lean#L419) 只给驴和另一只哺乳动物两个样本。由驴得驴，若把前提换成哺乳动物，就被另一只挡住。由哺乳动物得哺乳动物，若把结论换成驴，也一样。第 97 页首段又说，若第一项的范围是第二项范围的真子集，就能拿第一项替换第二项。这句话也把方向倒过来。这里按同页的佩德罗例、注 50 及[赫洛比尔注 16](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=69>)的推导读。

严格至宽容后承（ST）不普遍许可上述切规则。给高、中、低三值，约定前提全高时至少得有一个结论不低。甲到乙只要甲高时乙不低。若须把作前提的乙换成甲，一切本来因乙不高而通过的场合也得保住，因而要甲高时乙也高。要把作结论的甲换成乙，须在甲不低时乙也不低。[three](arguments/Brandom.lean#L461) 用空余项和任意附加项分别证明这两个条件既不能少也已经够用。[gap](arguments/Brandom.lean#L496) 从高到中再从中到低，两段内部后承都通过，高却不能直接到低。第一段前提替换失败，第二段结论替换失败。

前一种替换要求保持高值，同 K3 的检验合拍。后一种要求保持非低值，同 LP 的检验合拍。上面只算了一份赋值。[命题 95](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=34>)还要在所有锥形模型间往返，涉及一组句子的角色怎样合起来。另有个术语要当心。讲座提纲说 LP 不守不矛盾。强克莱尼表中若甲取中，非甲也取中，二者都在 LP 指定的值内，从二者却不能推出一个低值结论。但把不矛盾写成单独的公式 ¬(甲 ∧ ¬甲)，无论甲取何值，公式总取非低。[noncontradiction](arguments/Brandom.lean#L522) 逐值核对。[书中页 244](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=35>)把一种从矛盾推出任意结论的原则写成结论位置的删除规则。若从 Γ 能得「甲且非甲」或 Δ 中某项，就允许删去「甲且非甲」，只留下 Δ。照前面一份赋值来试，取甲为中值，Γ 和 Δ 都空着，「甲且非甲」取中，原序列通过，删后却不通过。[删除规则的检验](../notes/BrandomStudy.md#从序列里删去哪一项) 说明，总能删去一项结论，须那项结论取低值。按强克莱尼表，「甲且非甲」取低，恰在甲取低或高。这又恰好是甲能从上一步结论转作下一步前提而普遍许可切的条件。[cutAndDeletion](../notes/checks/BrandomStudy.lean#L218) 在这份赋值上复原了该页所论删除同切的关系。

[第六章第 6.2 节，第 290–291 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%206.pdf#page=10>)提出两种模态下的概念实在论，承诺能否同时有资格是一头，事态能否同成现实是另一头。两位作者把概念内容理解为某一项在理由关系中的作用。这同一种形式能体现于断言和判断，也能体现于事态，他们据此主张实在本身具有概念结构。第 291 页还引[斯宾诺莎《伦理学》第二部命题七](Spinoza.md)，把观念与事物的次序和联系相同，读作同一种形式可以有这两种体现。从前面的弱化就能看到这种对应的条件。若把可能性向一切部分传递，已不可能的事态便无从靠增加别的事态变得可能。经验推论却能因添加新前提而撤销，事态一侧也须有足够细的结构来容纳这种变化。
