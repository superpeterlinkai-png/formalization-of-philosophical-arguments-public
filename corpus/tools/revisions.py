"""Crosswalk between the archived exercises and the current Lean readings."""
from functools import lru_cache
from hashlib import sha256
import json

from check_corpus import ROOT, require


@lru_cache(None)
def revisions():
    raw = (ROOT / "data/revisions.jsonl").read_bytes()
    require(sha256(raw).hexdigest() == "fdd999bbe02fde213eca74d79c9e8c066c0297a5c6f7980fefe12575600c35e9", "Revision crosswalk")
    rows = list(map(json.loads, raw.splitlines()))
    indexed = {row["target"]: row for row in rows}
    require(len({row["current"] for row in rows}) == len(indexed) == len(rows), "Revision identifiers")
    return indexed


def current_key(key):
    return revisions()[key]["current"] if key in revisions() else key


def check_reading(key, old, new, name, symbols=None, expanded=None):
    """Check both versions. An archived judgment applies only to the first."""
    row = revisions().get(key)
    if row is None:
        require(old == new, key + " formula")
        require(symbols == expanded, key + " explicit type")
        return
    require(old != new and (old, new, name) == (row["prior"], row["formula"], row["name"]),
            key + " revised statement")
    if row["chapter"] == "variant":
        require((symbols or old, expanded or new) == (row["old_explicit"], row["explicit"]),
                key + " revised explicit signature")


def check_control(key, previous, current):
    """Keep the altered exercise on exactly the wording that was shown."""
    row = revisions().get(key, {})
    if "prior_test" in row:
        require(previous != current and (previous, current) == (row["prior_test"], row["current_test"]),
                key + " historical and current scope tests")
    else:
        require(previous == current, key + " unchanged scope test")


def report():
    import argparse
    from commentary import entries, notes
    from variants import readings
    from system_readings import study
    from companion_review import present
    from companion import companion
    from numbered_review import numbered
    from followup_review import earlier, followup
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    variants = readings()
    original = {r["id"]: r for r in numbered()}
    records = earlier()
    later = followup(records)
    cards = study()[0]
    extras = dict(present())
    han = {q["id"]: (q,f.stem) for f in (ROOT.parent / "catalog/chapters").glob("*.jsonl")
           if f.stem in {"Analects","Daodejing","SongMing"}
           for q in map(json.loads, f.read_text(encoding="utf8").splitlines())}
    require(len(records["chapter"]) == 157 and records["chapter"].keys() <= han.keys(),
            "Chinese references in the original review")
    doc = ["# 从原文重读命题与证明", "",
           "[黑格尔篇](systems/Hegel.md) · [《精神现象学》第四章](https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-173) · "
           "[维勒曼篇](systems/Velleman.md) · [2015 年增订第二版](https://doi.org/10.11647/OBP.0086) · "
           "[版本记录](data/revisions.jsonl) · [判读方法](SEMANTICS.md)", "",
           "## 黑格尔《精神现象学》序言、导论及前三章", "",
           "[序言第 1–3 段](notes/entries/04-PhG.md#0741)说，报出目的和结果只是认识的开头。花蕾、花、果实彼此排斥，又都为这株植物的生命所必需。第 95–97 段夜里写下的判断到正午已经变味，「现在」作为非夜保留，面对眼前的白日又作为非日保留。修订后的五项证明按书写、保存、重读和说出的次序考察这里的普遍性。", "",
           "## 黑格尔《精神现象学》第四章", "",
           "第 167 段回看意谓、知觉和知性所把握的规定。第 172 段说返回的统一保留了所经历的各个环节。"
           "欲望要得到满足，还得有它所取消的对象。第 175 段由此说明欲望和对象都会再生。"
           "第 182 段要求双方各自看见对方也在做同样的事。第 190 段说明主人的享用经过服役者的加工。"
           "第 191 段把主人和服役者的行动逐项写明，两条附证据此重写。第 194 段说，意识为自己的整个存在而恐惧。"
           "动摇的是它里面原来固定的一切，第 196 段由此区分一般的赋形和局部的技能。第 197 段的「对我们」限定了"
           "形式和自为存在的同一在何处得以把握。", "",
           "第 205 段把怀疑意识的言说、知觉与行动放在说话的这个意识里。第 211 段限制了下面的叙述所及，"
           "说的是不幸意识所经历的不变者。第 217 段寻到坟墓而不能长久占有，接下去在劳动和致谢中，"
           "这个意识一再发现自己参与了本想完全归给不变者的活动。下表沿用通行段号和 GW 第九卷的页码。", "",
           "## 黑格尔《精神现象学》第五至第八章", "",
           "[第 234–239 段](notes/entries/04-PhG.md#0845)从理性的直接确信谈到它所需的内容。接下去，观察者先要认出自然物，又从标志转向规律，再试着把行动和可见的形体联系起来。第 424 段把说真话的要求用回宣布这条命令的言说。补证跟随原段的两次改说，分别考察依所知所信说话和事先取得知识。", "",
           "第 452 段先说亲属使死者免受毁坏，随即改说由亲属接手形体不可免的毁坏。第 468–471 段写行动履行一项法，又唤起受侵犯的另一项法，行动者有时在事后才认出自己做了什么。宗教章重读悲剧，证明回用精神章关于两项法的推演。第 793 段从宽恕中读出对象的几项规定。要在这种自我活动中认出宗教所表象的内容，另须第 797 段的说明。", "",
           "## 黑格尔《哲学科学全书》", "",
           "[第 14–18 节](notes/entries/05-Enz.md#0937)从真理的具体性说到各门科学的关系和思维在开头所取的立场。"
           "这个起初显为直接的立场在科学内成为最后的结果。C16 把第 574 节接回到第 17 节。"
           "C17 [第 1098 条](notes/entries/05-Enz.md#1098)在第 189 节列出每格用到的两个前提各由哪一格中介。"
           "C18 则从第 577 节明指的两种显现回读前两次推论。原来为三条证明设定的逐点复原条件和函数已经撤去。", "",
           "[自然哲学](notes/entries/05-Enz.md#1056)用第 246 节附释分辨哲学以经验物理学为条件、在论述中指明现象和给出概念联系的几种意思。"
           "[第 552 节附释](notes/entries/05-Enz.md#1136)先说宗教从伦理生活中出现，继而又说宗教是实体性伦理生活的根据。"
           "第 1137 条接着说明，执行者的良心和法律发生冲突，怎样影响法律的施行。", "",
           "## 黑格尔《法哲学原理》", "",
           "[第 57 节附释](notes/Hegel-editions.md#57-附释所引的两处承认论述)把承认的斗争指回《精神现象学》和《哲学全书》。校记并列初印本所见的节号和按内容校读的节号，又查了第 71 节契约段的回指，以及第 135 节末「应当」的两处出处。", "",
           "[第 245 节](notes/Hegel-editions.md#245-以增加工作来救济贫困时的产品过剩)分别说直接供养和提供工作。"
           "C20 依原文读生计得到保障时可能遇到的两处困难。原式另设救济金上限，还把一单位劳动所得算作一单位新产品。"
           "C21 回到下一节，追踪这一市民社会到哪些地方去寻找消费者。", "",
           "[§§278–284](systems/Hegel.md)从国家职能在整体中的地位转入主权、君主的个人形态、出生和世袭，继而谈赦免、商议与责任。"
           "早先的命题把这段论证换成了三人投票、数列排序和报告的编码。"
           "现行证明在由人格说到具体的人、由直接性说到自然性之处标明各自要用的前提。", "",
           "[§§309–311](notes/entries/06-GPR.md#1408)说明受派代表怎样兼有本业知识和商议公共利益的职责。"
           "[§§333–334](notes/Hegel-editions.md#国家之间的争执与和平的可能)分别说明仲裁所赖的同意和未达协议时裁决的途径。"
           "第 347 节谈一个民族与一个时代的关系。第 352 节已经列定四项原则，第 353 节才逐项交代。"
           "旧式另设的第五项已撤去。末段的命题现以第 360 节的和解以及同一真理如何呈现为据。", "",
           "## 罗素", "",
           "[罗素篇](systems/Russell.md)依〈论指称〉原刊区分描述的辖域，按〈论时间的经验〉追查用一个事件的早期部分构成瞬间时所需的假定。《物的分析》第 255 页的印式与按正文读出的配对分别检验。《我的哲学发展》第 204 页关于三项互相支持的说法，须交代每次根据哪些证据估计概率。", "",
           "## 卡尔纳普", "",
           "[卡尔纳普篇](systems/Carnap.md)重算相似圈分割的临界值，沿同一推导核对初始条件、系数和物理定律。用还原句引入倾向概念时，尚未试验的物件能否有不同取值，要连同关于同种材料的定律一起看。关于语义信息量的演算，依原表及勘误逐项核对。", "",
           "## 维勒曼《道德相对主义的基础》", "",
           "维勒曼在第 1 页问，多种道德能否各在当地有效。第 2–3 页说明，风习可以有共同的道德题材，"
           "人们却未必能对一项具体选择形成意见。第 74 页暂许读者已经理解当地各种做法。"
           "批评若诉诸当事人当时能采取的其他做法，便在当地生活的脉络中展开。"
           "第 76 页承认实践上的分歧，接着辨认许可判断中「对我们」的所指。", "",
           "旧版把实践分歧定义成对两项行动的相反排序，另用调换标签的算例评判作者。"
           "这给原书增加了条件。本次重写相关命题，另按第 49、69、73、77–80 页重读举止的解读、"
           "行动的发明、指路与搭建住处。本书两条附证改写了论题。下表所列页码按原书，PDF 序号加 13。", "",
           "[第二章](READINGS.md#c51)从学生说自己走到教授面前谈起。玩家自己的信念和欲望促成意向，"
           "意向直接支配化身的动作。第 21 页从乐手穿西装的类比推想性情的养成，接着援引玩家的自述。"
           "C51 至 C53 现依次重建这层行动关系、类比所得的预期和同一心灵的两种自我构想。"
           "原来的时点取样只在[独立的数学分析](Recoverability.lean)中使用。", "",
           "[第 69 页的校记](notes/Inquiry.md)另有三处重写。原书接连写了目光停留、看出对方的反应和"
           "对方可能流露过想引人注意的样子。现据此说明注视的方向、注意的时间和解读的条件。", "",
           "[第三章第 30 页注 19](notes/entries/14-Velleman.md#3963)要求各视角都把全部事实计入。第 36 页论服务员，"
           "所说的承诺以这个角色本身为内容。第 49 页有意叫人看不懂的例子说到为此得了解对方会怎样解释。"
           "旧式另加了保证每次都能成功隐瞒的条件。第 50–51 页追溯人们从相互解释到成为行动者的过程。", "",
           "[第六章](systems/Velleman.md)由计划、交谈、共同意向、共同注意和独处说到人们所珍视的能力。"
           "第 108 页说意向内容可以不断展开，第 109 页写同伴移开视线时所见的变化。"
           "第 117 页末段有自发协调的条件。「不大可能」是维勒曼对这类生活的判断，原来另设的过半门槛已删。", "",
           "[第四章第 69–70 页](notes/Inquiry.md)写行人传递意向、看出对方收到信号，又从对方的反应得到确信。维勒曼写到这种确信得到印证时才说到知道。旧附证另设的地点、权数和赔率均已删去。", "",
           "第五章第 83 页末由亲自衡量理由转入关于日常交往的推测。第 87–90 页写当地人如何说明钦佩的理由。第 98 页说改变可从人们已有的生活里得到理由，注 24 把革命性的改变留待另论。", "",
           "第七章先引纳格尔，继而改写他的议案和电话两例。改动在于行动者此时也已知道事情的原委。第 126–127 页先述归谬论证所设的必要条件，再给出维勒曼自己的充分条件。修订保留了发言人和推论方向。", "",
           "## 维勒曼的行动论、道德心理学与福祉", "",
           "[正文所附的四十条证明](systems/parallel/Velleman.md)逐条复看后改写了三十七条。"
           "〈怎样分享一个意向〉第 206–208 页，听懂并相信对方的话，才认出对方已经有意向。"
           "双方共同定下散步，则还要用到彼此的话怎样一同促成行动。两步在证明中分别写出。"
           "〈答批评者〉的部分按发言人列出克拉克的论证和维勒曼的答复。"
           "〈理性行动的故事〉第 126 页注 3 的赔率和〈决定怎样决定〉第 212–213 页的刑期见原文，"
           "相关三条沿用原式。", "",
           "## 弗雷格", "",
           "[正文的三十四项证明](systems/parallel/Frege.md)中三十项改式。《概念文字》初版第 7 页末式的下支是 B → A，全式因而读作 (B → A) → Γ。按同节的定义，B 真而 A 和 Γ 假时下支为假，全式为真。初版的随文说明却说排除这一情形。证明按图逐层计算，正文保留了这处出入。", "",
           "《算术基本规律》第一卷第 10 节注一从两个已给外延的概念逐点比较。第二卷后记的修订式据第 262 页图文分述。把第 263 页保留的真值约定代入而得的冲突，标为本项目的推论。", "",
           "## 布兰顿", "",
           "[《从经验主义到表达主义》](notes/entries/13-Brandom.md)的 191 条基础命题逐一重写。"
           "第 61 页布兰顿讨论怎样反驳他所说的工具主义。只须有一个确实有所指而当下没有观察用法的理论词，"
           "就足以反驳那项限制。布兰顿继而写出的逆向限制会把一切可观察者排除在实在之外，他明说塞拉斯没有这样主张。", "",
           "[第 107–108 页](notes/entries/13-Brandom.md#3815)的论证用到约翰把领带拿到日光下复查。"
           "要把日光下确认的蓝色用来纠正先前的报告，必须保留移动没有改变领带颜色的条件。"
           "后来所谓「看起来绿」，表露了说绿的倾向。布兰顿在这里还区分了表露倾向和报告倾向。", "",
           "[三十九条对读](systems/parallel/Brandom.md)中有三十一条改式。〈莱布尼茨与知觉的程度〉原刊第 469 页"
           "把产生写成可传递的关系。后来的知觉重新表出先前的内容，便可能使我们后来才觉察先前的知觉。"
           "《使之明晰》第四章里，记分人可以在归给报告者的承诺和资格上意见相同，"
           "在自己是否认可这句话上却有分别。对知识的归属取决于这三项。", "",
           "## 韦瑟森", "",
           "[正文的六十二条证明](systems/parallel/Weatherson.md)依原文重读，三十七条改式。"
           "《用不精确概率作决定》第五节改用原书的交换条件。《登普斯特–谢弗函数的新用途》依照作者使用的"
           "严格适当性和可加性比较两项报告。《服从与无限框架》在印文、下注条件与实际计算有出入之处，"
           "分别列出原句和所取的修读。糖豆一例只在 Lean 中计算有限项，所用的级数估计另见正文。", "",
           "## 笛卡尔的著作和通信", "",
           "[《方法谈》第三部分](systems/Descartes.md)的旅人每一步都受原先决定的引导，除非有足够的理由改向。"
           "《音乐提要》把悲伤和悦人写在同一曲调上。《论灵魂的激情》第 75 条在讨论记忆时说到印象的加强。"
           "对于仅仅显得罕见的事物，笛卡尔点明起这种作用的激情是惊奇。", "",
           "1645 年 8 月 16 日伊丽莎白说，有的疾病能使人失去推理的能力，因而也失去享有合理满足的能力。"
           "原式改论能否照准则行动，漏了“因而”所引出的这层意思。1646 年 9 月笛卡尔谈盟友时特别说到"
           "守约有损才有赢得声誉的机会。相关的两条[对读](systems/parallel/Descartes.md)都照原信调整了前提。", "",
           "## 休谟的因果推断、信念和约定", "",
           "[《人性论》](systems/Hume.md)第三卷第二篇把彼此知道已经表示的共同利益写在行动之前。"
           "旧式只留下划桨动作之间的两个条件句。第一卷骰子的六个面上有两种图样，休谟要解释一项信念为何较强，"
           "本次恢复原有的四面和两面及两股倾向相抵的计算。1745 年的辩护谈到对因果通则的确信，"
           "原来另加的错误判断已移去。《人类理解研究》第七节所说的相继及其反事实改述又有各自的条件。", "",
           "划桨和反事实两项均另有编辑设计的条件检验。新旧试式另存于版本记录中的 "
           "`prior_test` 和 `current_test` 两栏，早先的判词仅指原题本的版本。", "",
           "[《道德原则研究》附录一第 3 段](../catalog/texts/Hume.md#hum-023)从关切某种目的说到关切人类的幸福。"
           "原式另设两位评判者，让他们在偏好上发生分歧。现在依原段标出休谟用来指明关切对象的理由，"
           "即德性与恶行所趋向的分别是人类的幸福和苦难。证明取其中关于德性的一步。", "",
           "## 《自然宗教对话录》第二部", "",
           "[第 7–9 段](https://davidhume.org/texts/d/2#9)从血液循环的几项推断谈到房屋及宇宙，又说到台阶与腿。"
           "克里安西斯承认两项推断的把握有高下，随即质疑把握较少的一项是否就只配称作猜测。"
           "旧式把斐罗的话改成可以移用一切性质的条件，漏掉了这个答复。"
           "[新式](../catalog/texts/Hume.md#hum-011)只把有无中间等级同克里安西斯的让步连起来。", "",
           "## 维特根斯坦的记号、语言与颜色研究", "",
           "[正文附证](systems/parallel/Wittgenstein.md)依《哲学研究》第 48 节原图和原字串分别数九处字母与四种字母。第 185 节照学生写下的三个后继数复算，产生这三步的分段口令取自维特根斯坦接着所作的比较。第 186 节谈发令时所指的意思，在这里不充当该口令的证据。", "",
           "第 258 至 270 节从写 E 到报出血压，证明分别说明照例落笔和仪表所显示的关系。《论颜色》第一部第 49–50 节读到白桶上的高光，正文标出把两节连读所得的解释。", "",
           "## 维特根斯坦《伦理学讲演》", "",
           "[讲演中的路](systems/parallel/Wittgenstein.md#routes)通往格兰切斯特。要尽快赶到那里，"
           "这条路合适，意思可以说成它到得了那里，而且没有别的路能更快到达。"
           "旧式把各条路所费的时间随意更换，转去讨论一条路能否始终最快，现已撤去这一步。", "",
           "## 马克思致查苏利奇的复信", "",
           "1881 年 3 月 8 日[发出的信](systems/Marx.md)说明《资本论》所述的运动起于私有制。"
           "俄国村社的土地起初共有。原式把西欧以外的地方一概另作一组，漏了马克思在信中说明限制的根据。"
           "对村社的积极判断出于他的专门研究。它要能起到社会新生的支点作用，复信又列了有先后关系的两项条件。", "",
           "## 胡塞尔的演算和明见", "",
           "[《形式逻辑与先验逻辑》](systems/Husserl.md)第 85 页列出三问。旧式把确定性归结为只剩一个容许的解释。"
           "现取胡塞尔列出的第二问，在明列的充分条件下考察借虚概念推出的结论如何回到原系统。"
           "《几何学的起源》第 375–377 页讨论怎样重新取得明见。有关例证现在保留同样的推导规则，"
           "让读者看出书面前提虽保存下来，能重新取得明见的起点却可能不齐。", "",
           "## 麦克法兰《评估敏感性》", "",
           "[第一章](notes/entries/12-MacFarlane.md#3544)从亲尝所得的味觉知识说起。例 15 里萨尔和萨姆都说葡萄干可口，这与他们各自认定对方喜欢葡萄干有别。"
           "第 3552 条把例 31 两个下标同前一页所引吉奇的文字对读。原书关于撤回的系统说明到第五章才出现。", "",
           "[第十章的雨例](notes/entries/12-MacFarlane.md#3708)用 every 解释同页公式中的 some。"
           "第 266 页注 20 的推导和例 34、35 的判断支持存在量词。"
           "[第十一章](notes/entries/12-MacFarlane.md#3716)的三只橡皮鸭各自有百分之一的渗漏风险。算出至少百分之九十七的下界是这里补做的一步，书中只说概率极高。", "",
           "[第 109 页](https://www.johnmacfarlane.net/reltruth.pdf#page=123)说的是发言人仍认为先前所说的是真的。"
           "原式把内容为真与撤回各记一项。现在写出原信念仍在时，撤回怎样解除了由那次发言而来的答辩义务。"
           "第 110 页先谈来吃午饭的消息，继而试论拒斥他人的言语行为。本书采用的撤回规则见第 108 页。", "",
           "[第 113 页](notes/entries/12-MacFarlane.md#3618)由知道的事实性谈到知识归属的评估敏感性。"
           "若知识归属处处不成立，内容仍可随评估改变。证明列出至少一处知道的条件。"
           "第 117 页在一切内容都不随评估改变的条件下谈到整套规范预测。新式分别核了相信和撤回。", "",
           "[第 124–126 页](systems/MacFarlane.md)论欲望满足的主体和信念准确的中心。"
           "原先分开赋值的几个判断现在要按食物的分配、相信的人和相信的时间算出。"
           "第 126 页注 11 所举的三项性质还给组合的范围带来一项限制，表中第 3755 条为这次据原注所作的推论。", "",
           "## 斯宾诺莎《伦理学》和两部政治著作", "",
           "[第二部命题 49](../catalog/texts/Spinoza.md#spn-071)从存在和被理解两方面说明肯定同观念的关系。"
           "依定义 2，先得出这一肯定属于三角形观念的本质，证明随即说两者是一回事。这里把后一步限制在所论的肯定和观念上。"
           "[第三部命题 8](systems/parallel/Spinoza.md#externallimit)从头到尾考察同一物的持续。第五部命题 42 的程度比较限于享有对神的理智之爱。"
           "由享有至福说明节制的能力和对已经做到的节制所作的解释，现分条列明。", "",
           "[第四部命题 72 附释和《神学政治论》第十六章](notes/Spinoza.md#立约时的诈意和后来解除承诺的许可)论及立约时有无诈意，"
           "前者谈合力、共有权利的约定，后者举许诺不进食的情形。旧式用一个谓词同时表示两项劝告，现取附释的反证逐步回推。"
           "《神学政治论》第二十章没有说公民建议废除的法律后来怎样裁决。《政治论》V.4 以心灵的坚毅说明和平，原稿另设的两城已经撤去。", "",
           "## 莱布尼茨的几处论证", "",
           "[《论组合术》初印本](../catalog/texts/Leibniz.md#lbn-017)第 17 步说推动者异于整体 C。"
           "第 18 步要排除一切物体，涉及回溯的范围和部分能否推动整体。修订后分别列出两个条件。"
           "《论普遍精神的学说》说的是所信的内容相反，原来只写了一处相信、另一处没有这一信念。", "",
           "[答阿尔诺](notes/Leibniz.md#针刺知觉与察觉)谈针刺以前就已有的表象。三项附证依第 594–597 页读。"
           "原式另造了一列没有挨针的事件。答贝尔谈的是灵魂中许多当下的思想，旧式所加的两步复原已经撤去。", "",
           "[《神义论》第一部 §§8–10](../catalog/texts/Leibniz.md#lbn-008)先从智慧说到若没有最好者便没有世界受造，"
           "继而请读者从已受造的世界判断。说明偏取其一的理由还用到《单子论》§§53–55，另列附证。"
           "相关命题已撤去给世界评分和给两项善加总的算法。", "",
           "## 康德的两部批判、德性论与人类学", "",
           "[A203，B248–249](notes/entries/01-KrV.md#0199)把球放上去，原来平坦的枕面凹下。"
           "枕面已有来历不明的凹痕时，康德接着说的是铅球不会因此随后出现。旧判断谈的是认出留下痕迹的原因。"
           "水面一例接着说明，状态有先后，直接作用至效果却可以不隔一刻。", "",
           "[《实践理性批判》AA V 69](notes/entries/02-KpV.md#0397)请读者设想自己也属于这种秩序。"
           "从漠然对待他人的急难说到意志的冲突，再读《奠基》AA IV 423。"
           "由我自己立下的法则使我丧失获援的一切希望，式中改用可能场合。", "",
           "[德性论 §13](systems/parallel/Kant.md#tribunal)把控告者每次都将败诉列在推论中。"
           "[《实用人类学》第二节](notes/KantStudy.md#判断的外在检验)说明何时须借助旁人的判断。"
           "误听的频率和两张统计表来自早先的构造，这一版按原段读数学家、听者和发表见解的作者。", "",
           "## 《道德经》《论语》与宋明著述", "",
           "[王弼本第四十八章](../catalog/texts/Daodejing.md#ddj-048)说「損之又損，以至於無為」。"
           "现把「以至於」读作达到，列为前提。原先为造作量编的自然数等级已经撤去。"
           "[第七十七章](../catalog/texts/Daodejing.md#ddj-077)根据「損」「補」「奉」各自所及读上下文。", "",
           "[《论语》〈子路〉](../catalog/texts/Analects.md#lyu-026)从民能有所措手足逐一追溯诸条件，"
           "用的是本章前后相承的五个「則」。[朱熹的格物补传](../catalog/texts/SongMing.md#smr-022)"
           "说久用其力，一旦贯通，下文才说表里精粗无不到、全体大用无不明。这次依此写出同一处贯通的两层意思。", "",
           "三篇校读另附六十条证明，五十一条改写了公式。"
           "[子贡问政](notes/AnalectsStudy.md)依原章两次「必不得已」说明每次所余。"
           "[《道德经》第七十九章](notes/DaodejingStudy.md)分别列出「不令怨生」和「不念怨生」两种文本。"
           "[《朱子语类》卷十八](notes/SongMingStudy.md)借邻契比验说格物，证明只展开契上各处记载怎样相互比对。", "",
           "## 对照表", "",
           "旧题本与判词原样保留。下列新式都须按新的前提和结论单独阅读，旧式上的一致判断不能移用。"
           "附证的原位置用于追溯版本。", "",
           "| 位置 | 原书 | 现行命题和回译 | Lean |",
           "| --- | --- | --- | --- |"]
    for k, row in revisions().items():
        n = row["current"]
        if row["chapter"] == "numbered":
            prior = original[k]
            r = entries()[k]
            q = notes()[k]
            link = "notes/" + q["address"]
            title = k
            formula = r["formula"]
            _, path, line = r["proofs"][0][:3]
            name = r["name"]
        elif row["chapter"] == "chinese":
            prior = records["chapter"][k]
            r, book = han[k]
            proof, = r["proofs"]
            formula, name, line = r["formula"], proof["name"], proof["line"]
            path = proof["source"].removeprefix("corpus/")
            title, link = k, "../catalog/texts/" + book + ".md#" + k.lower()
        elif row["chapter"] == "reading":
            prior = records["reading"][k]
            r = cards[n]
            name, line, formula = n, r["line"], r["formula"]
            path = "systems/" + r["file"]
            link = "systems/parallel/" + r["author"] + ".md#" + n.split(".")[-1].lower()
            title = "逐项对读"
        elif row["chapter"] == "supplement":
            prior = records["supplement"][k] if k in records["supplement"] else later[k]
            if k not in records["supplement"] or "symbols" in prior:
                require((prior.get("symbols") or prior["formula"]) == row["old_explicit"], k)
            formula, _, link, _, path = extras[n]
            name, line = n, companion()[n]["line"]
            require(row["explicit"] == companion()[n]["expanded"], name)
            title = "校记"
        else:
            prior = later[k]
            r = variants[n]
            link, formula, name, path, line = (r[x] for x in ("address", "formula", "name", "path", "line"))
            title = "正文附证"
        require(name == row["name"] and formula == row["formula"] and prior["formula"] == row["prior"], k)
        slug = name.split(",")[0].rsplit(".", 1)[-1]
        doc.append(f"| {title} | {row['locator']} | [{row['title']}]({link}) | [`{slug}`]({path}#L{line}) |")
    data = ("\n".join(doc) + "\n").encode()
    target = ROOT / "REVISIONS.md"
    if args.write:
        target.write_bytes(data)
    require(target.read_bytes() == data, "Rebuild REVISIONS.md")
    print(len(revisions()), "changes checked against both editions")


if __name__ == "__main__":
    report()
