"""Build the Chinese essays' concordance, offline reader and proof audit.

The edited alignment and control files are inputs. Lean checks the printed
formulae and the refutations of the specified alterations. This checks the
logical distinction being illustrated, without grading either translation.
"""
from collections import Counter
import csv
from functools import lru_cache
from html import escape
import io
import json
from pathlib import Path
import re
import sys
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from check_corpus import ROOT, declarations, require, run
from logic_check import cases
from study_notes import supplementary, ESSAYS
from commentary import commentary_chapters
from chinese_reader import add_chinese
from carnap_tables import audit as carnap_tables

HERE = ROOT / "systems"
CAT = ROOT.parent / "catalog"
TESTS = {"Transitions": 11, "Construction": 6, "Practice": 13, "ChapterTests": 5}
AUTHORS = dict(Aristotle="亚里士多德", Descartes="笛卡尔", Spinoza="斯宾诺莎",
               Leibniz="莱布尼茨", Hume="休谟", Kant="康德", Hegel="黑格尔",
               Marx="马克思", Frege="弗雷格", Husserl="胡塞尔", Russell="罗素",
               Wittgenstein="维特根斯坦", Carnap="卡尔纳普", MacFarlane="麦克法兰",
               Brandom="布兰顿", Velleman="维勒曼", Weatherson="韦瑟森")
WEB = ("https://github.com/superpeterlinkai-png/"
       "formalization-of-philosophical-arguments-public/blob/main/")
LINK = re.compile(r"\[([^\]]+)\]\((<[^>]+>|[^\s()]+)\)")
BASE = re.compile(r"\.\./(PhilosophyLean/\w+\.lean)#L([0-9]+)$")
ARG_FIELDS = set("author theorem file line source location words gloss context formula back limit".split())
TEST_FIELDS = set("theorem old new note counter test line".split())


@lru_cache(None)
def lines(path):
    return path.read_text(encoding="utf8").splitlines()


def data(name):
    return json.loads((HERE / (name + ".json")).read_text(encoding="utf8"))


def references():
    """Only the base theorems go here. Definition links are checked separately."""
    inventory = {(r["file"], r["line"]): r["name"] for r, _ in cases()}
    # Bind each Chinese label to one particular declaration. Some unchanged
    # statements occur inside revised paragraphs and have no revision record.
    with (ROOT / "data" / "revisions.jsonl").open(encoding="utf8") as handle:
        captions = {r["name"]: r["caption"] for r in map(json.loads, handle) if "caption" in r}
    retained_labels = {
        "PhilosophyLean.KantCritiques.KrV.APath1781.mediatedPredication": "经由物体概念把谓词用于金属",
        "PhilosophyLean.KantCritiques.KpV.Deduction.positiveDetermination": "积极规定",
        "PhilosophyLean.Spirit.virtue_and_world": "德性与世道",
        "PhilosophyLean.Spirit.law_test_underdetermines": "形式审查的证明",
        "PhilosophyLean.HegelLogic.noCriterion": "同样没有一项可据以区别",
        "PhilosophyLean.HegelLogic.ratios": "两个位置都随之改变",
        "PhilosophyLean.HegelLogic.uniqueSpecies": "恰属一项",
        "PhilosophyLean.HegelSyllogism.firstFigure": "第一格",
        "PhilosophyLean.HegelSyllogism.twoMiddles": "不同规定作中项",
        "PhilosophyLean.HegelSyllogism.oneMiddleTwoUniversals": "同一个中项",
        "PhilosophyLean.HegelEncyclopedia.judgmentByKind": "足以确定其中一项",
        "PhilosophyLean.HegelEncyclopedia.experienceWider": "已属经验",
        "PhilosophyLean.HegelEncyclopedia.QualityAndQuantity.equalBlocks": "数 n 个 u",
        "PhilosophyLean.HegelEncyclopedia.densityScaling": "这个比保持不变",
        "PhilosophyLean.HegelEncyclopedia.expansionAltersDensity": "比重便改变",
        "PhilosophyLean.HegelEncyclopedia.deathBlocksRecognition": "承认本身也就失去了实存",
        "PhilosophyLean.Frege.Book.Series.pathIff": "跟随",
        "PhilosophyLean.Frege.Book.Original133.n133": "末项",
        "PhilosophyLean.Frege.Book.Original133.strictOrder": "换序",
        "PhilosophyLean.Frege.Book.Original133.backTo1884": "1884 年的读法",
        "PhilosophyLean.Frege.Book.Admission.formula133": "直接证明",
        "PhilosophyLean.Frege.Book.Admission.additionAdmission": "存在和唯一的证明",
        "PhilosophyLean.Frege.Book.Units.noIndividualTest": "都有那项性质",
        "PhilosophyLean.Frege.Book.Concepts.removalNotSubtraction": "取去 1″ 和 1‴",
        "PhilosophyLean.Frege.Book.Concepts.countByStrokes": "逐项记录",
        "PhilosophyLean.Frege.Book.Concepts.poles": "凡是极都在两者之中",
        "PhilosophyLean.Frege.Book.ObjectModel.exactCondition": "给各个数外延配一个对象",
        "PhilosophyLean.Frege.Book.Independent.Ray.locateValues": "一种取法",
        "PhilosophyLean.Frege.Book.Recognition.expand": "展开",
        "PhilosophyLean.Frege.Book.Other.conflictingExtension": "同第二式抵触",
        "PhilosophyLean.Frege.Book.NewNumbers.irrationalWitness": "用有理数分割构造平方根",
        "PhilosophyLean.Frege.Book.ObjectModel.finiteCodes": "从 1 起逐次前进",
        "PhilosophyLean.Frege.Book.ObjectModel.infinityCode": "得号码 0",
        "PhilosophyLean.Russell.threeClausesIffDescription": "三项条件的合写",
        "PhilosophyLean.Tractatus.factsDetermine": "列尽成立者",
        "PhilosophyLean.TractatusAnalysis.negativeFromPositive": "否定事实",
        "PhilosophyLean.Tractatus.varyOne": "只改其中一项",
        "PhilosophyLean.TractatusAnalysis.anyTwo": "有四种配合",
        "PhilosophyLean.Tractatus.pictureBipolar": "同一幅图",
        "PhilosophyLean.TractatusAnalysis.twoComparisons": "两种情形",
        "PhilosophyLean.TractatusAnalysis.comparisonNeeded": "判定这幅图所需的事实",
        "PhilosophyLean.TractatusAnalysis.recoverDomain": "可能的结合",
        "PhilosophyLean.TractatusAnalysis.catalogueObjects": "同样的结合可能",
        "PhilosophyLean.TractatusAnalysis.truePictures": "真图的全体",
        "PhilosophyLean.TractatusAnalysis.separateFailure": "必需的结合可以落空",
        "PhilosophyLean.TractatusForm.senseDepends": "罗素的读法",
        "PhilosophyLean.TractatusForm.flipReference": "不再成立",
        "PhilosophyLean.TractatusForm.noUnconditionalPicture": "两个名称组成的图",
        "PhilosophyLean.TractatusForm.failedDescription": "合取就假",
        "PhilosophyLean.TractatusAnalysis.scopeOfFailure": "所得却是假",
        "PhilosophyLean.TractatusAnalysis.expansionEnds": "每替换一次，所有记号的数值之和都减小",
        "PhilosophyLean.TractatusElucidation.terminalBelow": "展开到末项",
        "PhilosophyLean.TractatusAnalysis.noDefinition": "再没有可用的定义",
        "PhilosophyLean.TractatusAnalysis.projectionAtEnd": "各个末项有所指",
        "PhilosophyLean.TractatusAnalysis.allContexts": "两种展开能不能继续会合",
        "PhilosophyLean.TractatusAnalysis.exactCondition": "终式处处唯一",
        "PhilosophyLean.TractatusAnalysis.analysisByEntries": "会合条件",
        "PhilosophyLean.TractatusElucidation.argumentPrototype": "在有限的原型外再添一层",
        "PhilosophyLean.TractatusAnalysis.typedApplication": "等于比它多一层的原型",
        "PhilosophyLean.TractatusAnalysis.expansionValue": "转到 Fu 上",
        "PhilosophyLean.TractatusAnalysis.substitutionRange": "取得这个值",
        "PhilosophyLean.TractatusAnalysis.diagonalTest": "代入 R 自己",
        "PhilosophyLean.TractatusElucidation.repeatedLetter": "多了一笔",
        "PhilosophyLean.TractatusOperations.crossDefinition": "定义析取",
        "PhilosophyLean.TractatusProjection.usableRule": "给出同一首交响曲",
        "PhilosophyLean.TractatusAnalysis.Projection.twoWays": "能否互译",
        "PhilosophyLean.TractatusProjection.discAndScore": "同一首交响曲",
        "PhilosophyLean.Tractatus.projectionComposes": "逐个译过去",
        "PhilosophyLean.Tractatus.projectionTruth": "逐层翻译",
        "PhilosophyLean.Tractatus.limitsOfVocabulary": "译文所能分辨的差别",
        "PhilosophyLean.TractatusAnalysis.rangeOfVariable": "取得同一个值",
        "PhilosophyLean.TractatusElucidation.showsCoincidence": "是否恒真",
        "PhilosophyLean.TractatusElucidation.sharedArgument": "仍可一真一假",
        "PhilosophyLean.Tractatus.allSentencesDetermined": "各个真值复合句",
        "PhilosophyLean.TractatusOperations.rowCount": "二的 n 次方行",
        "PhilosophyLean.TractatusOperations.twoRows": "四行依次为 WW、FW、WF、FF",
        "PhilosophyLean.TractatusReview.fourthTable": "WW–W 或 WWFW",
        "PhilosophyLean.TractatusTable.allPrinted": "这十六种写法",
        "PhilosophyLean.TractatusTable.exhaust": "四个位置任填 W 或 F",
        "PhilosophyLean.TractatusTable.fullTable": "一个表达式",
        "PhilosophyLean.Tractatus.extremes": "「下雨或不下雨」",
        "PhilosophyLean.TractatusElucidation.inspectExtremes": "列出整张表",
        "PhilosophyLean.TractatusElucidation.distinguishesWorlds": "留下某些行而排除另一些行",
        "PhilosophyLean.Wittgenstein.single_iff_inclusion": "q 的每个真值根据也是 p 的真值根据",
        "PhilosophyLean.Tractatus.senseInclusion": "前提都已排除",
        "PhilosophyLean.Tractatus.reciprocal": "相互推出",
        "PhilosophyLean.TractatusProjection.falseAntecedent": "仍能由它推出 p",
        "PhilosophyLean.Tractatus.bothGround": "合取",
        "PhilosophyLean.TractatusTable.commonAssertion": "同时肯定两者",
        "PhilosophyLean.Wittgenstein.disjunctive_syllogism": "推出 q",
        "PhilosophyLean.Wittgenstein.nor_encodes_disjunction": "(p∣q)∣(p∣q)",
        "PhilosophyLean.Wittgenstein.nor_encodes_negation": "p∣p",
        "PhilosophyLean.Tractatus.consequenceAsTautology": "一个恒真的蕴涵式",
        "PhilosophyLean.TractatusTable.ratios": "倒过来",
        "PhilosophyLean.Tractatus.certaintyCount": "两次计数",
        "PhilosophyLean.Tractatus.independentHalf": "两个独立的基本命题",
        "PhilosophyLean.Tractatus.disjointComposite": "给定 p，求「q 或 r」",
        "PhilosophyLean.TractatusOperations.guardNoTest": "说不成一句有真假的话",
        "PhilosophyLean.TractatusOperations.cubeAmbiguity": "逐点对调前后",
        "PhilosophyLean.TractatusOperations.hiddenCoordinate": "没有说到的那一点",
        "PhilosophyLean.TractatusOperations.sameRange": "只要取值范围相同",
        "PhilosophyLean.TractatusReview.differentThird": "经一和二到三",
        "PhilosophyLean.TractatusReview.separateVariables": "这两个中间位置都填不满",
        "PhilosophyLean.TractatusReview.series_without_repeats": "略去",
        "PhilosophyLean.TractatusTable.avoidEndpoints": "也都异于两端",
        "PhilosophyLean.TractatusReview.seriesJoin": "两段接续起来",
        "PhilosophyLean.TractatusReview.seriesLeast": "包含 R 的最小传递关系",
        "PhilosophyLean.Tractatus.noInstance": "没有任何 x 满足 f",
        "PhilosophyLean.TractatusOperations.universalByDenial": "每个 x 都满足 f",
        "PhilosophyLean.TractatusOperations.plugTruth": "先算出各处的值再代入",
        "PhilosophyLean.Tractatus.successiveN": "逐一改写成树",
        "PhilosophyLean.Tractatus.tableCorrect": "从任一张给定的真值表造出式子",
        "PhilosophyLean.Tractatus.everyFiniteTruthFunction": "能写成二元 N 的树",
        "PhilosophyLean.TractatusExponent.finiteTransition": "接到各个末端",
        "PhilosophyLean.TractatusOperations.evenSeries": "整列",
        "PhilosophyLean.TractatusOperations.noTreeForAll": "任何有限树",
        "PhilosophyLean.TractatusExponent.expandedCount": "变成两份，外面再添一个",
        "PhilosophyLean.TractatusExponent.returnTable": "回到原值",
        "PhilosophyLean.TractatusExponent.recoverSyntax": "认出做过多少次",
        "PhilosophyLean.TractatusExponent.recoverCriterion": "后继相同能认出前一项相同",
        "PhilosophyLean.TractatusOperations.leastSeries": "从首项施行有限次运算能得到的那些项",
        "PhilosophyLean.TractatusElucidation.eliminateClasses": "让指数取遍自然数",
        "PhilosophyLean.TractatusElucidation.arithmeticExactly": "直接按指数来读",
        "PhilosophyLean.TractatusExponent.threeExamples": "整个蕴涵式是重言式",
        "PhilosophyLean.TractatusExponent.counterRows": "把前提同结论的否定合取",
        "PhilosophyLean.TractatusElucidation.sameLogicalPatterns": "同样的重复位置",
        "PhilosophyLean.TractatusExponent.forAllAtOneWorld": "有一人不死",
        "PhilosophyLean.TractatusExponent.proofPreserves": "从重言式得到重言式",
        "PhilosophyLean.TractatusElucidation.processAndResult": "所有分枝都得真",
        "PhilosophyLean.TractatusElucidation.consequenceProof": "有限前提的一切逻辑后果",
        "PhilosophyLean.TractatusElucidation.oneStartingFormula": "这一条",
        "PhilosophyLean.Tractatus.iterationsMultiply": "将做两次这个运算再做两次",
        "PhilosophyLean.TractatusExponent.twoByTwo": "做四次",
        "PhilosophyLean.TractatusExponent.appliedEquality": "从一个有关事实的陈述走到另一个",
        "PhilosophyLean.TractatusExponent.fixedOperationFails": "接写和重复以后",
        "PhilosophyLean.TractatusExponent.interchangeable": "处处相互替换",
        "PhilosophyLean.TractatusLimits.significantLaw": "它不成立的情形",
        "PhilosophyLean.Tractatus.meshExact": "处处画准",
        "PhilosophyLean.TractatusLimits.generalRenaming": "任意物质点",
        "PhilosophyLean.TractatusLimits.generalStillExcludes": "一处不合",
        "PhilosophyLean.TractatusLimits.markedAlternative": "单独描述其中一件",
        "PhilosophyLean.TractatusLimits.oppositeSegments": "这一转法",
        "PhilosophyLean.Tractatus.noInduction": "截至今天日日升起，明天却没有升起",
        "PhilosophyLean.TractatusLimits.conditionalNexus": "另外给出一项联系",
        "PhilosophyLean.TractatusLimits.differentPlaces": "同一时刻在两处的粒子不能是同一个",
        "PhilosophyLean.TractatusLimits.elementaryPair": "有真例也有假例",
        "PhilosophyLean.Tractatus.colourExclusion": "两色同时同处",
        "PhilosophyLean.TractatusLimits.inTheDeed": "只凭行动确定奖惩",
        "PhilosophyLean.Assessment.anaphora_witness": "两人有一件共同相信的事",
        "PhilosophyLean.Assessment.extension_obstruction": "对同一句味觉断言的重评",
        "PhilosophyLean.Assessment.taste_comparison": "给同一句话定真值的办法",
        "PhilosophyLean.Assessment.diagonal_fragment": "添上否定、再用合取连接",
        "PhilosophyLean.Assessment.hales_frame_criterion": "甲所能到达的地方，乙也都能到达",
        "PhilosophyLean.Assessment.sentence_assignments": "没有自由变元的句子",
        "PhilosophyLean.Assessment.sitting_criterion": "到了三点就按三点的姿势评",
        "PhilosophyLean.Assessment.overlapping_worlds": "每一个这样的世界里遍取赋值",
        "PhilosophyLean.Assessment.now_noy_hunger": "吉姆饿了，过一阵不饿了",
        "PhilosophyLean.Assessment.Consequence.aesthetic_parameter": "「那幅画美」",
        "PhilosophyLean.Assessment.billy_endorsement": "比利说的都是真的",
        "PhilosophyLean.Assessment.fox_uniformity": "等值式对所有 x 都成立",
        "PhilosophyLean.Assessment.Retraction.diagonal_agreement_off_diagonal_retraction": "两种解释",
        "PhilosophyLean.Assessment.Applications.disagreement_quantifiers": "两种评估的比较",
        "PhilosophyLean.Assessment.Applications.change_not_challenge": "Yuk 说动了 Yum",
        "PhilosophyLean.Assessment.TasteCases.pairing": "各自品评的究竟是什么",
        "PhilosophyLean.Assessment.Applications.constant_flavor": "风味不变",
        "PhilosophyLean.Assessment.TasteCases.uninhabited": "没有感知者的世界",
        "PhilosophyLean.Assessment.Applications.standards_shift": "固定一套标准",
        "PhilosophyLean.Assessment.Applications.factivity_all_pairs": "事实性的证明",
        "PhilosophyLean.Assessment.Applications.no_neutral_observer": "没有这样的评估语境",
        "PhilosophyLean.Assessment.Applications.history_equivalence": "在此时彼此可及",
        "PhilosophyLean.Assessment.Applications.peirce_scope": "「明天不晴」的两种语序",
        "PhilosophyLean.Assessment.Applications.truth_table_limit": "析取真值表",
        "PhilosophyLean.Assessment.Applications.disjoint_not_intersection": "使所有句子都通过",
        "PhilosophyLean.Assessment.Applications.jake_branches": "回到图 9.1",
        "PhilosophyLean.Assessment.Applications.cases_rule_limit": "分类证明",
        "PhilosophyLean.Assessment.Applications.modal_duals": "「不可能」与「必定不」",
        "PhilosophyLean.Assessment.Applications.boston_china": "图 10.2 只留下上海和北京",
        "PhilosophyLean.Assessment.Applications.factual_update": "原信息里满足前件的世界",
        "PhilosophyLean.Assessment.Applications.yalcin": "「乔在波士顿，同时又可能不在波士顿」",
        "PhilosophyLean.Assessment.Applications.dry_streets": "下雨的世界一个都不能留下",
        "PhilosophyLean.Assessment.Applications.something_true": "相信了至少一件真事",
        "PhilosophyLean.Assessment.Applications.inherited_duty": "行动要求的传递性",
        "PhilosophyLean.Assessment.Applications.gaps_suffice": "还没排除的出错可能",
        "PhilosophyLean.Velleman.Doables.splitting_rationalizes": "将所做和所弃一起记下",
        "PhilosophyLean.Weatherson.ConditionalInquiry.oneMoreQuestion": "多关心一道题",
        "PhilosophyLean.Weatherson.loses_date": "沿用表 4.4 的推导",
        "PhilosophyLean.Weatherson.loses_date_by_witness": "至少有一张许可的非空表，各列都肯定蓝句",
        "PhilosophyLean.Weatherson.mortenChoice": "把两件一道给定",
        "PhilosophyLean.Weatherson.Checking.checkingScales": "两秤读数的比较",
        "PhilosophyLean.Weatherson.tori_concurrent": "把她正在做的事合在一起看",
        "PhilosophyLean.Weatherson.Checking.toriTestimony": "够不够使听者知道",
        "PhilosophyLean.Weatherson.SearchCosts.reachReverses": "严格偏好的逆转",
        "PhilosophyLean.Weatherson.SearchCosts.noPriorCalculationAtEveryLevel": "每一层计算都要等更高一层先完成",
        "PhilosophyLean.Weatherson.Changes.evidenceIdentity": "这个解释下",
        "PhilosophyLean.Weatherson.format_sensitive": "取信方法的安全性",
        "PhilosophyLean.Weatherson.Changes.cannotReadOffSignal": "根据屏幕上的这一句",
        "PhilosophyLean.Weatherson.Games.tableEightOne": "第一行的期望才严格较高",
        "PhilosophyLean.Weatherson.Games.mixedDamascus": "表 8.3",
        "PhilosophyLean.Weatherson.Games.upDownEquilibria": "双方都只取期望收益最大的行动",
        "PhilosophyLean.Weatherson.Games.symmetryStep": "两方都占满",
        "PhilosophyLean.Weatherson.Games.notForcedUp": "若 A 可以在这两项中任选",
        "PhilosophyLean.Weatherson.Forecasts.observerBound": "逐项加总",
        "PhilosophyLean.Weatherson.Games.sharedForecast": "容许 B 与 C 对 A 的预测相同",
        "PhilosophyLean.Weatherson.Thresholds.conjunctionAtAnyLine": "按严格介于零与一之间的任意有理门槛构造一例",
        "PhilosophyLean.Weatherson.Forecasts.sameForecastDifferentQuestions": "是否还留着另一列",
        "PhilosophyLean.Weatherson.EvidenceGame.manyAverages": "给四十五任何正的权重",
        "PhilosophyLean.Weatherson.SignalLaw.sectionIntegral": "逐条量出列方猎鹿的部分",
        "PhilosophyLean.Weatherson.NoisySignals.tenRounds": "表 9.6 的前十轮",
        "PhilosophyLean.Weatherson.SignalLaw.exAnteBound": "这一段上的增益",
        "PhilosophyLean.Weatherson.Asymmetric.realisedTable": "在 x＝4(L−9)/(L＋1) 处",
        "PhilosophyLean.Weatherson.Asymmetric.matchingCut": "人的切换点",
        "PhilosophyLean.Weatherson.Asymmetric.twoSurvivingPairs": "恒计入 p 配以人的切换点四，恒排除 p 配以切换点零",
        "PhilosophyLean.Weatherson.testimonyCut": "在证言例中",
        "PhilosophyLean.Weatherson.horizonAlone": "单有近处可推、远处不可推",
        "PhilosophyLean.Weatherson.inferredNotBasic": "新增观察后可以再走一步",
        "PhilosophyLean.Weatherson.BasicReasons.forgottenOrigin": "再推一轮",
        "PhilosophyLean.Weatherson.BasicReasons.signsAsEvidence": "同样处理这一要求",
        "PhilosophyLean.Weatherson.BasicReasons.signsAsReasons": "这条推理",
        "PhilosophyLean.Weatherson.BasicReasons.counterfactualAndGround": "原来这次推断的毛病",
        "PhilosophyLean.Weatherson.Power.informationNeeded": "能这样选对的方法"
    }
    require(not captions.keys() & retained_labels.keys(), "Check revised label")
    captions.update(retained_labels)
    require(len(captions) == len(set(captions.values())), "Ambiguous proof captions")
    seen = set()
    for author in AUTHORS:
        heading = ""
        essay = HERE / (author + ".md")
        for n, line in enumerate(lines(essay), 1):
            if line.startswith("#"):
                heading = line.lstrip("# ")
            for label, url in LINK.findall(line):
                m = BASE.fullmatch(url)
                if not m:
                    continue
                name = inventory.get((m[1], int(m[2])))
                plain = label.strip(chr(96))
                if name is None:
                    source = lines(ROOT / m[1])[int(m[2])-1]
                    require(source.startswith(("def " + plain + " ", "structure " + plain + " ",
                                               "inductive " + plain + " ")), url)
                else:
                    if plain == captions.get(name):
                        seen.add(name)
                    else:
                        require(plain == name.split(".")[-1], url + " " + label)
                    yield author, heading, n, name, m[1], int(m[2])
    require(seen == set(captions), "Unused proof captions")


def check_formula(value):
    """Lean terms in this edition use explicit binders and an occasional let."""
    require(value and not re.search(
        r"[\r\n\\#\x60\"]|--|/-|-/|\b(sorry|admit|sorryAx|unsafe|axiom|by|macro|elab|run_meta|theorem)\b",
        value), value)
    require(re.fullmatch(r"[\w .,:;!≥≤≠⟩⟨∧∨↔→¬∀∃∘+()\[\]{}*<>=^'|/∣×%∈&-]+", value), value)


def check_declaration(path, line, theorem):
    name = theorem.split(".")[-1]
    require(0 < line <= len(lines(path)) and re.match(
        r"theorem " + re.escape(name) + r"(?=\s|:|$)", lines(path)[line-1]), theorem)


@lru_cache(None)
def study():
    readings, tests = {}, {}
    require({p.stem for p in (HERE / "arguments").glob("*.lean")} == AUTHORS.keys(),
            "Check author modules")
    for r in data("alignments"):
        name, author = r["theorem"], r["author"]
        require(set(r) == ARG_FIELDS and all(str(v).strip() for v in r.values()), name)
        require(name not in readings and name.startswith("Read." + author + "."), name)
        require(author in AUTHORS and r["file"] == f"arguments/{author}.lean", name)
        require(r["source"].startswith("https://") and not re.search("[<>\\s]", r["source"]), name)
        check_formula(r["formula"])
        check_declaration(HERE / r["file"], r["line"], name)
        readings[name] = r
    for t in data("controls"):
        require(set(t) == TEST_FIELDS and all(str(v).strip() for k, v in t.items() if k != "new"), str(t))
        name = t["theorem"]
        r = readings[name]
        require(name not in tests and t["test"] == "Scope." + r["author"] +
                ".altered_" + name.split(".")[-1], name)
        require(t["old"] != t["new"] and r["formula"].count(t["old"]) == 1, name)
        altered = r["formula"].replace(t["old"], t["new"])
        check_formula(altered)
        check_declaration(HERE / r["file"], t["line"], t["test"])
        tests[name] = dict(t, altered=altered)
    for a in AUTHORS:
        names = [k for k, r in readings.items() if r["author"] == a]
        probes = [tests[k]["test"] for k in names if k in tests]
        path = HERE / "arguments" / (a + ".lean")
        require(len(probes) >= 2 and sorted(declarations(path)) == sorted(names + probes), a)
    return readings, tests


def audit_module(path, checks, expected, *, printed=None):
    names = list(declarations(path))
    require(len(names) == len(set(names)) == expected, path.stem)
    if printed is not None:
        from companion import command, signatures
        checks += command(names)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / path.name
        src.write_text(path.read_text(encoding="utf8") + "\n" + checks +
                       "".join(f"#print axioms {name}\n" for name in names), encoding="utf8")
        log = run(ROOT, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(src))
    results = re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
    require([name for name, _ in results] == names, path.name + " axiom report")
    if printed is not None:
        printed.update(signatures(names, log.split("'" + names[0] + "' ", 1)[0]))
    for name, deps in results:
        require({s.strip() for s in deps.split(",") if s.strip()} <=
                {"Classical.choice", "propext", "Quot.sound"}, name)
    print(path.stem, len(names), "tested,", sum(not s for _, s in results), "without axioms")
    return results


def table(header, rows):
    buf = io.StringIO(newline="")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return buf.getvalue().encode("utf8")


def lean_audit():
    require("version 4.8.0," in run(ROOT, "env", "lean", "--version"), "Use Lean 4.8.0")
    require({f.stem for f in HERE.glob("*.lean")} == TESTS.keys(), "Unexpected test module")
    audited = []
    for module, count in TESTS.items():
        audited += audit_module(HERE / (module + ".lean"), "", count)
    readings, tests = study()
    for a in AUTHORS:
        checks = [f"open Read.{a}\n"]
        for name, r in readings.items():
            if r["author"] == a:
                checks.append(f'example : ({r["formula"]}) := @{name}\n')
                if name in tests:
                    t = tests[name]
                    checks.append(f'example : ¬ ({t["altered"]}) := @{t["test"]}\n')
        audited += audit_module(HERE / "arguments" / (a + ".lean"), "".join(checks), len(checks)-1)
    print(len(readings), "reconstructions,", len(tests), "alterations refuted,",
          len(audited), "proofs,", sum(not s for _, s in audited), "without reported axioms")
    return table(("theorem", "standard_axioms"), audited)


def locations():
    """Keep a paragraph and heading for every first occurrence, in reading order."""
    found = {}
    by_line = {r["file"] + "#L" + str(r["line"]): name for name, r in study()[0].items()}
    require(len(by_line) == len(study()[0]), "One argument per Lean declaration")
    for a in AUTHORS:
        heading = ""
        for n, line in enumerate(lines(HERE / (a + ".md")), 1):
            if line.startswith("#"):
                heading = line.lstrip("# ")
            for label, ref in LINK.findall(line):
                if ref.startswith("arguments/"):
                    name = by_line.get(ref)
                    require(name is not None and study()[0][name]["author"] == a, ref)
                    # A prose link can describe the step in the language of the essay.
                    # An identifier in a link must still name the exact declaration.
                    if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", label):
                        require(name == "Read." + a + "." + label, ref + " " + label)
                    found.setdefault(name, (heading, n))
    require(list(found) == list(study()[0]), "Check argument links and reading order")
    return found


def concordances():
    readings, tests = study()
    loc = locations()
    for a, zh in AUTHORS.items():
        result = [f"# {zh}　逐项对读与反例", "",
                  f"[回到本章](../{a}.md) · [总目](../README.md) · [定义与证明](../arguments/{a}.lean)", "",
                  "原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。"
                  "公式明列本次读法所加的条件。回译须连同这些条件阅读。"
                  "下列改写是编辑为检验范围特意设计的，不能归给原作者。", ""]
        last = None
        for name, r in readings.items():
            if a != r["author"]:
                continue
            heading, n = loc[name]
            if last != heading:
                result.extend(["## " + heading, ""])
                last = heading
            key = name.split(".")[-1]
            url = WEB + f"corpus/systems/{a}.md?plain=1#L{n}"
            result.extend([f"### {key}", "",
                           f"[{r['location']}](<{r['source']}>) · [正文第 {n} 行]({url}) · "
                           f"[Lean 第 {r['line']} 行](../{r['file']}#L{r['line']})", "",
                           f"> {r['words']}", "", r["gloss"], "", r["context"], "",
                           "~~~lean", r["formula"], "~~~", "",
                           "**回译**　" + r["back"], "", "**范围**　" + r["limit"], ""])
            if name in tests:
                t = tests[name]
                result.extend(["**编者另设的条件检验**　" + t["note"], "", "~~~lean", t["altered"], "~~~", "",
                               f"[反例与反证](../{r['file']}#L{t['line']})　{t['counter']}", ""])
        yield "parallel/" + a + ".md", ("\n".join(result)).encode("utf8")


def citation(url):
    raw, _, anchor = url.partition("#")
    path = (HERE / raw).resolve()
    require(path.is_relative_to(ROOT.parent) and path.is_file(), url)
    if anchor and path.suffix == ".md":
        headers = {re.sub(r"[^\w -]", "", x.lstrip("# ").lower()).replace(" ", "-")
                   for x in lines(path) if x.startswith("#")}
        require(anchor in headers, url)
    if path.suffix == ".lean" and anchor:
        require(re.fullmatch("L[0-9]+", anchor), url)
        n = int(anchor[1:])
        require(0 < n <= len(lines(path)), url)
        require(re.match(r"(?:theorem|lemma|def|structure|inductive) ", lines(path)[n-1]), url)
    return WEB + path.relative_to(ROOT.parent).as_posix() + ("#" + anchor if anchor else "")


def lean_text(path, n):
    code = lines(path)
    end = n
    while end < len(code) and (not code[end] or code[end].startswith(" ")):
        end += 1
    return "\n".join(code[n-1:end]).rstrip()


def read_data():
    by_id, by_line = {}, {}
    notes = json.loads((ROOT / "passages.json").read_text(encoding="utf8"))
    for r, _ in cases():
        ref = "../" + r["file"] + "#L" + str(r["line"])
        by_line[ref] = r
        if r["case"]:
            by_id[f"C{r['case']:02}"] = r
    for chapter in commentary_chapters():
        with chapter.open(encoding="utf8") as file:
            for item in map(json.loads, file):
                by_id[item["id"]] = item
    return by_line, by_id, notes


def rich(raw, render):
    parts, pos = [], 0
    require(raw.count("](") == len(LINK.findall(raw)), raw)
    def plain(s):
        # Parse only text nodes. URLs and literal products in code survive intact.
        return re.sub(r"\x60([^\x60]+)\x60|\*([^*\n]+)\*",
                      lambda m: f"<code>{m[1]}</code>" if m[1] else f"<em>{m[2]}</em>", escape(s))

    for m in LINK.finditer(raw):
        parts.extend([plain(raw[pos:m.start()]), render(m)])
        pos = m.end()
    parts.append(plain(raw[pos:]))
    return "".join(parts)


def article(author, render):
    parts = []
    rows = lines(HERE / (author + ".md"))
    n = 0
    while n < len(rows):
        line = rows[n]
        n += 1
        if not line:
            continue
        if line.startswith("|"):
            start = n
            labels = line.strip("|").split("|")
            require(re.fullmatch(r"[- |:]+", rows[n]), line)
            n += 1
            parts.append(f'<div class="matrix" data-line="{start}"><table><thead><tr>' +
                         "".join(f"<th>{escape(x.strip())}</th>" for x in labels) +
                         "</tr></thead><tbody>")
            while n < len(rows) and rows[n].startswith("|"):
                cells = rows[n].strip("|").split("|")
                require(len(cells) == len(labels), rows[n])
                parts.append("<tr>" + "".join(f"<td>{escape(x.strip())}</td>" for x in cells) + "</tr>")
                n += 1
            parts.append("</tbody></table></div>")
            continue
        heading = re.match(r"^(#{1,3}) ", line)
        tag = f"h{len(heading[1])}" if heading else "p"
        raw = line.lstrip("# ") if tag != "p" else line
        parts.append(f'<{tag} data-line="{n}">{rich(raw, render)}</{tag}>')
    require(sum(x.startswith("<h1 ") for x in parts) == 1, author)
    return "\n".join(parts)


def dataset():
    by_line, by_id, notes = read_data()
    readings, tests = study()
    args = {r["file"] + "#L" + str(r["line"]): r for r in readings.values()}
    cards, articles, used, sources = {}, [], set(), {}
    index = {a: [] for a in AUTHORS}
    with (ROOT / "paper/cases.csv").open(encoding="utf-8-sig", newline="") as f:
        case_book = {f"C{int(r['id']):02}": r["author"] for r in csv.DictReader(f)}
    chapters = set()
    ledger = {}
    for chapter in commentary_chapters():
        for line in lines(chapter):
            ledger[json.loads(line)["id"]] = chapter.stem

    def snippet(src, n):
        path = src.resolve().relative_to(ROOT).as_posix()
        sources.setdefault(path, None)
        return dict(path=path, line=n, proof=WEB + f"corpus/{path}#L{n}")

    for author, zh in AUTHORS.items():
        def render(m):
            label, ref = m[1], m[2].strip("<>")
            title = escape(label.strip(chr(96)))
            if ref.startswith(("http://", "https://")):
                return f'<a href="{escape(ref)}" target="_blank" rel="noopener noreferrer">{title}</a>'
            if ref.startswith("../READINGS.md#c"):
                row = by_id[ref.rsplit("#", 1)[-1].upper()]
                ref = "../" + row["file"] + "#L" + str(row["line"])
            href = citation(ref)
            if ref == "../../catalog/texts/" + author + ".md":
                return f'<button class="showall" data-chapter="{author}">{title}</button>'
            if ref == "parallel/" + author + ".md":
                return f'<button class="showall" data-list="{author}">{title}</button>'
            if ref.endswith(".md") and ref[:-3] in AUTHORS:
                return f'<a class="cross" href="#{ref[:-3]}">{title}</a>'
            if ref.startswith("../notes/"):
                file, _, anchor = ref.rpartition("#") if "#" in ref else (ref, "", "")
                doc = Path(file).stem
                if file.endswith(".md") and doc in {d for docs in ESSAYS.values() for d in docs}:
                    return f'<button class="ref" data-cmd="doc:{doc}/{escape(anchor)}">{title}</button>'
                if file.endswith("Points.html"):
                    return f'<button class="ref" data-cmd="points">{title}</button>'
            row = by_line.get(ref)
            key = ref.rsplit("#", 1)[-1].upper()
            if key in by_id:
                row = by_id[key]
            if ref in args:
                r = args[ref]
                require(r["author"] == author, ref)
                details = dict(title=r["theorem"], loc=r["location"], group="逐项对读",
                               text=r["words"], gloss=r["gloss"], note=r["context"], back=r["back"],
                               limit=r["limit"], formula=r["formula"], source=r["source"],
                               **snippet(HERE / r["file"], r["line"]))
                if r["theorem"] in tests:
                    t = tests[r["theorem"]]
                    details["control"] = dict(note=t["note"], counter=t["counter"], formula=t["altered"],
                                              **snippet(HERE / r["file"], t["line"]))
            elif row and "proofs" in row:
                require(ref.split("/")[-1].split(".")[0] == author and key == row["id"], ref)
                if re.fullmatch(r"[A-Z]+-[0-9]+", label):
                    require(key == label, ref + " " + label)
                chapters.add(key)
                snippets = [dict(name=p["name"], **snippet(ROOT.parent / p["source"], p["line"]))
                            for p in row["proofs"]]
                details = dict(title=key + " · " + row["title"], loc=row["work"] + " · " + row["locator"],
                               text=row["source_words"], note=row["source_reading"], group="分章对照",
                               back=row["back_translation"], limit=row["scope_note"],
                               formula=row["formula"], source=row["source_url"], symbols=row["symbols"],
                               other=snippets[1:], **snippets[0])
            elif row:
                note = notes.get(f"C{row['case']:02}", {}) if row["case"] else {}
                loc = " · ".join(dict.fromkeys(
                    x["work"] + (" · " + x["locator"] if x["locator"] else "") for x in row["readings"]))
                details = dict(title=row["name"], loc=note.get("locator", loc),
                               work=row["readings"][0]["work"], item=row.get("case_title"),
                               note=note.get("reading"), back=note.get("back_translation"),
                               limit=note.get("scope_note"), source=note.get("edition_url"),
                               formula=row["formula"], signature=row["lean_signature"],
                               archived=[x["english"] for x in row["readings"]],
                               structural=row["structural_english"], group="基础声明" if not note else
                               ("原文案例 C%02d" % row["case"]), **snippet(ROOT / row["file"], row["line"]))
            elif ".lean#L" in ref:
                file, n = ref.split("#L")
                src = (HERE / file).resolve()
                if src.parent == HERE:
                    used.add((src.stem, int(n)))
                details = dict(title=label, loc=ref, group="补充检验或定义", **snippet(src, int(n)))
            else:
                return f'<a href="{escape(href)}" target="_blank" rel="noopener noreferrer">{title}</a>'
            cards[ref] = dict(details, href=href, author=author)
            if ref not in index[author]:
                index[author].append(ref)
            return f'<button class="ref" data-key="{escape(ref)}">{title}</button>'

        body = article(author, render)
        articles.append(dict(author=author, name=zh, body=body))
        # C cases and the seven chapter concordances are available even
        # where the essay does not cite a result in its running text.
        for key, book in ledger.items():
            if book == author:
                render((None, key, f"../../catalog/texts/{author}.md#" + key.lower()))
        for key, book in case_book.items():
            if book == author:
                render((None, key, "../READINGS.md#" + key.lower()))
        for ref, item in by_line.items():
            if item["readings"][0]["work"].split(" · ")[0] == author:
                render((None, item["name"].split(".")[-1], ref))
    expected = {(mod, n) for mod in TESTS for n, line in enumerate(lines(HERE / (mod+".lean")), 1)
                if line.startswith("theorem ")}
    require(used == expected, "Review test links " + str(used ^ expected))
    require(set(args) <= set(cards), "Missing reading in offline edition")
    print(len(articles), "essays,", len(chapters), "chapter IDs,", len(cards), "reader links")
    require(len(chapters) == 346 and set(by_line) <= cards.keys(), "Incomplete offline edition")
    chapter_ids = {}
    add_chinese(articles, cards, index, chapter_ids, snippet, WEB)
    supplement = supplementary(cards, index, snippet, WEB, LINK)
    require(chapter_ids.keys().isdisjoint(supplement['ids']), 'Overlapping reading IDs')
    supplement['ids'].update(chapter_ids)
    require(len(supplement['ids']) == 4970, 'Reading inventory')
    from terms import connect
    glossary = connect(cards, snippet)
    from variants import attach
    attach(cards)
    return dict(articles=articles, cards=cards, index=index, glossary=glossary, **supplement,
                files={p: "\n".join(lines(ROOT / p)) for p in sorted(sources)})


def reader():
    content = json.dumps(dataset(), ensure_ascii=False, separators=(",", ":"))
    template = (ROOT / "tools/reader.html").read_text(encoding="utf8")
    require(template.count("/*READINGS*/") == 1, "Expected one insertion point")
    page = template.replace("/*READINGS*/", content.replace("<", r"\u003c"))
    buf = io.BytesIO()
    with ZipFile(buf, "w") as z:
        # Compare the actual member, allowing different zlib versions.
        info = ZipInfo("Reader.html")
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        z.writestr(info, page.encode("utf8"), compress_type=ZIP_DEFLATED, compresslevel=8)
    return buf.getvalue()


def save(name, content, write):
    path = HERE / name
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    elif name.endswith(".zip"):
        with ZipFile(path) as saved, ZipFile(io.BytesIO(content)) as fresh:
            require(saved.namelist() == fresh.namelist() == ["Reader.html"], path)
            require(saved.read("Reader.html") == fresh.read("Reader.html"), "Regenerate " + name)
    else:
        require(path.read_bytes() == content, "Regenerate and review " + name)


def build(write=False, verify=True):
    require({p.stem for p in HERE.glob("*.md") if p.stem not in {"README", "VARIANTS"}} == AUTHORS.keys(), "Essay inventory")
    refs = list(references())
    print("Base declarations cited", len({r[3] for r in refs}), Counter(r[0] for r in refs))
    save("references.csv", table(("author", "section", "paragraph_line", "theorem",
                                  "file", "declaration_line"), refs), write)
    for name, content in concordances():
        save(name, content, write)
    require({p.stem for p in (HERE / "parallel").glob("*.md")} == AUTHORS.keys(), "Concordance inventory")
    if verify:
        carnap_tables()
        save("axioms.csv", lean_audit(), write)
    save("Reader.zip", reader(), write)


if __name__ == "__main__":
    build("--write" in sys.argv, "--render-only" not in sys.argv)
