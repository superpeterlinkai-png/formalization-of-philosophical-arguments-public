import PhilosophyLean.HegelSpiritRight

namespace Recheck.GPR

open PhilosophyLean.RightDevelopment

-- @1163 意志设下一项规定又将其扬弃，知道自己所设的是自己的规定，并能从中抽离。若经这样设定和扬弃而返回自身，能抽离又表明不受其束缚，便是同一规定既属于这个意志、又不束缚它，意志也正经由它返回自身。|第 7 节正文说规定是自己的，附释末说意志就是这种返回自身的活动。式中每个环节都涉及同一规定。
theorem theDeterminationThroughWhichWillReturns {W C : Type}
    (will : W → Prop) (sets lifts owns canWithdraw binds returnsThrough : W → C → Prop)
    (movement : ∀ w, will w → ∃ c, sets w c ∧ lifts w c)
    (own : ∀ w c, will w → sets w c → owns w c ∧ canWithdraw w c)
    (free : ∀ w c, canWithdraw w c → ¬ binds w c)
    (back : ∀ w c, will w → sets w c → lifts w c → returnsThrough w c) :
    ∀ w, will w → ∃ c, sets w c ∧ lifts w c ∧ owns w c ∧ ¬ binds w c ∧ returnsThrough w c := by
  intro w hw
  obtain ⟨c,hs,hl⟩ := movement w hw
  obtain ⟨ho,hc⟩ := own w c hw hs
  exact ⟨c,hs,hl,ho,free w c hc,back w c hw hs hl⟩

-- @1202 设合乎法的契约要求双方彼此承认为人格和所有人，又不能使一方交出人格。若把一方全部劳动时间和全部生产交给另一方便会交出人格，那么在这样的契约中，双方有上述相互承认，且任何一方都不能把这两项一并交给另一方。|合读第 66、67、71、75 节。让与的限制来自人格的不可让与。第 71 节附释另把相互承认列为契约的前提。
theorem thePartyToTheContract {P : Type}
    (contract asPerson asOwner allTime allProducts personality : P → P → Prop)
    (persons : ∀ a b, contract a b → asPerson a b ∧ asPerson b a)
    (owners : ∀ a b, contract a b → asOwner a b ∧ asOwner b a)
    (total : ∀ a b, allTime a b → allProducts a b → personality a b)
    (limit : ∀ a b, contract a b → ¬personality a b ∧ ¬personality b a)
    (a b : P) (signed : contract a b) :
    (asPerson a b ∧ asOwner a b ∧ ¬(allTime a b ∧ allProducts a b)) ∧
    (asPerson b a ∧ asOwner b a ∧ ¬(allTime b a ∧ allProducts b a)) := by
  obtain ⟨⟨pa,oa⟩,pb,ob⟩ :=
    Property.recognitionPriorToTheContract P contract asPerson asOwner persons owners a b signed
  obtain ⟨na,nb⟩ := limit a b signed
  exact ⟨⟨pa,oa,fun ⟨t,p⟩ => na (total a b t p)⟩,
    ⟨pb,ob,fun ⟨t,p⟩ => nb (total b a t p)⟩⟩

-- @1240 设主体的一个目的已经实行，每次这样的实行保留目的内容，算作这位主体的行动。若主体知道自己的行动，行动又有应然的规定且同他人的意志相关，就有一次实行，这几项规定都属于它，目的的内容在其中也保留下来。|将第 109–110 节的「我的」与第 113 节行动的三项规定连在一起。只考察属于行动的目的实现，外在附加的后果另见第 118 节。
theorem purposeInTheAction {W I E C : Type} (inner : I → C) (outer : E → C)
    (purpose : W → I → Prop) (realizes : E → I → Prop)
    (action own others : W → E → Prop) (ought : E → Prop)
    (content : ∀ e i, realizes e i → outer e = inner i)
    (act : ∀ w i e, purpose w i → realizes e i → action w e)
    (knows : ∀ w e, action w e → own w e ∧ ought e)
    (relates : ∀ w e, action w e → others w e)
    (w : W) (i : I) (mine : purpose w i) (done : ∃ e, realizes e i) :
    ∃ e, realizes e i ∧ inner i = outer e ∧ action w e ∧ own w e ∧ ought e ∧ others w e := by
  obtain ⟨e,he,ho,hi⟩ := Morality.theSameContentAsInnerAndExecutedPurpose W I E C
    inner outer purpose realizes own content
    (fun v x y pv ry => (knows v y (act v x y pv ry)).1) w i mine done
  have ha := act w i e mine he
  exact ⟨e,he,hi,ha,ho,(knows w e ha).2,relates w e ha⟩

-- @1267 依这里转述的或然论，知道一个支持行动的好理由便可获准并且安心。若该理由只提供或然性，而且主体知道另有相左的理由，那么在这套说法中获准和安心仍同知道这两项理由、支持该行动的理由只给出或然性相容。|第 140 页把理由所给的或然性同良心所得的安稳连说。onlyProbable 修饰理由对行动的支持，不把良心的安稳换算成概率。
theorem securityOnAProbableGround {A G : Type}
    (known favours onlyProbable : A → G → Prop) (opposed : G → G → Prop)
    (allowed secure : A → Prop)
    (account : ∀ a, (∃ g, known a g ∧ favours a g) → allowed a ∧ secure a)
    (a : A) (facts : ∃ g h, known a g ∧ favours a g ∧ onlyProbable a g ∧ known a h ∧ opposed g h) :
    allowed a ∧ secure a ∧ ∃ g h, known a g ∧ favours a g ∧ onlyProbable a g ∧ known a h ∧ opposed g h := by
  obtain ⟨g,h,k,f,p,l,o⟩ := facts
  obtain ⟨ok,s,_⟩ := Conscience.aGroundInTheAccountOfProbabilism A G known favours opposed
    allowed secure account a ⟨g,h,k,f,l,o⟩
  exact ⟨ok,s,g,h,k,f,p,l,o⟩

-- @1267 若已知的好理由中有相反者，由主体作决断，而主体并不明说自己作决断是原则，仍把采纳的一个理由说成决定性的，那么依黑格尔在该段的归类，这种做法仍属伪善，而且能指出被如此提出的理由。|把主体作决断和主体怎样表述这项决断分别写出。归入伪善是黑格尔在 c 末尾作的判断，另列为归类的条件。
theorem whatIsGivenOutAsDecisive {A G : Type}
    (knownGood used presented : A → G → Prop) (opposed : G → G → Prop)
    (subjectDecides avowed hypocrisy : A → Prop)
    (decision : ∀ a g h, knownGood a g → knownGood a h → opposed g h → subjectDecides a)
    (account : ∀ a, subjectDecides a → ¬ avowed a → ∃ g, used a g ∧ presented a g)
    (classification : ∀ a g, subjectDecides a → ¬ avowed a → used a g → presented a g → hypocrisy a)
    (a : A) (conflict : ∃ g h, knownGood a g ∧ knownGood a h ∧ opposed g h)
    (tacit : ¬ avowed a) :
    subjectDecides a ∧ (∃ g, used a g ∧ presented a g) ∧ hypocrisy a := by
  obtain ⟨g,h,kg,kh,diff⟩ := conflict
  have d := decision a g h kg kh diff
  obtain ⟨r,u,p⟩ := account a d tacit
  exact ⟨d,⟨r,u,p⟩,classification a r d tacit u p⟩

-- @1382 设教会团体进入世俗关系就受国家法律约束。团体的教导是一种表达，涉及客观伦理原则时进入国家的领域。若一个处在世俗关系中的团体作了这类教导，那么受法律约束的是这个团体，进入国家领域的表达正是它的这项教导。|第 270 节附释分别从财产等外部关系和教义作为教导的内容说起。此处明列团体与这次教导的关系，所指限于涉及相应内容的教导。
theorem theCommunityAndItsTeaching {C T : Type} (worldly governed : C → Prop)
    (teaches : C → T → Prop) (expressed ethical concernsState : T → Prop)
    (law : ∀ c, worldly c → governed c)
    (speech : ∀ t, (∃ c, teaches c t) → expressed t)
    (scope : ∀ t, (∃ c, teaches c t) → expressed t → ethical t → concernsState t)
    (c : C) (outward : worldly c) (content : ∃ t, teaches c t ∧ ethical t) :
    governed c ∧ ∃ t, teaches c t ∧ ethical t ∧ expressed t ∧ concernsState t := by
  obtain ⟨t,tc,e⟩ := content
  exact ⟨law c outward,t,tc,e,PublicFaith.teachingAsAnExpression T
    (fun u => ∃ d, teaches d u) expressed ethical concernsState speech scope t ⟨c,tc⟩ e⟩

-- @1385 按第 209 节，人因其为人而作为普遍人格受到看待。若脚注所说的犹太人首先是人，已经给予的市民权利又能使受领者自觉作为法权人格而有效，进而促成心志的调和，那么每位在此获得权利的人都同时有这三项规定。|前一判断只用人之为人。后两项依赖黑格尔关于给予权利所起作用的论断。脚注明引第 209 节附释。
theorem humanStandingAndCivilRights {I : Type}
    (inTheNote human countsAsPerson granted senseOfLegalPersonality accord : I → Prop)
    (first : ∀ i, inTheNote i → human i)
    (person : ∀ i, human i → countsAsPerson i)
    (effect : ∀ i, inTheNote i → granted i → senseOfLegalPersonality i)
    (root : ∀ i, inTheNote i → senseOfLegalPersonality i → accord i) :
    ∀ i, inTheNote i → countsAsPerson i ∧ (granted i → senseOfLegalPersonality i ∧ accord i) := by
  intro i h
  refine ⟨person i (first i h),fun g => ?_⟩
  have e := effect i h g
  exact ⟨e,root i h e⟩

-- @1385 在脚注所设想的排斥情形中，若排斥会使受到指责的分离延续，且国家因轻视自己的客观制度及其力量而须为这样的延续负责，那么实施排斥的同一国家也正是须为这项后果负责的国家。|依脚注 hätte 和 wäre 所表示的反事实，变量限于这种设想下的国家与群体。这里记录黑格尔对这种排斥的批评。
theorem theEffectOfExclusion {S I : Type}
    (excludes persists answerable : S → I → Prop) (misjudgesItsInstitutions : S → Prop)
    (separation : ∀ s i, excludes s i → persists s i)
    (mistake : ∀ s i, excludes s i → misjudgesItsInstitutions s)
    (blame : ∀ s i, excludes s i → persists s i → misjudgesItsInstitutions s → answerable s i) :
    ∀ s, (∃ i, excludes s i) → ∃ i, excludes s i ∧ persists s i ∧ answerable s i := by
  rintro s ⟨i,h⟩
  have p := separation s i h
  exact ⟨i,h,p,blame s i h p (mistake s i h)⟩

-- @1411 若每桩未达协议却得到裁决的争执都诉诸战争，且争执全未达成协议，那么只要有一桩得到裁决，就有一桩既得到裁决又诉诸战争。|以争执为单位对齐条件。没有从未达协议单独推出得到裁决，也未从战争反推一定能裁决。
theorem warIfDecided {D : Type} (agree decide war : D → Prop)
    (only : ∀ d, ¬ agree d → decide d → war d)
    (impasse : ∀ d, ¬ agree d) (settled : ∃ d, decide d) :
    ∃ d, decide d ∧ war d := by
  obtain ⟨d,h⟩ := settled
  exact ⟨d,h,only d (impasse d) h⟩

-- @1411 若仲裁人能介入这桩争执须有当事国同意，而在未能协议时能够裁决它的途径只有战争，那么各国既不同意仲裁又未能协议时，每一种能裁决这桩争执的途径都经战争，且没有仲裁人能够介入。|第 333 节附释说仲裁人和调停人取决于特殊意志。第 334 节的「未能协议」另指争执本身。式中将这两个条件限于同一桩争执。
theorem arbitrationAndSettlement {D J R : Type}
    (canArbitrate consents : D → J → Prop) (agreement : D → Prop)
    (couldSettle byWar : D → R → Prop)
    (byConsent : ∀ d j, canArbitrate d j → consents d j)
    (only : ∀ d r, ¬agreement d → couldSettle d r → byWar d r)
    (d : D) (refused : ¬∃ j, consents d j) (unsettled : ¬agreement d) :
    (∀ r, couldSettle d r → byWar d r) ∧ ¬∃ j, canArbitrate d j := by
  exact ⟨fun r => only d r unsettled,fun ⟨j,h⟩ => refused ⟨j,byConsent d j h⟩⟩

-- @1429 若等级中担负中介的部分须单独存在，因而分为两院，分院给审议成熟以更大保障，又若中介部分赞同另一部分时能使其意见显得较少偏私，因而更有分量，那么这里既有审议的保障，也有在该项赞同时增加的分量。|把第 312 节的分院理由和第 313 节先后说到的效果连起来。后一个效果只在中介部分站到第二部分一边的条件下成立。
theorem whenTheMediatingPartConcurs {A : Type}
    (mediates separate divided deliberation concurs appearsImpartial stronger : A → Prop)
    (role : ∀ a, mediates a → separate a) (form : ∀ a, separate a → divided a)
    (security : ∀ a, divided a → deliberation a)
    (alignment : ∀ a, divided a → concurs a → appearsImpartial a)
    (weight : ∀ a, appearsImpartial a → stronger a) :
    ∀ a, mediates a → divided a ∧ deliberation a ∧ (concurs a → appearsImpartial a ∧ stronger a) := by
  intro a h
  obtain ⟨d,g⟩ := Deputation.theMediatingMomentAndTheTwoChambers A
    mediates separate divided deliberation role form security a h
  exact ⟨d,g,Deputation.theConditionsOfTheMediatingFunction A
    divided concurs appearsImpartial stronger alignment weight a d⟩

-- @1433 若一项舆论含有现实的需要，而议论具体措施时又有一项错误判断，那么它确有现实的需要作为内容，同时也含有一项不能当成正确判断的意见。|第 317 节连说现实的需要和对具体事件、措施的错误认识。意见所属的舆论相同。需要、措施和对措施的判断分属不同的变量。
theorem needsAndJudgmentsAboutMeasures {P N M J : Type}
    (need : P → N → Prop) (realNeed : N → Prop) (judgment : P → M → J → Prop)
    (mistaken correct : M → J → Prop)
    (conflict : ∀ m j, mistaken m j → ¬correct m j)
    (p : P) (content : ∃ n, need p n ∧ realNeed n)
    (expression : ∃ m j, judgment p m j ∧ mistaken m j) :
    ∃ n m j, need p n ∧ realNeed n ∧ judgment p m j ∧ ¬correct m j := by
  obtain ⟨n,h,r⟩ := content
  obtain ⟨m,j,q,e⟩ := expression
  exact ⟨n,m,j,h,r,q,conflict m j e⟩

-- @1439 若自我意识在国家中找到一项真理的现实，在宗教中感受并表象的就是这项真理，又在科学中以概念认识它，便有同一项真理具有上述四个谓述。|把末句宗教处的「感受和表象」逐项保留。四个谓述共用同一项真理，三处的自我意识也相同。
theorem feelingAndRepresentation {I T : Type}
    (actualInState feltInReligion representedInReligion knownInScience : I → T → Prop)
    (i : I) (t : T) (a : actualInState i t)
    (f : feltInReligion i t) (r : representedInReligion i t) (k : knownInScience i t) :
    ∃ u, actualInState i u ∧ (feltInReligion i u ∧ representedInReligion i u) ∧ knownInScience i u :=
  LastPart.forms_of_truth (actualInState i) (fun x => feltInReligion i x ∧ representedInReligion i x)
    (knownInScience i) t a ⟨f,r⟩ k

-- @1439 若有同一项真理在国家中为现实、在宗教中为感受和表象、在科学中为概念认识的对象，且科学这样认识它是就其在国家、自然和观念世界的表现而言，那么这三项表现所关乎的正是自我意识在前三处找到的那项真理。|原句在科学处继续使用「这一真理」。以同一项真理贯穿全句，分别以谓词写把握方式、以关系写表现。结论也记录这两列各自所指。
theorem manifestationsOfTheVerySameTruth {T M : Type}
    (actual feltAndRepresented comprehended : T → Prop)
    (shows : M → T → Prop) (state nature idealWorld : M)
    (modes : ∃ t, actual t ∧ feltAndRepresented t ∧ comprehended t)
    (manifested : ∀ t, comprehended t → shows state t ∧ shows nature t ∧ shows idealWorld t) :
    ∃ t, actual t ∧ feltAndRepresented t ∧ comprehended t ∧
      shows state t ∧ shows nature t ∧ shows idealWorld t := by
  obtain ⟨t,a,r,c⟩ := modes
  exact ⟨t,a,r,c,manifested t c⟩

namespace Grounds

variable {A G : Type}

/-- 第 140 节附释 c 论「能找到一个好理由」时所用的范围。 -/
def available (known goodFor : A → G → Prop) (a : A) :=
  ∃ g, known a g ∧ goodFor a g

/-- 将被采作决定性根据的理由保留下来。 -/
def cited (known goodFor putForward : A → G → Prop) (a : A) :=
  ∃ g, known a g ∧ goodFor a g ∧ putForward a g

-- @1267 能找到一个好理由，恰好可以从已知的理由中单独指出一个支持该行动的好理由。|表述的是「能找到」的存在条件。是否实际把这个理由说成决定性的，另由 putForward 记录。
theorem aGoodGround (known goodFor : A → G → Prop) (a : A) :
    available known goodFor a ↔ ∃ g, cited known goodFor (fun _ h => h = g) a := by
  constructor
  · rintro ⟨g,k,v⟩
    exact ⟨g,g,k,v,rfl⟩
  · rintro ⟨_,h,k,v,_⟩
    exact ⟨h,k,v⟩

-- @1267 给定所提出的好理由及另一项已知且与之相反的好理由。若相反的理由不能是同一项，那么提出了一项好理由，同时也知道另一项不同的好理由。|两项理由都限于本段所说的好理由。它们的相反关系是原文所述情形的一部分。主体以何者为据取决于它自己。
theorem opposedGrounds (known goodFor putForward : A → G → Prop)
    (opposed : G → G → Prop) (irreflexive : ∀ g, ¬opposed g g)
    (a : A) (facts : ∃ g h, known a g ∧ goodFor a g ∧ putForward a g ∧
      known a h ∧ goodFor a h ∧ opposed g h) :
    cited known goodFor putForward a ∧
      ∃ g h, known a g ∧ goodFor a g ∧ putForward a g ∧ known a h ∧ goodFor a h ∧ g ≠ h := by
  obtain ⟨g,h,k,v,p,l,w,o⟩ := facts
  exact ⟨⟨g,k,v,p⟩,g,h,k,v,p,l,w,by rintro rfl; exact irreflexive g o⟩

-- @1267 若没有一项已知理由可以支持这次行动，则即使主体提出某项理由，也不能就此说已经提出了一个已知且能支持行动的理由。|第 140 页说，仍要求由一个理由来决定，便留有客观性的痕迹。此式只展开这一要求对所举理由的限制。
theorem requirementOfAGround (known goodFor putForward : A → G → Prop)
    (a : A) (missing : ¬ available known goodFor a) :
    ¬ cited known goodFor putForward a := by
  rintro ⟨g,k,f,_⟩
  exact missing ⟨g,k,f⟩

end Grounds

namespace Interstate

variable {S : Type}

/-- 这里记的是国际法要求仍然开放的和平可能。 -/
def prospect (admissible : S → S → Prop) (peace : S → Prop) (s : S) :=
  ∃ t, admissible s t ∧ peace t

-- @1411 若彼此承认的国家即使在交战时仍保持这种联系，这项联系使战争应当过去，而这又要求保留和平的可能，那么交战而仍承认对方的国家有这项要求，并且战争被规定为应当过去。|第 338 节的 Vorübergehensollendes 保留了应当。所推出的是应维持和平的可能这一国际法规定。
theorem dutyToPreservePeace (war recognition bond oughtToPass mustKeepPeacePossible : S → Prop)
    (tie : ∀ s, war s → recognition s → bond s)
    (temporary : ∀ s, war s → bond s → oughtToPass s)
    (requirement : ∀ s, war s → oughtToPass s → mustKeepPeacePossible s) :
    ∀ s, war s → recognition s → bond s ∧ oughtToPass s ∧ mustKeepPeacePossible s := by
  intro s w r
  have b := tie s w r
  have t := temporary s w b
  exact ⟨b,t,requirement s w t⟩

-- @1411 若维持和平可能的要求包含尊重使节，也要求不得以内部制度、和平的家庭和私人生活以及私人为战争对象，那么这几项限制都适用于同一场须保留和平可能的战争。|「因此，例如」之后先列使节，接着从一般方面列出不得针对的对象。式中的 mustRespect 和 mustProtect 都表示对行为的要求。
theorem protectionsInWar {X : Type} (preserve mustRespect : S → Prop)
    (mustProtect : S → X → Prop) (institutions peacefulFamilyLife privateLife privatePersons : X)
    (envoys : ∀ s, preserve s → mustRespect s)
    (limits : ∀ s x, preserve s → (x = institutions ∨ x = peacefulFamilyLife ∨
      x = privateLife ∨ x = privatePersons) → mustProtect s x) :
    ∀ s, preserve s → mustRespect s ∧ mustProtect s institutions ∧
      mustProtect s peacefulFamilyLife ∧ mustProtect s privateLife ∧ mustProtect s privatePersons :=
  fun s p => ⟨envoys s p,limits s _ p (.inl rfl),limits s _ p (.inr (.inl rfl)),
    limits s _ p (.inr (.inr (.inl rfl))),limits s _ p (.inr (.inr (.inr rfl)))⟩

-- @1411 把和平的可能解释为还有一个可达的和平后续。若某次交战有保持这种可能的要求，且这一要求获得履行，就有一个从该次交战可达的和平后续。|从规范到履行还需「实际遵守」这一前提。后续关系的存在是对可能的解释，时间与结果的实际发生都未指定。
theorem aProspectWhenTheRequirementIsMet (required complied peace : S → Prop)
    (admissible : S → S → Prop)
    (met : ∀ s, required s → complied s → prospect admissible peace s)
    (cases : ∃ s, required s ∧ complied s) :
    ∃ s t, required s ∧ complied s ∧ admissible s t ∧ peace t := by
  obtain ⟨s,r,c⟩ := cases
  obtain ⟨t,h,p⟩ := met s r c
  exact ⟨s,t,r,c,h,p⟩

-- @1411 若交战时的彼此行为及和平时期授予他国国民的私人交往权主要依据民族习俗，俘获敌军人员属于前者，那么俘获和给予这种交往权都各有主要依凭的习俗。|第 339 节用 vornehmlich 限定习俗的作用。存在量词各取相关习俗，分别保留 im Kriege 和 im Frieden 的位置。
theorem customsOfTheNations {A C : Type} (wartime capture privateDealingsInPeace : A → Prop)
    (chieflyRestsOn : A → C → Prop)
    (prisoners : ∀ a, capture a → wartime a)
    (custom : ∀ a, wartime a ∨ privateDealingsInPeace a → ∃ c, chieflyRestsOn a c) :
    ∀ a b, capture a → privateDealingsInPeace b →
      ∃ c d, chieflyRestsOn a c ∧ chieflyRestsOn b d := by
  intro a b ha hb
  obtain ⟨c,h⟩ := custom a (.inl (prisoners a ha))
  obtain ⟨d,k⟩ := custom b (.inr hb)
  exact ⟨c,d,h,k⟩

/-- §334 将量词分别放在给定的一桩争执和它的可能结局上。 -/
def viaWar (admissible settled agree war : S → Prop) :=
  ∀ s, admissible s → ¬agree s → settled s → war s

-- @1411 若每一种允许的结局中，未达协议而了结争执都须经战争，且允许的结局一概未达协议，那么存在允许的已决结局，当且仅当存在允许的、既已决又经战争的结局。|只谈同一桩争执，遍历其可能结局。反向取同一见证。这里没有说一定实际出现其中哪一种。
theorem possibility (admissible settled agree war : S → Prop)
    (h : viaWar admissible settled agree war)
    (no : ∀ s, admissible s → ¬agree s) :
    (∃ s, admissible s ∧ settled s) ↔ ∃ s, admissible s ∧ settled s ∧ war s :=
  ⟨fun ⟨s,a,d⟩ => ⟨s,a,d,h s a (no s a) d⟩,fun ⟨s,a,d,_⟩ => ⟨s,a,d⟩⟩

-- @1411 所有允许的结局都要求未达协议而已决须经战争，这等价于不存在既允许、又未达协议且已决、却未经战争的结局。这里假定对每个结局都能判定是否经战争。|在给定结局集上分别检查必要条件和对例外的排除。反推时只用关于战争这一谓词的逐项排中。
theorem noException (admissible settled agree war : S → Prop)
    (casesWar : ∀ s, war s ∨ ¬ war s) :
    viaWar admissible settled agree war ↔
      ¬∃ s, admissible s ∧ ¬ agree s ∧ settled s ∧ ¬ war s := by
  constructor
  · exact fun h ⟨s,a,n,d,w⟩ => w (h s a n d)
  · intro bad s a n d
    exact (casesWar s).resolve_right fun nw => bad ⟨s,a,n,d,nw⟩

end Interstate

end Recheck.GPR

