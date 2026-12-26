# 维勒曼　医生的预告、护士的传记与合作的起点

## 护士听见怎样的预告会照办

[〈认识上的自由〉第 50 页注 6](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=57>)既有化验室，也有放扫帚的壁橱。前一处医生说了，护士大概就会去。后一处他说了也要落空。[nurse](../systems/arguments/Velleman.lean#L312) 只在已知能说准的地方之间换预告。这里把范围放宽，另查从手头几条证据能保住哪些预告。

[Fits](checks/VellemanStudy.lean#L8) 把医生说什么记作输入，护士送病人去哪儿记作输出。s 取手术室。输入为空表示医生沉默，输出为空表示病人留在原地。先给定两条，医生说手术室，护士便送去手术室，医生沉默，护士就不动。后一条取自[第 57 页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=64>)传记揭示的因果关系，还把「不会送去手术室」加强成「哪儿也不去」。E 另列出已有把握医生说了护士就去的地点。这份记录只收肯定的根据，没列入的地点仍待查。

[untried](checks/VellemanStudy.lean#L36) 暂让 E 空着。护士可以听见什么去什么地方，也可以只听到手术室才动。两种反应都符合已经给出的两条，但医生改说化验室，前一种使他说准，后一种使他说错。[supported](checks/VellemanStudy.lean#L22) 让地点任意多。凡与证据相容的反应都能让医生说准的，恰好是手术室和 E 里的各处。证明把 [cautious](checks/VellemanStudy.lean#L12) 留作见证，它在范围以外一概不动，在其余场合又[完全符合已给的证据](checks/VellemanStudy.lean#L17)。因而只查明本次转送确实靠了这句话，还未查明[第 53 页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=60>)着重说的另一件事，即另说一句也会得到相应结果。

## 传记写定以后，医生还要读它

[第 57 页注 11](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=64>)说，传记作者知道医生会照读、护士会照办，本来有好几个去处可以写。这次先让传记写下 d，再看医生读了这一条会说什么。记载的只是去处。医生是否照读，护士若不照办是否会改送别处，都暂不限定。

[entry](checks/VellemanStudy.lean#L49) 按现有证据检验传记有没有把握写准。若要对所有符合记录的护士反应都写准，先试其中一位完全照办的护士。她最终得去 d，医生读完便得说 d。既然他说 d，再用前一节的结果，d 还须在有把握的范围内。两项齐备，也就够了。这里只检验凭有限证据能否保证一条记载属实。若另知护士听见任何地点都会把病人送去手术室，便不能再用那位完全照办的护士作见证。

[twoReaders](checks/VellemanStudy.lean#L63) 让化验室也在 E 里。把书翻到「手术室」，逢什么念什么的医生和一心要送病人去手术室的医生都会说同一句话。传记作者若换写「化验室」，前一位仍能使传记写准，后一位只会说手术室。后一位的愿望在读过预告以后也没有变。[第 58–59 页注 13](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=65>)特地把这点列为故事的条件。[contrarian](checks/VellemanStudy.lean#L80) 只给两个选项，医生看见预告便挑另一项，护士次次照办。医生次次说准，传记却无论先写哪一处都会写错。维勒曼也没有担保总能写成一本交给当事人看了仍然准确的书。

[earlierBelief](checks/VellemanStudy.lean#L89) 把医生前一天相信的「不会去化验室」固定下来。将后来的两条去向分别代进去，只有去手术室时这句话才真。[第 59–61 页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=66>)借此说明，改换今天的假设，不必连昨晚相信过什么也换掉。这里只查信念的真假，信赖传记的根据另由故事交代。

## 两个人都做和都等对方先做

[〈决定怎样决定〉附录第 234 页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=241>)说，若两人都要对方先做，合作就无从开始。[第 236 页注 35](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=243>)又提到各自把行动系在对方的行动上。[mirror](../systems/arguments/Velleman.lean#L410) 试的是双方做与否同真同假。只写这层关系，两人都做完全合式。

[oneGoesFirst](checks/VellemanStudy.lean#L117) 让阿方斯在第零刻做，加斯东在第一刻做。两人都做，只有加斯东等到了对方先做。[Waits](checks/VellemanStudy.lean#L99) 要求每次动手以前，另一方都已动过手。[cannotStart](checks/VellemanStudy.lean#L102) 容许两人反复行动，从第零刻起逐刻检查。若此前谁都没有做过，这一刻无论谁动手，都缺先行的一方。于是每一刻都动不了。

这一步用了时间从第零刻依次往后数的条件。[withoutFirst](checks/VellemanStudy.lean#L130) 改用全体整数作时刻，两人在每一刻都行动，各自都能指出对方在前一刻已经行动。这样的历史没有第一次。附录说的困难正在从尚未动手到开始合作这一步。
