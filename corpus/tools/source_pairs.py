"""Identify which parts of a paired reading were revised."""
from pathlib import Path
from functools import lru_cache
import re, csv, json, hashlib
def jl(p):
 with p.open(encoding='utf8') as f:return list(map(json.loads,f))
def js(p):return json.loads(p.read_text(encoding='utf8'))
def norm(t):return re.sub(r'#L\d+(?:-L?\d+)?','',t).strip()
def seal(x):
 raw=json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode()
 return hashlib.sha256(raw).hexdigest()
@lru_cache(None)
def entries(c):
 doc={};forms=jl(c/'data/theorems.jsonl')
 override=js(c.parent/'catalog/annotations.json')
 for p in (c/'notes/readings').glob('*.jsonl'):
  for g in jl(p):
   for item in g['items']:
    k=item['id']
    if k.isdigit():
     v=forms[int(k)-1]
     doc[k]={
      '出处':[g['location'],g['source'],g['words'],v['anchors']],
      '段意':[g['title'],g['context']],
      '中文':{a:b for a,b in item.items() if a not in ('id','name','record','line')},
      '英文':[v['structural_english'],v['readings']],
      '公式':override.get(v['name'],v)['formula'],
      'Lean':[v['name'],v['lean_signature']],'Lean 源码':code(c,v['file'],v['line'])}
 return doc
@lru_cache(None)
def lookup(c):
 with (c/'notes/Tractatus.tsv').open(encoding='utf8') as f:
  d={'T'+x['number']:x for x in csv.DictReader(f,delimiter='\t')}
 for k,v in js(c/'passages.json').items():d[k]=v
 for r in js(c/'systems/alignments.json'):d[r['theorem']]={k:v for k,v in r.items()if k!='line'}
 for r in jl(c/'systems/variant-types.jsonl'):d[r['name']]={k:v for k,v in r.items()if k not in ('line','article')}
 for p in (c/'notes/companion').glob('*.md'):
  for s in re.split(r'(?m)^## S(\d+)\n',p.read_text(encoding='utf8'))[2::2]:d[s.split(chr(96))[1]]=norm(s)
 return d
@lru_cache(None)
def lines(p):return p.read_text(encoding='utf8').splitlines()
@lru_cache(None)
def entry_keys(c):
 return {v['Lean'][0]:k for k,v in entries(c).items()}
def state(c,k,link,ref):
 if k.isdigit():return entries(c)[k]
 if k.startswith('P'):
  path=c/link
  raw=lines(path)[int(ref.split('第 ')[1].split()[0])-1]
  targets=[lines(path.parent/f)[int(n)-1].strip() for f,n in re.findall(r'\]\(<?([.\w/-]+\.lean)#L(\d+)',raw)]
  return {'正文':norm(raw),'链接':targets}
 if k.startswith('S'):
  path=c/link.partition('#')[0]
  raw=path.read_text(encoding='utf8').split(chr(96)+ref+chr(96))[1].splitlines()[0]
  f,n=re.search(r'\]\(<?([.\w/-]+\.lean)#L(\d+)',raw).groups()
  return {'校读':lookup(c)[ref], 'Lean 源码':code(c,(path.parent/f).resolve().relative_to(c.resolve()),int(n))}
 if k.startswith('C'):
  name=lookup(c)[k]['theorem']
  item=entries(c)[entry_keys(c)[name]]
  return {'校读':lookup(c)[k],**{label:item[label] for label in ('公式','Lean','Lean 源码')}}
 if k.startswith('L'):return {'附证':(c/link).read_text(encoding='utf8').split('theorem '+ref)[-1].split('\n\n')[0]}
 return {'校读':lookup(c)[k if k[0]in'CT'else ref]}

def code(c,f,n):
 """Declaration text up to the next command in the corpus layout."""
 src=lines(c/f)
 start=n-1
 end=n
 while end<len(src):
  line=src[end]
  if line and not line[0].isspace() and re.match(r"(?:@\[|/[-]|--|(?:theorem|lemma|abbrev|def|end|namespace|section|instance|noncomputable|open|variable|structure|inductive|private)\b)",line):break
  end+=1
 return '\n'.join(src[start:end]).rstrip()

from argparse import ArgumentParser
from collections import Counter
from check_corpus import ROOT, require

HERE=ROOT/'review'
DATA=ROOT/'data/source_pairs.jsonl'
REV='7707a405e08ca9fcd2b50824e46a5bd0b5449b4f'
FROZEN='https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/tree/'+REV+'/corpus'
TITLES={'01': '康德《纯粹理性批判》', '02': '康德《实践理性批判》', '03': '康德《判断力批判》', '07': '黑格尔《逻辑学》', '08': '弗雷格', '09': '罗素', '10': '维特根斯坦', '11': '卡尔纳普', '15': '韦瑟森', 'tract': '《逻辑哲学论》逐号释读', 'extras': '补证、正文附证与论文选例', 'prose': '正文、校记及导读'}
TEAMS={'01': 'AB', '02': 'AB', '03': 'AB', '07': 'BC', '08': 'BC', '09': 'AC', '10': 'AB', '11': 'AC', '15': 'BC', 'tract': 'BC', 'extras': 'AB', 'prose': 'AC'}
SHA='2264b6a7b80d25bc56c65cb99d3ef3292ce207945af13437ce316695a05bed0f'
DIM=['原典与释义','自然语言与公式','公式与 Lean']
LABELS='EQDUN'
def numbered():
 result={}
 for group,first,last in [('01',1,326),('02',327,516),('03',517,740),('07',1444,1787),
                          ('08',1788,2358),('09',2359,2886),('10',2887,3195),('11',3196,3543),
                          ('15',4110,4391)]:
  result.update({str(i).zfill(4):group for i in range(first,last+1)})
 return result

def clean(txt):
 return txt.replace('&','&amp;').replace('<','&lt;').replace('>','&gt;').replace('|','&#124;').replace('[','&#91;').replace(']','&#93;').replace(chr(96),'&#96;').replace('*','&#42;')

def audit(rows):
 require(hashlib.sha256(DATA.read_bytes()).hexdigest()==SHA,'Frozen independent assessments')
 keys=numbered()
 require(len(rows)==len(set(r['id']for r in rows))==3987,'Unique units')
 require(keys=={r['id']:r['group']for r in rows if r['id'].isdigit()},'Numbered units')
 require(Counter(r['group']for r in rows if not r['id'].isdigit())==
         Counter(tract=283,extras=101,prose=481),'Additional units')
 for r in rows:
  k=r['id']
  require(set(r['reviews'])==set('AB' if r['group']=='prose' and k>='P275' else TEAMS[r['group']])and len(r['reviews'])==2,k)
  for code,judgment,proposal in r['reviews'].values():
   require(len(code)==3 and set(code)<=set(LABELS) and judgment and proposal,k)
   if k.isdigit():require('N'not in code,k)
   if 'D'in code or 'U'in code:require(r['note'],k+' decision')
  require(r['after']==seal(state(ROOT,k,r['path'],r['reference'])),k+' reading has changed')
  require((r['before']!=r['after'])==bool(r['edits']),k+' revision')

def pair(r):return [a[0]for a in r['reviews'].values()]
def any_code(r,key):return any(key in code for code in pair(r))
def fraction(n,d):return f'{n:,} / {d:,}（{100*n/d:.1f}%）'if d else '—'
def stats(rows):
 a=['| 对应层次 | 两评同判 | 两评均 E | 至少一评 D | 至少一评 U | 任一评 N |',
    '| --- | ---: | ---: | ---: | ---: | ---: |']
 for j,label in enumerate(DIM):
  cc=[(x[j],y[j])for x,y in map(pair,rows) if 'N' not in (x[j],y[j])]
  counts=[fraction(sum(x==y for x,y in cc),len(cc)),fraction(cc.count(('E','E')),len(cc)),
          sum('D' in p for p in cc),sum('U'in p for p in cc),len(rows)-len(cc)]
  a+=['| '+label+' | '+' | '.join(map(str,counts))+' |']
 return a
def summary(rows):
 base=[r for r in rows if r['id'].isdigit()]
 a=['# 原典、释义、公式与 Lean 的独立双评','',
    '[全库目录](../../catalog/GUIDE.md) · [本轮评阅底本]('+FROZEN+') · [两份判读与处置数据](../data/source_pairs.jsonl) · [核验程序](../tools/source_pairs.py)','',
    '三位同一模型的 AI 评阅者分开工作，每项交给其中两位。评阅依据是同一版文本、所引原典和项目中的证明。各自提交判读后，主笔据原段和证明复核，修改正文、释读或证明。分开评阅仍可能有共同误读。','',
    '本轮覆盖上次集中修订涉及的九组编号命题，共 **3,122 条**。另编入与这些改动有关的校读和段落。一个论证可以同时出现在编号命题、选例和正文中，各组按各自单位计数。','',
    '## 查阅各组','',
    '| 底本范围 | 条目 | 两评三项全同 | 至少一评指出偏差 | 本次有改动 |',
    '| --- | ---: | ---: | ---: | ---: |']
 for b,title in TITLES.items():
  rr=[r for r in rows if r['group']==b]
  a.append(f"| [{title}]({b}.md) | {len(rr)} | {sum(len(set(pair(r)))==1 for r in rr)} | "
           f"{sum(any_code(r,'D') for r in rr)} | {sum(bool(r['edits'])for r in rr)} |")
 a+=['','## 编号命题的判读','',
     '下表统计修改前的两份意见。两评同判计入双方都注明范围限制的情形。两评均 E 只计算两位都认为该层表达吻合的条目。任一评为 N 即从该层分母中扣除。','',
     *stats(base),'',
     '原典与释义一栏包括段落归属、论证次序、例证和条件。第二栏检查自然语言和公式所说的对象、范围、量词、推理方向。第三栏核对展示式与 Lean 声明和证明。判词反映评阅者对这些对应关系的判断。编译及类型核验另见[检查说明](../README.md)。','',
     '## 判词与修订','',
     '从左到右的三个字母依次指原典与释义、自然语言与公式、公式与 Lean。','',
     '| 记号 | 含义 |','| --- | --- |',
     '| E | 就这一层而言，表达吻合。 |',
     '| Q | 需要保留限定，涉及重构所加前提、局部推论、模型或辅助证明。 |',
     '| D | 指出实质偏差，须回到原段或证明复查。 |',
     '| U | 现有材料不足以确定。 |',
     '| N | 这一层不适用。 |','']
 a+=['表内的改动按编号或段落计。Lean 表示声明签名，Lean 源码包括声明和证明。正文链接依所指的代码内容比较，单纯的行号平移不计入。同一段释义供几条命题共用时，各条都标明段意有改动。原判词照录，修改后的条目可从各组编号进入。改后的编译、引用及公式检查与这轮判读分别留档。','',
     '底本沿用书内页码及各版校记。有关扫描、转录、译文及异文的限制，见[版本目录](../../catalog/GUIDE.md#专题与版本)。弗雷格遗稿所用英译及罗素第 124 页的校补，依各书校记所列版本。','',
     '逐号释读按原书题号，正文按底本所在文件的行序。C 为论文选例，S 为本轮补证顺序号，R 为正文对读，V 为变式，L 为附证，P 为段落。部分附证和段落只涉及可比的层次。单条中的修改建议另存于数据文件。']
 return a

def section(group,rr):
 title=TITLES[group]
 a=['# '+title+' · 独立双评','',
    '[各组与判词说明](README.md) · [评阅底本]('+FROZEN+') · [完整记录](../data/source_pairs.jsonl)','',
    '每组三个字母从左到右表示原典与释义、自然语言与公式、公式与 Lean。E 吻合，Q 有限定，D 偏差，U 待查，N 不适用。两份判词均针对底本，条目链接指向修订稿。','',
    *stats(rr),'']
 if group=='prose':a+=['段落按底本的文件名和行号定位。各行先列底本段首供查找。P001–P274 由 A、C 分读，P275–P481 由 A、B 分读。','']
 if group=='extras':a+=['补证的 S 号按本轮顺序分配。点入编号可见原文件的补证号和 Lean 名。','']
 a+=['| 条目 | '+' | '.join('评阅 '+v for v in (['A','C 或 B'] if group=='prose' else TEAMS[group]))+' | 复核与改动 |',
     '| --- | --- | --- | --- |']
 for r in rr:
  k=r['id']
  ref=clean(r['reference'])
  if group=='extras':ref=ref.rsplit('.',1)[-1]
  if group=='prose':ref=Path(r['path']).stem+' · '+ref
  addr='['+k+'](../'+r['path']+')<br>'+ref
  comments=['**'+agent+' · '+code+'**　'+clean(why) for agent,(code,why,_) in r['reviews'].items()]
  revision='、'.join(r['edits'])
  if r['note']:revision+=('<br>'if revision else '')+clean(r['note'])
  a+=['| '+' | '.join([addr,*comments,revision or '—'])+' |']
 return a

def main():
 parser=ArgumentParser(description=__doc__)
 parser.add_argument('--write',action='store_true')
 args=parser.parse_args()
 rows=jl(DATA)
 audit(rows)
 if args.write:HERE.mkdir(exist_ok=True)
 def render(name,a):
  f=HERE/(name+'.md')
  expected=('\n'.join(a)+'\n').encode()
  if args.write:f.write_bytes(expected)
  require(f.read_bytes()==expected,'Regenerate '+name)
 render('README',summary(rows))
 for b in TITLES:
  render(b,section(b,[r for r in rows if r['group']==b]))
 print(len(rows),'pairs checked, including',len(numbered()),'numbered entries')
if __name__=='__main__':main()
