import PhilosophyLean.FregeRussellBooks

/- F. Hartogs, Über das Problem der Wohlordnung (1915), S. 438–443.
   用关系表示单射。固定宇宙，序型是子域上良序的等价类，包含空初段。
   明列排中律，不从一族存在证明抽出一族代表元。 -/
namespace Recheck.Hartogs
open PhilosophyLean.Russell.Book
universe u
variable {A B E : Type u}
abbrev EM := ∀ P : Prop, P ∨ ¬ P

/- 域外的项不进入初段。对已经到达的项 y，任何比它早的项仍在域内。 -/
structure W (A : Type u) where
  dom : A → Prop
  lt : A → A → Prop
  down : ∀ {x y}, dom y → lt x y → dom x
  irr : ∀ {x}, dom x → ¬ lt x x
  tr : ∀ {x y z}, dom z → lt x y → lt y z → lt x z
  cmp : ∀ {x y}, dom x → dom y → x ≠ y → lt x y ∨ lt y x
  first : ∀ P : A → Prop, (∃ x, dom x ∧ P x) →
    ∃ x, dom x ∧ P x ∧ ∀ y, P y → ¬ lt y x

def full {R : A → A → Prop} (w : WellOrdered R) : W A where
  dom _ := True
  lt := R
  down _ _ := trivial
  irr _ := w.1.diverse _
  tr _ := w.1.trans
  cmp _ _ := w.1.connected _ _
  first := by
    rintro P ⟨a,_,pa⟩
    obtain ⟨x,px,m⟩ := w.2 P ⟨a,pa⟩
    exact ⟨x,trivial,px,m⟩

def cut (C : W A) (x : A) (h : C.dom x) : W A where
  dom y := C.lt y x
  lt := C.lt
  down b a := C.tr h a b
  irr m := C.irr (C.down h m)
  tr m := C.tr (C.down h m)
  cmp p q := C.cmp (C.down h p) (C.down h q)
  first := by
    rintro P ⟨a,ax,pa⟩
    obtain ⟨b,_,⟨bx,pb⟩,l⟩ := C.first (fun t => C.lt t x ∧ P t)
      ⟨a,C.down h ax,ax,pa⟩
    exact ⟨b,bx,pb,fun y py yb => l y ⟨C.tr h yb bx,py⟩ yb⟩

/- 两点之前的项可逐一向两侧配回。Bi 只问向前看见的顺序，故切到初段后仍可用。 -/
def Bi (C : W A) (D : W B) (R : A → B → Prop) :=
  ∀ {x y}, R x y →
    (∀ a, C.lt a x → ∃ b, D.lt b y ∧ R a b) ∧
    (∀ b, D.lt b y → ∃ a, C.lt a x ∧ R a b)
def Twin (C : W A) (x : A) (D : W B) (y : B) :=
  ∃ R, Bi C D R ∧ R x y
def Similar (C : W A) (D : W B) :=
  (∀ x, C.dom x → ∃ y, D.dom y ∧ Twin C x D y) ∧
  (∀ y, D.dom y → ∃ x, C.dom x ∧ Twin C x D y)

variable {C : W A} {D : W B} {K : W E} {x a : A} {y b : B} {z : E}

-- @2644 同一点与自己同位。|为哈托格斯第 439 页第 1 条建立恒等对应。只考察前项。
theorem self (C : W A) (x : A) : Twin C x C x := by
  refine ⟨Eq,?_,rfl⟩
  rintro p q rfl
  exact ⟨fun a h => ⟨a,h,rfl⟩,fun a h => ⟨a,h,rfl⟩⟩

-- @2644 同位关系可逆。|取对应的逆关系，两侧向前的条件交换。
theorem rev (h : Twin C x D y) : Twin D y C x := by
  obtain ⟨R,t,p⟩ := h
  exact ⟨fun v u => R u v, fun q => ⟨(t q).2,(t q).1⟩,p⟩

-- @2644 经同一个位置相配，两端也同位。|合成只须追溯某个中间项，毋须提供所有中间项所成的函数。
theorem join (p : Twin C x D y) (q : Twin D y K z) : Twin C x K z := by
  obtain ⟨R,r,xy⟩ := p
  obtain ⟨S,s,yz⟩ := q
  refine ⟨fun u v => ∃ b, R u b ∧ S b v,?_,y,xy,yz⟩
  rintro u v ⟨c,m,n⟩
  constructor
  · intro u' d
    obtain ⟨c',e,f⟩ := (r m).1 _ d
    obtain ⟨v',i,j⟩ := (s n).1 _ e
    exact ⟨v',i,c',f,j⟩
  · intro v' d
    obtain ⟨c',e,f⟩ := (s n).2 _ d
    obtain ⟨u',i,j⟩ := (r m).2 _ e
    exact ⟨u',i,c',j,f⟩

-- @2644 同位的两个点，其前项在两侧都能按同位配回。|取见证这次同位的关系，仍可见证每一次向前的配对。
theorem close : Bi C D (fun p q => Twin C p D q) := by
  rintro p q ⟨R,r,t⟩
  constructor
  · intro a m
    obtain ⟨b,n,i⟩ := (r t).1 a m
    exact ⟨b,n,R,r,i⟩
  · intro b n
    obtain ⟨a,m,i⟩ := (r t).2 b n
    exact ⟨a,m,R,r,i⟩

-- @2644 两个点同位，恰好是各自以前的真初段相似。|向前逐次相配给出前段间的对应，反向把两个端点也配上。后面证明对应唯一。
theorem prior (cx : C.dom x) (dy : D.dom y) :
    Twin C x D y ↔ Similar (cut C x cx) (cut D y dy) := by
  refine ⟨fun t => close t, ?_⟩
  intro h
  refine ⟨fun p q => Twin C p D q ∨ p = x ∧ q = y,?_, Or.inr ⟨rfl,rfl⟩⟩
  intro p q t
  have k : (∀ u, C.lt u p → ∃ v, D.lt v q ∧ Twin C u D v) ∧
      (∀ v, D.lt v q → ∃ u, C.lt u p ∧ Twin C u D v) := by
    rcases t with d|⟨rfl,rfl⟩
    · exact close d
    · exact h
  constructor
  · intro a f
    obtain ⟨b,z,n⟩ := k.1 a f
    exact ⟨b,z,Or.inl n⟩
  · intro b f
    obtain ⟨a,z,n⟩ := k.2 b f
    exact ⟨a,z,Or.inl n⟩

-- @2644 良序中不可能有一点与自己的某个前项同位。|取第一处这样的点，前项对应会给出更早的一处。这一步连排中律都不需要。
theorem noDrop (cx : C.dom x) (ax : C.lt a x) (t : Twin C a C x) : False := by
  obtain ⟨p,_,⟨q,qp,r⟩,m⟩ := C.first (fun u => ∃ v, C.lt v u ∧ Twin C v C u)
    ⟨x,cx,a,ax,t⟩
  obtain ⟨v,h,n⟩ := (close r).2 q qp
  exact m q ⟨v,h,n⟩ qp

-- @2644 假定排中律。若 y、b 都在良序代表 D 的域内，相对于 C、D，x 与 y 同位，x 也与 b 同位，则 y 等于 b。|这里只用到 y、b 在 D 的域内。未另设 x 在 C 的域内。
theorem single (em : EM) (dy : D.dom y) (db : D.dom b)
    (p : Twin C x D y) (q : Twin C x D b) : y = b :=
  (em _).resolve_right fun ne => (D.cmp dy db ne).elim
    (fun yb => noDrop db yb (join (rev p) q))
    (fun by' => noDrop dy by' (join (rev q) p))

-- @2644 每一良序同自身相似。|哈托格斯第 439–441 页相似类的构成。
theorem refl (C : W A) : Similar C C :=
  ⟨fun x cx => ⟨x,cx,self _ _⟩,fun x cx => ⟨x,cx,self _ _⟩⟩

-- @2644 相似可以翻转。|两个良序可原本取自不同的背景。
theorem sym (h : Similar C D) : Similar D C := by
  constructor
  · intro b db
    obtain ⟨a,ca,t⟩ := h.2 b db
    exact ⟨a,ca,rev t⟩
  · intro a ca
    obtain ⟨b,db,t⟩ := h.1 a ca
    exact ⟨b,db,rev t⟩

-- @2644 两次相似可以接起来。|第 439 页第 1 条，接合时按需找中间项。
theorem comp (h : Similar C D) (f : Similar D K) : Similar C K := by
  constructor
  · intro a ca
    obtain ⟨b,db,t⟩ := h.1 a ca
    obtain ⟨c,kc,p⟩ := f.1 b db
    exact ⟨c,kc,join t p⟩
  · intro c kc
    obtain ⟨b,db,t⟩ := f.2 c kc
    obtain ⟨a,ca,p⟩ := h.2 b db
    exact ⟨a,ca,join p t⟩

-- @2644 良序和它的真初段不相似。|第 439 页第 5 条。会把截口处那一点配到它自己的前项。
theorem noCut (cx : C.dom x) : ¬ Similar C (cut C x cx) := by
  intro h
  obtain ⟨a,p,t⟩ := h.1 x cx
  exact noDrop cx p (rev (show Twin C x C a from t))

def Miss (C : W A) (D : W B) (x : A) := ¬ ∃ b, D.dom b ∧ Twin C x D b

-- @2644 假定排中律。若左侧良序中有一点在右侧良序里找不到同位者，则左侧良序有一个真初段与整个右侧良序相似。|第 440 页第 6 条的推演。取左序第一个落单的位置。若右序还有未配上的第一项，它正可同此位置相配。
theorem gap (em : EM) (m : ∃ x, C.dom x ∧ Miss C D x) :
    ∃ x, ∃ cx : C.dom x, Similar (cut C x cx) D := by
  obtain ⟨p,cp,miss,first⟩ := C.first (Miss C D) m
  have ok : ∀ a, C.lt a p → ∃ b, D.dom b ∧ Twin C a D b :=
    fun a ap => (em _).resolve_right fun no => first a no ap
  refine ⟨p,cp,ok,?_⟩
  intro b db
  refine (em _).resolve_right ?_
  intro none
  obtain ⟨q,dq,h,least⟩ := D.first (fun z => ¬ ∃ a, C.lt a p ∧ Twin C a D z)
    ⟨b,db,none⟩
  apply miss
  refine ⟨q,dq,(prior cp dq).mpr ⟨?_,?_⟩⟩
  · intro u up
    obtain ⟨v,dv,t⟩ := ok u up
    have ne : v ≠ q := fun e => h ⟨u,up,e ▸ t⟩
    refine ⟨v,(D.cmp dv dq ne).resolve_right ?_,t⟩
    intro qv
    obtain ⟨w,wu,l⟩ := (close t).2 q qv
    exact h ⟨w,C.tr cp wu up,l⟩
  · intro v vq
    exact (em _).resolve_right fun no => least v no vq

-- @2644 假定排中律。两个有指定域的良序 C 和 D 或者相似，或者 C 在某一点以前的初段与 D 相似，或者 D 在某一点以前的初段与 C 相似。|第 440 页第 6 条。双方都没有落单项便有双向覆盖，空域不需例外。
theorem compareOrders (em : EM) (C : W A) (D : W B) :
    Similar C D ∨ (∃ x, ∃ cx : C.dom x, Similar (cut C x cx) D) ∨
      (∃ y, ∃ dy : D.dom y, Similar (cut D y dy) C) := by
  rcases em (∃ x, C.dom x ∧ Miss C D x) with h|n
  · exact Or.inr (Or.inl (gap em h))
  rcases em (∃ y, D.dom y ∧ Miss D C y) with h|m
  · exact Or.inr (Or.inr (gap em h))
  refine Or.inl ⟨fun x cx => (em _).resolve_right fun f => n ⟨x,cx,f⟩,?_⟩
  intro y dy
  have h : ∃ x, C.dom x ∧ Twin D y C x :=
    (em _).resolve_right fun f => m ⟨y,dy,f⟩
  obtain ⟨x,cx,t⟩ := h
  exact ⟨x,cx,rev t⟩

/- 第 440–441 页。L 不收选出的代表，只收各个相似类。 -/
abbrev L (A : Type u) := {P : W A → Prop // ∃ C : W A, P = Similar C}
def rank (C : W A) : L A := Subtype.mk (Similar C) ⟨C,rfl⟩
def below (l k : L A) :=
  ∃ C : W A, k = rank C ∧ ∃ x, ∃ h : C.dom x, l = rank (cut C x h)

variable {F : W A} {l k j : L A}

-- @2644 每一相似类可由至少一个原域子集上的良序呈现。|第 441 页。对所给的一类使用存在命题，不用整体的选代表函数。
theorem present (l : L A) : ∃ C, l = rank C := by
  obtain ⟨P,C,rfl⟩ := l
  exact ⟨C,rfl⟩

-- @2644 在同一背景上相似，当且仅当相似类相同。|第 441 页。按外延区分类，反身对称传递已证。
theorem same : rank C = rank F ↔ Similar C F := by
  constructor
  · intro e
    have h := congrArg (fun l : L A => l.1 F) e
    exact Eq.mpr h (refl F)
  · intro h
    apply Subtype.eq
    exact funext fun _ => propext ⟨comp (sym h),comp h⟩

-- @2644 在某类之前的类，恰好由任意给定代表的各个真初段呈现。|第 441 页。前项同位把截口从一个代表送到另一个，次序遂与取哪个代表无关。
theorem segments : below l (rank C) ↔ ∃ a, ∃ ca : C.dom a, l = rank (cut C a ca) := by
  constructor
  · rintro ⟨F,e,b,fb,rfl⟩
    obtain ⟨a,ca,t⟩ := (same.mp e).2 b fb
    exact ⟨a,ca,(same.mpr ((prior ca fb).mp t)).symm⟩
  · exact fun h => ⟨C,rfl,h⟩

-- @2644 一类不先于自身。|否则类的一位代表和它的某个真初段相似。
theorem never (l : L A) : ¬ below l l := by
  obtain ⟨F,rfl⟩ := present l
  intro h
  obtain ⟨a,fa,e⟩ := segments.mp h
  exact noCut fa (same.mp e)

-- @2644 相似类之间的先后可传递。|在较晚类的同一个代表里再截一次前段，只需保留较早的截口。
theorem thru (p : below j k) (q : below k l) : below j l := by
  obtain ⟨F,rfl⟩ := present l
  obtain ⟨b,fb,rfl⟩ := segments.mp q
  obtain ⟨a,ab,rfl⟩ := segments.mp p
  exact segments.mpr ⟨a,F.down fb ab,rfl⟩

-- @2644 在排中律下，良序子集的相似类之间以先于为序构成严格全序。|第 441 页。这里比较的都是已经给出的良序，用不到任意集合的基数可比。
theorem serial (em : EM) : Serial (below (A:=A)) := by
  refine ⟨never,thru,?_⟩
  intro l k ne
  obtain ⟨C,rfl⟩ := present l
  obtain ⟨F,rfl⟩ := present k
  rcases compareOrders em C F with s | ⟨a,ca,m⟩ | ⟨b,fb,m⟩
  · exact False.elim (ne (same.mpr s))
  · exact Or.inr (segments.mpr ⟨a,ca,(same.mpr m).symm⟩)
  · exact Or.inl (segments.mpr ⟨b,fb,(same.mpr m).symm⟩)

-- @2644 假定排中律。若两个截口都在同一良序代表的域内，且截得的两个真初段属于同一相似类，则截口相同。|由同位唯一性给第 441 页的“一一”。
theorem unique (em : EM) (cx : C.dom x) (ca : C.dom a)
    (e : rank (cut C x cx) = rank (cut C a ca)) : x = a :=
  single em cx ca (self _ _) ((prior cx ca).mpr (same.mp e))

-- @2644 在排中律下，良序子集的相似类依照 below 的先后关系构成良序。|第 441–442 页。先取待查子类中任意一类，若还有更早者，就在该类的一个代表中找满足要求的最早截口。
theorem ordered (em : EM) : WellOrdered (below (A:=A)) := by
  refine ⟨serial em,?_⟩
  rintro P ⟨r,p⟩
  obtain ⟨C,rfl⟩ := present r
  rcases em (∃ l, P l ∧ below l (rank C)) with h|no
  · obtain ⟨l,m,s⟩ := h
    obtain ⟨a,ca,rfl⟩ := segments.mp s
    obtain ⟨b,cb,⟨_,t⟩,f⟩ := C.first (fun x => ∃ cx : C.dom x, P (rank (cut C x cx)))
      ⟨a,ca,ca,m⟩
    refine ⟨rank (cut C b cb),t,?_⟩
    intro l pl j
    obtain ⟨d,db,rfl⟩ := segments.mp j
    exact f d ⟨C.down cb db,pl⟩ db
  exact ⟨_,p,fun l pl j => no ⟨l,pl,j⟩⟩

def points (C : W A) (x : A) (k : L A) := ∃ h : C.dom x, k = rank (cut C x h)

-- @2644 在排中律下，把良序中每一项配给它以前的初段所归的相似类。对每一对配上的项，两边任一边的每个前项都能在另一边找到同样配上的前项。|第 442 页。对截口和相似类逐步核对。
theorem position (em : EM) (C : W A) :
    Bi C (full (ordered (A:=A) em)) (points C) := by
  rintro x k ⟨cx,rfl⟩
  constructor
  · intro y yx
    exact ⟨rank (cut C y (C.down cx yx)),segments.mpr ⟨y,yx,rfl⟩,C.down cx yx,rfl⟩
  · intro k h
    obtain ⟨a,ax,rfl⟩ := segments.mp (show below k (rank (cut C x cx)) from h)
    exact ⟨a,ax,C.down cx ax,rfl⟩

-- @2644 假定排中律。原域的每个良序子集 C 都与相似类全序中严格先于 C 所属类的初段相似。|第 442 页。空序也得到自己的位置。
theorem realizes (em : EM) (C : W A) :
    Similar C (cut (full (ordered em)) (rank C) trivial) := by
  constructor
  · intro a ca
    exact ⟨rank (cut C a ca),segments.mpr ⟨a,ca,rfl⟩,points C,position em C,ca,rfl⟩
  · intro k m
    obtain ⟨a,ca,rfl⟩ := segments.mp (show below k (rank C) from m)
    exact ⟨a,ca,points C,position em C,ca,rfl⟩

/- 关系 R 可把第一域的一部分一一配到第二域的一部分。 -/
structure Pairing (R : A → B → Prop) : Prop where
  one : ∀ {x y z}, R x y → R x z → y = z
  inj : ∀ {x y z}, R x z → R y z → x = y

def Embeds (A B : Type u) := ∃ R : A → B → Prop, Pairing R ∧ ∀ a, ∃ b, R a b

variable {R : A → B → Prop} {r : A → A → Prop}

-- @2644 假定排中律。两个域各有给定的良序时，至少有一个域能单射进另一个。|第 438 页。把同位关系取到两域之一全部有像为止。等势时两个方向均可。
theorem comparable (em : EM) {s : B → B → Prop}
    (w : WellOrdered r) (u : WellOrdered s) : Embeds A B ∨ Embeds B A := by
  let C := full w
  let D := full u
  have p : Pairing (fun a b => Twin C a D b) :=
    ⟨fun m n => single em (C:=C) (D:=D) trivial trivial m n,fun m n => single em (C:=D) (D:=C) trivial trivial (rev m) (rev n)⟩
  have q : Pairing (fun b a => Twin C a D b) := ⟨p.inj,p.one⟩
  rcases compareOrders em C D with h|⟨_,_,h⟩|⟨_,_,h⟩
  · left
    refine ⟨_,p,fun x => ?_⟩
    obtain ⟨b,_,t⟩ := h.1 x trivial
    exact ⟨b,t⟩
  · right
    refine ⟨_,q,fun y => ?_⟩
    obtain ⟨a,_,t⟩ := h.2 y trivial
    exact ⟨a,t⟩
  · left
    refine ⟨_,p,fun x => ?_⟩
    obtain ⟨b,_,t⟩ := (sym h).1 x trivial
    exact ⟨b,t⟩

def carry (r : A → A → Prop) (R : A → B → Prop) (y b : B) :=
  ∃ x a, R x y ∧ R a b ∧ r x a

def image (w : WellOrdered r) (h : Pairing R) : W B where
  dom y := ∃ x, R x y
  lt := carry r R
  down := by
    rintro y b _ ⟨x,_,m,_⟩
    exact ⟨x,m⟩
  irr := by
    rintro b _ ⟨x,a,p,q,g⟩
    exact w.1.diverse a (h.inj p q ▸ g)
  tr := by
    rintro y b c _ ⟨x,a,p,q,t⟩ ⟨a',v,q',i,s⟩
    exact ⟨x,v,p,i,w.1.trans t (h.inj q' q ▸ s)⟩
  cmp := by
    rintro y b ⟨x,p⟩ ⟨a,q⟩ ne
    have d : x ≠ a := fun e => ne (h.one (e ▸ p : R a y) q)
    exact (w.1.connected x a d).imp (fun t => ⟨x,a,p,q,t⟩) (fun t => ⟨a,x,q,p,t⟩)
  first := by
    rintro P ⟨y,⟨x,p⟩,py⟩
    obtain ⟨a,⟨b,q,pb⟩,m⟩ := w.2 (fun c => ∃ d, R c d ∧ P d) ⟨x,y,p,py⟩
    refine ⟨b,⟨a,q⟩,pb,?_⟩
    rintro d pd ⟨c,a',s,t,u⟩
    exact m c ⟨d,s,pd⟩ (h.inj t q ▸ u)

-- @2644 给定全域上的良序，若一一配对关系给原域每项都配到另一域的一项，则原良序与像上搬得的序相似。|第 442 页用来把类序搬回原集合。像外不补点。
theorem sent (w : WellOrdered r) (h : Pairing R) (t : ∀ x, ∃ y, R x y) :
    Similar (full w) (image w h) := by
  have bi : Bi (full w) (image w h) R := by
    intro x y xy
    constructor
    · intro a m
      obtain ⟨b,n⟩ := t a
      exact ⟨b,⟨a,x,n,xy,m⟩,n⟩
    · rintro b ⟨a,u,p,q,l⟩
      exact ⟨a,h.inj q xy ▸ l,p⟩
  constructor
  · intro x _
    obtain ⟨y,m⟩ := t x
    exact ⟨y,⟨x,m⟩,R,bi,m⟩
  · rintro y ⟨x,m⟩
    exact ⟨x,trivial,R,bi,m⟩

-- @2644 假定排中律。对任意域 A，A 的良序子集所成相似类的域不能单射回 A。|第 442 页。否则像上的良序既同类序相似，又同类序的真初段相似。
theorem hartogs (em : EM) (A : Type u) : ¬ Embeds (L A) A := by
  rintro ⟨R,h,t⟩
  have s := sent (ordered em) h t
  exact noCut (C:=full (ordered (A:=A) em)) (x:=rank (image (ordered em) h)) trivial (comp s (realizes em _))

-- @2644 任意域若能一一送进某个良序域，自身便可良序。|第 442 页末。把逆关系当部分配对，把良序限制在实际用到的那一部分。
theorem back {s : B → B → Prop} (w : WellOrdered s)
    (m : Embeds A B) : ∃ r : A → A → Prop, WellOrdered r := by
  obtain ⟨S,g,t⟩ := m
  let T := image w (show Pairing (fun b a => S a b) from ⟨g.inj,g.one⟩)
  have all : ∀ a, T.dom a := t
  refine ⟨T.lt,⟨fun a => T.irr (all a),fun {_ _ z} => T.tr (all z),fun x y => T.cmp (all x) (all y)⟩,?_⟩
  rintro P ⟨a,p⟩
  obtain ⟨x,_,px,h⟩ := T.first P ⟨a,all a,p⟩
  exact ⟨x,px,h⟩

def CanOrder (A : Type u) := ∃ r : A → A → Prop, WellOrdered r

-- @2644 在排中律下，任给域 A，A 与由其良序子集构成的相似类域 L(A) 至少有一方向存在单射，当且仅当 A 可以良序。|第 438 页第一条脚注及第 442 页。任意域与所有已良序的域都可比当然够用。
theorem justOne (em : EM) (A : Type u) :
    (Embeds A (L A) ∨ Embeds (L A) A) ↔ CanOrder A := by
  constructor
  · exact fun h => back (ordered em) (h.resolve_right (hartogs em A))
  · rintro ⟨r,w⟩
    exact comparable em w (ordered em)

-- @2644 假定排中律。同一类型层次中的任意两域都至少有一域能单射进另一域，当且仅当该层每个域都可以良序。|第 124 页。包含等势情形。公理只作为两边的全称命题，未将可比性作为已知事实调用。
theorem equivalence (em : EM) :
    (∀ A B : Type u, Embeds A B ∨ Embeds B A) ↔ ∀ A : Type u, CanOrder A := by
  constructor
  · exact fun c A => (justOne em A).mp (c _ _)
  · intro w A B
    obtain ⟨_,a⟩ := w A
    obtain ⟨_,b⟩ := w B
    exact comparable em a b

/- 罗素 1903 年第 306 页，双向可嵌入时的情况。
   从 S 没配到的项出发，反复经 R 去，再沿 S 回。 -/
open PhilosophyLean.Frege
def Visit (R : A → B → Prop) (S : B → A → Prop) (x : A) :=
  ∀ P : A → Prop, (∀ a, (¬ ∃ b, S b a) → P a) →
    (∀ a b c, P a → R a b → S b c → P c) → P x

variable {S : B → A → Prop}

-- @2644 设回程关系 S 是一一配对。若 x 在从起点依 R、S 往返生成的类里，且 S 把 y 送到 x，就有同一个生成类里的某个 a，使 R 把 a 送到 y。|靠回程的单射性排除两个不同的前身。生成类取满足两步封闭的各类之交。
theorem previous (q : Pairing S) (p : Visit R S x) (s : S y x) :
    ∃ a, Visit R S a ∧ R a y := by
  let T := fun c => (¬ ∃ b, S b c) ∨ ∃ a b, Visit R S a ∧ R a b ∧ S b c
  have h : T x :=
    (p (fun c => Visit R S c ∧ T c)
      (fun a m => ⟨fun _ z _ => z a m,Or.inl m⟩)
      (fun a b c m u v => ⟨fun P z st => st a b c (m.1 P z st) u v,
        Or.inr ⟨a,b,m.1,u,v⟩⟩)).2
  rcases h with no|⟨a,b,w,e,t⟩
  · exact False.elim (no ⟨y,s⟩)
  exact ⟨a,w,q.inj t s ▸ e⟩

-- @2644 假定排中律。若两个域各能单射进对方，就存在一个两端都配尽且双向唯一的配对关系。|《数学的原则》第 306 页的伯恩斯坦与施勒德定理。配尽取主库 Matching，构造不用基数可比公理。
theorem bernstein (em : EM) (p : Embeds A B) (q : Embeds B A) :
    Nonempty (Matching A B) := by
  obtain ⟨R,r,u⟩ := p
  obtain ⟨S,s,v⟩ := q
  refine ⟨fun a b => Visit R S a ∧ R a b ∨ ¬ Visit R S a ∧ S b a,?_,?_,?_,?_⟩
  · intro a
    rcases em (Visit R S a) with h|n
    · obtain ⟨b,m⟩ := u a
      exact ⟨b,Or.inl ⟨h,m⟩⟩
    have old : ∃ b, S b a := (em _).resolve_right fun g => n (fun _ z _ => z a g)
    obtain ⟨b,m⟩ := old
    exact ⟨b,Or.inr ⟨n,m⟩⟩
  · intro b
    obtain ⟨a,m⟩ := v b
    rcases em (Visit R S a) with h|n
    · obtain ⟨x,w,j⟩ := previous s h m
      exact ⟨x,Or.inl ⟨w,j⟩⟩
    · exact ⟨a,Or.inr ⟨n,m⟩⟩
  · rintro a b c (⟨h,m⟩|⟨h,m⟩) (⟨n,k⟩|⟨n,k⟩)
    · exact r.one m k
    · exact False.elim (n h)
    · exact False.elim (h n)
    · exact s.inj m k
  · rintro a c b (⟨h,m⟩|⟨h,m⟩) (⟨n,k⟩|⟨n,k⟩)
    · exact r.inj m k
    · exact False.elim (n fun P z st => st a b c (h P z st) m k)
    · exact False.elim (h fun P z st => st c b a (n P z st) k m)
    · exact s.one m k

def Fewer (A B : Type u) := Embeds A B ∧ ¬ Embeds B A

-- @2644 等势给出两个方向的单射。|不限定先选左向或右向，把原关系反过来就行。
theorem bothWays (p : Nonempty (Matching A B)) : Embeds A B ∧ Embeds B A := by
  obtain ⟨m⟩ := p
  exact ⟨⟨m.relates,⟨m.uniqueRight,m.uniqueLeft⟩,m.hasRight⟩,
    ⟨m.reverse.relates,⟨m.uniqueLeft,m.uniqueRight⟩,m.hasLeft⟩⟩

-- @2644 假定排中律。两域中至少有一域能单射进另一域，当且仅当在两域间没有双射的条件下有一域严格较小，即它能单射进另一域且不存在反向单射。|第 124 页原句在关系写法下的回译。双向可嵌入却不能配尽的第四种情形已由前证排除。
theorem unequal (em : EM) : (Embeds A B ∨ Embeds B A) ↔
    (¬ Nonempty (Matching A B) → Fewer A B ∨ Fewer B A) := by
  constructor
  · rintro (p|q) ne
    · exact Or.inl ⟨p,fun q => ne (bernstein em p q)⟩
    · exact Or.inr ⟨q,fun p => ne (bernstein em p q)⟩
  intro h
  rcases em (Nonempty (Matching A B)) with m|n
  · exact Or.inl (bothWays m).1
  exact (h n).imp And.left And.left

end Recheck.Hartogs
