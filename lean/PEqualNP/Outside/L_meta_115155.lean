import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115155

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 28 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 16 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def f_B : BFn 7 := fun x => (317524098861467476083601808129788004544 : ℕ).testBit (tableIndex x)
def rows_B : List ℕ := [2, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 13, 13, 13, 17, 18, 19, 19, 20, 20, 25, 25, 25, 25, 26, 26, 26, 28, 28, 33, 34, 35, 35, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60, 66, 67, 67, 68, 69, 69, 73, 73, 73, 74, 74, 76, 77, 77, 77, 81, 81, 82, 83, 83, 84, 84, 88, 90, 90, 90, 92, 92, 97, 98, 99, 99, 100, 101, 101, 101, 104, 106, 106, 106, 108, 108, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124, 6, 7, 11, 6, 7, 21, 11, 41, 11, 14, 14, 15, 29, 45, 21, 22, 23, 27, 21, 22, 27, 29, 57, 89, 27, 30, 58, 29, 30, 41, 38, 39, 43, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62, 70, 71, 75, 70, 71, 85, 75, 89, 105, 75, 78, 78, 79, 93, 109, 85, 89, 86, 87, 91, 85, 86, 89, 91, 94, 122, 93, 94, 105, 102, 103, 107, 102, 103, 109, 117, 105, 107, 110, 122, 109, 110, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def pool_B : List ℕ := [0x1ac3e13c9b1bc92, 0x9062170951c07f, 0x40b160a733075, 0x70180586f1ec6d, 0x5026140ab2f48a, 0x1405e10cab2c8cb, 0x10c5e1b0cb22873, 0x1b02f160962389b, 0xc81409c8e2487b, 0x17869110b0220a1, 0x19443160902ccab]
def xs_B : List ℕ := [0x15cd3ed4ddf3f65734fb53eef3ec066076806f8fb01981da0f378f6, 0x2af2e3ebae1e5fabcb8fae371ebe0787071c7030381e1c1c7038307, 0x33574f6d36fc3bcd5d3db45bfc779818786183c1c66061e180c3c38, 0x3cabf49fc97fc4f2afd27fe47f89e01f807e03fe07807e01ff03fc0, 0x3ffc880fffa0a0fff2203fffa041ffe0007ffc0007ff8001fffc000, 0x3ffffff2004100ffffffc8804101ffffff80000007fffffe0000000, 0x3fffffffffffff00000001000001fffffffffffff80000000000000]
def NN_B : ℕ → ℕ
  | 5 => 8
  | 6 => 312
  | 7 => 3017
  | 8 => 1729
  | 9 => 71
  | 10 => 1
  | _ => 0
def HT_B : ℕ → ℕ
  | 5 => 0xdde76b58d5c8e7c3c4df1b36ac23163095fd636367314adc23c4d1a70c0ab857
  | 6 => 0xfde38368fcd27327fb8a6387fb89c59ffb016629f9b06e72f9a510f3f94a5146f92cab69f8bdab4cf86003d7f8223af6f58c7642f5606afaf00d8f32efaa7af7ef5a7ea4ede20607ece67125ecd1f5a4ec6c742debf1118febe7273feb94f72feb25fb03ead96c22e9fd1909e8d6d463e7624641e71015c7e6cd0276e6af62cbe61ee0d2e5f45aabe410b49ae3474cd9e2f5f963e2c00080e28a9a91e1d8fa3be0a378b2e08d8ec8df5b1de6de900ca9dda651aadc632909dc408626dbb11aeddbaa4e23db247667dab3e6ebda548e5ed97292e0d81b27a1d7f7b185d7e72eb0d7e39ca0d76a7609d5c7df7ad461be39d344115dd2295e3bd11d3c1cd0fe704bd0363dc8ce4b904ccd95eebccd8fcb8fcc4e78dcca459f64c8dcbfb9c851d6fdc75b179cc72b165dc6072296c5783e00c4f8dfeac31e94e8c2162af8c079d7c5c00660f0bf33973dbf1b9aa8be02aa4ebdd34b83bd801eb3bbe6eddbbbd91700bb8cac6dba7267c3b8f12902b7d804d4b4acabd8b4979b93b323ae8eb2be9147b28b8614b1f24520b02f0f23affaf0a3aed3e044acaffe65ac30e82cac2a709eaaab629caa863b33aa79e82ea98eb8bea95f4bd7a955c0a6a8a4f57ea73bb5d2a6fa017ba6ef4527a3adcf06a2e93f98a2d6187aa27a219ea1ae1b56a15e6c0fa125a9f8a0d11b5ea05aa87aa057f5c0a030c73a9fad69639fa35b299e8ea2e69dcafa5b9b484d509b10713f97644f9896174828955c609c946c12a694567e31930223c692cc21e391e54aab91c66d5090aafcda9071a5579009e2af8e5f6ca68d3ac2bc8bdef06e8bd1d8e98baf40c88b5b66058b37ef338b3184c58ac0084e8aad63fe892e5c488884e2238815a8e987f46eca87f3501387853674868f8bf4862384df85e1471985c8fbde84d1b1c68467f97e8352e720834fafdd8225237480fdfec5805d1e27805c49ee7f8aa6d87f77b8457cc72adb7bab96667b9942db7ad380de79c9ed9a78e4199c77fbfbee77a91840776b50ae761bef29757077807562413f73f67f3570a1c3e76fb6ab316f7c58356f56f4376f00e3c26ebaca0d6d7d26296d64c1236d5173146d2160ae6c2317c46bfc60a36a617297693b1a55676995dc6735cd9567212ab266e7690466b5443e6508d58064029be462d6abf261da82dc61439047606ca8985c0f595c5bca3beb5a57b1c257522f5e572013ec56fe835756bdbb4e54503a3d5411a81752810101520264a54fea39094faf7c8c4ebf1f064ea1d5004e8f42c44e70ace84de9bf924d1628224c4e46bb4b1c92a24a61ed8949480f6c493602d24777a92645fffeac457c996a45771f2a42c4595042ba567c413840aa410627a4401b800e3ff24dc83f67d10f3e7cb4ca3dfd2f7f3d4c80993c7921fb39e5b21838dec95e38a1ef5f387c391d38346de837eeaeec37b8cfb8379482f1362fa64234329d8033db198933af3ae6333b2b7b3227ad4a2fa443832ecab7ca2e2734192e08e8cc2d9a304c2cab78672ac241e7288799a82833e8a127d3422627cb42d1274c0cc826f8bde726a4116825c08ad42355e152230e7e6122a71606214da2742008496f1fd856961e5225541dd5a9ec1c2cb30d1c21d40d1c1fe7901a6d93fa1a1dfe9117e78047169b256d162556c61535379b14c171f012d7620e1178a9700f416ec20e03b7970dbcedc606ff2ae80576e66d05763a330532dd1604aac1c403967d21027f64b601f1cec4017375020079225a
  | 7 => 0xfff66906fff51015ffed6669ffaf90a2ffa030c0ff9df0a8ff85fbc5ff8266eaff787daaff6d8478ff52e9a2ff40a86dff14c9d6ff0f7e47ff05731dfed3b2acfec0a62dfebc3b5cfe95b545fe8e62f9fe7c088efe75a5e6fe32b6cefe2ec08efe0ded48fe01582bfddb0769fdbde3e3fdb00b19fd98d308fd838334fd7e0a6dfd6f7237fd6f5f54fd4876ccfd148613fd144073fd0ca86efcfbcebafcea7304fcbbe572fca7fe97fca65d1afc9f1a9bfc688f9ffc583eaffc3c0d16fc085dcefc066591fc02f90efbf264bffb9bd3c4fb958e5dfb8db046fb8677acfb8538fafb68aadefb419802fb405de4fb3ddf9dfb3c18bafb1ca6b8fb0f9eeafb04fc6cfaea33f9fada9a8efad107fafac3db22fab6c516fab0946dfaa1570dfa9c614cfa9025e2fa7ea14dfa75e597fa61b60bfa3e6649fa3d09c1fa2f167ffa2e7ed9fa1c32cafa049706f9f7fb47f9ec9368f9d79d8af9c9b0a2f9bd39f9f9b0362df990737af9797a78f965824cf95c89d2f95072bdf94d8ec4f93c47c5f912d0c8f90baeddf8ff463ff8eed0f8f8ee952ff8c83608f8be09d4f8bdab4cf8bad940f8848000f86661f7f8627280f835fb1bf8186900f80dd5d4f7f8c70ff7cbcf92f7b9c69cf79aa6d5f799c1a4f7912da1f7882e9af75f55b4f7460b21f71e4b48f7195ae9f6f1f93ff6bc7c2ff6a586bbf6961a1ff68a7072f686de04f666c197f656fc27f63cf61df637c052f6188c58f6185dc3f5f16060f5c41215f5a1b3e8f5a09cd3f59ae1a1f5990446f5972cb3f5970955f58c9cbaf57da455f569d019f551557af54dbda0f536c6b8f5346bd7f5207329f515b6bef4f8a5b7f4e1d59af4d260ccf4cfdee8f4ca4a6af4c7c054f4bd88d3f4b42972f47df1ecf45ab46cf403eb66f3d8d8a1f3b13453f3a9157ff335a9f9f32dcef6f31e0496f2da751df2cc82abf2c1b7f2f29e4c31f29e0d34f28dd463f285cdf1f27e6a93f273801cf24006f8f1b5fdddf1b32e54f1ae973ff197ec12f18ee301f154a365f14ed1e5f1167580f1144e81f1143b12f1041f6bf100e547f0ff9548f0b062f4f09fd964f0369958f0360d45f00985b4eff91ae9efe74463efdd6ca4efd731fbefc74905efc4d898efb05a4bef9c670fef96c954ef8c5e19ef79f8b7ef6829dbef445fabef3f7866ef305eb4ef20cb41ef1008e7eee4a3cceecc97a2eeb5cbc2eeadafeaeea6c02cee9dcbb4ee812c97ee735052ee3e70acee32dd0dee26839eee0c442eedfc4a51edfbbda0edf876e3edf52dd7edf50e19ede20607edd84c48edc97206ed9cc206ed987954ed95687ded833d3ded821a15ed6b05e3ed4243e1ed136e82ed0eb37ced0e1a9aecc8b13cecb251baec8cfdc8ec8ba191ec872a88ec869366ec863635ec6bb111ec58d668ec40079fec0ddf9debfda7d6ebc78c23ebc70dcdebb8c7d2ebb417a0eb6533ffeb64addbeb5027ebeb3f8bf3eb3ce7c4eb31eeaeeb1c35eaeb10913deaed56c4eaeaa170eae1175beacda80aeac22691ea208744e9e313d1e9dac172e9cf9604e9c95ab5e9c163b8e9a8e18de95ca404e9554a14e947fa3ee92199cde8dcb25ae89dba8ee87c4d33e8340d11e83154ace82d2d14e821fa07e81c81b4e8091173e7e5e7b1e7ce6f91e7c3a3fee7a80595e78aafbfe77c3b9ee76db84de76c939ce742af7fe72e98f2e713f47ee6ff346ae6def7b6e6d2bb85e6a1b9d3e69d1bace67e86d8e638a779e62fba58e605b9f7e5fd8fa0e5efe107e5edae2ee5ec456ee5e1a97fe5b5fb8de590f91ae555ed59e547d788e532a59ce4ca6e2de4bdf784e47dfd3ce47ae3a7e475995fe460c37ae3d582c3e3c16096e3bd1ec8e3b49f64e3b32a34e3a23477e38b12c1e383e6aae36af162e3214010e3192260e2f9849ae2ecfddde2e29a94e2c99910e29df077e2830d90e260ff98e260133fe232dc06e23158eee221864be21d2f4ee206c81ae200ce18e1dd5507e1affc4ce1a6d5e8e1a1b450e18fc6bee18557bce17c1cd7e1549f44e14ddff7e1191b4ee0df8f8ee0a75a12e0a3a147e0a2b1f1e08c8d15e0716ae8e04b4a3fe049da58e0378443e003d36fdfd09c73dfca1670dfbaf826dfabd9c1df982e60df8ccf71df66d328df66145cdf61fc2fdf5fb8f8df5cd532df460b59df2fa4c3df21b57adf168074dee5dba1dee1db3edebfc84bdeb641b5de92c9cbde63c5e6de4d8602de492932de2bc34dde1d9404de1808a4ddcd4036ddcb40b3dd76ef1cdd643d80dd3c85ccdd2892afdd049b03dd00becedcf5f07adceb5272dceae1e7dcdf193ddcdd0e93dcc8cd55dcacb5e6dc7e7fdddc7c341fdc5844e2dc543009dc408626dc239895dc17330bdc11086ddc0a13f2dc0818cfdbdc2636dbd5e24adbc5d4c9dba5e253dba126f7db533309db414475db11a3c9dafe8c6bdae0e448dad96063dac794dedabf1e1cdabd36e4da9c9081da56f444da2571e4da20bb9cda1db670da06a013da060907d9f8668ed9d34d00d9c955d8d98e4fe0d98aaa1ad93f5063d93caa70d93c8712d9274129d912eeb4d90dcca0d90d01b9d8f1ce9cd8d15396d8c6c4f9d8bf1665d8bea7f5d8bc9a8bd8a57d20d88a798ad888aeecd87bc9e2d8630690d85f8357d84c2f53d8420ff9d81e6f02d8142c0dd80c6b61d80a109fd7e72eb0d7da5d73d7b028b0d799c9a1d774316fd75ee717d74e4ea5d74c20ded744ecf8d70a14b4d6fe6561d6c835dad6c4d539d6c3bba9d6c38253d6afcd60d6aa2820d6a81fd7d69c1fe3d698b10dd69717e7d687b8edd66c087cd658d50bd6531957d645024ed644189ad640497ed63dfe35d633a593d619e398d619c589d60a241ed601ecf7d5fd1407d5ce6595d5c6e557d5c09eead5a33fa8d59f694ed59acd23d56acff2d558adfad5546338d50d5b91d4ce306dd4cb3227d4a99d28d4a8395cd49fed19d49b2b41d48f36b4d48b8cb1d48476b5d480f8c8d46bfa56d450a737d443533ed43251d1d422b5fdd41a3411d40c58fed40116c0d3dd6fe5d3bac807d3b9c0bfd3b9bb34d3a16fc6d3850390d37ad884d36cd171d32c0b1cd3058a34d2fafc6ad2f663f8d2f49040d2eb9da2d2e68f0cd2ce4f85d2bd94f3d2bcaaefd2baa08bd2879b8ed284cc8dd278723ad252b827d1e9d640d1e0af4bd1ddeee8d1d85acad1d33640d1ce7f1fd1a6dc26d19f4492d1819621d17b0e96d16640ded13f9d6bd0ed02f9d0e2670ad0d38bcfd0a0d037d0861d29d07be1b3d0649c14d05aeb28d03b5172d038d1f9d00051cccffcd1ddcff89c81cff51ce1cff2a53bcfdabeeacfcf768ecfce43decfcb9a28cfb7b2cbcfa0070fcf935911cf7ab741cf7656eacf6d09e0cf52cd82cf46fce6cf262fb5cee75bfbcec079e7ceb373d0cead1f6bce931dd0ce92bc9bce8bd04cce862328ce7f0c7bce724ff8ce3e83c1ce3912b2ce154016cde40861cdba5f7fcdb74604cd9fbe93cd972abecd88d67fcd8714decd83cb1bcd7fdf16cd7dd277cd66e175cd339991cd2fa4b9cd04fcebcd018ba3ccb3da7accb0b9d7cc861547cc85b8f8cc7cda62cc73ffaecc715f99cc482fa5cbfd5634cbfb8930cbf1b358cbe51e4dcbcd13d5cbca9ba1cbb524f5cba0a993cb66e61dcb641cb1cb4c07cacb4a97e3cb3c8ca4cb2df293cb07107fcadf39e2cacb6a18cab5db0fca8c6de7ca85d13dca6da810ca66bc66ca5fee45ca5bd6aeca506ba7ca4f5635ca36b9ffca34c91aca2b9be6ca0cc53bca068823c9cd1e03c9bb92bec9b73d8ac9a9567cc99a8460c999f51dc95d3873c9392b46c9277595c91f7eb8c900ac54c8efecc7c8e97972c8e562fdc8b035a6c8b01b25c88ec63dc8751e8ec86febeac86595e4c8637541c82f7205c81e94bbc7fae420c7e7945dc7d1ac7cc7b7ed98c7a8f392c7a58776c7829c78c7523463c7441b07c73fd039c735b195c7272527c6f4309bc6db4266c6cd2e79c6c2d7eac69f0257c673dc77c672f2e6c6728becc66beabec63e2b6fc630fa11c62cf91dc60154dbc5e28643c5bc6c4bc5aec8f1c59f6d54c578d37fc5424883c5075d9ec4f6b25cc4ec8ad2c4e216b2c4be990bc4ad11cfc49dbdbac4958eb5c4884666c487c810c47598e5c463b88bc440c069c429dee7c419c330c416e8a5c40e8a2bc409acd6c3fb3726c3f55c54c3e46736c3dd0200c3d2fe27c3bfd3f0c3a63aabc3840c0fc3761a30c36040e2c35f42f3c33b8a72c321d8fec2ee2cdfc2de8c46c2b92284c275e5b4c229c8d0c21600a9c201b45dc1f48ed4c1eb42f8c1bf6a17c1a8dd62c1a1eeecc188df1bc17751aec172bdf3c16fec81c1594e61c153d6e2c13e54eac12848b8c11d3b18c11a4e6cc0f761bac0e95c6dc0d2a96ac0d1c442c0cde053c09f59a9c05520c3c028a782bfd7d850bfc982f4bfbcb0c8bf96ae08bf94c5efbf9358ffbf75f315bf63fa78bf5d593dbf3526eebf33b6a4bf329bfdbf117f4bbf0bb3dbbefeff00beec148ebe89c501be6d8efcbe4cedeebe3d6c4ebe3211dabe1f7f25be08d2eabdf026b8bde88584bdbd5d1dbd75c776bd58590ebd521580bd3ea9fcbd1daa62bcea3c7dbce71601bcc4d690bcb27f76bc75057abc66fe69bc52ecb7bc4604ebbc40faa2bc100113bbf4b169bbf4a1c7bbea8ad6bbdff77bbbbb25b7bbb9a9cabb9b70d6bb85931cbb65599fbb56b327bb512fa0bb450923bae3092bbad272b1bac91b35bab51786ba9eb535ba82f006ba61576bba3e2ecaba3a7557ba3836fcb9ef1ff9b9e5c73bb9e10e7cb9db5b08b9d99d05b9ceebafb9cdf3e4b9a69467b991be97b973e352b90fc629b8fa540bb8c70a8cb8b8038fb8b72588b87c2373b86f353db84192f7b81b8718b805ba76b7f960d9b7e61defb7e2076eb7c263c8b7c22b15b7af0980b7853fbdb782eda2b742a821b72c64feb704b7d8b7003c82b6f04f94b6ea0709b6e49401b6b25070b6b2052cb6a1671eb69b2688b695f51eb686e8bab67dab6cb67a6fc2b65cf621b6534446b64fa044b62cd370b5fa75a7b5ef0986b5e7d37eb5d5492ab5ba2440b58da07cb58c2af8b5565cc1b5307ea9b51190cdb50fc8cab4fdbc20b4ecddb1b4cddb8eb4c140abb4b28537b49ab2a8b498d8e0b49280b6b47ba979b44133d9b43a8935b42734f4b4212b46b419a0efb418e8ecb418bb21b3e81ad7b3e62088b3e20b95b3c70fa8b3b0f331b3a4fcb5b37326bbb371be0bb36ecafab346d31ab31dc032b31bd4a7b2fbb86cb2f89bc4b2cf01b4b2cea5fbb2a38cb9b28c23bab26ee3f0b2654803b2553dd6b244d892b2314e09b22e6a16b1fd243ab1ec875cb1c2d21ab1b2b4f0b1ab74f5b1ab2568b1a9ffddb1616889b15c1f9cb14e2099b14c433eb13a3e94b12948d8b1291935b10ab703b1040ae2b0f2ceefb0e81ba4b0d9174eb0cf7febb0c8f5b6b0bc43f3b0a70960b0833056b07d8962b06c2788b05c1222b0563794b055f482b02b9304b0134da8afee1712afac7469af8f67b7af8903f1af88859baf770e91af6b3885af3d3d91af0ece8faf04f198af017eadaef619dfaef18587aef015a0aed3bbb2ae991025ae93b50dae90be15ae896dd3ae72b6d2ae6c2783ae68ce82ae5bfb96adedede1aded68aeadd70306adc9a630ad8ffc19ad5f3e83ad5038f1ad4bd476ad3afcdbad328740ad1bea5cacf0c67aac9c8b1aac9b197aac7a23fdac728494ac4952e3ac0a5608abf30b01abd5f200abd0c62cab923c17ab650ee6ab59dceeab3ab87caafa1794aaf4f6b2aae5361eaae3cf17aac66d0caa976b93aa496a68aa3cc6a7aa1366eea9a67230a97d5a2ba9728eb4a969ab1fa96645f9a96423c7a94d2674a93b23b2a91e25d3a917863ba90939c5a906df27a900a237a8e1b012a8dbab72a8d8c35aa8c57299a8acdb5ba87981c0a86b6caea86017f2a858cba8a852d30ba85205dba84c0f42a8314ffca82254eea7eafa08a7e7d38ca7e79b94a7e73a13a7d40c69a7b6d48ba7b407e8a79d30aba7814f14a76551ada74bb868a74b2b09a73b2821a7345dd0a7340189a705be9fa6bcd1c3a6b86aaaa6674f00a65f0151a6520f57a629cb6ca5ff9d7da5de53e7a5d7faf3a5d4b5b7a5c49acba5c3f0c3a5b5d511a5acdc91a55c2085a556efbba54e5b1fa52038d6a4f9549fa4d62a84a4d4d8c5a49ce735a46fa7cba46dca70a4394c3ba43120f8a3fa9e80a3ea7ce8a3d92bb5a3a2738ea39f1094a381ae89a324c341a2fa7480a2f4f1a6a2f1c493a2ccfc2da2c93ccba2c73376a2ba5377a2845404a27a37f2a2682621a24565e5a22c009ca224ea7fa21b7571a2130cb9a20ee7c6a20b3163a200fa0da1ebe671a1e7e75ea1e64298a1d6f191a1c609a9a1bfaea4a161ceeea15401d1a14bc19da117d94ba116e45ea0edf52ea0d917e8a0ce6274a0befa78a0b42c1ba09b3322a08483eaa06bfd42a05ab8cfa052d96ca0313c34a02e229fa00c7c269fed9b3c9fe9e2d79fe73a8a9fd8301b9fd058869fad69639fabad949f9d748d9f8a054c9f8313009f71a2519f49710d9f410b189f29d6de9f21e8d19f1987159f0ad75c9ed514c09ead19c29e4790a59e2e1c1c9e05a3ca9e04b3229dfc75f79dd4c5439dc970729d5a14e09d49bc5c9d23d1569d1bb96c9d1a1dcc9d1996149d152b609d08adec9cfd6d249cdacfa49cca10ef9cc4680f9c9a93ec9c9730aa9c9388869c752f329c72a1ce9c71c17b9c6f333c9c5d814c9c468a559c3d30db9c21a7ff9c1a65f69be40b259bd4cf839bcfeff29bc874fd9bbfe8879bab38339b999c5e9b7763939b74f8fe9b6154729b3d6e9c9b3160949b266fd99b0a7ba79ae538ef9a991a999a7aab3b9a46e4db99fd58b499fc795e99a6f9329987d334997be22299698c0d9921663c9913af8a98dd52f798a92f729893ec86988d20ed987da7b79879bff3987876ed9873594b9861ac8d98403065981514ea980bed1e97f65ff797f4fe7297bfdcd297a7eb0a97a06f1497680975975aebfb975670ee974a106e9729daf19718b844970a273997070c5f9706b27496decc6796cd447496c7848996b4b3ec96b2426096b1094396a335bb96959ca59677b6f7965ba9f6965a9a799636087396245b579610962f95fcd20295fad51f95eb5bb795ea564f95a4a76595711a78956c79f794fe78b894f7559b94efe96894efc60a94e0416994c0568b94bdb81c94bd0cba94957c3094876ef194734c3f945a49a594567e31944241c0943e7df99429e78c941645889407ab7793e5988493d0b79393a3572993a03d5a939eb5c19390ec3c937b5fa893775e8593621488935752af9352c366934fa9d1934760f49341dfaf932e81ae932e0358931d430d930c7ab6930554ca92fa4db392e8323a92e0a38992a1fbfa929b979c9279396f9276c14b92720aa8925afbe09248c9a7923e564692351b5b91e9383191d661fa91c9a5ab91bab6b691b5564e91a20458919fa9ab91932da6915a39e491584f57913e963b9126177f90ff4a3790f64c75907b9c129069f21e905cdc20905b130f9032fe9c902ace3290077e6290055d988fe3df8b8fc91fb18fb77c878faf57d68f8e4cfe8f8df78c8f5efbec8f4e85578f4beb628f00fa9e8efdc2f38efcb79e8efaa5de8ebb6af48e9db7838e9a746f8e6a8c908e6045908e5bf0ec8e3f47338e179ed58e103c438de3045e8dcf88e68dbaa1cb8da665c58d95d6ad8d8b99c28d80934d8d7af57d8d6500e38d64599b8d6180f48d4ded8b8caa01cb8ca95a668c2d66178c1896d68bfb91e28bf850c88bf590678beeb2b98bd97eef8bcab6a48b8d51498b6267248b5b66058b527d2c8b441ae68b376ff18b2048d88b1c6d5b8b176ffd8af9246e8adfaa118ac3d0ed8a9aad388a9848a88a7ba2678a53ce278a3cfc5489e8b66789e3eab689d8aec589c496a989aa46ee89a8178c8995eac3897db6cc8979128d896d9f308958220a892ed9a789293722892852b9892073c7891a206d890cc6b488eccf1688aed0e98892a1aa885535ca8854cb148853ff64884c6ab38811709a88114d3c87f3501387caa1d787c5259a87c085c5877a61ee87746cb18761ce28874747e0873f51f68737ccba86f9067986e23e2f86db4fe286cf7d3a86c9328886c4dcce86898371866ec3b786512a388650823c860b854085f3755485bfa925859cb8ef8598487d858d651b8577386384f97f8e84f4758684e3e2c984dd830484d6f23684c1c85c849749078489d3dd847c9fad8462dce38458e72c84232ae283f60ac683d6b9f183b13f50839318f9838dde78837e6352835ca8ea8354890b833ecd05833b104f83218618831be30f8309d89a82c7668e829226ef828f403d8258cc568257713f8252414f822c94b8822739028219c61481d1ac5a81bea39281a1f3b4819e2d598183b4bd814c087581180f9b810c81a880f774ac80cf9bcf80cef24280b85c0880b8009180b7e8d98093784c808688158071d803805ef8a1805d1e27802d1fdf801dd19b800a605e7fff36437fd707e87fc1e6ef7fb23e207fb1a2817fac58a27fa40f857f9040f87f81a6e77f7798ea7f2959287eed8e327eecece47ed1751e7e8e9c2e7e8d5c617e8cc4897e7f503a7e7528287e707c7b7e5a36c87e454ef17e41d00a7e2c51f97df5937b7dbbadbb7db9cfda7d981bff7d72c8337d7291c47d522eda7d43a11b7d25fceb7d0f09ca7d0d1e8f7cf2a1d07cd20bb07cd1696f7ccc2b717cc72adb7cc208547cb613d97ca58f397c6f53407c46f3937c3ba79f7c2034a97bf07d337be045267bc4127d7bc146587b9d30aa7b9a2a0b7b96e0687b9603a57b7439147b6fefc07b6d1faa7b5bd09a7b4d349b7b3de1d27b33bc277b2efd057b2ef6ba7afdbf057aef8e2b7aea016f7ac26b767abb69e77aba8b2b7aba11d57aae50f87a9b1ce47a97e2cd7a72c2317a4f42e27a33ebc17a3133797a04b1347a01050b7a00183679fd4eae79e0ed6e79db863079b9285c79a29b0579a1db5f79a052dc7988babb79864c4679650c967954a3e67939386879363b167911f7b478bcf33278bca21778a92f737865be6e78623e7f7853b845785231ad78403b47783106ca7818c9fc77fb3ce377f4904f77db379177d7b93277d1969577cb228b77a6248b77758d52776ce8c2776734ac775b2bb77757469d7744b21477383b6b772e23a2772778a376f8412376efbc4776da35c076d0837076cad70876b246587639355c7617c6407607366e75e608f875dd6fd375c2ab8875a541a875990633758b1b977573c881756e1b217546b685750cf54874fda88974f6419374f30dfd74ed2d8174ec2ef174d96c5074a8d51774a44be074405739743d622d7428463b7421ce2973f523d873c9895373935f357393064e738e3b89738d03fd736c7d217363b646736369ef73362c9a72f7009572f51f2a72d8a87172c1435072bb0bd872b1c82a729b97af729331a372866a47727e4c5272730dac72626b37725ae5c2724ae05a721f5c6e721651a871e290da71b5645671ab7487719c9711719ad5b37195254a712bbebf712a37fb710b08e07109a3887103638e70fc0dd270f432df70c5663e70adc54d709521207077e6cb7076e98f705d4adb7047841d7014e105700bb4e16ff9d4056fdc41516fd7afc16fd5b5c46fbe14936f9d86e86f9430766f93d47e6f93192d6f918eae6f78c56f6f53c50f6f50e8146f2305ed6f0cf5676ee1adc86ed8967f6ed6a45a6ed5f4886ecf139f6ec450e66e9176f26e583b266e292df76e060cba6e022c0a6dfbfaee6de48d016ddfa95b6dd568f96dd23dc06da5f3fc6da3624f6d7255576d5c1efe6d519f786d4783546d42a46a6d1827c36cf45be56cf18ef46cdc87d06cd457646cc71c436cc435cc6cbd80276caf82516caa087e6c89e55e6c8536d76c7ed9016c78c9786c75bce66c5b779d6c327c546c1469276c09768c6bda070d6bd8f4116bc2788e6b8745a06b6aa3576b5cc6fc6b5b12a36b5a55446b365ad66b2045e06b1e8f266b098fc16aecc59d6ad5ee606accbdfe6acb2ed16ac447f36ab6a9836aa354986a8f7e1a6a8714db6a6eb0456a666b426a2da3fe6a24d6b96a169f5e6a013a3169ee4bbd69a1afce698ff747698ebc1e698e19ec695f5c6c6957ba1869238ac0690acc6468ec8d3468ce937368bf601068bb735168ba8d6568949b3368785c72686c9d40686319ba6848a97c683b030868221d6a681c176a680cb9ea67d5b71967c2c5df67b14b6d67aa5e7067a9c7b56756ae4e67335c356703a87466fa06c866d85b7866c3229a66c203e366bc1d8e66a725626684ebc7666e66fc665ec0f66657b3cc664df22666465f29664210a5660c9ea465e21aa0658b8b39655fec46652d475d6518d7906502cdf664f904cd64f8a44e64e5fe2b64d6fcc064cbc73f64aef0ff6497afae6488a80f64601a53645d66966453a21b643d7a3e6439dc3b6429bfde641755c06415a70a63eff8df63a4b400636746e06355330163289fda6326739a631890a56316ddcb63153fc663142c4b63118ba862e96f8862d8cd8a62c66b2662b8fd9762b315e0629db2a4628b9a2f62812da16276f2db62498e05621b569f6206375461f09ad161ed496061daba9261b9852d6157609b61522fd1611dc739611ab25c611845f0610c19606106143361019a1760f31ecd60d018db60cb7aa860b9b2ec60ac93976088819e60812ec1605c0d66605b919660477410602f233e602d022d5ffe0f025ff6ff1e5faddd785f8dc0dd5f8999965f8417215f6fe07a5f67a7785f5c92425f57d6ef5f5097d05f3fa7c85f2afdbe5f1ded475f0ec3325f014e575f00592e5ed939e45ec2738c5e759bfd5e6c17b25e69b6aa5e466c155dfb77ab5df4c09f5dc64bb15dc4dbca5dbbc9635d9df7335d98c6695d78b1fd5d7427e45d6a60635d6328c25d32700e5d2f5fc65d269b435d16af735cdc19485cb98c275cac2fcb5ca5ba2f5ca564135c992cdd5c883e6b5c8504505c7609425c53108a5c2c7c4a5c2962b55c0e27b35c0b3c2b5c07bc3c5bf0e4ff5bc385375bb134a25bac3fbc5babb38e5b8edc755b5e08665b4e2bb35b090a245b08f95b5abe16545a93d6b85a8953195a57b1c25a3c67765a2dbd1f5a0835c159f9f9a359dbf37059d00559599e050c5976e32f595554f6594cc9eb593e83f058f2307558e62ea558ddb55e58c35c1f58c17ec458a3edff5894121e58832b62587eea0d587312e2586ff94d586881e2586078ee584e52d45846c0df58462b58583e313c58290cd85810c04457f2c4e8578ac7e65784bae95781a185577aa93557458ff45738dcf2572f79fe57286273571934a1569b298a56945aaf568615535666c10d564bc1c8563a17d7563a047e563048a856207e9256169bf155fa23d355eea5f155da84c955c5f03c55ae724955a3c945558d6a9d5583134a5567ba5e552bb672550c9a215501f7bc54f927f254e3f94554c17613549a0df45499b09c549368e754896e61547aabdb545877a3542698435423214953f36f5d53ed01da53e9148753e09e6e53ce1ac953af699e53aadf32537bccc5537b0dbc536c65cb5355b0e55339822c53139598530d77755309afe652f665d152eaf71052daf14752cceaa452a0e225526d57b452547521522505a251fefa4751fe342151c9a9e251c99069519a6565517230ed516c5a8e515ddc1951471cb4510dfa8f5108f97e50eb297e50eb062050c8f32d50c731d550b653a3508868a2504ca28250233061501c1575501243ae4ffec9f94feb453a4fe6bbb64fe2181b4fb8ede34f93e7ba4f874d604f689f494f47309c4f2cc35d4f2249974f2199ca4f17f5484ee4431b4ee1c0a64ee142504ec40ce34ec3d91d4ebb0bf64eaedbfc4ea255614e855f014e7201614e4ed6944e4b0c054e29f16b4e295d654e1249334dec855e4de99b684ddf9d864dd079cc4dc18b374dc1088b4db2f1264d93c97a4d7cd8a64d3397a94d31c0164cdbd6444cd55ef34cd15c0b4ccc2b414cb6caff4c790ae94c600b224c581c364c50aa084c4a144b4c3609434c09f0574bdcb9634bb65c784bac3b424b9d920c4b9741654b8eb53a4b78a8c14b74eb5a4b68439c4b6042194b4a2b904b3247764afaf97e4af6ea0f4ac7f3374abea86e4abb55ba4ab897f94a8a57214a7ffe5d4a7f58ec4a709e054a6781a04a590e344a56e8e74a3c6efc4a35298149f36fe349f2751749e94bae4986d9d8496121f7496040f94944ce6249417c28491bab054890a2c1487509d04861f67a485769074839aee34807534547ffab0b47fc152a47ebba5147ba49b247ab8fc047a677ba47a35e25479d6b2a4795806c47481f7547409041472f898b4728e68d471cafaa471b88ee471630024714f68f46ddba9546cc1d3246acfd47469388be4690a8f1468da19746680f94463b7cb3462b371845f8e0df45f040ee45dfb0ca45cd707045a6d79145873a1e4575fc53455d3555454a00c9452aeb714515608344cf506644bf1c794497f165446aef68444977c743ecf1cd43e5dea943dc612243c97feb43b202f243621f8643513f08433e11fb4324583c42f958a642da1f5642cc35fe428a29d442447de3420e561f420ce508420347d841fab7ad41f26da241c0ddad41a892c941a46e514186d2de41705dc641614720415bf71b414dff99414b994641452814412e228e4108a67f4103b1ba4101555b40fd0eba40f99d9140f93dab40f28d8f40e8ef4340e3126940acbe8640a585c2409a53c54094ab3a407159c0406fbec14040470d403f40ef401e6af840151fd44011f44f400d57ac3ff70ce53fed33433fdc1b5f3fd1fa073fbb22ca3fb67ee13fb505b63f5c83473f4977383f4657f13f231b7a3f0386233ee6901c3e7bcb473e7aa5863e4d81653e3954753e00b7e93de3d01c3d6dd2a03d5532ac3d2e30683d2df3c33d25c32d3d163aaf3d0ea3843d07ee993d00735f3cf6dd8e3ce655fe3ccbdd943cae4b463c9598c93c6d18193c6524ee3c6501903c588ae73c3263eb3c18909f3bd5de2b3b8b810e3b89cd363b837dac3b7a64b43b5fa1c63b5d0c7d3b5a49593b28a99a3b0009573af773f33ad23cc93acd16f23ac01c693abbf9273aabc9eb3a9417fd3a7e103f3a70f9203a6217733a50c6933a2b08e83a1f34423a19ef4d3a0a3e5039f881e639ebfcd139ae45703987cfb5398071153956156939213d013916e26d390412033901f28f38d49ed738c248c238b3aeb138a7757938908297387c580b382eec1e382a6be03826fbeb3802aedf37fdf56037f3642e37d217a637ca937537b1580437a3f422376b7013376b2fd637491ce3371ff7b836ed730236c15d8e36a2cd23369de77f3695bfb03679b7e53675a8e53666315a3664ca363662cf53365a56543646422f362f1c8f35eec7bc35c7ec6f35b9977a35b3572e3567d3993558e06c355391d4354f39cb352011c435191216350588b734ec9a7134da3c6934854b4b3460fe8433ce45b833cc08f433c718d033b7c16b338c3973336828d833338b6a33239450331eee0d32e17df432d39f3632ab801b3295845e3271183f3270fe2f3267df23324e2309323dab60320d842e3202df2231e1033231cedb2231b8931031b7c6f031aebc4b319c2cb83194464931867d403183aaee317b2334316d4db53149ae8d31349fcd312b6e99312a02503122626030f7b56530a7951c30a2158e309fdfd13096690c308f5bf33084b9aa3076b9de30612ee7305fcff93051b00a302016382ffcded22feda39b2fd9234e2f7ef2582f316cb02eca3d762ec127da2ea0d4ab2e918de22e8789462e7e305c2e69340c2e2fd4de2e2515c72e161bc22df4bf6b2ddadce12dc72da92dac35d42d6b13e72d68f8f82d5df6942d5cd6702d5c22552d4f15832d4e19482d2b5fc22d0dcb4d2cf766ce2cdb44612cc9476f2cbba6692cbae30c2c93a8e62c779c9b2c23e5942bf626092bf34b1a2be3cff42b8e7e6f2b8ccec42b8befbf2b81432d2b7803482b71538b2b4bf5772b476f6e2b3057152aeea07c2aec086e2aeb8c092ad5645f2aca53b52ab64e8f2ab055ae2aad7dda2aa753812a666dd62a5c8ad82a590afc2a527b0429ff1a2f29faa0d829f188e829eb467229dfcd1729c77cd529c4545529c026b429ab8bb629aa81f929a9c95f299b7bd92995bd3129907181295c31f0295c0af1295a04e7294a7a7129436a052942bdcd28d7c7e628d6b55528d4de6028bd7ae428a36a0f2887965c2875e94728751906286583692857a0132855886e28410763283c1e252808ac242804b6a22803a08927e7138927da121227d3655c27ac912b27aba47427a666e1279fcc252789d81a276094ff275e8a62275581f3273939d2271de24f27130c322710ea4d26f4a65e26f2c90326ee72d026d144c026c5a26b26a00495269e94ae26744c62266f7b7b266d5cf9263afae4262663af26240f272621ef3d25ebd39525d19696259b56bd2593dcf325851baa2577f5dc2562555a2553c3ae252c509b251e5e7e250afbdb24f93f7124eb4d3924c74c85249c1f06249b3871246bfac4244b4d3a2444e7572434fa9d24297f1f2420a8aa240d718d23e5ced723e2909223db3e9823d55c6223b2d56923a09acf23713a0f2370b69f232065aa231aa2ac2315c27f22e69b2d22e52b4622e15c4522c77f7822b48d3f22a45fda229789ba22465a10223916e3221e94fe22095cb721a8d350219ea50a21790792216dd6f5213eb990213a396021220eb920fab06920f034d120e50bf220cb40ea20c8a9fa2084974a2080e2dc205b5a69203d7aee201295d620077a941ffbbe991ff0ba441fdaf9f41fd33ff41fc9d9301fad73571f9bfec01f744eb31f57f2f81f5280fb1f2f2aea1f13d0bb1efeebd01efa37761ef13bac1ee224481ec52b2b1ec21a0d1ec101981ebff40e1eb43dad1e92dabd1e8637b11e6d91ab1e68f6a01e4962ce1e42dd051e313f7d1e2c75af1df633f41dd80cef1dd54b791dcc557f1dbf33061d7d19a61d3e68eb1d34da1e1d1f7dac1d128c8f1d0e41b91cfcda2d1ccb84e81cc6babe1cb4f5c81ca7d3ad1ca1f1011ca093891c9c5dd01c8f950e1c873acb1c67c67f1c592c6e1c0ed08e1bf872f01bf6c0a91be7e3171bd2fff21bbe683d1bb536b61ba91d8e1b870a9b1b800c391b7c1d401b78f15e1b5a67531b40ce0e1b205ab51b02a64a1ab48d4f1a8f04671a8c78dc1a7b5e8a1a6717141a5d095d1a3f69811a3ca33f1a293fba1a29169f1a1b26a219fa035719c18bc719a7ff971979d295197584c1195d6de919593c471948a4da194370c51942c05e192e1fcb1928344e1913427e190d515618ee6a4518d711fe18cb131318c95db018aea7861874c947186db93b1869a71818612ce8185fe72f184fd30e183b2266180de8c918067c4117f16ad217efa50417bafb34179f662c179e91c8179c68e917926c361789c37f174aeced172a4f8c171e6c3b171d6274171670111715340c16f6e39416c0691c16b9566a167fc346166167901653375a16444f251615e12f1608225f1605930915ff1c0e15d7c1f915d4a86415b910ec15b70c1a15b1133915a8110c1559c8871539c4061522ecc915111cfc14fe5a1214c0e43f1451c356144d12d9143229051431b0bd1420d014141c379b1417c96e14133d12140c005a140191cc13e8c05613d4865e13cf83de139913ee1384e15e137eb212137b4b08135b71931359b7411346ad9e1345377313441b951301515013009aa512ec1bea12ebdb3312d59c9f12c9e31d12c539d612797a2a121a00051210575c1201211411f6659e11f563e911f3868e11cf3e6211ca9384119280b811805a9e11703906116cc157114bb9051124ccb211185b3b1107ce2310f9942110ec5fa510d704db10c1cd81108a4b09105296f2104cef94103fa05e1021d859101e6fb10feeaf730fed0c1a0fe44a9a0fd2e4db0fc52b140fa04dd90f98c8d70f91f4980f894db10f5717540f562d8a0f48b7b10f3057c00f04effc0f033ee60f01c3a90ee5c1dc0edf1dc60ea18d9f0e83ca3f0e4fb5370e3bfa810ddd6f860dd614810dd0e4da0db90cc50db8bc120dae000e0d98d55d0d732d870d6bfb910d57cc9e0d41d4b20d3ee60f0d0499fb0d02be4c0cf5e7e90ccbc2b50cc986c90ca733590c7ef51b0c686ef10c35460b0c2ae3660c259fb10c05a4400c0237e50bfcd7e30bf81f920bd555d90bae29e10b8c91460b8512130b7a2c370b4b86940b3e38790ae002550add00bc0adc82660ad4cb640aab4ab10a966f2d0a964bcf0a8dcc2b0a7a670b0a774bdb0a7432e60a6a0c7d0a3c7e5e0a2a8c130a27b87d0a263af909f469c409df6bf509bccb4d09b7b1f809aa1b1309a7322f099d9639097d936e0963f4cd0955382b0947087209395ab00930d3f708e6d6a108caeb4608b5531908b079980876d59d0840b62e082d86390821cf1d081d4710081931da08134a1a07f7da2e07da925007d2159a07bf3023077ada1f0772ba560753b037074b0cf407239754072318fe07029c7106f5aa1406e2377506d2a0f606b9e82b06a4e5cb066e4f15064cf503061ac098060363d5060361e505fe330b05e6c10805c723b105a6aedb058dd94a057c1c15055fe1fc055b43e8055b26b5054ba18b054422c7053b87370507e854050750ae0503b7dc04eef98204cbd10504c0bd0404a91b7b047f8e87045d36900458fed604585a2e0449b6de042fb975042c28ce0428f1d903f0b03803c6c1a3039a9c4f038077b1036e76c6035f6ce0033bd05703321f87032e85310314b12d02eebfbb02e9f43602d85bf202c6e63802ac6213029329c10242e42d02354ff8023351da021efc1e0219567101f102dc01e6e74601c8673801b13b2f015a854300d87f8400d565ef00c6ce9d00b3bf7600a60cb50059ed42002cb888
  | 8 => 0xfff0c284ffe22889ff92436bff80779bff08468dfe87cd60fe849909fe7c088efe01582bfdce02fbfd48ce43fd34441ffd0d30f3fd04fcb9fcb3bf60fc788847fc785615fc64c324fc12a974fbe8c9fafbe81e15fbe7b5a8fbdc7c49fbd0a5b2fbbb5dfffbb36410fbb1d0dbfb8cd57bfb405de4fb23d5c5fae7ea7bfac53d9cfabe6151fab010dafa95d7a5fa6795b6fa678be4fa3dcd9efa2f167ff9f4e376f9dfb03ff9abd00cf998deaaf994e6ddf98e9124f97f5e9df960d5fcf9522c22f95072bdf945f139f935cadff90e5496f8f09e89f8c01d40f8823d7ff875b25af86b0e35f7f9faa8f7f5eb92f7e4c23ef7df8fd5f7bd8ca8f7ab4774f7a09031f7790735f75c2daaf746839bf73d6db8f7240c12f6c8e28bf6185dc3f61268e1f602edbbf5d57dfff5d527bcf5a70046f5972cb3f5970955f596bd5af58c87d1f55aa232f54e7711f4f0b222f4bd88d3f4a675c4f49d3681f481b5b6f40dbae1f40d8f8bf3ed95f5f3ea7c60f3c93e4bf3a89e29f3a4f60af31e0496f30c7f52f2e67d39f2dbd0e6f2c12605f2a3f745f2640c96f23e527ff22e2726f1ba8c7df1b98db8f190088ef1041f6bf04d94edf00f18abf00d5964efd73f0aefca3af6efc01620ef9f8fa8ef32cb9cef0073f0eef739e1eeca2de4eea9318eee32dd0dee0c442eedee5baeedd8bb81eda96bafeda7bc42ed8029ffed6a1509ed48d090ed0546b6ece366edecd275a4ecb66e0feca3ee3fec718d93ec164cc0ec10d18eebf18015ebd8b10cebcfae32ebc78c23ebc44d54ebbbca50eba4777beb8b723feb745e0deb589444eb3f8bf3eae88914ea81c060ea5ef4eaea3238eaea293fc7e9f10043e9c163b8e9a80bf8e99ae100e9285806e8e60eade8d67001e8123954e7ec6bfbe7e39026e7ddfa46e7d2b2dfe76580afe759ef7ce72d5f80e6df6289e6c856f8e6be144fe6a376f7e5d38cd5e5c1ebf5e56f2dc6e5088c94e507f716e4e0c531e4cf8099e4ca6e2de4c504afe4bfeca9e4bdf784e4887c6ce47dfd3ce458a2cce40f1221e3f15c14e3ef9b62e3c7e270e3b29d48e3aa1de0e3a08614e36df014e31cdcebe2ff2cf4e2f9849ae2c275a6e28ac376e22e20abe200d352e1f7c6a9e1b8f44de1abc5a8e12a1666e1191b4ee116015be10d167ce0f8f8a2e0e80a3ce0d9f518e0d76ebee0a8376fe0836646e06aedb3e03c24c1e0378443dffeccd1dfd09c73dfb486acdf156672df0d8238dee8e7b8de7e4472de54a269de0d3cddde0d09a1dde34b5bddcd4036ddccf4e5ddb893b6dda22418dd6f6c86dd514dc9dd283279dcf51792dceb6ef6dcd67a2edcb8f1e4dc665955dc37d28edc17330bdbe19bd0db8fb5f1db714104db6be2e7db5bfd0adb4e5278db443666db2469eedaee49dddadf9147dacaf881dab74786dab03c87da87d807da0c936dd9ef3f5ed9eb5a88d9cf2cf3d9a70ed9d9a171cbd99fbbcad9746b43d94d551dd924dffdd90d01b9d8ffee06d8a51f40d8986472d8895a3ed830c28fd8265b24d8243e47d8142c0dd7e68be1d7de535bd76b978ed7118f19d6fccc07d64ca75dd640497ed6245d9cd615c38bd5fbbbd0d5ce6595d544a7f5d529fd52d513bcc8d4ebb5d8d4e71193d4acd84fd436bdbcd42e31c4d424e9f3d420094ad4057a88d3dd6fe5d3d7bdbfd3b49668d391545dd37cbcc7d369cd73d3130decd3042411d301c1d4d2f275e7d2d3eaecd240bc53d23d582cd23267e1d2050a6ad1e02014d1dd2600d1c3135ed1955836d13efc0ed1144e83d0ed02f9d0c77946d0669fe2d055f6add038d1f9d02cfb7cd01b0ab6d0169ec4cf96fdd2cf7656eacf69cb11cf4ee1a7cf368d0dcef65b23cee7eb84cec89ffbcec7c346cebee88cce8bd04cce7f0e1bce3e3bccce09a9f6cdd8ceb8cdd1abd8cdc8b6ddcd9719bbcd8d948dcd83cb1bcd722080cd5d8b69cd339991cd018ba3ccdaf7feccc06473ccb24788ccb0b9d7cc8714c1cc861547cc5ec6b5cc22182fcbda9cc9cb9a1192cb872aa1cb78f085cb71edb3cb554736cb4c07cacb4a97e3cb3e7b32cb3cf1bbcb0afe6ccb057f24caf79d4bcaf5a83fca8f61e2ca5d1698ca44d4b1ca38b99cca2b071fca0e3fc3c9555ff4c945e4cec93372e9c8d2ca5fc88a2a74c8757c2ac8547ee2c828f004c81a6843c8064a1ec7ab662ac796d9d1c78c37fdc74b0103c700087cc67ef687c644f3f1c6167b09c5c90561c5b9d105c5555651c553ef13c5492863c5101c68c5075d9ec4fe6e28c4e93d14c4c282dec4be990bc4bce6c3c4a4cbd6c48b89bfc45bfb47c41f1ab0c40e8a2bc406c83ec3bfd3f0c3a63aabc38bec71c3736034c36040e2c3584ecbc28eb543c26d10b5c2256ce7c223b85dc20fdfa7c1b6a2b9c1b2ba9ac1a8dd62c18f5d6cc17e3f5ec172bdf3c167fc85c15fbafdc153d6e2c137713cc1180a8dc1091976c1021db2c0d22057c0a01eb5c098e191c085a463c0783750c05520c3c0540b8cc035e68ec0225df3c020f399c0147a53bf9a04babf9819c8bf2187afbf188e28bf0e7431bf00b9e4beea8e90bea467fdbe84beaebe70763ebe6d8efcbe599f01bdd0d9e7bdc12a27bd90ce73bd81be61bd3d0ecebd108314bd0402d3bcf58b7ebcd5129bbcc06d66bcb27f76bc7c7d26bc6f33c8bc66fe69bbef89d6bbcbd8e1bbbd0c3fbb829d65bb65599fbb2ee5acbafd9fdebac5185cbab70cd6ba94eb5fba8281d1ba705693ba607252ba38e3fcba374a98b9f236efb9e94fa5b9e5c73bb9e05799b9c5f99bb9bc6a69b9657bccb90bf0f8b8cf7b0fb8b8038fb897d746b8853420b88009a5b851fad9b805ba76b7cb4524b79b5d0db7936b83b732f26eb72e3727b6d4ea66b6c8008cb6b43735b6ad2532b6a1671eb69e28b7b63f38bdb61ad4aeb5f886e0b5e5d92fb5cd54d4b59026f3b58d4f25b58cb6c6b5859dd1b55ea9bfb4cddb8eb49ab2a8b458f86eb44c0de4b3f70c3db3b0f331b3aa6942b339d6d3b338adceb3385b3ab32c462db322cc17b31920f4b3008199b2fbb86cb2f136e8b2bbdd61b2b2294fb2808c81b27c2183b26e1db8b26d4103b244d892b222f919b1d6bd8bb1d43e04b1ce2354b1889b75b1596237b0ffbd1bb0ebf238b05613dcb03c7e4eb034f4aeb028b1d9b005852fafef2bc4afc0ce83af8903f1af88859baf7f4466af5778c3af559b68af34e543af21ad28af0785c9aefac4f3aef619dfaed3bbb2aed24de0ae8ca9fcae86e18cae8673d4ae68ce82ae599fadae0e98fdadde3759adbd14dbadb3bd80ad97b29fad3288d0ad007ae2acfaddb1ac850486abce6dc1abafe1feabad888dab9e4fadab9a4424ab4af709ab38391aaafbf56eaabce43faa8ec33eaa18d278aa0f31bca9f73125a9ea71aea9a19aa6a97580a5a95cb77da93c5be0a926352ba913662ea90939c5a906dc85a8d19772a8cac643a8a3e213a8693830a852d30ba807df16a7e9587ba7e8263ba7e7d38ca7e2f204a7c98bb8a797b85da7824768a77ee976a743d25ea7228c96a71a9ea3a6edc9c2a6d95edba64dcd5fa5c96956a5c5e2b4a5a3955da59da8b5a44c9f09a42d060fa3a529eaa365c8bca36578afa3644285a35d298ba3567be0a32c1f85a30a7ef1a2e255b5a2de30efa23349d9a200570da15401d1a1367f6ca10a2263a1074c99a105352ba0d08ba0a0c044c5a0beacaea0721092a05f674aa05bef61a0313c349fed9b3c9fa2da5a9f7658019f4f10009f4ccb6f9f30909e9f21e8d19eb2a93e9e4b6eda9e3a945e9e377ac99e1395399dfc75f79df1f4739de83dec9ddcc8559d1935c39d06db5d9cdcaea69cc321d89c6d9cb69c65eda89c4ee4b59c4c936b9be6feb69bde1d6d9b636d0a9b1f49969aeb12ea9a9393c89a06956a99fd58b499e4b67a99cb0f1999c0489999a1bebf999c4c8d997be222996d690599698c0d99048cc198f057a898c0ac2198a272c3989eadee987548379804a9b597e8cb67978d36e6974a106e9742f66b9720a96f96dec48696b2879c969f40509684cc74966590f2965a9a7995fad51f95f0b6ab95a1d6de9591df609569da589536ee40950962a394763e3094734c3f94351ad49406bc1993fb919993d3806193cfc2fa93bb91819397ee13937a72a29352c366934f5c799343571a92f9419292f91e3492f2c51e92c4618c92ad0386925064ef9243c7d1923227b9922db243921f9db2921e687091fa7bd591f1e28a91ca6c3c91bab6b69189990a9139634f911a7e7891118c6d90cbd80a90c06728908019758fe51c7d8f7a1fc98f67d5608f5b01be8f2ffbbf8f2dc39a8eda5cae8ed2aaf18e9a3b7c8e66344a8e3f419e8e2da7f78dcb4ef98db4af798d3782528d2a7d828d22faa88ce1cfcb8c7ea2838c77152f8c49930c8c3a40358c2613f38c1896d68c05f2b68beeb2b98bc035208b6e590d8b5232938ae6ab898ab636fa8a9848a88a9175878a743e8f8a4fcd8b8a1a18ab895401fd893072c2892ed9a78929a102890da411890cc6b488a1a0d2888cacc88829f44a8819f34e87e37ba587c5259a87632865874747e0872378978705129986c9328886be3d64868e21e7865fadf18649a6d885fc1bbf851aa8aa84d6268684d4602e84cb464284b584b2847c9fad846a531884385a5e8404e50783eeeca683e1392183c169ac83b2fa9e83a4de54838dde78834a18c9833ecd0582b5035482895c92827ce709825182f18243b3f6822c830c82015ddf81f3771181e0121b81bbaeb681a57c1e81a1f3b481977230818b05e481717dc8815382658147e86881142bed8071d803805b997980302b73801ddab5801c764380131a738011bcaa7fff36437ff2c5a77f76fbbb7f5d74eb7f570ed07ed1c1ea7ed1751e7eb896a77e7f503a7e7b302d7e6dc88d7e43bd967e36cf6e7dfb65367db9cfda7d9999227d72c8337d65f9927d608d277d51227a7d3f9a167d32b1527d1292347d0f09ca7d04f62a7cc8266e7cb613d97c8a56957c2034a97bf9c9e67bf8ca9b7b98c4bf7b97458d7b5bd09a7b33bc277b2f55157ad54d6d7ab047287a5c34fd7a4f42e27a04b13479e12c3d79dfc49679a7a367797947ea796f843679687b4c793bced3792ce5e878cc0c847880de11786aed4a7865be6e78623e7f784a95f2783106ca781bbbed781240557806da227791b62377834ed1777f17d97759cb9b76c3b24276a7c4d4766f1698766b9ffb766546337648d675760dbdb8759bb7bc75990633758d17307527738b7526cc6e74d96c5074a8d5177452d3bb744757e874105ec973a25e5d73969d2373935f35737f566b736c7d21736aebc67342cd3373307a7472d3415772c14350724d467f723146ad7230c858722883d0721614c471b9a5f571b5ec8b719a078a7138dcc970f432df70bdd56d70a966e4708dc3eb708aacab708780c470047e006fdd33bb6fcdfe076fc098ed6fbabb986fad3e1d6fab70736fa524046f4569556f3b6ca26f2786436e7761996e5cab5c6e48d29d6e215cb06df5a1f46df54b486d820f2d6d42444d6ced3f766ce3f37d6cd86bc96c7519956c3b3e536c3034c46c0445346bfeb8066bfada016bede52b6bbf710b6bbc0e996b8745a06b6e1cdb6b69dd3e6b52c4356b50895d6b21a5286b1e8f266b1c2a766b127a356b039e256ae5dffa6abdf8316aa970306aa09f0b6a9737e76a28406d6a24d6b96a12ceb669ee4bbd698ebd91698e19ec69868b14697d4fa9696e86186966fc7869378cf968df1f1868d6666a68ba8d6568ae1ca968acacc268a762956887ca956876cb5c6873a0c768441d6f683490e368221d6a681b93c36802a53167c2c5df67aea2036781acb96766e76966c203e3668f3995664df226661b136a661a214865f6c0d765e931b365ae20ec65ae1544659cdabc659546856531a79d6514fbfd64e1e9c864d27539647b8eec645a63fb6454f67863c4cbce6388a9d9631c797862bd82d86269727d6220adea61e371546163d6ed6142e3e26132823c6121e8cf611b370260f6a03760968fd36070c74260477410603427dc6033c83e602fd452600bdbfb600b62665ffbdf8d5f1098935f0af2415ed648a35ed4d2d25ed0645d5eb5ebc15e926a0b5e72c3555e23d09f5dbbc9635d9934895d9010345d71e1325d676fa15d6328c25d5b78595d43dbf85d3204385d08e2685cf91df55cd599575cc9002b5c8883aa5c718a415c5e35f25c326aa95c2c7c4a5c256b025c20e2aa5c192a1b5bcfa3db5bac3fbc5ba084b05b9e1a705b5e08665b53d95c5b3895235b08f95b5ad96ea45ab169435aa333eb5aa181b35a93d6b85a6b8a745a64a5e75a3c2a2d5a1494555a12500d59f9a36959f15d0959d5c2765990074d593e83f058d8f265587312e25864adad585b9766583c45ee57e4b10857aa3034579f80bf578b55e75776bc615747dc1a57360a095720e57d571a45b657106983570deda157090a3b56e9f01356a091335677d290565381c056441fe05629df87561a186e55fd1f4155ce018d55bb88af5597f572555a3c07554479d15501f7bc54ffccd754cf3fa95499ee04545877a354156a5554037bfd53c21f2f531b888b529b9d5752570629523fec02522ff06d5212804b52021f4751fcc78751a3ff8f5189bfa851471cb45146636f5116d62c50e8505450e0849c5062a0f6505dcd4b504519cf501a8d804ffd24ff4fe6bbb64fd61fc74faed0914f5ed1a84f3ec73e4f2f35454ef8f2d54e9bbd794e8bf55e4e60427e4e295d654e1249334dfaddc54de566b14d1403d54d12ad444ceb18d04cdd0ab64cb18e7f4caafc734c76ea8d4c600b224c52e3914c35d0914c2e4aa24bf413a24bcae3614bbf3d234b7d96254b6315764b5efcc34b4335dd4b2b3bd54b1904d54b1412eb4a8a57214a709e054a395c3049c933fb4968e84f48fef76c48b97ca44887678548752cb24864dacd4839003a482a542747d8eda647c1b51e47a9ac0e47a677ba4771d26d4753724e4742bb6647332834471815e046eaac3b46e4a2c546c1f73546b17f9c46acfd47469388be4667e58c463f527546375ca645c21a4745b4e7ea458a40a6456d1313456c47ff456bf5e84549e86b45424fa5450fc66b450d4ef344f9d16f44cd2016444d601f444977c74446830e43f0651f43dbbaa743340af142dad65e42da1f5642d057c342b97d7a42b2945f42a03e4a425f7e614239db74422c77a841f773c241e6c8d341a472bc4186d2de4181c9b0415a4dff413597c14135841f412aa9964106ede340f28d8f40d5882a408838fd407a65094079c84740783205407159c04069131d4013e974400d57ac3fb823ff3fb399243fac9f973f84f71d3f63f97e3f4558df3f0014123efdd70e3eb616b03e8ad7d23e6bbf7e3e2b43113e26259c3de1a7ea3dbb9ad43db27d013d9c5ae23d9351133d6a19c93d5532ac3d4ab1283d25c32d3d18824b3c8b17453c83fdb03c6fe3da3c6d18193bf54f133bcbad3e3b8bef773b8a2ec53b746dff3b5e8ad63b4bdb593b0047d43afef9ac3af168f33ae035633a4248e539da595f39a45db039985927396139a8393d732f38ffb9c438f28d2938ea6bec38df9c4338c8ad7338c248c238b3aeb13822160137f3642e37b1580437aac84536ddf70136dd10e636cba0ec36a537453675a8e53656497d35fe2dce35a7d04035a6636c34e113f734dbbf9434ac254d3485458d3460fe84344171d434081eb333f7267533e387b433d6ea1533cefae533c03e7933bcaf583384bf5a337a57ef335ce9fe3309050932d9ab31324378f1320d842e31fdbfdb31db329e31d5611e31944649312ab29130f3b97230b4d84530a7951c309220043076b9de306c385a3001ae582fc0ee872f7470d42f4fb7a02ec51a932e944dfc2e86804f2e7367842e3378ea2e2515c72ddadce12db351ea2d41e2d22d341cdf2cb7865c2ca185102c9e16412c97c8a72c833a372c757f422c60cf882c59c1762bf34b1a2be3cff42bc15a732bb2e9342b8d78a92b5eaf6b2b47beb92b0a70842ae253ab2ad8a5f12ac6acc42abf544f2a3ff5212a2ef5e92a1c9cc6297ab377297aabb52969b9992958bbb12911c5bc290ef06728fc18e628df45e728d2cbf228835bfc2822a748280b2c572808ac2427e7138927b60277279321b02772b0032770a165270862b326f0821726dc434b26ad61192663335e2655d80a2654b4972645bc072605c5c325db7a73256848632567544825623c8e2556e6e625273a79250afbdb24ffc1ea24db351824b54a6e24ab6cc724a95cbf248460be247ba1972444061223f9ac0f23eb297723de273f23d55c6223bfd262237ceccf2362a7c4233b6371231b722d231a2661228a299122646ff3221e94fe21f856a621deb48c21a8d32621a80781219ea50a219ae9ce2167b9072141d89f20eff357202e035d1fdaf9f41fc383671fc1415f1fa8c5fa1fa0dd811f48206b1f0861901f0408931f01058a1ef4d8361ef4535f1ecfb8701eac5b4d1e80369d1dfc36a31ddbf1a01dd41c4d1dd3ece21dc4de611dc13c071dae6df71d70117d1d656cbc1d614b221d5421eb1d0e41b91ca9df2f1ca32f5e1c873acb1bf872f01be3134a1bc65c661bb509ce1b9b59191b8a9db41b4b9c521b40e3a31b29c5211b0f58981b0df3971b04b5f71ad4dd121aa74eb11a9437351a712a9b1a711ea91a6f75101a1828b819abb967198ed0391922362918c1380118bde57918ae184f1895d106184f24e5184988491842a05d1824c93917f9f08c17e1069617b157c117aadc471773e328176dd2c4175f96d716f6e39416ee7d0e16d2f5c016c217fe16a041b8167f28ee16616790163bad93160c941315f0ca4a15f01d0e15d7c1f915c7d34d15b70c1a15a8110c15969836158b47631559c8871549601f1539c4061522ecc91521afc61517a40b14dcc83f14c0e43f14a9d9bd1435f29d13d3897d13a8f039137a5a5a135b88f61349a0d81334ca0e1334bffd132364d3131e3ff712fb1b1212ebd58912c3a87b1276304c1253cb04123b960d11fdb6b511f563e911f3868e11f13fa211da046f11d1ddfb1193358811805a9e1178adc91170afe4117039061158cfa7114c97bb113fb1ff1124ccb210f5741410dc37fe106811d31023582f0fea4c340fd43f020fcb66610f98c8d70f66ce5e0f049a7c0ef6e83f0eab12860e934be70e89921a0e5647be0e4533b30dd9cc200d2874780d1596310c9e5df10c0386d30bf23a590baa10a70ba9f8310b6405770b46506b0b3d87430b284a450b22ef7a0aaf5f440a5b82940a4c26fe0a48ddf609fa325409e0a6c70927becc08e95a7f08e4675008c742cd08a572e308958a8e089049ae0880a4050878805c0870cf08082304b508189e7f08134a1a08079b6307f0a73f07e632f2079a16170750609c074718f20737780607277add070ad1f506f02ecb06a2192c06273d5f06210737061ca244060a305f06091578060363d505fe330b05e52fad059e0f7105843249057c1c150558875b05405db9050e5b2505087f8e04e2f1f904d6818404ba87650484a1e1046b0236043fab98043aa67d0428f1d90425943d041ec30e03d44ba103b945fe03b00705036e76c6031ab74f0316d5e50297de25029329c10275362d026edaab023adcd4021e0039014d45c00132b8bd010542d300d87f8400d565ef00c59d7100b3bf76006c2ad5004a1daa
  | 9 => 0xfa678be4f9abd00cf945f139f00f18abefd73f0aeb3f8bf3e76580afe3f15c14e1191b4ede0d3cddd90d01b9d640497ed1e02014cec89ffbca0e3fc3c9555ff4c828f004ba374a98b9e5c73bb63f38bdb05613dcaf0785c9ae8ca9fca8d19772a05f674a9e3a945e9dfc75f79df1f47399698c0d94763e308f2dc39a8c05f2b68819f34e847c9fad83c169ac7f76fbbb7e7b302d7d51227a7c8a569578cc0c84766f16987599063373a25e5d696e861869378cf968ba8d6564e1e9c8631c79785a3c2a2d57e4b1085597f572456c47ff3d9c5ae23b5e8ad636cba0ec32d9ab31319446492ddadce12bf34b1a21deb48c1d0e41b91842a05d16c217fe13d3897d132364d310dc37fe106811d30a48ddf60870cf0800d87f84004a1daa
  | 10 => 0xd640497e
  | _ => 0
def PT_B : ℕ → ℕ
  | 5 => 0x2c205005033100c5252005e20500f9331004b251004c2420043331
  | 6 => 0x7de30105cd23108a622302e92210164240040f104021e301034420503492150025320063275104e5214016c206011d2600b1c2050201340087b206005320302c5213040f103040f10001c633002412410b4c210087836001663200483205066a212056c21508783400a6d31000b2206018633100632520a7834006321020087206025c20505d936202a92140a03301003f232083631000102520243361073b232010f30105e3102022320500f934002022150a4e20107db20201e420505b5215000b21204c4221029020505bd31001ae2050440212065b105018620508c93600453215022020509f9301061231004b733200a622109bc301060b206056c21404dd215063a2210651221002c35108d020407b1301060123200b320204743300022231043c3300bb5201003730101922610531205007e21500d420306e932006ef20406b825201f53200a0d20607dc221046f204040f102045321405ea32103d92010026232002d20302a020307db20107461050a276050528232037220606c4654023f32105f436004c222101902060a1d340060b20404d930205da261087c30105e2252040f1010a8d231065b615070b203030f206002531204a82320b3a3010a271000881301000b26104c7201064c20502a0206039534001b5302088430303072240960221021d203095d310050c360050725103fe3010295221060b205098b22102832030018203037b221023020602ab235036a21001b5312028d201039b23204a22530243210092c3310a833100380221024823200043310b8033001582230746104069e321078e2510b7621000262120211221055d340043b26100bf210030e232050436001bc221048a230064f20606c410502a423203e0272041530305b810000332130b0a201091032103842610381261024a352065b101046936002a12100125332045d20600c4205072120107a122102562210847212065625006b7360085f2150432350059a21000f52020058216062225001cc205065b10005b8102056531001c3201008230306c41000274231084620605ea36000fc35000fd232028820105e31000249351022b261022c20501e8321022026200bc243052a25008f2210034e20101f526307b62210b3b31001d62620063340043b33001a626204b42050678205044430107812320827360022a205016626305f233002552050000351066735000282320297201008921306162310105253008120309152250205361020136000ea26400d225101c63600504330060521403da24005172100a783500053231015e33205c6226007b26104963300750203004626307f4205011a310003e2530a78360034e24006321010a9122100f9360022e23201ff3210492232051721404583400333206007020503bf30404ee20606321030742230089720400c924009ee100033e2130af936005e3101043c32104512050315215098623200522030814262083235205b33100433201090123203b2215089d340001521002e2206
  | 7 => 0x161270015b321041a3210131271028e10400c6105021427101e72700371610017366101bc221014010002d5100013020505c822101ae20501b210200fc221064437000b73210051203019e36001a961404ad31001343700119301052d27001a4215009b10002d51040215203020e603023f26001aa2700527370027e105056c33204ae6600470372069d2100279105043710101cc20702cb10100a1605001a203016232102c7102020eb600562332024731001e6716006d60400b33600316261026d1050117a2001fb205006b33001db61200236030174663026737002681060073232017366200966140507207026510203421000093623009c372035d66005b92610425102020b32101ce302029f2210084330019c270008d62106b91000484101025437006c0270010927100ce262011866001a960601e337104a137000941060106270009310502af103049d1040530332000276106922300437103029527002c832104e222103b0a40024e2210089102020da50042d206060827002612040444272025110504d635001e4271005b221023f27001e7205018f2310011b30007732104bfb3006ab34004251010095312000d1010209221017f303049d10001e661303d8303042936002742310428231001a27001b5221048310501d720700761060075106019921000eb2700459100026f221006b331040c104027e6600155662045122002cb604006d10606502400149340038a21501db76400691020635a400151661026437003652210177b30011220206692700230101001a240016721601dd331024e30205f2370032b272028e10204c2270018eb3001f470301ca7640453210005a31202612070118a04011e37003f2104040c1020017720013732100f527001c476300d731001cf36000bc21002e032104ee3430123321022210203f1100027e10303b7331000d74106ab370027910300922210052321011866401c637102d426000822610085302007c203008960301692020218105069a60403b232103e42030176b20004b3310170270012f343026d103027b22004e327003c1371018636004ca301026810403ac2420081302000d761015822103f2101052310004062210265104023d2710204221041920400e227001b3321020e102020d10500d5310005d221017e2210206370028e10002d56050510b3004e2621068e27001e322000f42060161260022c36001652600037321056a3600102230036e370003910500e037005eb360047b2700050206001d310022c370022727101ba22004bb270025110301f7205033b76003a8762020e704008d100004237000ee66100143020177b6001331000028101001f270016a22106ab3500023102011c31201dca020174a14010a270013d213063a2100437105023f221016d7040674a20001710501222160362304004e2120234101015d22103b010302dc31306a4100001110601e6105005523102301040136370033e37001f1312000d1050174764015e37004d32050425104017376301db105018f260031e3700681270041535000ee66204ff3700045202003c25000051060004102013d27201db1000398b40022210401a522100c66630176b1001ca10501093720279b60059532000492700398104019d302001b2210318a1502b376100fb20601b27240218104011322101c4105000d100069d217030521400d0221035934303f2605040662100b633202ac3250022302044423102d8350045b230007e221001b20101b910501c4100020e104008a203020d1030236270015e372015576300ca661000d731015176200c93210363b6001f2232005123100d0203025b32101a910204b6321039810202ad704022260505ff37000c6661004d23203b4371037f104015637200d736100f526002ee21405663700186350042b100009b6610117b30029b27003b0a0105716050093662035c27003f210501f510103b0b60008e66402392210132b60008d662049d763005e27002f8207003f23202e422600bb2210516604057a36000ab205013f761035130305eb340022726001702030089100018e10503f26060277230016410002bd22104d427300ab221047034300e226005cf22102c97040510b600363a20019a231012520601e61040265704042833001a9704002a231032e75105f63040102221009b663041323202b61010070664011137000fd22101db104000f33200d42400093663026d61501b262300083210474223010736204a122101012210050205008e66200ce213008d66100d42300627b400009301017610503491030118204031533200c1221014d1000347103040d23204c22040174105038c371017310504cd3600076b60027521201ca10403717140164704009d3620107372042133103ba22005ff3600341105010e206006f34005106650118762052d206000031000ab270038c36103177510516605005520603b323003b4310016d10102c760401741000015312005732101f5706026560301fb26001c4103025161504e0321038a214018a272034271300a823200b322104d323004da27000fc20700b222000c7b30002c203018f221011637200c6760069120601f560301b9103006e301034710200973300164101045f763032c10502c7706011137204fd302049a2740004704014d70300c0330006232103b01040341103016d7060247314018522101a910401cc206020e60501cb3700176b30057160200a0232041c321010537102c760500c6b0101e726000d321300253210155105009d303015110401132600462210011e32100502070657207044422400ee7630224332008f212014d101031710304dc370039b310008a2600002b10003966402e3313032c10300f33710193103017827006a0270000f202034cb4103d221304ef2700366230018e10302f036101d822000073600117b10065d330004530104c020200bf36100b9230036b3700082232030a10500e7331002766400ce27200d0205027c2040127312019310000b130200d137001401050061101013f10404b2b20005d20602c4321062771000ac22003c222101f7206023e35001e5321042d207030010300c036002fe20602c96130017664011865001f460601186040059270036e32105ed37000d837000ca7620039662017610202da3610056340032023200c6a3101d532100b92060174104015336001a7330030a10300d3371000d66304df37000c67620173103005e260053427000de3720056221060b6210535370005d24104b266405e9702040c661002766100c837102ab331016d1030035270047eb020107312004732103001020174a13037110200b1206060b105038d2700316271016320502e4204020d7100644360039032106a460502c96140017663049d654011710500a0271026b33001f5605016410400e31000349b30030b2710173760008131201f837101ad270040d214023c215004e24300ef2040333270000d66202f7270009220602cb10202c910402e830102c770201c930202c710304d510602b3101009b764040c76400966240155103045026000f770401e6615012c23100ef205017c27001511020627a5005f635000602210093764000266203ac343013360200663500349104008e763003c212008d763008d760014d1030347104001b20601e537004b310000e370402af10102ae203023070402fd37002b43610066370012527002c910300ee10500616100635a500280371016d1000222704053b2700117b400510b4000e91020080206017026003f527002656050140104013f10101652050083371023410000707620268100035370405fc304037235006222070124221058f20300e310104557030050231031b205032c101054c36000bf35100743700300b600076a5003d222401d035003531000017760010e2700363a50011522102df370025c343011b270049d10602d837000202700408321025923102af76500ca104004122100b3370059810004f661000432700092203050720400c7105011e36003b433202332040674a400078202007937000c6104030f100034d35003fd27104f4302056a3700405221011810201171030609610025e361026b221048db60000210101d032101c523005afa040021221009f206033a221024037002537610125205025b2700196230002a230018ea40039861005f6370000db120542260016520301f62600038205022120401373600300104043760300a1703059810500b9232031e340033133201db7600423230022e31202072100234604026510100332200155b4100bf3100186304008136205b0302004632103d837200a1105002860302152060375321009137004b7221009b1020353b6001f4704010e205009610603d727100941010176a400020204000570606583210090105004c21000ee103008e105008d105023c2320027762034710003ce372008910100e9101038c33206a0260024b32003bf332021e37100663400096100044327005a932000fc20601c476002c9603034ca61021c232014d704055d3030376370002d321009822101df270001776100e310400d0220057110600723700174613016e370035f343066260301802300316232027723201b7205035132100761050075105064b20300617130437605056810002cb7600247361027e1000070105003d231006d10502c9105020a332021f370006910603b0b2002c710402b66150234103030b232003227003fc270017e270054c340000560200ca10201bd20400ed3020523b4006a936101a121500c71030323301000c372000276302013010077232043710000ae22101ad26000c610200f6321008f272017770205bc2100399232037d764006a270027c20303a722101ca10005c0205053f32102d56030092270038021002341020222101057e2620398a2003fa6640580270016a2700391343009070603cf6020398a5003f2625021810203f1662057337005fa370033ca50042b10601dc10000ad23202ec203033b1000102231013c2710171243035d764018ea10039037005a460500a732102d222101e6760022930101f471601ca7600222103009b104020db60054c22102ea320040537002433700174760032822101d33210096105033037000941040093104023e370017f3020150302055a262009010300d0260008e103008d10302181030061612052210501443700089104064872000cf27003d933201f320702b732101ab3020153350041d370023c21401a421401f5104051f661025827001f4104012427004cd370020d102002810600271050516106038423205101060380232002310600b927000761030075102006960300901000070102006d102036f37005ec37000691010017102037527201aa37101a6221047c22103faa40032c7250011105042b662065532101557600627a2003cc26000e370501f510306a3260006110300ef20701f410201dc105000d104010c36004ae65000652210265100020c20700063700036330021722103b066406463510107325052266004c910003ae6600674a50014061401f460502f5370030f760000e3040005105000410100021050078203005923001d533004c223102fd321051f241013a27001ca10102a13210342f4300b532101af32001e610301bb32101903010646371030b21406a46040398b3001dc10301c410403f2100019e370001031004bc2170279b300018232000332000fb20306842600032231001337001a1232026b34000f022101b91020344243039866101b7232051660300d533206102300179321009070402b932104ce10601b210506a327000cb30205ce30201ca10301f720402341040131225069637004c9105053d2710167215051d2700164b600009271031a2320101270039661004c237101ea370053031004bf10601c621002e4221009f20401ea3600171324000027001b9101035371202d570401951050234b5101b21030028104019310400271020061714041537004b2106022210501ac102002310403242720560b60014db6002c97120210221039310004ae10501a5301050837001c12310246270063510005986630362370010b20200bf3140189221014c3210076a2000171010691270000d7510089606015c30105ddb400288213019d31204a13600159210020420303b436104dd221036a6650306270036366500ae27000f7100019510301e61010193102015034301863700280270009733100ec221061e331057a33002412310055270025d60501771040176103039e106035d6250121270037d76002ff260021860304c425201b9a50030727203732700005103000410400593310040312048d106000210301722210140603017310404c026200f2210013a22103de221028b332025933201957040096626014737102c520700fc23103f930202b43010527360016d104007f321034966400e82150043260010a20601b720401f510501f410502d423100de3210462217054633200c71000177101034266501b26210138343055b370012221501fa20404153600328203022a2430183370017410301a9713033c6640173102036730201a1214062321005aa320008132504b2b60049e3700602370012930201d034003ca270037d106016d102039130202c9b60018737001b271503b0b300254321023227001dc10102cd27302ae312015510401b9100001c230018736001e3270029a310014d104012033201cf3500066303039e665014b1040455106052266404b320600af231017122106683100177b40032432101ca102010360400fb20501423700140713015e2200028705039e610041427002517100674710001d32102e4220035d106015510200b22260027604014010100313700117761013f102065720400f77020218704055510101e332104ae10004e2100031166405fd10001b5270027e764005b23000a1100014b1030174213026261500c331001b210100a4203035d723042c71000fe30201ac104013210301ed332016d60200e3b600522663009e204010d2700307321002020300177500243321037d66501e92720140103028e66006621010047360057ab6002913700050204008a221033b106026860303cf10004192070329370003d221048e31004f5370019510101037060253764023c216042b10500e530201321010118103006c20200f923001171040241224035d6210314217028b371001a2600599302031b20601fa2070143270033d32100fd370051936201533700011a5000dc231028327100e422000e376203e061001fa205008022104ed205006d7030342603040320305ddb3002a331002db665031c1060103102010320502af100001d3700140a2100e432100db37004c966400e823201bd270051fa41028026301771050117102022c35000f710402c966501ab3430055202022a22101c4762027822100ca75002772720454207051432100d73710132b30007560403bd37001187650111220044c3700005605008ea400174101016d105000c27100b623101ac10100e91040040303033b66203417040568205011c3430234602010310302f3370011810004f6101010530104a63030075706024a2600131224058537004172700674b30000470504bfb6000f7103045027100c130202ad62500a5331002860204c966100e310502e122703fa10604ed270019622101f41000262101056b37004cb2700277a620099320016227000f03010075605002f221005523002fd36002b03700362350065a3700513b400070a4002e5370017a22103f1106006d605030331200c2370053635100e910301002210239270008c31001c471201ae203009521000ca10304f337002462610163207004d21000242320662a5001f6250004a27001d23320061a50069f30300b224300e310301ea32100281000174a150536371014b101040f251015627000f4207020376302b310004ae66302c9100009076101c9343009d3720349b2103623600004603050227005213120698360001821203ae10000ea27002df360005d204022210000bf37104b0370014010205fa3600596203009e22100ca101010730203cd3700437606047a270002e270042f207039f37002bf10600c610102c5206056860600863600347760049e32104a9351044023002f8206057a7600065302018f203013210400d733203bf310019f33201f627000512070279661015430200a110301a7331055571004f9362009b10500c6765027732100e821404d22710059371026b3500094105006e36105161000093101001110101fc34300901040568605020c204008d104026566505dd103008910500691000118101050920601dc603014d702034c10101bb33003ae1050210270025d662020f262017f31200e960306382700497312033ca4001b7207053d2040118104024626000b0230050720500a1102053f3700662100039e612002a270009b103049237101ad25000a23210223270069a10000412300096104002c302009410300751030093103007c2210090102008137200f7706007010301fd270006d103008d101052d20500941000103a0501a1217016523100691040598a03008910301e033104ff37100f760500a422101031040393623004422003711010064232009376504b360604f1206001b205003e301003b3710061104027f2120036331001b203031b204031b20700f7105009d31304bb23103931050363b3000333210066360000e370023466401f56020196205007610200b2225002f3020536341023062601c7332006d10100ee101030832100691030138320000a310027e1060523b3000e910503f5221003976005072060024313021810002d834005d8203008632100ee660042935003e3271061f3600061102003a23002b66100158230045a205009e20302c96050023704064435003b8370027e723044a3510012210011c3720456206032a33000632210094704006e33201bf231060b66002ae302032c10003103120096621067e2600300b3001cb36005bf330017a725036ab600513b30031d27000897050393720025d70402531060461212021a2300363106003910300c7101020e665025d6030523106042b661009b715028e664009610203f3270000461300c6103020f32101b8262002710000967130568603035d10201737640381232027e6210132a5004ae76102d622101b0231002810500271030153312035d10003531060393760043e371048e371034170500231050253660026b370028f220027e6650243360010360502b6613022f2100174a16001c23200a170604273700039102023010001f5665024537001f461502c520400696050674b600080207036527000a1604031e22103db310034210600ea22100616150011103057ab3004e42700004615048da410230705033c106003976500a1104006a2030028103002710100da3210234612054c37000252100129343009b101018d243002310300931000308370054c3500096101065026002ff250040a27000852030093102043837000051010004105020db30017d2720002104008d10200171030215204001e23102462500089106020e70104c966000111020019301014320300a4202067370200c734001cc205000d1020397310017823100177650305217011d37003cf66503d4321064c37002530000627b30058f27006152700076104007510400c02210284321034d321031810500051020004103055b360041d36000021020294370000d765006d104000a27004532710069105044536101a32030311b60010f37001543430203106016b2620167214048d100004e202001637000602700061105042560404f66130353e5301d0370043b35102ee21703ff27006bf27001b832100cc321068031001893200445371001636004e6221022a22001a9616006d702068920703cf662016b3700627a60009c271020da200634270009f2050230000042c716043b371036aa20020366003d727002c12030311a5000ef20603ae663025e310018f27001a6270034a20700ba33101f4713023e340048e351057b2700103603000137002c520500b92210076b300195661014f27102832700084331000136001453700325232024a270018e664000d760008637002cb100012627005e710003a1663039e6610011b60039436005e760201f62400514360042b650057335000782700142360000560404423710011a400078213007327100843700279a20020366500e8217046127004bb271006e371042c613003910402d5106009f20701e033002f820504be2210393662066210400c532103426050423206011f230000510004ce703038636000ea20401d723001776650163204017666402b66160341100007076105d010000ac32105fb2700028102002710400ee764012d261020300004ab27101ac1000023101039e66203cc231011f231012221403e527103f170406a2203063b3700017100016d66502b3105011a321008c232040f271037d6620017104001a25005ff33003491000662103003433003b120500e960500fc23002af105054c330016b3210011104007821202ad102039366300b12210091321000d1030164665008837000fa33103ad27006b97040075a0100f13210640206011224304af37000b335003cc270065720602763700197221000510400041060261205044535103e071603c527002a5270002870400f337004e831200b22270311a2006983700327321001e301010626000fb204035d665037d6630309272043b3410108207016320600f42040072321014d6650017740014b66101ea303027c20706ab360039610103543210187350005522102e3303009e206028e10500643210022343009672003e5216063510205da27000562430140662031a27100eb26000e827300c33710542270064f370038121503e0613035d6610218b60033b665035b66203943210040302005f321027e102037f1010044321056476105eb35001222170279106058f26003fa602064f360009b7650315310001e30305c6320013266400c93700268623060b10005fc370003b2100089704009376101a910002e22720069704029d2510004b2003b3221014f20702de212026d106008d764021222000343310628321000334303c520500fa3700265106033c602011327000c537005fd105025d10600c774001a1216020c20501950000342500033b661014f30101f5100053d260002022102b8270026a32100c32720149370041920502bc2710151106055410002ba272028925101fa206007076302a4370032e6620346370009a3210195702052210004bfa200135207030f6650455704064337003e3270014e22100b227400da270059865005fd1030085372027f272037b27004e266003ae761000737003cf1010096725067ab02060e7030491270038f31200ac27100a922104f72700285232001f321066027000f76650177000013f10602341060076a400349b6005792700261206004332103186620230102009e2620424271015632100673600140605052f60603a1762039e763042f206030f6050644340036ab3000e9665030f66305d2321016d0000590210065e230002776000e3702030b21000c610002f82040364270000460600f137004de27003a227002b127000176240043250031f312021f3710222106008527302f33400071270006237002163210584370049e3500218106001632104983700021203066f35000f233201f7207003976305e9b400127330006a213037b205007570302686060067261010820402cb664020e10602e5340020d10602e0370005f370001631000c7661056a321032027003c937002782310425605054527002afa520583760005d2050058270035361400be3700027763030a100023d232014b0000455100042937003d327002306030045371049d66001f130302b366402f035101dc705005b204036020605f6360000471402af662069a76001f51060140000010b33006532700001310021522100cd32005143700565760056070402f5321022c221017a37002cb6630186321034b20700ee1060051271053d270035b76301ad203028d221004f22105ff35000a16640008310013200002ad100004a2620214251011523002da3510177100000276403ae10405fdb60057a73002b366204612600038271016460300946620308306005427000936520598660016c221004527201dc10204e4206039e6600341b2103ca27102e237105a5270001110000896260485271036d221035f3020064330039c22002c637204bc210053533101a96030103100047030201ca62303967140614270009a37002282070004b2103a11040363610025f270039e105029333101a3221033b763003026100383010560104022f27100ca10601c2321002e26102332030061a1002fd330016527003faa50048db30034b23001cc204028c3700195100000a3210260203007666400756640104321001b20404293040396106032e76305fd705005d20700a420705a460202ba37100696250393104001c24200872700234605010c37002c122102232710318a13009b76001b9106037f7130005703042831000ee6650593370018b221046627000e97040560103009060502fb22106c026001a232104cb206005632000a2370046336000f700001a910100a0261040a260028e66103f1b6004132710318763037f1060317762015f370055e6120180221017537002b1260040e370019232100ee00000c7b40030f76400af230067e27002b8260006f332009b10602e631201951060618203027e66100dc33202d327002ad7030093106018eb6002d8360008e106027f202008227101da37000ca6640445314055b331019d303045027004b3605032f10001d03600562371039661301ac76102dc351020e10001ae22100c6664027d32102af660011a330004a32101321000179270068427003ae1010419206006f3700467270008221005d3210035b1050279b4001a4232051c206058227001dc606007a32100833700039654000210002dc3710353101008e660061f370018ea500176b60065025004e7760002310000c70000177106007010600f760300c60000279a500408370012a20203f0370020da4003a1102035510001cb35002226030114221047822102b435100041000028612032f703057ab400341106002362103d831200ad331014b10002a723202d1206026b360016d10600907030396104033c1050094b60011c302033b10202ac37201f722102b437100a3330009b6620017654001c32100706600176a500262100060f321013b320009060200b2221001166403b836002cb761014623200f9370026030200d3270008e66500f9231004e272032e1040255321055b35002f2231000d653003f217044f2140650270020c206025d10001b970305fc35000a100001b9b6004e2104057f661009b00004ee30200e36030602312037f10300c7b6002b376300056640004626025f2600094000027630600322030090000008e000003c26005eb37002af763007f370030a7040070665031810404d73700208331014b106040131204ceb60029d2710317104009366003943700128221014c370028e65004fd20301312270028606023320501162210093b020167232012d33001fe3430039106037d10000f420500e8210030f10202db100030a106012d312052f60205fc36000760000075000017b321014010602453600070000006d0000568a050295206006900004e27650386370035b1030094705001b207038e37003b0a500289271030010504f437202123210473203018ea2003531040023606026c232042510002212050061000024a221013210601cf3400158260007826000a160202dc34100b03020017106029932102852170452221028e76201db661021e27000c037001693030455b60006d70602152070341104001635002ee210000d10604b3603035b760018127004b2b30006d100037533100237050311b30055e651033b1030251716029a22002ff270046337001ca66200302700110332027e7630117b600118105000210601ac760056010002b4341023e36002db101026d612032e1030657205032c104040610201c4661030a603044237002d51050247351001e33202d427004ce704048310406b9706016d605000135001db663031876002fc231051f66004f120702cb10502ac362033e3600014203004737000e9b6002c7105002766501ed31001031060247371000266001ac6640117a5004a572404e27140039000049d7650077230012223202a920200f710601ca663031810304b3a06037a2210317102052e22000176620398b6004ce100052f60504883700483102023d21602af104002370202e62730027000030f104013737002ad10603dd2210023000000d66406833700318a1200e034000e9106030a10404ad37101f027001cd31202b3751040d2100447370021a221042b6600125221045e20601f121301b437003f526003cc25000170000415330049730301ac662000266500110000155a2101fb270057731300c8370032a32100df302045f10101eb30301cf37000fb221000d00001e4232006960604e210105fd7040155b010227205057a1000363b40011323100e910000050000004000047eb52000200001fc302058f25000c7106
  | 8 => 0x15b400035b50003a724003ce0300307040010625000ce320008207001032100047500027603003cf42000a4040012a70001ba70003cf320001f510040661003c504000fa5100091060007603000b60700047700008623000e4020019f63003cf04002f3700044b40003ef510022a500019f40003ee43000f67400081060000b300017b70002f360001062000126030000b20001a1000016105002d1010031b700001f620002b60000e663000e5000021b500041f60003f665001e705003ef500025f040030b21000d4010035b70003d60300407030026606003ee20000ef40000710600181030014b500015105000ae620006102003e664000c403000f6720005612000df6200086050025100000d6630017103000d402000ae6500316700014101000e6610001404001df50000510600217030004106002d727000ce060045b31000b624000c404002c70300297260024b50003cf120001f43003ce540010b30003ee54000de50003da70000ee40002670300152710041e600000b500040b60002ba40000ee530044b20000ae210040b700004623000fa60003ef520007b700035321003c665000310200047400022b600015a3000086060002621002d6050001f03002c5000022a30000fb31002a500000ae500002106000de530017b300012771000df20002ab300017b400027605001f606003aa70002d100002770500292200002670000ef430015102003ce15000ce150019e40000c1000003a21000b6250018607003d10700037700014103001bb700009a30002d6070010b700033605000ef64000a402003a665000df43003cf130044b700005b500014b200028603000af63000b623000cf650001e4300052710013106000a40300022500014b3000011060044b300029b70002eb500000106002972300137030045603000df64000ef52000ae20002261000282700004a400005b200005a200035b21001a70700277270004a500008a62003b106000f771003a10000307070005b60003cf610001405000de10001de30002fa40003cf60000a6610009675000e762000df51000ee5100386600046a7000086720029b7200237060034f310034f600017270000cf13001b7700024100001eb700034f21003666200121060034503000c500003a1070001e03000af30000d7610008b5200076750045a0500096710015a610011a700005a61001df30002d6240006676000e40500111060013b700011b21000ee300025f050008673000e506004467000391070001e42000ce12003f605002d627001e220002072100211010005671000fb700044a200005a100004674002f321001310400201020026723000d4050007673000667300003100010106000d5060005b51001d7600027606000c4010041f04000de520038107003a6720005b3000227170015a31000ef53000567200073500014b700034f5100046730034e430001e320024721000ce1400361070019f30000af64003f603000ce42000f1050003675002bb500009b70000ee640039676001ba50003d100000e104000df40000df53004070400312620002672000b721000fa610034f2000092700034f3000286600035662000e406000af520000b600017a4000447100005370000cf150030100000de640011104002f770001f6050041e04000f670000c70300036730026605000d104001b3210038675002f76000047210025604003a60300282210031a52001e727003f60400026710011705003ee3000096230017a50000c106000a7620033665000d4060034e540015b0100014030036675000ae5100451000004b210017a60002ce040002602001c7070010103002af4000014000001401001bb500025e02002eb40004010000006740007b500034f5200201000008a040009a510009773000a4050004b03003a60400077030032675000f101000a5060035107003eb6000087740012703000ee4200341060002a500016a70000ef63002ae20000ae53000e1020031662000c60200043500029a7200006700002221000ae310042703000b7040001f02002cf420007774004367000177160004370003a605000ae300034660002cf320006774003ea50000b1060033107000de41002c504000df630022a40000cf03000ee500002704000d1010028621000ef61000de60002610000297050005b610028a60000ce6300057730001e64003fa70001a7270004771001a606000e505000c1030002a60002f664003aa60002af310018707000ae64000370600356750044b60002af210014a7000346650015b71002a503000a104000df50001761000397060006100002820300226130019e300002604000d5050018727001de40000a406001f7040005710002ea400020a600010a50003400000311070001f540043a0500226170033670000c50100022700021a5000037740019f5000357210045205002cf520009102002ce140010a700002a21000ce020009b30001a6030002773004427000277250006b1000081050004703003ce0500147700016102002af200025e050034f53002e6640001706003ea10000b1010041e030016a500004340002f107002d675000e501002af510007102001e6240011a60002ae43002c661002b664000af600001f630036100000610100177120034e30002f3500006b70000df210031675002d604003fa60001e6270007760000e504001c603000ae4200051050019f200005b71000cf4300041050001602000a102000d400000ee600015b700045606002ce510000a400034e400020321001e3210045607001c6070012b700000772002a6640001e62000cf060034e500021b600034404000c502000d504001bb210017b710028a210034f42000af61002cf53002f6750037604000c506002e107002af600009103002ae540025e0600014060009b40000a50500031060029620000660500081040009b500022714002432100167700000a20002b1070025f320031b310013321001f6700001e610025f120043270000cf040002105000df1000255030004b400008a030001e12002af5200036060046a500007104002cf6500116040005a600006104000476000286610004b50002fb600011b700001f64001a6040005103002e675002ce600004101001fa70002fb21002fb300021370002af65000af32001e72500276760019e600013101002b6750002b700004b1000187060001105004320500001050004a6000291070012a5000316230020370000a5010025f52001c70400376070025e4300112200003601000ae400034e420026625000de62000b70300031040017b50000a5040005a300044b50002867000086070010b21001372700021030015a600028107001f22100331060002b50001df310019e20002cf540025664001f1000000270001df21000ee520024625002fb70001d503001860500456050016b500018704003eb200029676001b7210022716000ee63001df40002cf620044a50002437000362700046a600025e540026a700005b40000de51002af530023605000b2210015b300001e5300321070043660001a7250043605001577000226750001103000ce13002cf04000b100000de630026107000010200311060021625002fb500017a710025f51000ee610032b500028672002af61002cf10000632100206640014a20003570300117270008603003d6050011704002cf13001872400147120032b40001de4300280000007770001e721002410700101010016603000e502001f6210001506002a4040014a3000186040019f210010727002f1060025f65000ae63000f712002a100001c70600043030019502001e676002af420026676000b604001d6540027100000d50100231070035b4000221010021100000d1020010b400015a200041100001c675000c503002110700237030036670002c1000020107000c1040037100003ce04000820400146150024676000de400004a52003d604001df10002f7500001f130008a060042770000b302000ae520007a70002e106001f603001df200000a600045a04001f107000c1020014713003626000307050019f4100015020019e3200236760005a71000ee20002ce13002d107000fb20002ce02002c106002b1060016a400019e500007704001e1020016a60001d1060028a70000150500216760025f530034f400041f50003c1000004a700003602002677000206750035b6000392060044a40000a750001c100001b6650022710001a671002c4050019653000ae6100016050014b61002ae4200210000032b70000b104002ae40002a1060025f620001f0600256020000a30001232100436030012b40001f6760024b30003c703000c6050017a70002ce500005a40002ae60003eb30004326000186750019e43000a502000b1030029613002a405001e6200015b50001f000001277000286040014271000a1030025404001a207001761500116240014a60000b7270001e0200146100039a06002ce120020b21001c606000fb510025f410011627003f1000036603001d0000003703003666000066130008221000a1010028a03001b107001a102000b60200091040019106001062300073600005b100011b60001df600028106000a76500057600041e50002ae410017b600008101000672100106270003a700014714000f27000071000025f03002ce3200327030019f54001372100091010003705000fa200018102000ae600027107003ce020020b300016664000710100061050008103000ce05001df5100097760017107002ce03003ef600013a7000156640009a700008776001b6720005104001a6260028605002ae210005b7000177130004102001966400071030042b600041e020042704002cf6000423700031b300029b600019f60000b70700061030017670000f610001466500186060004360000b6050025605003ee50000d76000077760016703001b000001d404001a000000372600067720019000001df65000af620008a210015a7000051020025e41000fb500001e630025106002c403000410300073210018626001df4200176120008203000577600392700004776001a60500117250017676002b674004667000031010024b600044a6000161070000b70003ee6000254050019f420015b600002104002a402001700000151070022b700022107000310300107240019f510020a400037603002a40300176140010a4000141070045204003cf020009100002010600067040002101000377200091050004b7000396700034e6000396060022a60000b6210031b4000027760039205000ce0400057140001503001e703003ea4000307060025e42000660600166750011703003ee10000b62700194030017715001810000296710001101003d6700008100001de600019f65004176000366040000103003c704000de30001bb60003032100027030015675000fb4100071050035370001367500421000016000001e1070020b500022a700006106003ce60001de42001d1050006705000110200146710027707002cf03000010000051010029673000df30000fa50001c10700041040020b400005a5000177100025e120006a7000286710003605000ef300024a500039a050008a050002a7000007760034f50004471200140000017b200014b60002ab20000ef210012b60000e400003d27000456040044a7000117260039100001262500286730024b210003b7000097210015b310022a200006770003960500073700015b2100031050008604000d5020017a2000116710013102000cf420015b2000016040026675001de62000cf3200021020010726000c5040025401003cf05001de41003a27000011000001f04001de65001b106003ef10002d603001a107000fa410010b60000b7240019105002af30001eb21002540300037040010675001e7060024675000ef41003f703002667300421010025f02000ef10001b370002ab60000b705003a6700009625003ef4000194040018107001210700217700013626001de21000f6640007b210015b510001104000de32000266000415000023675000010400246710003100001710100276070029370000e653003960400127210011102000cf620013b21000ce540001e05001300000207700043a70000de20000460300216750007625002870400431000008206002067400137040024770001fa210001e52000d653000fa71000ee430025e6400236720032b600022b20001f706000ef600012623001010200462700019e310001f410025500000af310014a400019e65000c6150006714001f6710021673000af21000fb4000032210012676000a503003cb60001d4020020671000ef20003ef200045a03000ef42000de430008a070021b7000357700001e5100116260022b5000161060001e65000f1070012000001df630025f54001d664001d4030011321000ce6500086210020b700041f02000e106001f6730014b40000df41001510600015040011000000f6120001e13002cf500006b210002603000b7260016100000cf630010626000ef5400141060034f100025e030041f03001b1000012b50001d661000d1060020b6000082620005360000cf05000b675000af410000a70000561400143700025f610031100000df54000f6750001f610045a070022b30001b703000e664003a7030034e10002fb4000097240003603001de54000cf160024b70000ee1000446100036a700001f42000f0000029100000526100247730046603000ba21000e000001b67500117210019f62000d664001de1000196630019402002ae500015a010007721003f6700015a50000360400147150007a500005a51002c704000d00000237730009665003a101000b102000af400011723001b673001de200036a6000107250026604000c00000196610008662000b70600217740014b710020a410030703000077300176750020773000af420004a410006706000ef51000df4200101000045a06000af1000131070013b60000ae100005a700007665000fa40000662600107210009321000a106000af50000cf64001df520029703001f7740019e5300406700044a300015b610036a500017a300017672000fb600005661001a7060004664000e4030012b21001110000017030001f12000af54002cf02000b626000ef650046100000cf120001f32002660300297040001501001d762002ae30000ef3200087070043a600009107001de51003ef3000087050034a400016674000b000000d4030019f43003f2700008107001a6070012102000df65003c500000a664000df31000c405000660300156740003625000c40000111070024b4000121000005610001d40500071070019f640006107000cf530009b60001d506001f604003f723000fb3000026620016673001e1000014675000a000001de530007b60002aa400045203001de3100067240005107001bb40003cf03002810000041070014a5000096720015671000af20002d6060001f52000fb61003210000101070001e41000b603000210000086750025f060014672001e704000af4300376060025e04000ef500000a50001df540003f640001e040022b40001b771000b7250006623001de50000f3710002650000870400080000007672000f10600282600019e5100015000001f05000667100016640014a71002ca500008205000af51000ee32000a7600000664000e10500022600003107003f6250008724000637000436040019f100007000000567500396030004b6000021070004675000cf020006000000b723001c106000372400147100001e0600217040031b500001e54000e66000153700019405003fa04000de31000e404000d105000967000077500045207001777300186030031b600012370001950600050000004000000af65000ce53002af500019e52000c1010041f420019e2100057130041f3200036230001f53000fa700041504000d404001162500036760006703003d606000c406000ee620013b5000267060019f530002675001aa0700001070027604000ee310009a5000030000034e20000ee6500057700019e64002f10000146130001f650010624001a1060042b7000167710000b400003621003ff4300191040009b21000de6100376050042b50000b60600131000040705000fa300046a40000df600015a41000de65001577200194060010b500032727002cb600045206000f710003ee40000b107001f2700012675003ef310041f52003510000297700041e14000ce52003ef21000410000307210018106003f204000ee21003e50300147730015a400039a7000196600011620000067500066040004321001710600116050019e10002f721000ce030010a3000056130001000000c6060012673000a1050015a210000000
  | 9 => 0xf200000f1000005020000f400000e3200006530000e430000f4100001060000f54000066400000000000f420000f5000004030000f650000f310000e31000010500004040000e610000e300000e650000e1000004010000f620000663000040200006600000e530000f430000f640000f5100007610000e50000040500005060000e520000e200000f530000e64000010400004060000e410000f6300001010000f6000005050000f21000050000005040000e620000e510000e630000e6000005010000102000010000007650000f6100001030000e400000f320000e420000e5400005030000e210000f520000f3000007620000400
  | _ => 0
def Z_B (s : ℕ) := bar 109 (Sgen 109 10 xs_B PT_B) NN_B (idxGen NN_B HT_B) id pool_B s
theorem z_B_0 : span (Z_B 0) 0 0 = true := rfl
theorem z_B_1 : span (Z_B 1) 0 0 = true := rfl
theorem z_B_2 : span (Z_B 2) 0 0 = true := rfl
theorem z_B_3 : span (Z_B 3) 0 0 = true := rfl
theorem z_B_4 : span (Z_B 4) 0 0 = true := rfl
theorem h_B_5_0 : span (Z_B 5) 8 0 = true := by decide +kernel
theorem z_B_5 : span (Z_B 5) 8 0 = true := h_B_5_0
theorem h_B_6_0 : span (Z_B 6) 12 0 = true := by decide +kernel
theorem h_B_6_12 : span (Z_B 6) 12 12 = true := by decide +kernel
theorem h_B_6_24 : span (Z_B 6) 12 24 = true := by decide +kernel
theorem h_B_6_36 : span (Z_B 6) 12 36 = true := by decide +kernel
theorem h_B_6_48 : span (Z_B 6) 12 48 = true := by decide +kernel
theorem h_B_6_60 : span (Z_B 6) 12 60 = true := by decide +kernel
theorem h_B_6_72 : span (Z_B 6) 12 72 = true := by decide +kernel
theorem h_B_6_84 : span (Z_B 6) 12 84 = true := by decide +kernel
theorem h_B_6_96 : span (Z_B 6) 12 96 = true := by decide +kernel
theorem h_B_6_108 : span (Z_B 6) 12 108 = true := by decide +kernel
theorem h_B_6_120 : span (Z_B 6) 12 120 = true := by decide +kernel
theorem h_B_6_132 : span (Z_B 6) 12 132 = true := by decide +kernel
theorem h_B_6_144 : span (Z_B 6) 12 144 = true := by decide +kernel
theorem h_B_6_156 : span (Z_B 6) 12 156 = true := by decide +kernel
theorem h_B_6_168 : span (Z_B 6) 12 168 = true := by decide +kernel
theorem h_B_6_180 : span (Z_B 6) 12 180 = true := by decide +kernel
theorem h_B_6_192 : span (Z_B 6) 12 192 = true := by decide +kernel
theorem h_B_6_204 : span (Z_B 6) 12 204 = true := by decide +kernel
theorem h_B_6_216 : span (Z_B 6) 12 216 = true := by decide +kernel
theorem h_B_6_228 : span (Z_B 6) 12 228 = true := by decide +kernel
theorem h_B_6_240 : span (Z_B 6) 12 240 = true := by decide +kernel
theorem h_B_6_252 : span (Z_B 6) 12 252 = true := by decide +kernel
theorem h_B_6_264 : span (Z_B 6) 12 264 = true := by decide +kernel
theorem h_B_6_276 : span (Z_B 6) 12 276 = true := by decide +kernel
theorem h_B_6_288 : span (Z_B 6) 12 288 = true := by decide +kernel
theorem h_B_6_300 : span (Z_B 6) 12 300 = true := by decide +kernel
theorem z_B_6 : span (Z_B 6) 312 0 = true := (@span_join (Z_B 6) 12 0 300 h_B_6_0 (@span_join (Z_B 6) 12 12 288 h_B_6_12 (@span_join (Z_B 6) 12 24 276 h_B_6_24 (@span_join (Z_B 6) 12 36 264 h_B_6_36 (@span_join (Z_B 6) 12 48 252 h_B_6_48 (@span_join (Z_B 6) 12 60 240 h_B_6_60 (@span_join (Z_B 6) 12 72 228 h_B_6_72 (@span_join (Z_B 6) 12 84 216 h_B_6_84 (@span_join (Z_B 6) 12 96 204 h_B_6_96 (@span_join (Z_B 6) 12 108 192 h_B_6_108 (@span_join (Z_B 6) 12 120 180 h_B_6_120 (@span_join (Z_B 6) 12 132 168 h_B_6_132 (@span_join (Z_B 6) 12 144 156 h_B_6_144 (@span_join (Z_B 6) 12 156 144 h_B_6_156 (@span_join (Z_B 6) 12 168 132 h_B_6_168 (@span_join (Z_B 6) 12 180 120 h_B_6_180 (@span_join (Z_B 6) 12 192 108 h_B_6_192 (@span_join (Z_B 6) 12 204 96 h_B_6_204 (@span_join (Z_B 6) 12 216 84 h_B_6_216 (@span_join (Z_B 6) 12 228 72 h_B_6_228 (@span_join (Z_B 6) 12 240 60 h_B_6_240 (@span_join (Z_B 6) 12 252 48 h_B_6_252 (@span_join (Z_B 6) 12 264 36 h_B_6_264 (@span_join (Z_B 6) 12 276 24 h_B_6_276 (@span_join (Z_B 6) 12 288 12 h_B_6_288 h_B_6_300)))))))))))))))))))))))))
theorem h_B_7_0 : span (Z_B 7) 12 0 = true := by decide +kernel
theorem h_B_7_12 : span (Z_B 7) 12 12 = true := by decide +kernel
theorem h_B_7_24 : span (Z_B 7) 12 24 = true := by decide +kernel
theorem h_B_7_36 : span (Z_B 7) 12 36 = true := by decide +kernel
theorem h_B_7_48 : span (Z_B 7) 12 48 = true := by decide +kernel
theorem h_B_7_60 : span (Z_B 7) 12 60 = true := by decide +kernel
theorem h_B_7_72 : span (Z_B 7) 12 72 = true := by decide +kernel
theorem h_B_7_84 : span (Z_B 7) 12 84 = true := by decide +kernel
theorem h_B_7_96 : span (Z_B 7) 12 96 = true := by decide +kernel
theorem h_B_7_108 : span (Z_B 7) 12 108 = true := by decide +kernel
theorem h_B_7_120 : span (Z_B 7) 12 120 = true := by decide +kernel
theorem h_B_7_132 : span (Z_B 7) 12 132 = true := by decide +kernel
theorem h_B_7_144 : span (Z_B 7) 12 144 = true := by decide +kernel
theorem h_B_7_156 : span (Z_B 7) 12 156 = true := by decide +kernel
theorem h_B_7_168 : span (Z_B 7) 12 168 = true := by decide +kernel
theorem h_B_7_180 : span (Z_B 7) 12 180 = true := by decide +kernel
theorem h_B_7_192 : span (Z_B 7) 12 192 = true := by decide +kernel
theorem h_B_7_204 : span (Z_B 7) 12 204 = true := by decide +kernel
theorem h_B_7_216 : span (Z_B 7) 12 216 = true := by decide +kernel
theorem h_B_7_228 : span (Z_B 7) 12 228 = true := by decide +kernel
theorem h_B_7_240 : span (Z_B 7) 12 240 = true := by decide +kernel
theorem h_B_7_252 : span (Z_B 7) 12 252 = true := by decide +kernel
theorem h_B_7_264 : span (Z_B 7) 12 264 = true := by decide +kernel
theorem h_B_7_276 : span (Z_B 7) 12 276 = true := by decide +kernel
theorem h_B_7_288 : span (Z_B 7) 12 288 = true := by decide +kernel
theorem h_B_7_300 : span (Z_B 7) 12 300 = true := by decide +kernel
theorem h_B_7_312 : span (Z_B 7) 12 312 = true := by decide +kernel
theorem h_B_7_324 : span (Z_B 7) 12 324 = true := by decide +kernel
theorem h_B_7_336 : span (Z_B 7) 12 336 = true := by decide +kernel
theorem h_B_7_348 : span (Z_B 7) 12 348 = true := by decide +kernel
theorem h_B_7_360 : span (Z_B 7) 12 360 = true := by decide +kernel
theorem h_B_7_372 : span (Z_B 7) 12 372 = true := by decide +kernel
theorem h_B_7_384 : span (Z_B 7) 12 384 = true := by decide +kernel
theorem h_B_7_396 : span (Z_B 7) 12 396 = true := by decide +kernel
theorem h_B_7_408 : span (Z_B 7) 12 408 = true := by decide +kernel
theorem h_B_7_420 : span (Z_B 7) 12 420 = true := by decide +kernel
theorem h_B_7_432 : span (Z_B 7) 12 432 = true := by decide +kernel
theorem h_B_7_444 : span (Z_B 7) 12 444 = true := by decide +kernel
theorem h_B_7_456 : span (Z_B 7) 12 456 = true := by decide +kernel
theorem h_B_7_468 : span (Z_B 7) 12 468 = true := by decide +kernel
theorem h_B_7_480 : span (Z_B 7) 12 480 = true := by decide +kernel
theorem h_B_7_492 : span (Z_B 7) 12 492 = true := by decide +kernel
theorem h_B_7_504 : span (Z_B 7) 12 504 = true := by decide +kernel
theorem h_B_7_516 : span (Z_B 7) 12 516 = true := by decide +kernel
theorem h_B_7_528 : span (Z_B 7) 12 528 = true := by decide +kernel
theorem h_B_7_540 : span (Z_B 7) 12 540 = true := by decide +kernel
theorem h_B_7_552 : span (Z_B 7) 12 552 = true := by decide +kernel
theorem h_B_7_564 : span (Z_B 7) 12 564 = true := by decide +kernel
theorem h_B_7_576 : span (Z_B 7) 12 576 = true := by decide +kernel
theorem h_B_7_588 : span (Z_B 7) 12 588 = true := by decide +kernel
theorem h_B_7_600 : span (Z_B 7) 12 600 = true := by decide +kernel
theorem h_B_7_612 : span (Z_B 7) 12 612 = true := by decide +kernel
theorem h_B_7_624 : span (Z_B 7) 12 624 = true := by decide +kernel
theorem h_B_7_636 : span (Z_B 7) 12 636 = true := by decide +kernel
theorem h_B_7_648 : span (Z_B 7) 12 648 = true := by decide +kernel
theorem h_B_7_660 : span (Z_B 7) 12 660 = true := by decide +kernel
theorem h_B_7_672 : span (Z_B 7) 12 672 = true := by decide +kernel
theorem h_B_7_684 : span (Z_B 7) 12 684 = true := by decide +kernel
theorem h_B_7_696 : span (Z_B 7) 12 696 = true := by decide +kernel
theorem h_B_7_708 : span (Z_B 7) 12 708 = true := by decide +kernel
theorem h_B_7_720 : span (Z_B 7) 12 720 = true := by decide +kernel
theorem h_B_7_732 : span (Z_B 7) 12 732 = true := by decide +kernel
theorem h_B_7_744 : span (Z_B 7) 12 744 = true := by decide +kernel
theorem h_B_7_756 : span (Z_B 7) 12 756 = true := by decide +kernel
theorem h_B_7_768 : span (Z_B 7) 12 768 = true := by decide +kernel
theorem h_B_7_780 : span (Z_B 7) 12 780 = true := by decide +kernel
theorem h_B_7_792 : span (Z_B 7) 12 792 = true := by decide +kernel
theorem h_B_7_804 : span (Z_B 7) 12 804 = true := by decide +kernel
theorem h_B_7_816 : span (Z_B 7) 12 816 = true := by decide +kernel
theorem h_B_7_828 : span (Z_B 7) 12 828 = true := by decide +kernel
theorem h_B_7_840 : span (Z_B 7) 12 840 = true := by decide +kernel
theorem h_B_7_852 : span (Z_B 7) 12 852 = true := by decide +kernel
theorem h_B_7_864 : span (Z_B 7) 12 864 = true := by decide +kernel
theorem h_B_7_876 : span (Z_B 7) 12 876 = true := by decide +kernel
theorem h_B_7_888 : span (Z_B 7) 12 888 = true := by decide +kernel
theorem h_B_7_900 : span (Z_B 7) 12 900 = true := by decide +kernel
theorem h_B_7_912 : span (Z_B 7) 12 912 = true := by decide +kernel
theorem h_B_7_924 : span (Z_B 7) 12 924 = true := by decide +kernel
theorem h_B_7_936 : span (Z_B 7) 12 936 = true := by decide +kernel
theorem h_B_7_948 : span (Z_B 7) 12 948 = true := by decide +kernel
theorem h_B_7_960 : span (Z_B 7) 12 960 = true := by decide +kernel
theorem h_B_7_972 : span (Z_B 7) 12 972 = true := by decide +kernel
theorem h_B_7_984 : span (Z_B 7) 12 984 = true := by decide +kernel
theorem h_B_7_996 : span (Z_B 7) 12 996 = true := by decide +kernel
theorem h_B_7_1008 : span (Z_B 7) 12 1008 = true := by decide +kernel
theorem h_B_7_1020 : span (Z_B 7) 12 1020 = true := by decide +kernel
theorem h_B_7_1032 : span (Z_B 7) 12 1032 = true := by decide +kernel
theorem h_B_7_1044 : span (Z_B 7) 12 1044 = true := by decide +kernel
theorem h_B_7_1056 : span (Z_B 7) 12 1056 = true := by decide +kernel
theorem h_B_7_1068 : span (Z_B 7) 12 1068 = true := by decide +kernel
theorem h_B_7_1080 : span (Z_B 7) 12 1080 = true := by decide +kernel
theorem h_B_7_1092 : span (Z_B 7) 12 1092 = true := by decide +kernel
theorem h_B_7_1104 : span (Z_B 7) 12 1104 = true := by decide +kernel
theorem h_B_7_1116 : span (Z_B 7) 12 1116 = true := by decide +kernel
theorem h_B_7_1128 : span (Z_B 7) 12 1128 = true := by decide +kernel
theorem h_B_7_1140 : span (Z_B 7) 12 1140 = true := by decide +kernel
theorem h_B_7_1152 : span (Z_B 7) 12 1152 = true := by decide +kernel
theorem h_B_7_1164 : span (Z_B 7) 12 1164 = true := by decide +kernel
theorem h_B_7_1176 : span (Z_B 7) 12 1176 = true := by decide +kernel
theorem h_B_7_1188 : span (Z_B 7) 12 1188 = true := by decide +kernel
theorem h_B_7_1200 : span (Z_B 7) 12 1200 = true := by decide +kernel
theorem h_B_7_1212 : span (Z_B 7) 12 1212 = true := by decide +kernel
theorem h_B_7_1224 : span (Z_B 7) 12 1224 = true := by decide +kernel
theorem h_B_7_1236 : span (Z_B 7) 12 1236 = true := by decide +kernel
theorem h_B_7_1248 : span (Z_B 7) 12 1248 = true := by decide +kernel
theorem h_B_7_1260 : span (Z_B 7) 12 1260 = true := by decide +kernel
theorem h_B_7_1272 : span (Z_B 7) 12 1272 = true := by decide +kernel
theorem h_B_7_1284 : span (Z_B 7) 12 1284 = true := by decide +kernel
theorem h_B_7_1296 : span (Z_B 7) 12 1296 = true := by decide +kernel
theorem h_B_7_1308 : span (Z_B 7) 12 1308 = true := by decide +kernel
theorem h_B_7_1320 : span (Z_B 7) 12 1320 = true := by decide +kernel
theorem h_B_7_1332 : span (Z_B 7) 12 1332 = true := by decide +kernel
theorem h_B_7_1344 : span (Z_B 7) 12 1344 = true := by decide +kernel
theorem h_B_7_1356 : span (Z_B 7) 12 1356 = true := by decide +kernel
theorem h_B_7_1368 : span (Z_B 7) 12 1368 = true := by decide +kernel
theorem h_B_7_1380 : span (Z_B 7) 12 1380 = true := by decide +kernel
theorem h_B_7_1392 : span (Z_B 7) 12 1392 = true := by decide +kernel
theorem h_B_7_1404 : span (Z_B 7) 12 1404 = true := by decide +kernel
theorem h_B_7_1416 : span (Z_B 7) 12 1416 = true := by decide +kernel
theorem h_B_7_1428 : span (Z_B 7) 12 1428 = true := by decide +kernel
theorem h_B_7_1440 : span (Z_B 7) 12 1440 = true := by decide +kernel
theorem h_B_7_1452 : span (Z_B 7) 12 1452 = true := by decide +kernel
theorem h_B_7_1464 : span (Z_B 7) 12 1464 = true := by decide +kernel
theorem h_B_7_1476 : span (Z_B 7) 12 1476 = true := by decide +kernel
theorem h_B_7_1488 : span (Z_B 7) 12 1488 = true := by decide +kernel
theorem h_B_7_1500 : span (Z_B 7) 12 1500 = true := by decide +kernel
theorem h_B_7_1512 : span (Z_B 7) 12 1512 = true := by decide +kernel
theorem h_B_7_1524 : span (Z_B 7) 12 1524 = true := by decide +kernel
theorem h_B_7_1536 : span (Z_B 7) 12 1536 = true := by decide +kernel
theorem h_B_7_1548 : span (Z_B 7) 12 1548 = true := by decide +kernel
theorem h_B_7_1560 : span (Z_B 7) 12 1560 = true := by decide +kernel
theorem h_B_7_1572 : span (Z_B 7) 12 1572 = true := by decide +kernel
theorem h_B_7_1584 : span (Z_B 7) 12 1584 = true := by decide +kernel
theorem h_B_7_1596 : span (Z_B 7) 12 1596 = true := by decide +kernel
theorem h_B_7_1608 : span (Z_B 7) 12 1608 = true := by decide +kernel
theorem h_B_7_1620 : span (Z_B 7) 12 1620 = true := by decide +kernel
theorem h_B_7_1632 : span (Z_B 7) 12 1632 = true := by decide +kernel
theorem h_B_7_1644 : span (Z_B 7) 12 1644 = true := by decide +kernel
theorem h_B_7_1656 : span (Z_B 7) 12 1656 = true := by decide +kernel
theorem h_B_7_1668 : span (Z_B 7) 12 1668 = true := by decide +kernel
theorem h_B_7_1680 : span (Z_B 7) 12 1680 = true := by decide +kernel
theorem h_B_7_1692 : span (Z_B 7) 12 1692 = true := by decide +kernel
theorem h_B_7_1704 : span (Z_B 7) 12 1704 = true := by decide +kernel
theorem h_B_7_1716 : span (Z_B 7) 12 1716 = true := by decide +kernel
theorem h_B_7_1728 : span (Z_B 7) 12 1728 = true := by decide +kernel
theorem h_B_7_1740 : span (Z_B 7) 12 1740 = true := by decide +kernel
theorem h_B_7_1752 : span (Z_B 7) 12 1752 = true := by decide +kernel
theorem h_B_7_1764 : span (Z_B 7) 12 1764 = true := by decide +kernel
theorem h_B_7_1776 : span (Z_B 7) 12 1776 = true := by decide +kernel
theorem h_B_7_1788 : span (Z_B 7) 12 1788 = true := by decide +kernel
theorem h_B_7_1800 : span (Z_B 7) 12 1800 = true := by decide +kernel
theorem h_B_7_1812 : span (Z_B 7) 12 1812 = true := by decide +kernel
theorem h_B_7_1824 : span (Z_B 7) 12 1824 = true := by decide +kernel
theorem h_B_7_1836 : span (Z_B 7) 12 1836 = true := by decide +kernel
theorem h_B_7_1848 : span (Z_B 7) 12 1848 = true := by decide +kernel
theorem h_B_7_1860 : span (Z_B 7) 12 1860 = true := by decide +kernel
theorem h_B_7_1872 : span (Z_B 7) 12 1872 = true := by decide +kernel
theorem h_B_7_1884 : span (Z_B 7) 12 1884 = true := by decide +kernel
theorem h_B_7_1896 : span (Z_B 7) 12 1896 = true := by decide +kernel
theorem h_B_7_1908 : span (Z_B 7) 12 1908 = true := by decide +kernel
theorem h_B_7_1920 : span (Z_B 7) 12 1920 = true := by decide +kernel
theorem h_B_7_1932 : span (Z_B 7) 12 1932 = true := by decide +kernel
theorem h_B_7_1944 : span (Z_B 7) 12 1944 = true := by decide +kernel
theorem h_B_7_1956 : span (Z_B 7) 12 1956 = true := by decide +kernel
theorem h_B_7_1968 : span (Z_B 7) 12 1968 = true := by decide +kernel
theorem h_B_7_1980 : span (Z_B 7) 12 1980 = true := by decide +kernel
theorem h_B_7_1992 : span (Z_B 7) 12 1992 = true := by decide +kernel
theorem h_B_7_2004 : span (Z_B 7) 12 2004 = true := by decide +kernel
theorem h_B_7_2016 : span (Z_B 7) 12 2016 = true := by decide +kernel
theorem h_B_7_2028 : span (Z_B 7) 12 2028 = true := by decide +kernel
theorem h_B_7_2040 : span (Z_B 7) 12 2040 = true := by decide +kernel
theorem h_B_7_2052 : span (Z_B 7) 12 2052 = true := by decide +kernel
theorem h_B_7_2064 : span (Z_B 7) 12 2064 = true := by decide +kernel
theorem h_B_7_2076 : span (Z_B 7) 12 2076 = true := by decide +kernel
theorem h_B_7_2088 : span (Z_B 7) 12 2088 = true := by decide +kernel
theorem h_B_7_2100 : span (Z_B 7) 12 2100 = true := by decide +kernel
theorem h_B_7_2112 : span (Z_B 7) 12 2112 = true := by decide +kernel
theorem h_B_7_2124 : span (Z_B 7) 12 2124 = true := by decide +kernel
theorem h_B_7_2136 : span (Z_B 7) 12 2136 = true := by decide +kernel
theorem h_B_7_2148 : span (Z_B 7) 12 2148 = true := by decide +kernel
theorem h_B_7_2160 : span (Z_B 7) 12 2160 = true := by decide +kernel
theorem h_B_7_2172 : span (Z_B 7) 12 2172 = true := by decide +kernel
theorem h_B_7_2184 : span (Z_B 7) 12 2184 = true := by decide +kernel
theorem h_B_7_2196 : span (Z_B 7) 12 2196 = true := by decide +kernel
theorem h_B_7_2208 : span (Z_B 7) 12 2208 = true := by decide +kernel
theorem h_B_7_2220 : span (Z_B 7) 12 2220 = true := by decide +kernel
theorem h_B_7_2232 : span (Z_B 7) 12 2232 = true := by decide +kernel
theorem h_B_7_2244 : span (Z_B 7) 12 2244 = true := by decide +kernel
theorem h_B_7_2256 : span (Z_B 7) 12 2256 = true := by decide +kernel
theorem h_B_7_2268 : span (Z_B 7) 12 2268 = true := by decide +kernel
theorem h_B_7_2280 : span (Z_B 7) 12 2280 = true := by decide +kernel
theorem h_B_7_2292 : span (Z_B 7) 12 2292 = true := by decide +kernel
theorem h_B_7_2304 : span (Z_B 7) 12 2304 = true := by decide +kernel
theorem h_B_7_2316 : span (Z_B 7) 12 2316 = true := by decide +kernel
theorem h_B_7_2328 : span (Z_B 7) 12 2328 = true := by decide +kernel
theorem h_B_7_2340 : span (Z_B 7) 12 2340 = true := by decide +kernel
theorem h_B_7_2352 : span (Z_B 7) 12 2352 = true := by decide +kernel
theorem h_B_7_2364 : span (Z_B 7) 12 2364 = true := by decide +kernel
theorem h_B_7_2376 : span (Z_B 7) 12 2376 = true := by decide +kernel
theorem h_B_7_2388 : span (Z_B 7) 12 2388 = true := by decide +kernel
theorem h_B_7_2400 : span (Z_B 7) 12 2400 = true := by decide +kernel
theorem h_B_7_2412 : span (Z_B 7) 12 2412 = true := by decide +kernel
theorem h_B_7_2424 : span (Z_B 7) 12 2424 = true := by decide +kernel
theorem h_B_7_2436 : span (Z_B 7) 12 2436 = true := by decide +kernel
theorem h_B_7_2448 : span (Z_B 7) 12 2448 = true := by decide +kernel
theorem h_B_7_2460 : span (Z_B 7) 12 2460 = true := by decide +kernel
theorem h_B_7_2472 : span (Z_B 7) 12 2472 = true := by decide +kernel
theorem h_B_7_2484 : span (Z_B 7) 12 2484 = true := by decide +kernel
theorem h_B_7_2496 : span (Z_B 7) 12 2496 = true := by decide +kernel
theorem h_B_7_2508 : span (Z_B 7) 12 2508 = true := by decide +kernel
theorem h_B_7_2520 : span (Z_B 7) 12 2520 = true := by decide +kernel
theorem h_B_7_2532 : span (Z_B 7) 12 2532 = true := by decide +kernel
theorem h_B_7_2544 : span (Z_B 7) 12 2544 = true := by decide +kernel
theorem h_B_7_2556 : span (Z_B 7) 12 2556 = true := by decide +kernel
theorem h_B_7_2568 : span (Z_B 7) 12 2568 = true := by decide +kernel
theorem h_B_7_2580 : span (Z_B 7) 12 2580 = true := by decide +kernel
theorem h_B_7_2592 : span (Z_B 7) 12 2592 = true := by decide +kernel
theorem h_B_7_2604 : span (Z_B 7) 12 2604 = true := by decide +kernel
theorem h_B_7_2616 : span (Z_B 7) 12 2616 = true := by decide +kernel
theorem h_B_7_2628 : span (Z_B 7) 12 2628 = true := by decide +kernel
theorem h_B_7_2640 : span (Z_B 7) 12 2640 = true := by decide +kernel
theorem h_B_7_2652 : span (Z_B 7) 12 2652 = true := by decide +kernel
theorem h_B_7_2664 : span (Z_B 7) 12 2664 = true := by decide +kernel
theorem h_B_7_2676 : span (Z_B 7) 12 2676 = true := by decide +kernel
theorem h_B_7_2688 : span (Z_B 7) 12 2688 = true := by decide +kernel
theorem h_B_7_2700 : span (Z_B 7) 12 2700 = true := by decide +kernel
theorem h_B_7_2712 : span (Z_B 7) 12 2712 = true := by decide +kernel
theorem h_B_7_2724 : span (Z_B 7) 12 2724 = true := by decide +kernel
theorem h_B_7_2736 : span (Z_B 7) 12 2736 = true := by decide +kernel
theorem h_B_7_2748 : span (Z_B 7) 12 2748 = true := by decide +kernel
theorem h_B_7_2760 : span (Z_B 7) 12 2760 = true := by decide +kernel
theorem h_B_7_2772 : span (Z_B 7) 12 2772 = true := by decide +kernel
theorem h_B_7_2784 : span (Z_B 7) 12 2784 = true := by decide +kernel
theorem h_B_7_2796 : span (Z_B 7) 12 2796 = true := by decide +kernel
theorem h_B_7_2808 : span (Z_B 7) 12 2808 = true := by decide +kernel
theorem h_B_7_2820 : span (Z_B 7) 12 2820 = true := by decide +kernel
theorem h_B_7_2832 : span (Z_B 7) 12 2832 = true := by decide +kernel
theorem h_B_7_2844 : span (Z_B 7) 12 2844 = true := by decide +kernel
theorem h_B_7_2856 : span (Z_B 7) 12 2856 = true := by decide +kernel
theorem h_B_7_2868 : span (Z_B 7) 12 2868 = true := by decide +kernel
theorem h_B_7_2880 : span (Z_B 7) 12 2880 = true := by decide +kernel
theorem h_B_7_2892 : span (Z_B 7) 12 2892 = true := by decide +kernel
theorem h_B_7_2904 : span (Z_B 7) 12 2904 = true := by decide +kernel
theorem h_B_7_2916 : span (Z_B 7) 12 2916 = true := by decide +kernel
theorem h_B_7_2928 : span (Z_B 7) 12 2928 = true := by decide +kernel
theorem h_B_7_2940 : span (Z_B 7) 12 2940 = true := by decide +kernel
theorem h_B_7_2952 : span (Z_B 7) 12 2952 = true := by decide +kernel
theorem h_B_7_2964 : span (Z_B 7) 12 2964 = true := by decide +kernel
theorem h_B_7_2976 : span (Z_B 7) 12 2976 = true := by decide +kernel
theorem h_B_7_2988 : span (Z_B 7) 12 2988 = true := by decide +kernel
theorem h_B_7_3000 : span (Z_B 7) 12 3000 = true := by decide +kernel
theorem h_B_7_3012 : span (Z_B 7) 5 3012 = true := by decide +kernel
theorem z_B_7 : span (Z_B 7) 3017 0 = true := (@span_join (Z_B 7) 12 0 3005 h_B_7_0 (@span_join (Z_B 7) 12 12 2993 h_B_7_12 (@span_join (Z_B 7) 12 24 2981 h_B_7_24 (@span_join (Z_B 7) 12 36 2969 h_B_7_36 (@span_join (Z_B 7) 12 48 2957 h_B_7_48 (@span_join (Z_B 7) 12 60 2945 h_B_7_60 (@span_join (Z_B 7) 12 72 2933 h_B_7_72 (@span_join (Z_B 7) 12 84 2921 h_B_7_84 (@span_join (Z_B 7) 12 96 2909 h_B_7_96 (@span_join (Z_B 7) 12 108 2897 h_B_7_108 (@span_join (Z_B 7) 12 120 2885 h_B_7_120 (@span_join (Z_B 7) 12 132 2873 h_B_7_132 (@span_join (Z_B 7) 12 144 2861 h_B_7_144 (@span_join (Z_B 7) 12 156 2849 h_B_7_156 (@span_join (Z_B 7) 12 168 2837 h_B_7_168 (@span_join (Z_B 7) 12 180 2825 h_B_7_180 (@span_join (Z_B 7) 12 192 2813 h_B_7_192 (@span_join (Z_B 7) 12 204 2801 h_B_7_204 (@span_join (Z_B 7) 12 216 2789 h_B_7_216 (@span_join (Z_B 7) 12 228 2777 h_B_7_228 (@span_join (Z_B 7) 12 240 2765 h_B_7_240 (@span_join (Z_B 7) 12 252 2753 h_B_7_252 (@span_join (Z_B 7) 12 264 2741 h_B_7_264 (@span_join (Z_B 7) 12 276 2729 h_B_7_276 (@span_join (Z_B 7) 12 288 2717 h_B_7_288 (@span_join (Z_B 7) 12 300 2705 h_B_7_300 (@span_join (Z_B 7) 12 312 2693 h_B_7_312 (@span_join (Z_B 7) 12 324 2681 h_B_7_324 (@span_join (Z_B 7) 12 336 2669 h_B_7_336 (@span_join (Z_B 7) 12 348 2657 h_B_7_348 (@span_join (Z_B 7) 12 360 2645 h_B_7_360 (@span_join (Z_B 7) 12 372 2633 h_B_7_372 (@span_join (Z_B 7) 12 384 2621 h_B_7_384 (@span_join (Z_B 7) 12 396 2609 h_B_7_396 (@span_join (Z_B 7) 12 408 2597 h_B_7_408 (@span_join (Z_B 7) 12 420 2585 h_B_7_420 (@span_join (Z_B 7) 12 432 2573 h_B_7_432 (@span_join (Z_B 7) 12 444 2561 h_B_7_444 (@span_join (Z_B 7) 12 456 2549 h_B_7_456 (@span_join (Z_B 7) 12 468 2537 h_B_7_468 (@span_join (Z_B 7) 12 480 2525 h_B_7_480 (@span_join (Z_B 7) 12 492 2513 h_B_7_492 (@span_join (Z_B 7) 12 504 2501 h_B_7_504 (@span_join (Z_B 7) 12 516 2489 h_B_7_516 (@span_join (Z_B 7) 12 528 2477 h_B_7_528 (@span_join (Z_B 7) 12 540 2465 h_B_7_540 (@span_join (Z_B 7) 12 552 2453 h_B_7_552 (@span_join (Z_B 7) 12 564 2441 h_B_7_564 (@span_join (Z_B 7) 12 576 2429 h_B_7_576 (@span_join (Z_B 7) 12 588 2417 h_B_7_588 (@span_join (Z_B 7) 12 600 2405 h_B_7_600 (@span_join (Z_B 7) 12 612 2393 h_B_7_612 (@span_join (Z_B 7) 12 624 2381 h_B_7_624 (@span_join (Z_B 7) 12 636 2369 h_B_7_636 (@span_join (Z_B 7) 12 648 2357 h_B_7_648 (@span_join (Z_B 7) 12 660 2345 h_B_7_660 (@span_join (Z_B 7) 12 672 2333 h_B_7_672 (@span_join (Z_B 7) 12 684 2321 h_B_7_684 (@span_join (Z_B 7) 12 696 2309 h_B_7_696 (@span_join (Z_B 7) 12 708 2297 h_B_7_708 (@span_join (Z_B 7) 12 720 2285 h_B_7_720 (@span_join (Z_B 7) 12 732 2273 h_B_7_732 (@span_join (Z_B 7) 12 744 2261 h_B_7_744 (@span_join (Z_B 7) 12 756 2249 h_B_7_756 (@span_join (Z_B 7) 12 768 2237 h_B_7_768 (@span_join (Z_B 7) 12 780 2225 h_B_7_780 (@span_join (Z_B 7) 12 792 2213 h_B_7_792 (@span_join (Z_B 7) 12 804 2201 h_B_7_804 (@span_join (Z_B 7) 12 816 2189 h_B_7_816 (@span_join (Z_B 7) 12 828 2177 h_B_7_828 (@span_join (Z_B 7) 12 840 2165 h_B_7_840 (@span_join (Z_B 7) 12 852 2153 h_B_7_852 (@span_join (Z_B 7) 12 864 2141 h_B_7_864 (@span_join (Z_B 7) 12 876 2129 h_B_7_876 (@span_join (Z_B 7) 12 888 2117 h_B_7_888 (@span_join (Z_B 7) 12 900 2105 h_B_7_900 (@span_join (Z_B 7) 12 912 2093 h_B_7_912 (@span_join (Z_B 7) 12 924 2081 h_B_7_924 (@span_join (Z_B 7) 12 936 2069 h_B_7_936 (@span_join (Z_B 7) 12 948 2057 h_B_7_948 (@span_join (Z_B 7) 12 960 2045 h_B_7_960 (@span_join (Z_B 7) 12 972 2033 h_B_7_972 (@span_join (Z_B 7) 12 984 2021 h_B_7_984 (@span_join (Z_B 7) 12 996 2009 h_B_7_996 (@span_join (Z_B 7) 12 1008 1997 h_B_7_1008 (@span_join (Z_B 7) 12 1020 1985 h_B_7_1020 (@span_join (Z_B 7) 12 1032 1973 h_B_7_1032 (@span_join (Z_B 7) 12 1044 1961 h_B_7_1044 (@span_join (Z_B 7) 12 1056 1949 h_B_7_1056 (@span_join (Z_B 7) 12 1068 1937 h_B_7_1068 (@span_join (Z_B 7) 12 1080 1925 h_B_7_1080 (@span_join (Z_B 7) 12 1092 1913 h_B_7_1092 (@span_join (Z_B 7) 12 1104 1901 h_B_7_1104 (@span_join (Z_B 7) 12 1116 1889 h_B_7_1116 (@span_join (Z_B 7) 12 1128 1877 h_B_7_1128 (@span_join (Z_B 7) 12 1140 1865 h_B_7_1140 (@span_join (Z_B 7) 12 1152 1853 h_B_7_1152 (@span_join (Z_B 7) 12 1164 1841 h_B_7_1164 (@span_join (Z_B 7) 12 1176 1829 h_B_7_1176 (@span_join (Z_B 7) 12 1188 1817 h_B_7_1188 (@span_join (Z_B 7) 12 1200 1805 h_B_7_1200 (@span_join (Z_B 7) 12 1212 1793 h_B_7_1212 (@span_join (Z_B 7) 12 1224 1781 h_B_7_1224 (@span_join (Z_B 7) 12 1236 1769 h_B_7_1236 (@span_join (Z_B 7) 12 1248 1757 h_B_7_1248 (@span_join (Z_B 7) 12 1260 1745 h_B_7_1260 (@span_join (Z_B 7) 12 1272 1733 h_B_7_1272 (@span_join (Z_B 7) 12 1284 1721 h_B_7_1284 (@span_join (Z_B 7) 12 1296 1709 h_B_7_1296 (@span_join (Z_B 7) 12 1308 1697 h_B_7_1308 (@span_join (Z_B 7) 12 1320 1685 h_B_7_1320 (@span_join (Z_B 7) 12 1332 1673 h_B_7_1332 (@span_join (Z_B 7) 12 1344 1661 h_B_7_1344 (@span_join (Z_B 7) 12 1356 1649 h_B_7_1356 (@span_join (Z_B 7) 12 1368 1637 h_B_7_1368 (@span_join (Z_B 7) 12 1380 1625 h_B_7_1380 (@span_join (Z_B 7) 12 1392 1613 h_B_7_1392 (@span_join (Z_B 7) 12 1404 1601 h_B_7_1404 (@span_join (Z_B 7) 12 1416 1589 h_B_7_1416 (@span_join (Z_B 7) 12 1428 1577 h_B_7_1428 (@span_join (Z_B 7) 12 1440 1565 h_B_7_1440 (@span_join (Z_B 7) 12 1452 1553 h_B_7_1452 (@span_join (Z_B 7) 12 1464 1541 h_B_7_1464 (@span_join (Z_B 7) 12 1476 1529 h_B_7_1476 (@span_join (Z_B 7) 12 1488 1517 h_B_7_1488 (@span_join (Z_B 7) 12 1500 1505 h_B_7_1500 (@span_join (Z_B 7) 12 1512 1493 h_B_7_1512 (@span_join (Z_B 7) 12 1524 1481 h_B_7_1524 (@span_join (Z_B 7) 12 1536 1469 h_B_7_1536 (@span_join (Z_B 7) 12 1548 1457 h_B_7_1548 (@span_join (Z_B 7) 12 1560 1445 h_B_7_1560 (@span_join (Z_B 7) 12 1572 1433 h_B_7_1572 (@span_join (Z_B 7) 12 1584 1421 h_B_7_1584 (@span_join (Z_B 7) 12 1596 1409 h_B_7_1596 (@span_join (Z_B 7) 12 1608 1397 h_B_7_1608 (@span_join (Z_B 7) 12 1620 1385 h_B_7_1620 (@span_join (Z_B 7) 12 1632 1373 h_B_7_1632 (@span_join (Z_B 7) 12 1644 1361 h_B_7_1644 (@span_join (Z_B 7) 12 1656 1349 h_B_7_1656 (@span_join (Z_B 7) 12 1668 1337 h_B_7_1668 (@span_join (Z_B 7) 12 1680 1325 h_B_7_1680 (@span_join (Z_B 7) 12 1692 1313 h_B_7_1692 (@span_join (Z_B 7) 12 1704 1301 h_B_7_1704 (@span_join (Z_B 7) 12 1716 1289 h_B_7_1716 (@span_join (Z_B 7) 12 1728 1277 h_B_7_1728 (@span_join (Z_B 7) 12 1740 1265 h_B_7_1740 (@span_join (Z_B 7) 12 1752 1253 h_B_7_1752 (@span_join (Z_B 7) 12 1764 1241 h_B_7_1764 (@span_join (Z_B 7) 12 1776 1229 h_B_7_1776 (@span_join (Z_B 7) 12 1788 1217 h_B_7_1788 (@span_join (Z_B 7) 12 1800 1205 h_B_7_1800 (@span_join (Z_B 7) 12 1812 1193 h_B_7_1812 (@span_join (Z_B 7) 12 1824 1181 h_B_7_1824 (@span_join (Z_B 7) 12 1836 1169 h_B_7_1836 (@span_join (Z_B 7) 12 1848 1157 h_B_7_1848 (@span_join (Z_B 7) 12 1860 1145 h_B_7_1860 (@span_join (Z_B 7) 12 1872 1133 h_B_7_1872 (@span_join (Z_B 7) 12 1884 1121 h_B_7_1884 (@span_join (Z_B 7) 12 1896 1109 h_B_7_1896 (@span_join (Z_B 7) 12 1908 1097 h_B_7_1908 (@span_join (Z_B 7) 12 1920 1085 h_B_7_1920 (@span_join (Z_B 7) 12 1932 1073 h_B_7_1932 (@span_join (Z_B 7) 12 1944 1061 h_B_7_1944 (@span_join (Z_B 7) 12 1956 1049 h_B_7_1956 (@span_join (Z_B 7) 12 1968 1037 h_B_7_1968 (@span_join (Z_B 7) 12 1980 1025 h_B_7_1980 (@span_join (Z_B 7) 12 1992 1013 h_B_7_1992 (@span_join (Z_B 7) 12 2004 1001 h_B_7_2004 (@span_join (Z_B 7) 12 2016 989 h_B_7_2016 (@span_join (Z_B 7) 12 2028 977 h_B_7_2028 (@span_join (Z_B 7) 12 2040 965 h_B_7_2040 (@span_join (Z_B 7) 12 2052 953 h_B_7_2052 (@span_join (Z_B 7) 12 2064 941 h_B_7_2064 (@span_join (Z_B 7) 12 2076 929 h_B_7_2076 (@span_join (Z_B 7) 12 2088 917 h_B_7_2088 (@span_join (Z_B 7) 12 2100 905 h_B_7_2100 (@span_join (Z_B 7) 12 2112 893 h_B_7_2112 (@span_join (Z_B 7) 12 2124 881 h_B_7_2124 (@span_join (Z_B 7) 12 2136 869 h_B_7_2136 (@span_join (Z_B 7) 12 2148 857 h_B_7_2148 (@span_join (Z_B 7) 12 2160 845 h_B_7_2160 (@span_join (Z_B 7) 12 2172 833 h_B_7_2172 (@span_join (Z_B 7) 12 2184 821 h_B_7_2184 (@span_join (Z_B 7) 12 2196 809 h_B_7_2196 (@span_join (Z_B 7) 12 2208 797 h_B_7_2208 (@span_join (Z_B 7) 12 2220 785 h_B_7_2220 (@span_join (Z_B 7) 12 2232 773 h_B_7_2232 (@span_join (Z_B 7) 12 2244 761 h_B_7_2244 (@span_join (Z_B 7) 12 2256 749 h_B_7_2256 (@span_join (Z_B 7) 12 2268 737 h_B_7_2268 (@span_join (Z_B 7) 12 2280 725 h_B_7_2280 (@span_join (Z_B 7) 12 2292 713 h_B_7_2292 (@span_join (Z_B 7) 12 2304 701 h_B_7_2304 (@span_join (Z_B 7) 12 2316 689 h_B_7_2316 (@span_join (Z_B 7) 12 2328 677 h_B_7_2328 (@span_join (Z_B 7) 12 2340 665 h_B_7_2340 (@span_join (Z_B 7) 12 2352 653 h_B_7_2352 (@span_join (Z_B 7) 12 2364 641 h_B_7_2364 (@span_join (Z_B 7) 12 2376 629 h_B_7_2376 (@span_join (Z_B 7) 12 2388 617 h_B_7_2388 (@span_join (Z_B 7) 12 2400 605 h_B_7_2400 (@span_join (Z_B 7) 12 2412 593 h_B_7_2412 (@span_join (Z_B 7) 12 2424 581 h_B_7_2424 (@span_join (Z_B 7) 12 2436 569 h_B_7_2436 (@span_join (Z_B 7) 12 2448 557 h_B_7_2448 (@span_join (Z_B 7) 12 2460 545 h_B_7_2460 (@span_join (Z_B 7) 12 2472 533 h_B_7_2472 (@span_join (Z_B 7) 12 2484 521 h_B_7_2484 (@span_join (Z_B 7) 12 2496 509 h_B_7_2496 (@span_join (Z_B 7) 12 2508 497 h_B_7_2508 (@span_join (Z_B 7) 12 2520 485 h_B_7_2520 (@span_join (Z_B 7) 12 2532 473 h_B_7_2532 (@span_join (Z_B 7) 12 2544 461 h_B_7_2544 (@span_join (Z_B 7) 12 2556 449 h_B_7_2556 (@span_join (Z_B 7) 12 2568 437 h_B_7_2568 (@span_join (Z_B 7) 12 2580 425 h_B_7_2580 (@span_join (Z_B 7) 12 2592 413 h_B_7_2592 (@span_join (Z_B 7) 12 2604 401 h_B_7_2604 (@span_join (Z_B 7) 12 2616 389 h_B_7_2616 (@span_join (Z_B 7) 12 2628 377 h_B_7_2628 (@span_join (Z_B 7) 12 2640 365 h_B_7_2640 (@span_join (Z_B 7) 12 2652 353 h_B_7_2652 (@span_join (Z_B 7) 12 2664 341 h_B_7_2664 (@span_join (Z_B 7) 12 2676 329 h_B_7_2676 (@span_join (Z_B 7) 12 2688 317 h_B_7_2688 (@span_join (Z_B 7) 12 2700 305 h_B_7_2700 (@span_join (Z_B 7) 12 2712 293 h_B_7_2712 (@span_join (Z_B 7) 12 2724 281 h_B_7_2724 (@span_join (Z_B 7) 12 2736 269 h_B_7_2736 (@span_join (Z_B 7) 12 2748 257 h_B_7_2748 (@span_join (Z_B 7) 12 2760 245 h_B_7_2760 (@span_join (Z_B 7) 12 2772 233 h_B_7_2772 (@span_join (Z_B 7) 12 2784 221 h_B_7_2784 (@span_join (Z_B 7) 12 2796 209 h_B_7_2796 (@span_join (Z_B 7) 12 2808 197 h_B_7_2808 (@span_join (Z_B 7) 12 2820 185 h_B_7_2820 (@span_join (Z_B 7) 12 2832 173 h_B_7_2832 (@span_join (Z_B 7) 12 2844 161 h_B_7_2844 (@span_join (Z_B 7) 12 2856 149 h_B_7_2856 (@span_join (Z_B 7) 12 2868 137 h_B_7_2868 (@span_join (Z_B 7) 12 2880 125 h_B_7_2880 (@span_join (Z_B 7) 12 2892 113 h_B_7_2892 (@span_join (Z_B 7) 12 2904 101 h_B_7_2904 (@span_join (Z_B 7) 12 2916 89 h_B_7_2916 (@span_join (Z_B 7) 12 2928 77 h_B_7_2928 (@span_join (Z_B 7) 12 2940 65 h_B_7_2940 (@span_join (Z_B 7) 12 2952 53 h_B_7_2952 (@span_join (Z_B 7) 12 2964 41 h_B_7_2964 (@span_join (Z_B 7) 12 2976 29 h_B_7_2976 (@span_join (Z_B 7) 12 2988 17 h_B_7_2988 (@span_join (Z_B 7) 12 3000 5 h_B_7_3000 h_B_7_3012)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_8_0 : span (Z_B 8) 12 0 = true := by decide +kernel
theorem h_B_8_12 : span (Z_B 8) 12 12 = true := by decide +kernel
theorem h_B_8_24 : span (Z_B 8) 12 24 = true := by decide +kernel
theorem h_B_8_36 : span (Z_B 8) 12 36 = true := by decide +kernel
theorem h_B_8_48 : span (Z_B 8) 12 48 = true := by decide +kernel
theorem h_B_8_60 : span (Z_B 8) 12 60 = true := by decide +kernel
theorem h_B_8_72 : span (Z_B 8) 12 72 = true := by decide +kernel
theorem h_B_8_84 : span (Z_B 8) 12 84 = true := by decide +kernel
theorem h_B_8_96 : span (Z_B 8) 12 96 = true := by decide +kernel
theorem h_B_8_108 : span (Z_B 8) 12 108 = true := by decide +kernel
theorem h_B_8_120 : span (Z_B 8) 12 120 = true := by decide +kernel
theorem h_B_8_132 : span (Z_B 8) 12 132 = true := by decide +kernel
theorem h_B_8_144 : span (Z_B 8) 12 144 = true := by decide +kernel
theorem h_B_8_156 : span (Z_B 8) 12 156 = true := by decide +kernel
theorem h_B_8_168 : span (Z_B 8) 12 168 = true := by decide +kernel
theorem h_B_8_180 : span (Z_B 8) 12 180 = true := by decide +kernel
theorem h_B_8_192 : span (Z_B 8) 12 192 = true := by decide +kernel
theorem h_B_8_204 : span (Z_B 8) 12 204 = true := by decide +kernel
theorem h_B_8_216 : span (Z_B 8) 12 216 = true := by decide +kernel
theorem h_B_8_228 : span (Z_B 8) 12 228 = true := by decide +kernel
theorem h_B_8_240 : span (Z_B 8) 12 240 = true := by decide +kernel
theorem h_B_8_252 : span (Z_B 8) 12 252 = true := by decide +kernel
theorem h_B_8_264 : span (Z_B 8) 12 264 = true := by decide +kernel
theorem h_B_8_276 : span (Z_B 8) 12 276 = true := by decide +kernel
theorem h_B_8_288 : span (Z_B 8) 12 288 = true := by decide +kernel
theorem h_B_8_300 : span (Z_B 8) 12 300 = true := by decide +kernel
theorem h_B_8_312 : span (Z_B 8) 12 312 = true := by decide +kernel
theorem h_B_8_324 : span (Z_B 8) 12 324 = true := by decide +kernel
theorem h_B_8_336 : span (Z_B 8) 12 336 = true := by decide +kernel
theorem h_B_8_348 : span (Z_B 8) 12 348 = true := by decide +kernel
theorem h_B_8_360 : span (Z_B 8) 12 360 = true := by decide +kernel
theorem h_B_8_372 : span (Z_B 8) 12 372 = true := by decide +kernel
theorem h_B_8_384 : span (Z_B 8) 12 384 = true := by decide +kernel
theorem h_B_8_396 : span (Z_B 8) 12 396 = true := by decide +kernel
theorem h_B_8_408 : span (Z_B 8) 12 408 = true := by decide +kernel
theorem h_B_8_420 : span (Z_B 8) 12 420 = true := by decide +kernel
theorem h_B_8_432 : span (Z_B 8) 12 432 = true := by decide +kernel
theorem h_B_8_444 : span (Z_B 8) 12 444 = true := by decide +kernel
theorem h_B_8_456 : span (Z_B 8) 12 456 = true := by decide +kernel
theorem h_B_8_468 : span (Z_B 8) 12 468 = true := by decide +kernel
theorem h_B_8_480 : span (Z_B 8) 12 480 = true := by decide +kernel
theorem h_B_8_492 : span (Z_B 8) 12 492 = true := by decide +kernel
theorem h_B_8_504 : span (Z_B 8) 12 504 = true := by decide +kernel
theorem h_B_8_516 : span (Z_B 8) 12 516 = true := by decide +kernel
theorem h_B_8_528 : span (Z_B 8) 12 528 = true := by decide +kernel
theorem h_B_8_540 : span (Z_B 8) 12 540 = true := by decide +kernel
theorem h_B_8_552 : span (Z_B 8) 12 552 = true := by decide +kernel
theorem h_B_8_564 : span (Z_B 8) 12 564 = true := by decide +kernel
theorem h_B_8_576 : span (Z_B 8) 12 576 = true := by decide +kernel
theorem h_B_8_588 : span (Z_B 8) 12 588 = true := by decide +kernel
theorem h_B_8_600 : span (Z_B 8) 12 600 = true := by decide +kernel
theorem h_B_8_612 : span (Z_B 8) 12 612 = true := by decide +kernel
theorem h_B_8_624 : span (Z_B 8) 12 624 = true := by decide +kernel
theorem h_B_8_636 : span (Z_B 8) 12 636 = true := by decide +kernel
theorem h_B_8_648 : span (Z_B 8) 12 648 = true := by decide +kernel
theorem h_B_8_660 : span (Z_B 8) 12 660 = true := by decide +kernel
theorem h_B_8_672 : span (Z_B 8) 12 672 = true := by decide +kernel
theorem h_B_8_684 : span (Z_B 8) 12 684 = true := by decide +kernel
theorem h_B_8_696 : span (Z_B 8) 12 696 = true := by decide +kernel
theorem h_B_8_708 : span (Z_B 8) 12 708 = true := by decide +kernel
theorem h_B_8_720 : span (Z_B 8) 12 720 = true := by decide +kernel
theorem h_B_8_732 : span (Z_B 8) 12 732 = true := by decide +kernel
theorem h_B_8_744 : span (Z_B 8) 12 744 = true := by decide +kernel
theorem h_B_8_756 : span (Z_B 8) 12 756 = true := by decide +kernel
theorem h_B_8_768 : span (Z_B 8) 12 768 = true := by decide +kernel
theorem h_B_8_780 : span (Z_B 8) 12 780 = true := by decide +kernel
theorem h_B_8_792 : span (Z_B 8) 12 792 = true := by decide +kernel
theorem h_B_8_804 : span (Z_B 8) 12 804 = true := by decide +kernel
theorem h_B_8_816 : span (Z_B 8) 12 816 = true := by decide +kernel
theorem h_B_8_828 : span (Z_B 8) 12 828 = true := by decide +kernel
theorem h_B_8_840 : span (Z_B 8) 12 840 = true := by decide +kernel
theorem h_B_8_852 : span (Z_B 8) 12 852 = true := by decide +kernel
theorem h_B_8_864 : span (Z_B 8) 12 864 = true := by decide +kernel
theorem h_B_8_876 : span (Z_B 8) 12 876 = true := by decide +kernel
theorem h_B_8_888 : span (Z_B 8) 12 888 = true := by decide +kernel
theorem h_B_8_900 : span (Z_B 8) 12 900 = true := by decide +kernel
theorem h_B_8_912 : span (Z_B 8) 12 912 = true := by decide +kernel
theorem h_B_8_924 : span (Z_B 8) 12 924 = true := by decide +kernel
theorem h_B_8_936 : span (Z_B 8) 12 936 = true := by decide +kernel
theorem h_B_8_948 : span (Z_B 8) 12 948 = true := by decide +kernel
theorem h_B_8_960 : span (Z_B 8) 12 960 = true := by decide +kernel
theorem h_B_8_972 : span (Z_B 8) 12 972 = true := by decide +kernel
theorem h_B_8_984 : span (Z_B 8) 12 984 = true := by decide +kernel
theorem h_B_8_996 : span (Z_B 8) 12 996 = true := by decide +kernel
theorem h_B_8_1008 : span (Z_B 8) 12 1008 = true := by decide +kernel
theorem h_B_8_1020 : span (Z_B 8) 12 1020 = true := by decide +kernel
theorem h_B_8_1032 : span (Z_B 8) 12 1032 = true := by decide +kernel
theorem h_B_8_1044 : span (Z_B 8) 12 1044 = true := by decide +kernel
theorem h_B_8_1056 : span (Z_B 8) 12 1056 = true := by decide +kernel
theorem h_B_8_1068 : span (Z_B 8) 12 1068 = true := by decide +kernel
theorem h_B_8_1080 : span (Z_B 8) 12 1080 = true := by decide +kernel
theorem h_B_8_1092 : span (Z_B 8) 12 1092 = true := by decide +kernel
theorem h_B_8_1104 : span (Z_B 8) 12 1104 = true := by decide +kernel
theorem h_B_8_1116 : span (Z_B 8) 12 1116 = true := by decide +kernel
theorem h_B_8_1128 : span (Z_B 8) 12 1128 = true := by decide +kernel
theorem h_B_8_1140 : span (Z_B 8) 12 1140 = true := by decide +kernel
theorem h_B_8_1152 : span (Z_B 8) 12 1152 = true := by decide +kernel
theorem h_B_8_1164 : span (Z_B 8) 12 1164 = true := by decide +kernel
theorem h_B_8_1176 : span (Z_B 8) 12 1176 = true := by decide +kernel
theorem h_B_8_1188 : span (Z_B 8) 12 1188 = true := by decide +kernel
theorem h_B_8_1200 : span (Z_B 8) 12 1200 = true := by decide +kernel
theorem h_B_8_1212 : span (Z_B 8) 12 1212 = true := by decide +kernel
theorem h_B_8_1224 : span (Z_B 8) 12 1224 = true := by decide +kernel
theorem h_B_8_1236 : span (Z_B 8) 12 1236 = true := by decide +kernel
theorem h_B_8_1248 : span (Z_B 8) 12 1248 = true := by decide +kernel
theorem h_B_8_1260 : span (Z_B 8) 12 1260 = true := by decide +kernel
theorem h_B_8_1272 : span (Z_B 8) 12 1272 = true := by decide +kernel
theorem h_B_8_1284 : span (Z_B 8) 12 1284 = true := by decide +kernel
theorem h_B_8_1296 : span (Z_B 8) 12 1296 = true := by decide +kernel
theorem h_B_8_1308 : span (Z_B 8) 12 1308 = true := by decide +kernel
theorem h_B_8_1320 : span (Z_B 8) 12 1320 = true := by decide +kernel
theorem h_B_8_1332 : span (Z_B 8) 12 1332 = true := by decide +kernel
theorem h_B_8_1344 : span (Z_B 8) 12 1344 = true := by decide +kernel
theorem h_B_8_1356 : span (Z_B 8) 12 1356 = true := by decide +kernel
theorem h_B_8_1368 : span (Z_B 8) 12 1368 = true := by decide +kernel
theorem h_B_8_1380 : span (Z_B 8) 12 1380 = true := by decide +kernel
theorem h_B_8_1392 : span (Z_B 8) 12 1392 = true := by decide +kernel
theorem h_B_8_1404 : span (Z_B 8) 12 1404 = true := by decide +kernel
theorem h_B_8_1416 : span (Z_B 8) 12 1416 = true := by decide +kernel
theorem h_B_8_1428 : span (Z_B 8) 12 1428 = true := by decide +kernel
theorem h_B_8_1440 : span (Z_B 8) 12 1440 = true := by decide +kernel
theorem h_B_8_1452 : span (Z_B 8) 12 1452 = true := by decide +kernel
theorem h_B_8_1464 : span (Z_B 8) 12 1464 = true := by decide +kernel
theorem h_B_8_1476 : span (Z_B 8) 12 1476 = true := by decide +kernel
theorem h_B_8_1488 : span (Z_B 8) 12 1488 = true := by decide +kernel
theorem h_B_8_1500 : span (Z_B 8) 12 1500 = true := by decide +kernel
theorem h_B_8_1512 : span (Z_B 8) 12 1512 = true := by decide +kernel
theorem h_B_8_1524 : span (Z_B 8) 12 1524 = true := by decide +kernel
theorem h_B_8_1536 : span (Z_B 8) 12 1536 = true := by decide +kernel
theorem h_B_8_1548 : span (Z_B 8) 12 1548 = true := by decide +kernel
theorem h_B_8_1560 : span (Z_B 8) 12 1560 = true := by decide +kernel
theorem h_B_8_1572 : span (Z_B 8) 12 1572 = true := by decide +kernel
theorem h_B_8_1584 : span (Z_B 8) 12 1584 = true := by decide +kernel
theorem h_B_8_1596 : span (Z_B 8) 12 1596 = true := by decide +kernel
theorem h_B_8_1608 : span (Z_B 8) 12 1608 = true := by decide +kernel
theorem h_B_8_1620 : span (Z_B 8) 12 1620 = true := by decide +kernel
theorem h_B_8_1632 : span (Z_B 8) 12 1632 = true := by decide +kernel
theorem h_B_8_1644 : span (Z_B 8) 12 1644 = true := by decide +kernel
theorem h_B_8_1656 : span (Z_B 8) 12 1656 = true := by decide +kernel
theorem h_B_8_1668 : span (Z_B 8) 12 1668 = true := by decide +kernel
theorem h_B_8_1680 : span (Z_B 8) 12 1680 = true := by decide +kernel
theorem h_B_8_1692 : span (Z_B 8) 12 1692 = true := by decide +kernel
theorem h_B_8_1704 : span (Z_B 8) 12 1704 = true := by decide +kernel
theorem h_B_8_1716 : span (Z_B 8) 12 1716 = true := by decide +kernel
theorem h_B_8_1728 : span (Z_B 8) 1 1728 = true := by decide +kernel
theorem z_B_8 : span (Z_B 8) 1729 0 = true := (@span_join (Z_B 8) 12 0 1717 h_B_8_0 (@span_join (Z_B 8) 12 12 1705 h_B_8_12 (@span_join (Z_B 8) 12 24 1693 h_B_8_24 (@span_join (Z_B 8) 12 36 1681 h_B_8_36 (@span_join (Z_B 8) 12 48 1669 h_B_8_48 (@span_join (Z_B 8) 12 60 1657 h_B_8_60 (@span_join (Z_B 8) 12 72 1645 h_B_8_72 (@span_join (Z_B 8) 12 84 1633 h_B_8_84 (@span_join (Z_B 8) 12 96 1621 h_B_8_96 (@span_join (Z_B 8) 12 108 1609 h_B_8_108 (@span_join (Z_B 8) 12 120 1597 h_B_8_120 (@span_join (Z_B 8) 12 132 1585 h_B_8_132 (@span_join (Z_B 8) 12 144 1573 h_B_8_144 (@span_join (Z_B 8) 12 156 1561 h_B_8_156 (@span_join (Z_B 8) 12 168 1549 h_B_8_168 (@span_join (Z_B 8) 12 180 1537 h_B_8_180 (@span_join (Z_B 8) 12 192 1525 h_B_8_192 (@span_join (Z_B 8) 12 204 1513 h_B_8_204 (@span_join (Z_B 8) 12 216 1501 h_B_8_216 (@span_join (Z_B 8) 12 228 1489 h_B_8_228 (@span_join (Z_B 8) 12 240 1477 h_B_8_240 (@span_join (Z_B 8) 12 252 1465 h_B_8_252 (@span_join (Z_B 8) 12 264 1453 h_B_8_264 (@span_join (Z_B 8) 12 276 1441 h_B_8_276 (@span_join (Z_B 8) 12 288 1429 h_B_8_288 (@span_join (Z_B 8) 12 300 1417 h_B_8_300 (@span_join (Z_B 8) 12 312 1405 h_B_8_312 (@span_join (Z_B 8) 12 324 1393 h_B_8_324 (@span_join (Z_B 8) 12 336 1381 h_B_8_336 (@span_join (Z_B 8) 12 348 1369 h_B_8_348 (@span_join (Z_B 8) 12 360 1357 h_B_8_360 (@span_join (Z_B 8) 12 372 1345 h_B_8_372 (@span_join (Z_B 8) 12 384 1333 h_B_8_384 (@span_join (Z_B 8) 12 396 1321 h_B_8_396 (@span_join (Z_B 8) 12 408 1309 h_B_8_408 (@span_join (Z_B 8) 12 420 1297 h_B_8_420 (@span_join (Z_B 8) 12 432 1285 h_B_8_432 (@span_join (Z_B 8) 12 444 1273 h_B_8_444 (@span_join (Z_B 8) 12 456 1261 h_B_8_456 (@span_join (Z_B 8) 12 468 1249 h_B_8_468 (@span_join (Z_B 8) 12 480 1237 h_B_8_480 (@span_join (Z_B 8) 12 492 1225 h_B_8_492 (@span_join (Z_B 8) 12 504 1213 h_B_8_504 (@span_join (Z_B 8) 12 516 1201 h_B_8_516 (@span_join (Z_B 8) 12 528 1189 h_B_8_528 (@span_join (Z_B 8) 12 540 1177 h_B_8_540 (@span_join (Z_B 8) 12 552 1165 h_B_8_552 (@span_join (Z_B 8) 12 564 1153 h_B_8_564 (@span_join (Z_B 8) 12 576 1141 h_B_8_576 (@span_join (Z_B 8) 12 588 1129 h_B_8_588 (@span_join (Z_B 8) 12 600 1117 h_B_8_600 (@span_join (Z_B 8) 12 612 1105 h_B_8_612 (@span_join (Z_B 8) 12 624 1093 h_B_8_624 (@span_join (Z_B 8) 12 636 1081 h_B_8_636 (@span_join (Z_B 8) 12 648 1069 h_B_8_648 (@span_join (Z_B 8) 12 660 1057 h_B_8_660 (@span_join (Z_B 8) 12 672 1045 h_B_8_672 (@span_join (Z_B 8) 12 684 1033 h_B_8_684 (@span_join (Z_B 8) 12 696 1021 h_B_8_696 (@span_join (Z_B 8) 12 708 1009 h_B_8_708 (@span_join (Z_B 8) 12 720 997 h_B_8_720 (@span_join (Z_B 8) 12 732 985 h_B_8_732 (@span_join (Z_B 8) 12 744 973 h_B_8_744 (@span_join (Z_B 8) 12 756 961 h_B_8_756 (@span_join (Z_B 8) 12 768 949 h_B_8_768 (@span_join (Z_B 8) 12 780 937 h_B_8_780 (@span_join (Z_B 8) 12 792 925 h_B_8_792 (@span_join (Z_B 8) 12 804 913 h_B_8_804 (@span_join (Z_B 8) 12 816 901 h_B_8_816 (@span_join (Z_B 8) 12 828 889 h_B_8_828 (@span_join (Z_B 8) 12 840 877 h_B_8_840 (@span_join (Z_B 8) 12 852 865 h_B_8_852 (@span_join (Z_B 8) 12 864 853 h_B_8_864 (@span_join (Z_B 8) 12 876 841 h_B_8_876 (@span_join (Z_B 8) 12 888 829 h_B_8_888 (@span_join (Z_B 8) 12 900 817 h_B_8_900 (@span_join (Z_B 8) 12 912 805 h_B_8_912 (@span_join (Z_B 8) 12 924 793 h_B_8_924 (@span_join (Z_B 8) 12 936 781 h_B_8_936 (@span_join (Z_B 8) 12 948 769 h_B_8_948 (@span_join (Z_B 8) 12 960 757 h_B_8_960 (@span_join (Z_B 8) 12 972 745 h_B_8_972 (@span_join (Z_B 8) 12 984 733 h_B_8_984 (@span_join (Z_B 8) 12 996 721 h_B_8_996 (@span_join (Z_B 8) 12 1008 709 h_B_8_1008 (@span_join (Z_B 8) 12 1020 697 h_B_8_1020 (@span_join (Z_B 8) 12 1032 685 h_B_8_1032 (@span_join (Z_B 8) 12 1044 673 h_B_8_1044 (@span_join (Z_B 8) 12 1056 661 h_B_8_1056 (@span_join (Z_B 8) 12 1068 649 h_B_8_1068 (@span_join (Z_B 8) 12 1080 637 h_B_8_1080 (@span_join (Z_B 8) 12 1092 625 h_B_8_1092 (@span_join (Z_B 8) 12 1104 613 h_B_8_1104 (@span_join (Z_B 8) 12 1116 601 h_B_8_1116 (@span_join (Z_B 8) 12 1128 589 h_B_8_1128 (@span_join (Z_B 8) 12 1140 577 h_B_8_1140 (@span_join (Z_B 8) 12 1152 565 h_B_8_1152 (@span_join (Z_B 8) 12 1164 553 h_B_8_1164 (@span_join (Z_B 8) 12 1176 541 h_B_8_1176 (@span_join (Z_B 8) 12 1188 529 h_B_8_1188 (@span_join (Z_B 8) 12 1200 517 h_B_8_1200 (@span_join (Z_B 8) 12 1212 505 h_B_8_1212 (@span_join (Z_B 8) 12 1224 493 h_B_8_1224 (@span_join (Z_B 8) 12 1236 481 h_B_8_1236 (@span_join (Z_B 8) 12 1248 469 h_B_8_1248 (@span_join (Z_B 8) 12 1260 457 h_B_8_1260 (@span_join (Z_B 8) 12 1272 445 h_B_8_1272 (@span_join (Z_B 8) 12 1284 433 h_B_8_1284 (@span_join (Z_B 8) 12 1296 421 h_B_8_1296 (@span_join (Z_B 8) 12 1308 409 h_B_8_1308 (@span_join (Z_B 8) 12 1320 397 h_B_8_1320 (@span_join (Z_B 8) 12 1332 385 h_B_8_1332 (@span_join (Z_B 8) 12 1344 373 h_B_8_1344 (@span_join (Z_B 8) 12 1356 361 h_B_8_1356 (@span_join (Z_B 8) 12 1368 349 h_B_8_1368 (@span_join (Z_B 8) 12 1380 337 h_B_8_1380 (@span_join (Z_B 8) 12 1392 325 h_B_8_1392 (@span_join (Z_B 8) 12 1404 313 h_B_8_1404 (@span_join (Z_B 8) 12 1416 301 h_B_8_1416 (@span_join (Z_B 8) 12 1428 289 h_B_8_1428 (@span_join (Z_B 8) 12 1440 277 h_B_8_1440 (@span_join (Z_B 8) 12 1452 265 h_B_8_1452 (@span_join (Z_B 8) 12 1464 253 h_B_8_1464 (@span_join (Z_B 8) 12 1476 241 h_B_8_1476 (@span_join (Z_B 8) 12 1488 229 h_B_8_1488 (@span_join (Z_B 8) 12 1500 217 h_B_8_1500 (@span_join (Z_B 8) 12 1512 205 h_B_8_1512 (@span_join (Z_B 8) 12 1524 193 h_B_8_1524 (@span_join (Z_B 8) 12 1536 181 h_B_8_1536 (@span_join (Z_B 8) 12 1548 169 h_B_8_1548 (@span_join (Z_B 8) 12 1560 157 h_B_8_1560 (@span_join (Z_B 8) 12 1572 145 h_B_8_1572 (@span_join (Z_B 8) 12 1584 133 h_B_8_1584 (@span_join (Z_B 8) 12 1596 121 h_B_8_1596 (@span_join (Z_B 8) 12 1608 109 h_B_8_1608 (@span_join (Z_B 8) 12 1620 97 h_B_8_1620 (@span_join (Z_B 8) 12 1632 85 h_B_8_1632 (@span_join (Z_B 8) 12 1644 73 h_B_8_1644 (@span_join (Z_B 8) 12 1656 61 h_B_8_1656 (@span_join (Z_B 8) 12 1668 49 h_B_8_1668 (@span_join (Z_B 8) 12 1680 37 h_B_8_1680 (@span_join (Z_B 8) 12 1692 25 h_B_8_1692 (@span_join (Z_B 8) 12 1704 13 h_B_8_1704 (@span_join (Z_B 8) 12 1716 1 h_B_8_1716 h_B_8_1728))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_9_0 : span (Z_B 9) 12 0 = true := by decide +kernel
theorem h_B_9_12 : span (Z_B 9) 12 12 = true := by decide +kernel
theorem h_B_9_24 : span (Z_B 9) 12 24 = true := by decide +kernel
theorem h_B_9_36 : span (Z_B 9) 12 36 = true := by decide +kernel
theorem h_B_9_48 : span (Z_B 9) 12 48 = true := by decide +kernel
theorem h_B_9_60 : span (Z_B 9) 11 60 = true := by decide +kernel
theorem z_B_9 : span (Z_B 9) 71 0 = true := (@span_join (Z_B 9) 12 0 59 h_B_9_0 (@span_join (Z_B 9) 12 12 47 h_B_9_12 (@span_join (Z_B 9) 12 24 35 h_B_9_24 (@span_join (Z_B 9) 12 36 23 h_B_9_36 (@span_join (Z_B 9) 12 48 11 h_B_9_48 h_B_9_60)))))
theorem h_B_10_0 : span (Z_B 10) 1 0 = true := by decide +kernel
theorem z_B_10 : span (Z_B 10) 1 0 = true := h_B_10_0
theorem base_B : ∀ s : ℕ, HasCircuitSize 7 f_B s → 11 ≤ s := by
  refine prove_base 7 109 10 f_B rows_B xs_B pool_B NN_B HT_B PT_B
    ⟨fun i => (2 : ℕ).testBit i.val, fun i => (6 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_B_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_9 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_10 i (Nat.zero_le i) hi
    )

end Leaf927

def tableFn (a : Nat) (x : Fin 7 → Bool) : Bool := a.testBit (tableIndex x)

def assignment (a : Nat) (i : Fin 7) : Bool := a.testBit i.val

lemma vectorSix (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i
  fin_cases i <;> rfl

lemma equalSix {f g : BFn 7}
    (h : ∀ a b c d e v w : Bool, f ![a, b, c, d, e, v, w] = g ![a, b, c, d, e, v, w]) : f = g := by
  funext x
  rw [vectorSix x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

lemma lo_0 (t : Nat) (h : HasCircuitSize 7 (tableFn 317524098861467476083601808129788004544) t) : 11 ≤ t := by
  let r : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
  have eq : (fun x : Fin 7 → Bool => tableFn 317524098861467476083601808129788004544 (x ∘ r)) = (fun x : Fin 7 → Bool => (317524098861467476083601808129788004544 : ℕ).testBit (tableIndex x)) := by decide +kernel
  have mapped := yn r (tableFn 317524098861467476083601808129788004544) t h
  rw [eq] at mapped
  exact Leaf927.base_B t mapped

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [3, 0]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.and, [14, 16]⟩], 17⟩

lemma upper : HasCircuitSize 7 (tableFn 317524098861467476083601808129788004544) 11 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 7 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 317524098861467476083601808129788004544) :=
    equalSix (by decide)
  exact congrFun eq

end PEqualNP.Outside.L_meta_115155

open PEqualNP.Outside.L_meta_115155 in
theorem PEqualNP.Outside.L_meta_115155 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524098861467476083601808129788004544 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524098861467476083601808129788004544 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  have h6 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tableFn 317524098861467476083601808129788004544) s := h
  have size : 11 ≤ s := lo_0 s h6
  have eq : (fun x : Fin 7 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 317524098861467476083601808129788004544) :=
    equalSix (by decide)
  refine ⟨witnessCirc, ?_, Nat.le_trans (by decide) size, fun x => congrFun eq x⟩
  intro gate member
  simp only [witnessCirc, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Set.mem_insert_iff]
