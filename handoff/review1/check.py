import ctypes as C
import itertools as I
import random
import json
from pathlib import Path
P=Path(__file__).resolve().parent
lib=C.CDLL(str(P/'libreview.dylib'))
U=C.c_uint64; N=C.c_long; D=C.c_int; B=C.c_uint8
lib.review_diff.argtypes=[C.POINTER(U),C.POINTER(D),N,C.POINTER(U),C.POINTER(D),N,D,D,C.POINTER(N),C.POINTER(B)]
lib.review_diff.restype=N
lib.review_indent.argtypes=[C.POINTER(C.c_uint32),N];lib.review_indent.restype=D
stats={}; failures={}; examples={}
rng=random.Random(50401)
def hit(k):stats[k]=stats.get(k,0)+1
def require(k,ok,case):
 hit(k)
 if not ok and k not in failures:failures[k]=case;print('FAIL',k,case,flush=True)
def diff(a,b,m,ind,ia=None,ib=None,stages=True):
 a=tuple(a);b=tuple(b);n=len(a);q=len(b)
 aa=(U*n)(*a);bb=(U*q)(*b)
 ai=(D*n)(*(ia if ia is not None else [0]*n));bi=(D*q)(*(ib if ib is not None else [0]*q))
 out=(N*(4*(n+q+1)))();marks=(B*(3*(n+q)))()
 k=lib.review_diff(aa,ai,n,bb,bi,q,m,ind,out,marks)
 s=[tuple(out[4*i:4*i+4]) for i in range(k)]
 if stages:
  for stage in range(3):
   ch=tuple(marks[stage*(n+q):(stage+1)*(n+q)])
   projection_a=tuple(x for x,flag in zip(a,ch[:n]) if not flag)
   projection_b=tuple(x for x,flag in zip(b,ch[n:]) if not flag)
   require('stage_alignment',projection_a==projection_b,(a,b,m,ind,stage,ch))
   if stage:
    prev=marks[(stage-1)*(n+q):stage*(n+q)]
    require('compact_count',sum(prev[:n])==sum(ch[:n]) and sum(prev[n:])==sum(ch[n:]),(a,b,m,ind,stage,ch))
  final=marks[2*(n+q):]
  require('build_script_flags',all(bool(final[i])==any(j<=i<j+c for j,_,c,_ in s) for i in range(n)) and all(bool(final[n+i])==any(j<=i<j+c for _,j,_,c in s) for i in range(q)),(a,b,m,ind,s,tuple(final)))
  if tuple(marks[:n+q])!=tuple(marks[2*(n+q):]) and 'slide' not in examples:examples['slide']=(a,b,m,ind,s,tuple(marks))
 at1=at2=0;outids=[];wf=True
 for ix,(i,j,c,d) in enumerate(s):
  wf &= at1<=i and at2<=j and i-at1==j-at2 and (ix==0 or at1<i) and c+d>=1
  outids+=a[at1:i]+b[j:j+d];at1=i+c;at2=j+d
 outids+=a[at1:]
 wf &= at1<=n and at2<=q and n-at1==q-at2
 require('replays',tuple(outids)==b,(a,b,m,ind,s))
 require('well_formed',wf,(a,b,m,ind,s))
 if a==b:require('same_is_empty',s==[],(a,b,m,ind,s))
 if not a and b:require('all_added',s==[(0,0,0,q)],(a,b,m,ind,s))
 if a and not b:require('all_removed',s==[(0,0,n,0)],(a,b,m,ind,s))
 return s

def cost(s):return sum(c+d for _,_,c,d in s)
def optimal(a,b):
 row=list(range(len(b)+1))
 for i,x in enumerate(a):
  new=[i+1]
  for j,y in enumerate(b):new.append(row[j] if x==y else min(row[j+1],new[j])+1)
  row=new
 return row[-1]

def case(a,b,meta=None,heads=False):
 ia=ib=None
 if meta:ia=[meta[x] for x in a];ib=[meta[x] for x in b]
 scripts={}
 for m in (0,1):
  for ind in (0,1):scripts[m,ind]=diff(a,b,m,ind,ia,ib)
  require('indent_keeps_cost',cost(scripts[m,0])==cost(scripts[m,1]),(a,b,m,scripts))
 opt=optimal(a,b)
 for ind in (0,1):require('minimal',cost(scripts[1,ind])==opt,(a,b,ind,scripts[1,ind],opt))
 if heads:
  x=max((*a,*b,0))+1
  for ind in (0,1):
   h=diff((x,)+a,(x,)+b,1,ind,([0]+ia) if ia is not None else None,([0]+ib) if ib is not None else None)
   t=diff(a+(x,),b+(x,),1,ind,(ia+[0]) if ia is not None else None,(ib+[0]) if ib is not None else None)
   require('shared_head',cost(h)==cost(scripts[1,ind]),(a,b,x,ind,h,scripts[1,ind]))
   require('shared_tail',cost(t)==cost(scripts[1,ind]),(a,b,x,ind,t,scripts[1,ind]))
 if scripts[0,0]!=scripts[0,1] and 'indent_moves' not in examples:examples['indent_moves']=(a,b,ia,ib,scripts[0,0],scripts[0,1])
 hit('input_pairs')

def indent(s):return lib.review_indent((C.c_uint32*len(s))(*s),len(s))
space={9,10,13,32}
for n in range(221):
 require('indent_blank',indent([32]*n)==(-1 if n<200 else 200),n)
 for h in range(256):
  if h not in space:
   for tail in ([],[9,10,32,88]):
    require('indent_spaces',indent([32]*n+[h]+tail)==min(n,200),(n,h,tail))
    require('indent_tab',indent([32]*n+[9,h]+tail)==min(n+8-n%8,200),(n,h,tail))
 for c in (10,13):
  for tail in ([],[9],[32],[88],[32,10,9,88]):require('indent_line_end',indent([32]*n+[c]+tail)==indent([32]*n+tail),(n,c,tail))
for alpha,limit in ((2,6),(3,4)):
 seq=[x for n in range(limit+1) for x in I.product(range(alpha),repeat=n)]
 for a in seq:
  for b in seq:case(a,b,heads=True)
 print('exhaustive',alpha,limit,len(seq)**2,'pairs complete',flush=True)
for trial in range(10000):
 alpha=rng.randint(1,12);a=tuple(rng.randrange(alpha) for _ in range(rng.randrange(41)));b=tuple(rng.randrange(alpha) for _ in range(rng.randrange(41)))
 meta={x:rng.choice([-1,0,1,2,4,8,40,199,200]) for x in range(alpha)}
 case(a,b,meta,heads=True)
print('small random complete',flush=True)
# Nonminimal cutoff: large structured inputs with full optimal oracle.
for trial in range(160):
 n=rng.randrange(520,900);m=rng.randrange(520,900)
 if trial%4==0:
  a=tuple(range(n));b=tuple(range(n,n+m))
 elif trial%4==1:
  a=tuple(rng.randrange(300) for _ in range(n));b=tuple(rng.randrange(300) for _ in range(m))
 elif trial%4==2:
  a=tuple(range(n));b=tuple(rng.sample(list(a),min(n,m)))+tuple(range(n,n+max(0,m-n)))
 else:
  a=tuple(rng.randrange(15) for _ in range(n));b=tuple(rng.randrange(15) for _ in range(m))
 meta={x:rng.choice([-1,0,2,8,200]) for x in set(a+b)}
 # Avoid head/tail repeat at this size, but test both modes and compact passes.
 case(a,b,meta,heads=False)
 if trial%20==0:print('large random',trial,flush=True)
print(json.dumps({'stats':stats,'failures':failures,'examples':examples},indent=2),flush=True)
(P/'results.json').write_text(json.dumps({'stats':stats,'failures':failures,'examples':examples},indent=2))
