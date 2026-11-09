# Load only the declarations and helper functions, without rerunning check.py.
exec(open('check.py').read().split('space={9,10,13,32}')[0])
for alpha in (2,3):
 seq=[x for n in range(4) for x in I.product(range(alpha),repeat=n)]
 for a in seq:
  for b in seq:
   for x in range(alpha):
    for ind in (0,1):
     s=diff(a,b,1,ind)
     for name,aa,bb in [('shared_head_existing',(x,)+a,(x,)+b),('shared_tail_existing',a+(x,),b+(x,))]:
      require(name,cost(diff(aa,bb,1,ind))==cost(s),(a,b,x,ind))
for trial in range(1000):
 a=tuple(rng.randrange(4) for _ in range(rng.randrange(25)));b=tuple(rng.randrange(4) for _ in range(rng.randrange(25)))
 ia=[rng.choice([-1,0,8,200]) for _ in a];ib=[rng.choice([-1,0,8,200]) for _ in b]
 for m in (0,1):require('arbitrary_metadata_cost',cost(diff(a,b,m,0,ia,ib))==cost(diff(a,b,m,1,ia,ib)),(a,b,ia,ib,m))
# Check proposed mixed-tab law, and pure block insertion/deletion in all modes.
for k in range(221):
 for _ in range(30):
  t=[rng.choice([9,10,13,32,88,11,12]) for _ in range(rng.randrange(20))]
  require('mixed_tab',indent([32]*k+[9]+t)==indent([32]*(k+8-k%8)+t),(k,t))
for trial in range(1000):
 p=tuple(rng.randrange(4) for _ in range(rng.randrange(10)));q=tuple(rng.randrange(4) for _ in range(rng.randrange(10)));r=tuple(rng.randrange(4) for _ in range(rng.randrange(10)))
 for m in (0,1):
  for ind in (0,1):
   require('one_block_insert',cost(diff(p+q,p+r+q,m,ind))==len(r),(p,q,r,m,ind))
   require('one_block_delete',cost(diff(p+r+q,p+q,m,ind))==len(r),(p,q,r,m,ind))
# A C byte cast shows why the U32 input domain needs an explicit policy.
print('U32 265 byte cast:',indent([265]),'; Spec.is_space(265) is False')
print(json.dumps({'stats':stats,'failures':failures},indent=2))
(P/'extra-results.json').write_text(json.dumps({'stats':stats,'failures':failures},indent=2))
