exec(open('check.py').read().split('space={9,10,13,32}')[0])
lib.review_marks.argtypes=[C.POINTER(U),C.POINTER(D),N,C.POINTER(U),C.POINTER(D),N,D,C.POINTER(B),C.POINTER(B),C.POINTER(N)];lib.review_marks.restype=N
for trial in range(5000):
 a=[];b=[];ma=[];mb=[]
 for group in range(rng.randrange(15)):
  x=[rng.randrange(4) for _ in range(rng.randrange(6))];y=[rng.randrange(4) for _ in range(rng.randrange(6))]
  a+=x;b+=y;ma += [1]*len(x);mb += [1]*len(y)
  if rng.randrange(4):
   anchor=rng.randrange(4);a.append(anchor);b.append(anchor);ma.append(0);mb.append(0)
 n=len(a);m=len(b);meta={i:rng.choice([-1,0,4,200]) for i in range(4)}
 for ind in (0,1):
  after=(B*(n+m))();out=(N*(4*(n+m+1)))()
  k=lib.review_marks((U*n)(*a),(D*n)(*(meta[x] for x in a)),n,(U*m)(*b),(D*m)(*(meta[x] for x in b)),m,ind,(B*(n+m))(*(ma+mb)),after,out)
  s=[tuple(out[4*i:4*i+4]) for i in range(k)];aa=list(after[:n]);bb=list(after[n:])
  assert bb==mb
  assert sum(aa)==sum(ma)
  assert [x for x,f in zip(a,aa) if not f]==[x for x,f in zip(b,bb) if not f]
  assert all(bool(aa[i])==any(j<=i<j+c for j,_,c,_ in s) for i in range(n))
  assert all(bool(bb[i])==any(j<=i<j+c for _,j,_,c in s) for i in range(m))
  p=q=0;replayed=[]
  for idx,(i,j,c,d) in enumerate(s):
   assert p<=i and q<=j and i-p==j-q and (idx==0 or p<i) and c+d>0
   replayed+=a[p:i]+b[j:j+d];p=i+c;q=j+d
  replayed+=a[p:]
  assert p<=n and q<=m and n-p==m-q and replayed==b
print('10000 arbitrary valid-mask compaction/build calls: all proposed contracts pass')
