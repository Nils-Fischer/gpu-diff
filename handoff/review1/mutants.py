exec(open('check.py').read().split('space={9,10,13,32}')[0])
def mutant_indent(xs):
 xs=[x for x in xs if x not in (10,13)]
 k=0
 while k<len(xs) and xs[k]==32:
  k+=1
  if k>=200:return 200
 if k==len(xs):return -1
 if xs[k]!=9:return k
 col=min(k+8-k%8,200)
 if col==200:return 200
 if k+1<len(xs) and xs[k+1] not in (9,32):return col
 return -1
for n in range(221):
 assert mutant_indent([32]*n)==(-1 if n<200 else 200)
 for h in range(256):
  if h in (9,10,13,32):continue
  for tail in ([],[9,9,88],[10,13,32,88]):
   assert mutant_indent([32]*n+[h]+tail)==min(n,200)
   assert mutant_indent([32]*n+[9,h]+tail)==min(n+8-n%8,200)
 for c in (10,13):
  for tail in ([],[9,9,88],[10,32,13,9,88]):assert mutant_indent([32]*n+[c]+tail)==mutant_indent([32]*n+tail)
print('mixed whitespace mutant: all sampled original indent claims pass')
for xs in ([9,9,88],[9,32,88],[9]+[32]*192):print('input',xs if len(xs)<10 else '[TAB]+192 spaces','mutant',mutant_indent(xs),'C',indent(xs))
# Marking recursion with the same correct boundary trimming, a size-decreasing
# split guard, and depth fuel. Only the split policy is wrong.
def arbitrary_compare(a,b,total):
 def go(oa,la,ob,lb,fuel):
  while oa<la and ob<lb and a[oa]==b[ob]:oa+=1;ob+=1
  while oa<la and ob<lb and a[la-1]==b[lb-1]:la-=1;lb-=1
  if oa==la or ob==lb:return (la-oa)+(lb-ob)
  if not fuel:return (la-oa)+(lb-ob)
  if la-oa==1 or lb-ob==1:pa,pb=oa+1,ob
  elif total==4:pa,pb=oa+1,lb
  else:pa,pb=oa+1,ob+1
  assert oa<=pa<=la and ob<=pb<=lb and oa+ob<pa+pb<la+lb
  return go(oa,pa,ob,pb,fuel-1)+go(pa,la,pb,lb,fuel-1)
 return go(0,len(a),0,len(b),len(a)+len(b))
a=(0,1);b=(1,0)
print('bounded progressive splitter:',arbitrary_compare(a,b,4),arbitrary_compare((2,)+a,(2,)+b,6),arbitrary_compare(a+(2,),b+(2,),6),'(base, shared head, shared tail)')
