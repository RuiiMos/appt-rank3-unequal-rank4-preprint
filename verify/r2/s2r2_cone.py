from fractions import Fraction as F
# All quantities stored as int*N^degree. s and t increments exact.
N=3000000;N2=N*N;h=6000;cells=active=0
for m in range(340*N//1000,500*N//1000,h):
 for n in range(0,140*N//1000,h):
    sn=3*N//2-(n+h)*34//1000
    lo=sn*sn//3-(n+h)**2//2-sn*(m+h);hi=3*N2//4-n*n//2-3*N*m//2
    u=sn//3-817*(n+h)//1000;w=N//2+817*(n+h)//1000
    xp=u*u;xn=u*m
    hi=max(0,hi);lo=max(0,lo);assert sn%3==0 and 0<=lo<=hi
    for t in range(0,90*N//1000,h):
        cells+=1;d=N2-sn*sn//3-m*m-n*n-t*t;b3=6*d*d-2*lo*lo
        if d<=0 or b3<0:continue
        active+=1;z=w*(t+h)
        assert xp-z>hi//3+1 and xn>z
        c9=min(18*(xp-z)**2-12*hi*xp+lo*lo,18*(xn-z)**2+12*lo*xn+lo*lo)
        assert c9>0 and 3*b3*10<c9 and 3*b3*N2*5<4*c9*d,(m,n,t,3*b3/c9,3*b3*N2/c9/d)
print(cells,active)


# Exact LDL checks for the alternative negative-column cases and rank-four upper bound.
def pd(cut,L,n,part):
    p=max(n,max(part));u=[F(int(j<n)) for j in range(p)]
    M=[[ (L-u[i]/2 if i==j else 0)+(F(1,2)-L/cut**2)*u[i]*u[j]-sum(int(max(i,j)<r) for r in part)/(4*L) for j in range(p)] for i in range(p)]
    for i in range(p):
        assert M[i][i]>0,(part,i)
        for j in range(i+1,p):
            for k in range(i+1,p):M[j][k]-=M[j][i]*M[i][k]/M[i][i]
for p in [[2,1],[1,1,1]]:pd(F('1.480'),F('1.733'),3,p)
def partitions(n,h):
    if n==0:yield []
    for i in range(1,min(h,n)+1):
        for p in partitions(n-i,i):yield [i]+p
for p in partitions(6,6):pd(F('1.690'),F('2.45'),4,p)
assert F('1.733')**2>3 and F('2.45')**2>6
# exact APPT comparisons, t^3+2t^2-8t+4=0, L=1/t.
poly=lambda L:4*L**3-8*L**2+2*L+1
assert poly(F('1.585043243313016'))<0<poly(F('1.585043243313017'))
assert F('0.630897613815144')*F('1.585043243313017')<1<F('0.630897613815146')*F('1.585043243313016')
assert F('1.04')**2+2<(2*F('1.48')-F('1.04'))**2
assert 2*F('1.04')**2<F('1.48')**2
assert 3*F('.817')**2>2
assert F('.04')*F('.817')/(1-F('.04')/3)<F('.034')
assert F('.71')*F('.14')**2>F('.135')**2/4+F('.0544')*F('.14')
assert F('.135')**2/4+F('.0544')**2/(4*F('.71'))<F('.09')**2
assert F('.16')*(F('.135')-F('.16'))+F('.0544')**2/(4*F('.71'))<0
assert F('2.6')-(F('.615')**2+F('.615')*F('.09'))*F('.8')>F('2.1')
assert F('2.16')*F('.034')<F('.074')
assert F('.074')**2/6<F('.031')**2 and F('.074')**2/F('.8')<F('.0069')
assert F('.5')+F('.817')*F('.074')<F('.561') and F('1.497')/3-F('.817')*F('.074')>F('.438')
assert 6-2*(1+F('.468'))/F('.561')<F('.77') and (2*F('.561')-F('.84'))/F('.5')<F('.77')
assert F('.23')/F('1.366')>F('.16')
assert (F('.438')**2-F('.561')*F('.031'))**2*33>1
assert 33*F('.0069')**2<F('.0016') and 33*F('.0069')<F('.228')
assert 2*F('.66')-(F('.561')**2+F('.561')*F('.031'))*F('.228')>F('1.24')
for l,x,U in [(F('.1'),F('.1'),F('2.1')),(F('.0016'),F('.001'),F('1.11'))]:
    assert 5*x-F(5,4)*x*x-x**3/16>2*l and (U-1)**2>12*(1-(1-x/2)**2)
print('LDL_and_cone_and_K4_ok')
