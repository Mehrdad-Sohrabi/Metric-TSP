"""Numerical checks for An Improved Approximation Ratio for Metric TSP via Double-Edge Deletion.
Run with Python 3. No third-party packages are required.
All assertions use exact fractions. The exponential bounds use a rational
Taylor enclosure. Monotonicity, concavity, and the graph arguments are
justified in the paper.
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled.")

def q(x):
    return F(str(x))

def show(label,x):
    with localcontext() as ctx:
        ctx.prec=15
        print(f"{label:50s} {Decimal(x.numerator)/Decimal(x.denominator)}")

def exp_bounds(x):
    """Rational lower and upper bounds for exp(x) for |x| <= 2."""
    assert abs(x)<=2
    if x<0:
        lo,hi=exp_bounds(-x)
        return 1/hi,1/lo
    n=32
    partial=sum(x**k/factorial(k) for k in range(n+1))
    return partial,partial+(x**(n+1)/factorial(n+1))/(1-x/(n+2))

def maxquad(c,b,a):
    assert a<0
    return c-b*b/(4*a)

def polycoefs(values):
    """Recover coefficients of a polynomial of degree below len(values)."""
    n=len(values)
    cols=[[F(x)**k for k in range(n)]+[y] for x,y in enumerate(values)]
    for k in range(n):
        v=cols[k][k]
        cols[k]=[x/v for x in cols[k]]
        for j in range(n):
            if j!=k:
                u=cols[j][k]
                cols[j]=[x-u*y for x,y in zip(cols[j],cols[k])]
    return tuple(row[-1] for row in cols)

eps,rho,d,theta=q('1.00001e-7'),q('.0046'),q('.006'),q('.013')
eta=12*rho
gamma,a,lam=q('.003'),q('.017'),q('.064')
t,p,kap,tau=q('.00025'),q('.115'),q('1.23'),q('.02075')
u=a+gamma
beta=t/(4+2*t)
half=F(1,2)
H=q('2.179e-5')
assert eta==q('.0552') and u==q('.020')
assert (1/rho+half)*eps<H
show('Weighted defect upper bound',(1/rho+half)*eps)
for b in [theta,q('.8')]:
    gap=9*b*(1-b-eta)-8*min(b,theta)*exp_bounds(2*b)[1]
    assert gap>0
    show(f'Exterior credit gap at b={b}',gap)
assert 9*(3+q('.2'))/(1-q('.2')/2)==32
assert min(32*(1+e/4)-9*(3+e) for e in [q('.2'),q(2)])>0
assert 2+q('.2') <= q('2.1')+q('.2')/2
assert 4*rho*3==eta

# Removal and sibling bundles.
rate=(1-rho)*d/(1+d)-rho
W,Nf=q('7.5e-5'),q('1.08e-6')
assert rate>0 and eps/rate<W
assert (eps+rho*H)/(q('.2')-3*rho)<Nf
show('Bound on W',eps/rate)
show('Bound on fast-pair prices',(eps+rho*H)/(q('.2')-3*rho))
assert 1+F(2,58)<q('1.035') and 2+F(4,58)<q('2.07')
assert d*(1+q('1.6')+q('29.1'))<q('.2')
assert q('30.1')*d+(1+2*d)*theta<q('.2')
assert 3*q('.8')>q('2.2') and 2+gamma<3*(1-a/2)
assert (1+d)*gamma<=a-2*d and 1/gamma>=1/a
assert 2*(1+2*d)/(a-2*d)>=2/a
assert (2+q('.2'))/q('.8')<=14*q('.2')
assert q('7.5')+1/a<67 and 2+2/gamma<669
assert 14+5*6+2==46 and max(5/theta,1+2*(1+2*d)/(a-2*d))<406
bmax=max(669+F(406,2),46+2*406,q('2.07')*406+q('1.035')*73,q('1.05')*406)
assert bmax<917
loss=eps+rho+137*H+146*W+406*(32*eps+8*Nf)+1834*H
assert loss<lam
show('Largest common budget coefficient',bmax)
show('Upper bound on lost price',loss)

# Extremal shores and the reference tree.
Lamb=1-(1-a/2)*(1-lam)
assert Lamb==q('.071956')<q('.072')
assert 1-a/2>t and gamma<1-a/2
assert 1+u/2==q('1.01') and 2+u==q('2.02')
assert 2-a-t-(1+gamma)>gamma
assert (a+gamma+3*t)/2==tau/2<q('.01075')
assert (a+gamma+t)/2<=tau/2
assert (half-beta)*(2+t)==1
assert 2*(1-a/2)+1-(a+t)/2>2+t
assert 2*t+a<1-a
assert a+q('1.5')*t+(1+gamma)*(a/2+q('1.5')*t)<q('.03')
retain=1-q('1.5')*a-2*gamma-2*t
assert retain==q('.968')
nonterm=p*(a+gamma+t)/2+((a+q('1.5')*t)*(q('1.5')*a+gamma/2+3*t)+(1+gamma)*(5*t+p*(2*gamma+6*t+(a-gamma)*Lamb)))/retain
assert nonterm<q('.003972')
show('Nonterminal coefficient',nonterm)

# Terminal costs. w = s - 1/2.
Z=1+gamma/2+t
G=1-a/2-gamma
varrho=1-G
assert Z==q('1.00175') and G==q('.9885') and varrho==q('.0115')
assert 1-1/kap+u/2+max(2*gamma,varrho/2+t)<q('.203')
assert (1+exp_bounds(-2*(1-q('.203')))[1])/2<q('.63')
single=q('.63')*Z+gamma+t
assert single<q('.64') and Z-1+a/2+single<q('.87')
assert q('.63')*(2*Z-q('.99'))+2*(gamma+t)<q('.870')
assert 1-gamma/2>q('.99') and 3*(1-a/2)>2*Z
A=lambda w: half+varrho*(w+half)+w*(2*kap*(Z-G*(w+half))+u+gamma-1)
m2=lambda s: Z-G*(1-s)
assert polycoefs([A(F(i)) for i in range(3)])==tuple(map(q,['.50575','.28295','-2.43171']))
assert 1-(gamma+t)/G>q('.996')
assert A(q('.496'))<q('.05') and q('.28295')-2*q('2.43171')*q('.496')<0
assert Z-G*q('.996')<q('.018')
assert q('1.006')*q('.05')+q('.018')+single<q('.71')
assert a/2+gamma+t/2==q('.011625')
assert 2*(kap-1)*G*half>=q('.22')
assert Z-G*half>=q('.506')
assert q('.011625')*q('.506')<q('.006') and q('.22')*q('.506')>=q('.11')
assert half+2*gamma-G/2==q('.01175') and 1+G==q('1.9885')
assert q('.01175')+q('.006')<=q('.018')
corr=lambda w: -varrho*G*(half+w)**2-2*w*G*(half+w)*((u+gamma)/2-t)
two=polycoefs([(w+half+2*gamma)*A(w)+corr(w) for w in map(F,range(4))])
assert all(l<=r for l,r in zip(two,map(q,['.254','.627','-.981','0'])))
two_peak=max(maxquad(q('.254'),q('.627'),-q('.981')),maxquad(q('.272'),q('.517'),-q('.981')))
assert two_peak<q('.40') and 2*Z-2*(1-a/2)<q('.021')
assert 2*q('.40')+q('.021')<q('.87')
show('Two-bundle maximum per bundle',two_peak)
# Tangent to (Z-G(1-s)) exp(-2(s-0.203)) at s=0.7.
s0=q('.7')
assert m2(s0)<G<m2(F(1))
for s in [half,F(1)]:
    fac=m2(s0)+(s-s0)*(G-2*m2(s0))
    assert fac>0
    lo,hi=exp_bounds(-2*(s0-q('.203')))
    assert fac*hi<q('.2923')-q('.156')*(s-half)
    if s==1:
        assert fac*lo>m2(s)*exp_bounds(-2*(s-q('.203')))[1]
def one(w):
    return Z-1+corr(w)+Z*A(w)+m2(w+half)*(half+varrho*(w+half))+w*(q('.2923')-q('.156')*w)
coeff=polycoefs([one(F(i)) for i in range(3)])
assert coeff==tuple(map(q,['.76221125','1.0590269125','-2.6142067425']))
assert all(l<=r for l,r in zip(coeff,map(q,['.7623','1.06','-2.614'])))
peak=max(maxquad(q('.7623'),q('1.06'),-q('2.614')),maxquad(q('.7803'),q('.95'),-q('2.614')))
assert peak<q('.870')
show('One-bundle quadratic maximum',peak)
assert q('.63')*(1+a+gamma/2+2*t)+2*(gamma+t)<q('.870')
assert q('.870')/(1-a/2)<q('.8775')
assert q('.870')/(1-gamma-t)<q('.8729')
assert (gamma+t)/((1-gamma/2)*p)<q('.0284')
assert q('.8729')+q('.0284')==q('.9013')
unmarked=q('.870')/(1-gamma-t)+(gamma+t)/((1-gamma/2)*p)
assert unmarked<q('.901141')
show('Unmarked terminal coefficient',unmarked)
# Exterior-pair flow.
assert 2-q('1.01')-q('.01075')==1-tau
assert 1-tau+q('.02')<1
f=lambda y:(2-y)/(2+y)
U=lambda y:y*y*f(y)
y=q('.278')
slope=2*y*f(y)-4*y*y/(2+y)**2
assert slope>q('.36') and U(y)-slope*y>-q('.042') and U(F(1))>q('.318')
assert (2+y)**3<16<27
assert (1-F(1,3))**2-q('.36')/3-q('.318')>=0
lines=[(q('.36'),-q('.042')),(q('.27'),-q('.0124')),(q('.065'),q('.0944'))]
for (lo,hi),(m,h) in zip([(F(1,3),q('.52')),(q('.52'),F(1))],lines[1:]):
    assert min(min(f(z)*(z-(1+z)**2/8),z*(2-z)/6,q('.36')*z-q('.042')-(q('1.36')*z-q('.432'))**2/q('5.44'))-(m*z+h) for z in (lo,hi))>0
mins=[]
for m,h in lines:
    for g in (F(0),q('.02')):
        theta0=q('.99')*(m-g)
        assert theta0>0
        v=p*(kap*(1-tau)-1)-(theta0*g+q('.99')*h-p*kap)**2/(4*theta0)
        assert v>q('.000016')
        show(f'Flow minimum for slope {m}, g={g}',v)
        mins.append(v)
show('Minimum of all six exterior-pair quadratics',min(mins))
assert min(mins)==F(63551,3960000000)
# Expected saving and the finite-precision margin.
saving=beta*(p*((1-q('.8775'))*(1-q('.072'))-q('.9013')*q('.072'))-q('.003972'))
assert saving>q('1.01e-7')>eps
tv=q('1e-14')+q('1e-13')/2
assert tv<q('1e-13')
net=eps-F(3,2)*q('1e-13')
assert net==q('1.0000085e-7')>q('1e-7')
show('Certificate saving with rounded bounds',saving)
show('Guaranteed saving after sampling error',net)
# Formal proof uses an ordinary, rather than logarithmic, shift.
Hformal=q('0.00002184')
assert (1+rho)*eps/rho < Hformal
assert (eps+rho*Hformal)/(q('0.2')-3*rho)<Nf
formal_loss=eps+rho+1971*Hformal+146*W+406*(32*eps+8*Nf)
assert formal_loss==q('0.063403792993')<lam
assert loss==q('0.063305242993')<lam
show('Lean loss bound',formal_loss)
show('Marked terminal coefficient',q('0.870')/(1-a/2))
assert F(3,2)-q('1e-7')==F(14999999,10000000)
def max_on(c,b,a,left,right):
    assert left<=right and a<0
    w=max(left,min(right,-b/(2*a)))
    return (c+b*w+a*w*w,w)
join=q('0.018')/q('0.11')
assert join==F(9,55)
for desc,(c,b,a0) in [('exact coefficients',coeff),('rounded coefficients',tuple(map(q,['0.7623','1.06','-2.614'])))]:
    v1=max_on(c+q('0.018'),b-q('0.11'),a0,F(0),join)
    v2=max_on(c,b,a0,join,half)
    assert v1[0]<v2[0]<q('0.87')
    show(desc+' first piece',v1[0])
    show(desc+' second piece',v2[0])
    show(desc+' optimizer',v2[1])
    print('    Exact maximum =',v2[0])
    if desc.startswith('rounded'): assert v2[0]==peak
assert nonterm==F(96107636437,24200000000000)
assert beta==F(1,16002)
assert tv==q('6e-14')
show('Net saving above 10^-7',net-q('1e-7'))
print('All numerical checks passed.')
