"""Draw power-mean-growth.svg: the percentage increase of the power mean M_p when the
next whole number n+1 joins the list 1, ..., n, as a function of the exponent p.
Pure Python, no dependencies. Run: python3 make_power_mean_growth.py
"""
import math
import os
def M(p, xs):
    if abs(p) < 1e-12:
        return math.exp(sum(math.log(x) for x in xs)/len(xs))
    return (sum(x**p for x in xs)/len(xs))**(1/p)
def g(n, p):
    return 100*(M(p, range(1, n+2))/M(p, range(1, n+1)) - 1)
W, H = 760, 430
L, R, T, B = 70, 150, 60, 60
x0, x1, y0, y1 = -6, 10, 0, 50
def X(p): return L + (p-x0)/(x1-x0)*(W-L-R)
def Y(v): return T + (1-(v-y0)/(y1-y0))*(H-T-B)
series = [(2, '#257de0', 'adding 3 to 1, 2'), (3, '#f47230', 'adding 4 to 1, 2, 3'), (5, '#00b894', 'adding 6 to 1, …, 5')]
out = []
o = out.append
o(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" font-family="-apple-system, Segoe UI, Helvetica, Arial, sans-serif" role="img" aria-labelledby="t d">')
o('<title id="t">How much one new, larger number raises a power mean</title>')
o('<desc id="d">Percentage increase of the power mean when the next whole number is added to the list 1, 2, ..., n, plotted against the exponent p from -6 to 10, for n = 2, 3 and 5. Every curve rises from near 0 percent toward (n+1)/n - 1. For the list 1, 2 the ordinary average (p = 1) rises 33 percent and the root-mean-square (p = 2) rises 37 percent.</desc>')
o(f'<rect width="{W}" height="{H}" fill="#ffffff"/>')
o(f'<text x="{L}" y="26" font-size="17" font-weight="600" fill="#191919">One more number moves the mean more when the power is higher</text>')
o(f'<text x="{L}" y="46" font-size="13" fill="#666666">Increase of the power mean when the next whole number joins the list, by exponent p</text>')
for v in range(0, 51, 10):
    o(f'<line x1="{L}" x2="{W-R}" y1="{Y(v):.1f}" y2="{Y(v):.1f}" stroke="#e8e8e8" stroke-width="1"/>')
    o(f'<text x="{L-8}" y="{Y(v)+4:.1f}" font-size="12" fill="#666666" text-anchor="end">{v}%</text>')
for p in range(-6, 11, 2):
    o(f'<text x="{X(p):.1f}" y="{H-B+20}" font-size="12" fill="#666666" text-anchor="middle">{p}</text>')
o(f'<text x="{(L+W-R)/2:.1f}" y="{H-14}" font-size="13" fill="#666666" text-anchor="middle">exponent p (negative p favors small values, positive p large ones)</text>')
ends = {}
for n, c, lab in series:
    pts = []
    steps = 320
    for i in range(steps+1):
        p = x0 + (x1-x0)*i/steps
        pts.append(f'{X(p):.1f},{Y(g(n,p)):.1f}')
    o(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{c}" stroke-width="2" stroke-linejoin="round" stroke-linecap="round"/>')
    ends[n] = g(n, x1)
for n, c, lab in series:
    o(f'<text x="{W-R+8}" y="{Y(ends[n])+4:.1f}" font-size="12" fill="#191919">{lab}</text>')
# markers on n=2
for p, name in [(1, 'average'), (2, 'root-mean-square')]:
    v = g(2, p)
    o(f'<circle cx="{X(p):.1f}" cy="{Y(v):.1f}" r="4.5" fill="#257de0" stroke="#ffffff" stroke-width="2"/>')
v1, v2 = g(2,1), g(2,2)
o(f'<text x="{X(1)-10:.1f}" y="{Y(v1)-6:.1f}" font-size="12" fill="#191919" text-anchor="end">average (p = 1): +{v1:.0f}%</text>')
o(f'<text x="{X(2)+12:.1f}" y="{Y(v2)+8:.1f}" font-size="12" fill="#191919">root-mean-square (p = 2): +{v2:.0f}%</text>')
o('</svg>')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'power-mean-growth.svg'), 'w', newline='\n').write('\n'.join(out))
for n,_,_ in series:
    print(n, [round(g(n,p),2) for p in (-6,-2,0,1,2,4,10)], round(ends[n],2))
