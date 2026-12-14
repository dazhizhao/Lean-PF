"""Export candidates, then require Lean to check them against the existing theorems."""
import json
import subprocess
from pathlib import Path
import sympy as s

out = Path("output/symbolic")
out.mkdir(parents=True,exist_ok=True)
a,b,E,e,d = s.symbols("a b E e d", real=True)
x,y = s.symbols("x y",real=True)
alpha = 2*d-d**2
values = {
    "square_add": s.expand((a+b)**2),
    "strainEnergy_hasDerivAt": s.diff(E*e**2/2,e),
    "alpha_hasDerivAt": s.factor(alpha.diff(d)),
    "damage_irreversible": s.Max(x,y)
}
assert s.simplify(values['damage_irreversible'].rewrite(s.Abs) - (x+y+s.Abs(y-x))/2)==0
assert s.Max(x,y).subs(y,x+s.Symbol("h",nonnegative=True)) == x+s.Symbol("h",nonnegative=True)

def lean(expr):
    if expr.func is s.Max:
        return "max " + " ".join(map(lean,expr.args))
    if expr.is_Symbol or expr.is_Integer: return str(expr)
    op={s.Add:" + ", s.Mul:" * ",s.Pow:" ^ "}[expr.func]
    return "(" + op.join(map(lean,expr.args)) + ")"

v = {k:lean(expr) for k,expr in values.items()}
text=f"""import LeanPF
open LeanPF
example (a b : ℝ) : (a+b)^2 = {v['square_add']} := by
  rw [square_add]; ring
example (E e : ℝ) : HasDerivAt (strainEnergy E) {v['strainEnergy_hasDerivAt']} e :=
  strainEnergy_hasDerivAt E e
example (d : ℝ) : HasDerivAt α {v['alpha_hasDerivAt']} d := by
  rw [show {v['alpha_hasDerivAt']} = 2 * (1 - d) by ring]
  exact alpha_hasDerivAt d
example (x y : ℝ) : x ≤ {v['damage_irreversible']} := damage_irreversible x y
"""
path=out/'Candidates.lean'
path.write_text(text)
(out/'expressions.tex').write_text("\n".join('\\['+s.latex(e)+'\\]' for e in values.values())+'\n')
(out/'expressions.py').write_text('from sympy import *\n' + ''.join(f'{k} = {s.srepr(e)}\n' for k,e in values.items()))
result = {k:dict(expression=str(e),srepr=s.srepr(e),latex=s.latex(e),lean=v[k],theorem='LeanPF.'+k,domain='real') for k,e in values.items()}
subprocess.run(['lake','env','lean','-DwarningAsError=true',str(path)],check=True)
(out/'results.json').write_text(json.dumps(dict(sympy=s.__version__,checked=True,results=result),indent=2))
print('PASS: four generated Lean examples')
