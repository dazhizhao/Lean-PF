"""Optional independent CPU/x64 differentiation, outside the locked Lean-PF venv.
The root seed is held constant and the load is never differentiated.
"""
from pathlib import Path
import json
import jax
jax.config.update("jax_enable_x64", True)
import jax.numpy as jnp


def evaluate(row,root):
    n,l,u,g=row["N"],row["lam"],row["U"],row["g"]
    x=root['z']
    grid=jnp.linspace(0.,jnp.pi/2,n+1)
    def opening(z):
        y=jnp.sqrt(jnp.sin(grid)**2+z*z*jnp.cos(grid)**2)
        return z*jnp.mean(1/(y[1:]*y[:-1])-1)
    def residual(z,a):
        return l*z+a*opening(z)-u
    tangent=jax.grad(residual,0)
    def solve(a):
        v=jax.lax.stop_gradient(x)
        for _ in range(3):
            v=v-residual(v,a)/tangent(v,a)
        return v
    dz=float(jax.jacfwd(solve)(g))
    reverse=float(jax.grad(solve)(g))
    p=1/tangent(x,g)
    adj=-float(p*jax.grad(residual,1)(x,g))
    assert max(abs(t-root['dg']) for t in (dz,reverse,adj)) < 2e-7
    return dict(N=n,z=x,load=u,Wz_AD=float(jax.grad(opening)(x)),
                dg_forward=dz,dg_reverse=reverse,dg_adjoint=adj,
                dg_implicit=root["dg"],dg_fd=root['fd'],dg_continuum=row['continuum_dg'])


if __name__=='__main__':
    src=json.loads(Path(__file__).with_name("layer.json").read_text())
    rows=[evaluate(r,x) for r in (src["fixed"][1],src["fixed"][2],src["moving"][-2])
          for x in r["roots"]]
    data=dict(jax=jax.__version__,backend=jax.default_backend(),x64=jax.config.x64_enabled,rows=rows)
    Path(__file__).with_suffix(".json").write_text(json.dumps(data,indent=2)+"\n")
    print(rows[-2:])
