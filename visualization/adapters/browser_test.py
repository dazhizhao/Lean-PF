"""Exercise the real offline file in Chromium and cross-check against the captured export."""
from pathlib import Path
from playwright.sync_api import sync_playwright
import json, sys

html, source, captures=map(Path,sys.argv[1:])
captures.mkdir(exist_ok=True)
graph=json.loads((source/'verification/proof_graph.json').read_text())
nodes={n['id']:n for n in graph['nodes']}
direct={k:[] for k in nodes}
users={k:[] for k in nodes}
for e in graph['edges']:
    direct[e['source']].append(e['target'])
    users[e['target']].append(e['source'])
errors=[]
with sync_playwright() as p:
    browser=p.chromium.launch(args=['--enable-unsafe-swiftshader'])
    for w,h in [(1440,900),(1920,1080),(390,844)]:
        mobile=w<500
        page=browser.new_page(viewport=dict(width=w,height=h),has_touch=mobile,is_mobile=mobile)
        page.context.set_offline(True)
        page.set_default_timeout(12000)
        page.on('console',lambda m:errors.append(m.text) if m.type=='error' else None)
        page.on('pageerror',lambda e:errors.append(str(e)))
        page.on('request',lambda r:errors.append(r.url) if r.url.startswith('http') else None)
        page.goto(html.resolve().as_uri())
        page.wait_for_selector('#loading',state='hidden')
        def view(s):return page.evaluate('()=>window.__ATLAS_QA__.'+s)
        def wait():page.wait_for_timeout(450)
        def snap(name):
            wait()
            page.screenshot(path=str(captures/f'{w}-{name}.png'))
        def search(q):
            page.fill('#searchInput',q)
            page.press('#searchInput','Enter')
        for layout in ('dendrite','protein-fibers'):
            page.select_option('#layout',layout)
            page.wait_for_selector('#loading',state='hidden')
            snap(layout)
            boxes=page.locator('.label-text:visible').evaluate_all('''els=>els.map(e=>{
              const r=e.getBoundingClientRect(),s=getComputedStyle(e);
              return [r.left,r.top,r.right,r.bottom,s.fontSize,s.fontWeight,e.textContent];
            })''')
            if mobile:
                assert not boxes
            else:
                assert len(boxes)==len(view('getData().labels'))
                print(layout,w,len(boxes),set(q[4] for q in boxes),flush=True)
                assert len(set(q[4] for q in boxes))==1 and {q[5] for q in boxes}=={'400'}
                assert float(boxes[0][4][:-2])>=(18 if w>=1700 else 16)
                for i,(x,y,r,b,*_) in enumerate(boxes):
                    assert 0<x<r<w and 0<y<b<h
                    assert all(r<=a or x>=c or b<=t or y>=d for a,t,c,d,*_ in boxes[:i])
            for concept in ['Griffith Limit','Discrete Reconstruction','Variational Relaxation','Cantor Contribution']:
                page.fill('#searchInput',concept)
                assert concept in page.locator('.result').first.inner_text()
            page.fill('#searchInput','')
        page.select_option('#layout','dendrite')
        page.wait_for_selector('#loading',state='hidden')
        wait()
        assert not errors,errors
        assert page.evaluate('document.body.scrollWidth<=innerWidth && !document.querySelector("#error").textContent')
        assert view('getRenderInfo().triangles')>0
        assert view('getData().layout')=='dendrite'
        print(w,h,'rendered',view('getRenderInfo()'),flush=True)
        camera=view('getCamera()')
        if mobile:
            cd=page.context.new_cdp_session(page)
            def touch(kind,points):
                cd.send('Input.dispatchTouchEvent',dict(type=kind,touchPoints=[dict(x=x,y=y,id=i) for i,(x,y) in enumerate(points)]))
            touch('touchStart',[(168,360)])
            for x in range(170,270,15):touch('touchMove',[(x,367)])
            touch('touchEnd',[]);wait()
            assert view('getCamera()')!=camera
            page.tap('#resetView');wait()
            touch('touchStart',[(150,380),(220,380)])
            for x in range(10,65,10):touch('touchMove',[(150-x,380),(220+x,380)])
            touch('touchEnd',[]);wait()
            assert abs(view('getCamera()')[2]-camera[2])>0.1
            page.tap('#resetView')
            search('joint_slope_iff')
            assert view('getOverlay().id').endswith('.joint_slope_iff')
            snap('touch')
        if w==1440:
            def drag(button):
                page.mouse.move(720,460);page.mouse.down(button=button)
                page.mouse.move(883,407,steps=9);page.mouse.up(button=button);wait()
            for button in ['left','right']:
                drag(button)
                assert view('getCamera()')!=camera
                page.click('#resetView');wait()
            page.mouse.move(710,440);page.mouse.wheel(0,-360);wait()
            assert view('getCamera()')[2]<camera[2]
            page.click('#resetView');wait()
            assert all(abs(a-b)<.01 for a,b in zip(camera,view('getCamera()')))
            page.click('#orbitBtn');wait()
            assert view('getCamera()')!=camera
            page.click('#orbitBtn');page.click('#resetView');wait()
            for kind in ['modules','memberships']:
                js="getData()."+kind
                point=view("project(window.__ATLAS_QA__."+js+(".find(m=>m.id==='LeanPF').pos)" if kind=='modules' else ".find(m=>m.name.endsWith('.classification')).points.at(-1))"))
                box=page.locator('#graphShell').bounding_box()
                page.mouse.click(box['x']+point['x'],box['y']+point['y']);wait()
                print(kind,view('getSelected()'),view('getOverlay()'),flush=True)
                assert view('getSelected()')=='LeanPF' if kind=='modules' else view('getOverlay().id').endswith('.classification')
                page.click('#closePanel');wait()
            page.click('#playBtn');wait()
            before=view('getReveal()');wait()
            page.click('#playBtn');after=view('getReveal()')
            assert before<after<view('getData().max_stage')
            wait();assert view('getReveal()')==after
            page.locator('#stageSlider').press('Home');page.click('#stepNext')
            assert view('getReveal()')==1
            page.click('#stepBack');assert view('getReveal()')==0
            page.click('#completeBtn');assert view('getReveal()')==view('getData().max_stage+1')
            page.click('#toggleLabels');assert not page.locator('#labelsLayer').is_visible()
            page.click('#toggleLabels')
            page.select_option('#layout','protein-fibers');page.wait_for_selector('#loading',state='hidden')
            assert view('getData().layout')=='protein-fibers'
            page.select_option('#palette','noctilux');page.wait_for_selector('#loading',state='hidden')
            snap('fibers')
            assert page.evaluate("getComputedStyle(document.body).backgroundColor")=='rgb(0, 0, 0)'
            page.select_option('#palette','phase');page.wait_for_selector('#loading',state='hidden')
            page.select_option('#layout','dendrite');page.wait_for_selector('#loading',state='hidden')
            search('LeanPF.Wu2018.Scale')
            assert view('getSelected()')=='LeanPF.Wu2018.Scale'
            page.click('#closePanel')
            for q in ['prescribed_iff','classification','joint_slope_iff','barenblatt_equivalence_iff','free_profile_impossible','free_rankine_all_sections_impossible','LeanPF.Gamma.Admissible.mk']:
                search(q)
                overlay=view('getOverlay()')
                id=overlay['id']
                n=nodes[id]
                assert (id==q or id.endswith('.'+q)) and n['module']==view('getSelected()')
                assert n['source']+(':'+str(n['line']) if n['line'] else '') in page.inner_text('#detail')
                assert overlay['direct']==len(direct[id])
                for i,items in enumerate([direct[id],users[id]]):
                    assert page.locator('#detail > section').nth(i).locator('button').all_text_contents()==items
                seen={id}; todo=[id]
                while todo:
                    for name in direct[todo.pop()]:
                        if name not in seen:seen.add(name);todo.append(name)
                seen.remove(id)
                if q=='classification':snap('selection')
                page.click('.transitive summary')
                page.wait_for_function('n=>window.__ATLAS_QA__.getOverlay().highlighted===n',arg=len(seen))
                page.locator('.transitive section').wait_for(state='attached')
                assert set(page.locator('.transitive button').all_text_contents())==seen
                print(id,len(direct[id]),len(users[id]),len(seen),flush=True)
                page.click('#closePanel')
            page.click('#aboutBtn');assert 'Apache License' in page.text_content('#credits')
        page.close()
    browser.close()
assert not errors,errors
print('Offline checks passed, no page errors, console errors or network requests.')
