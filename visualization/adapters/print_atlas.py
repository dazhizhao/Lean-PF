"""Export the upstream SVG via Chromium's vector print backend."""
from pathlib import Path
import sys, os, base64, xml.etree.ElementTree as ET
from playwright.sync_api import sync_playwright
import pymupdf
from PIL import Image
svg, dest = map(Path,sys.argv[1:3])
root=ET.parse(svg).getroot()
w,h=int(root.attrib['width']),int(root.attrib['height'])
font=base64.b64encode((Path(os.environ['FONTS'])/'LiberationSans-Regular.ttf').read_bytes()).decode()
with sync_playwright() as p:
    b=p.chromium.launch()
    page=b.new_page(viewport=dict(width=w,height=h))
    style=f"""@font-face{{font-family:Atlas;src:url(data:font/ttf;base64,{font})}}@page{{size:{w}px {h}px;margin:0}}
    body,svg{{display:block;margin:0}} text{{font-family:Atlas!important;font-weight:400!important}}"""
    page.set_content(f'<style>{style}</style>'+svg.read_text().split('?>')[-1])
    page.evaluate('document.fonts.ready')
    page.pdf(path=str(dest.with_suffix('.pdf')),prefer_css_page_size=True,print_background=True)
    b.close()
pdf=pymupdf.open(dest.with_suffix('.pdf'))
page=pdf[0]
assert all(e.text in page.get_text() for e in root.iter('{http://www.w3.org/2000/svg}text'))
assert len(pdf)==1 and not page.get_images() and page.get_drawings()
assert all(pdf.extract_font(f[0])[3] for f in page.get_fonts()) and page.get_fonts()
assert 'Γ-Convergence' in page.get_text() and '\ufffd' not in page.get_text()
for width,suffix in [(6000,''),(2300,'-preview')]:
    z=width/page.rect.width
    pix=page.get_pixmap(matrix=pymupdf.Matrix(z,z))
    pix.save(str(dest)+suffix+'.png')

    if suffix:
        name=str(dest)+suffix+'.png'
        with Image.open(name) as raster:
            palette=raster.quantize(256,method=Image.Quantize.MEDIANCUT)
        palette.save(name,optimize=True)
