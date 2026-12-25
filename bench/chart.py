#!/usr/bin/env python3
"""Build a self-contained, interactive table of the measured distributions."""
from pathlib import Path
import json

doc = json.loads(Path("baselines_zen5.json").read_text())
rows = [{k: row[k] for k in ("corpus","codec","level","ratio","compressed_bytes","encode_MB_s","decode_MB_s")}
        for row in doc["summary"]]
page = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Zen 5 compression baselines</title>
<style>
*{box-sizing:border-box} body{margin:0;color:var(--foreground,CanvasText);font:13px/1.45 var(--font-sans,system-ui);font-variant-numeric:tabular-nums}
:root{color-scheme:light dark}header,nav{display:flex;align-items:center;gap:8px;flex-wrap:wrap}
header{justify-content:space-between;margin:0 0 14px}nav{gap:4px}
button{color:inherit;background:transparent;border:1px solid var(--border,#9997);font:inherit;
border-radius:7px;cursor:pointer;padding:5px 9px}button[aria-pressed=true]{background:var(--secondary,#80808024);font-weight:600}
small,footer,aside{color:var(--muted-foreground,GrayText);font-size:12px}
.row{display:grid;grid-template-columns:94px 1.1fr 1.6fr 1.6fr;gap:13px;align-items:center;
height:36px;border-bottom:1px solid var(--border,#9994)}
.row .cell{position:relative;text-align:right;isolation:isolate;padding:1px 5px}
.bar{position:absolute;left:0;top:0;height:100%;border-radius:3px;opacity:.24;z-index:-1;background:var(--ink)}
.name{display:flex;justify-content:space-between;align-items:center;font-weight:550}
.name b{font:500 12px var(--font-mono,monospace);padding-left:5px}
.head{font-weight:600;color:var(--muted-foreground,GrayText);font-size:12px}
.head>div:not(:first-child){text-align:right;padding-right:4px}
article{outline-offset:1px}article:is(:hover,:focus){background:var(--secondary,#80808010)}
article.misa77{--ink:var(--chart-1,#348acb)}article.zstd{--ink:var(--chart-2,#16956d)}article.lz4{--ink:var(--chart-3,#cc8725)}
article .name:before{content:"";width:6px;flex:0 0 6px;height:6px;background:var(--ink);border-radius:50%;margin-right:6px}
article .name span{margin-right:auto}footer{margin-top:12px}aside{min-height:44px;margin-top:8px}strong{font-weight:600}
@media(max-width:520px){.row{grid-template-columns:72px 1fr 1.25fr 1.25fr;gap:3px;height:33px}.cell,body{font-size:11.5px}
.row .cell{padding:1px 2px}.name b,.head{font-size:11px}aside{min-height:70px}}
</style></head>
<body>
<header><div><strong>Ryzen 9 9955HX</strong><br><small>WSL2 · CPU 0 · single thread</small></div>
<nav aria-label="Corpus"><button id="silesia">Silesia</button><button id="holdout_sealed">Sealed holdout</button></nav>
</header>
<div class="row head"><div>Codec · level</div><div>Ratio</div><div>Encode</div><div>Decode</div></div>
<main id="body"></main>
<aside id="detail" aria-live="polite"></aside>
<footer>Median MB/s of original bytes. Bars use a separate linear scale for each column. Ratio is original size divided by encoded size. Select a row for the full range and IQR.</footer>
<script>
const data=DATA;
function draw(id) {
  const rows=data.filter(x=>x.corpus===id);
  const metrics=[x=>x.ratio,x=>x.encode_MB_s.median,x=>x.decode_MB_s.median];
  const maxima=metrics.map(fn=>Math.max(...rows.map(fn)));
  document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-pressed',b.id===id));
  const body=document.querySelector('main');
  body.replaceChildren();
  const detail=document.querySelector('aside');
  detail.textContent=id==='silesia'?'12 files · 211,938,580 bytes':'7 files · 42,565,487 bytes';
  for(const x of rows) {
    const row=document.createElement('article');
    row.className='row '+x.codec;
    row.tabIndex=0;
    row.innerHTML='<div class="name"><span>'+x.codec+'</span><b>'+x.level+'</b></div>'+
      metrics.map((fn,i)=>'<div class="cell"><span class="bar" style="width:'+100*fn(x)/maxima[i]+'%"></span>'+
        fn(x).toFixed(i===0?4:2)+(i===0?'×':'')+'</div>').join('');
    const spread=y=>y.min.toFixed(2)+'–'+y.max.toFixed(2)+' MB/s · IQR '+y.iqr.toFixed(2);
    row.onfocus=row.onmouseenter=row.onclick=()=>{
      detail.textContent=x.codec+' '+x.level+' · '+x.compressed_bytes.toLocaleString('en-US')+
        ' bytes · Encode '+spread(x.encode_MB_s)+' · Decode '+spread(x.decode_MB_s);
    };
    body.append(row);
  }
}
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>draw(b.id));
draw('silesia');
</script></body></html>"""
Path("baselines.html").write_text(page.replace("=DATA;", "="+json.dumps(rows, separators=(",",":"))+";"))
