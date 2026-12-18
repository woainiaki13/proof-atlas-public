const repo = "https://github.com/woainiaki13/proof-atlas-public";
const raw = "https://raw.githubusercontent.com/woainiaki13/proof-atlas-public/main/";
const source = path => `${repo}/${path.endsWith("/") ? "tree" : "blob"}/main/${path}`;
const projects = [
  {
    id: "gmm", topics: ["ml"], art: "density",
    title: ["Separated spherical Gaussian mixtures", "分离球形高斯混合的参数恢复"],
    area: ["Statistical learning", "统计学习"], status: ["Lean 4.24 · Supplied audit", "Lean 4.24 · 附核验记录"],
    summary: ["A uniform learner recovers weights, centers, and unequal scales from unlabeled samples in an exact-real model.", "在精确实数模型中，从无标签样本恢复混合权重、中心和可不相等的尺度。核验依据为随稿提供的审计记录。"],
    path: "separated_gmm_lean/",
    links: [
      ["paper","Paper","论文",raw+"separated_gmm_lean/paper/separated_spherical_gmm_strict_arithmetic_en.pdf"],
      ["code","Lean proof","Lean 证明","separated_gmm_lean/SeparatedGMM/UniformRecoveryProof.lean"],
      ["book","Audit","核验记录","separated_gmm_lean/BUILD_AUDIT.txt"],
      ["down","ZIP","下载 ZIP",raw+"separated-gmm-public.zip"]
    ]
  },
  {
    id: "erdos-132",topics:["erdos"],art:"circle",
    title:["Distinct distances on a circle with one additional point","圆上点集与额外一点的不同距离"],
    area:["Erdős #132 · Geometry","Erdős #132 · 几何"],status:["Manuscript + Lean lemmas","论文手稿与 Lean 引理"],
    summary:["For sufficiently large m, adding one point off the circle and away from its center gives at least m − 12 distinct distances. Lean covers the counting steps.", "对充分大的 m，圆上 m 个点再加一个不在圆上、也不是圆心的点，至少确定 m − 12 种距离。Lean 覆盖计数步骤。"],
    path:"erdos/132/",
    links:[["paper","Paper","论文",raw+"erdos/132/erdos132_proof.pdf"],["code","Lean lemmas","Lean 引理","erdos/132/RareCount.lean"],["code","LaTeX","LaTeX","erdos/132/erdos132_proof.tex"]]
  },
  {
    id:"erdos-647",topics:["erdos","nt"],art:"sieve",
    title:["A finite interval search for divisor counts","约数计数的有限区间搜索"],
    area:["Erdős #647 · Number theory","Erdős #647 · 数论"],status:["Computation + Lean lemmas","计算结果与 Lean 引理"],
    summary:["No solutions were found in (10²², 10²² + 10¹⁷]. Python runs the enumeration; Lean checks the divisor-pair exclusion rule.", "在 (10²², 10²² + 10¹⁷] 内未发现解。Python 负责区间枚举，Lean 核验约数配对排除规则。"],
    path:"erdos/647/",
    links:[["code","Python","Python","erdos/647/erdos647_interval.py"],["paper","Run log","运行记录","erdos/647/run.txt"],["code","Lean lemmas","Lean 引理","erdos/647/DivisorSieve.lean"]]
  },
  {
    id:"sigma-cut",topics:["nt"],art:"cut",
    title:["Divisor-sum outflow beyond the quadratic range","奇完全数：超平方范围的外流下界"],
    area:["Number theory","数论"],status:["Conditional estimate","条件估计"],
    summary:["A lower bound on logarithmic outflow for a set of prime divisors of a hypothetical odd perfect number. Three supporting lemmas are formalized.", "假设存在奇完全数，估计一组素因子的对数外流下界。三个辅助引理已形式化，渐近估计仍为纸面论证。"],
    path:"number-theory/指数商不受限时的两笔大额输入与超平方范围.md",
    links:[["paper","Manuscript · 中文","中文原稿"],["code","Lean lemmas","Lean 引理","number-theory/OrderOneResidue.lean"],["book","Statement","英文陈述","https://gist.github.com/woainiaki13/6c31f8b26edfb1ea25061f5b071097f3"]]
  },
  {
    id:"squarefree-part",topics:["nt"],art:"lattice",
    title:["The squarefree part of prime powers minus one","素数幂减一的平方自由核下界"],
    area:["Number theory","数论"],status:["Manuscript + Lean lemma","研究稿与 Lean 引理"],
    summary:["An explicit estimate in terms of the odd part of the exponent. The Lean file proves a supporting square criterion for geometric sums.", "用指数的奇部表示平方自由核的显式下界。Lean 文件证明了其中用到的几何和平方判定。"],
    path:"number-theory/由平方自由核计数二次整环中的格.md",
    links:[["paper","Manuscript · 中文","中文原稿"],["code","Lean lemma","Lean 引理","number-theory/OrderOnePell.lean"],["book","Statement","英文陈述","https://gist.github.com/woainiaki13/a505b15d44c00bee861683c86966693d"]]
  },
  {
    id:"goldbach",topics:["erdos","nt"],art:"hex",
    title:["Goldbach verification archive","Goldbach 形式化贡献归档"],
    area:["Proof archive","证明归档"],status:["57 upstream commits","57 次上游提交"],
    summary:["387 Lean files, including the rainbow six-cycle case of Erdős #811. Each task links to its original revision and credits.", "387 个 Lean 文件，包含 Erdős #811 彩虹六边形特例，以及 #66、#840、#1035 等任务。每项均可追溯至上游提交与署名。"],
    path:"goldbach/",keywords:"66 811 840 1035 Vizing lonely runner twin primes",
    links:[["book","Task index","任务目录"],["code","Lean sources","Lean 源码","goldbach/lean/Conjectures/"],["code","#811","#811","goldbach/lean/Conjectures/Erdos/P811V2.lean"]]
  },
  {
    id:"u4",topics:["nt"],art:"wave",
    title:["U4 · Finite sieve lemmas","U4 · 有限筛法引理"],
    area:["Number theory","数论"],status:["Lean 4.36 · 42 theorems","Lean 4.36 · 42 个定理声明"],
    summary:["Finite estimates for character sums, matching, energy, and capacity. The unrestricted sieve problem remains open in these notes.", "关于字符和、匹配、能量与容量的有限估计。这些引理尚未解决无限制的筛法问题。"],
    path:"number-theory/U4-2026-12-18/",
    links:[["book","Reading guide","阅读指南"],["code","Lean sources","Lean 源码","number-theory/U4-2026-12-18/U4MissingClass.lean"]]
  }
];

const green="currentColor", rust="var(--spot)";
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const point=([x,y])=>`${x.toFixed(2)},${y.toFixed(2)}`;
const line=(points,color=green,width=1,attrs="")=>
  `<path d="M${points.map(point).join(" L")}" stroke="${color}" stroke-width="${width}" ${attrs}/>`;
const dot=([x,y],r=3,c=rust)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}"/>`;
const gaussian=(x,y,a,b,s)=>Math.exp(-((x-a)**2+(y-b)**2)/(2*s*s));
// Precompute a density mesh. Draw opaque strips from back to front to hide occluded lines.
const peaks=[[-1.34,.13,.78,162,"₁"],[1.28,-.86,.71,126,"₂"],[1.22,1.39,.57,72,"₃"]];
const height=(x,y)=>peaks.reduce((v,[a,b,s,h])=>v+h*gaussian(x,y,a,b,s),0);
const mesh=seq(45,j=>seq(121,i=>{
  const x=6.4*(i/120-.5), y=5*(j/44-.5);
  return [x,y,height(x,y)];
}));
const canvas=document.getElementById("surface"),ctx=canvas.getContext("2d");
ctx.scale(2,2);
const lines=ctx.createLinearGradient(0,42,0,300);
lines.addColorStop(0,"#ffdf9e");lines.addColorStop(.28,"#b8f8ca");
lines.addColorStop(.68,"#59d7b2");lines.addColorStop(1,"#308f82");
const shade=ctx.createLinearGradient(0,40,0,300);
shade.addColorStop(0,"#7bb99b");shade.addColorStop(.5,"#1f6558");shade.addColorStop(1,"#0c3b37");
function surface(angle=.56){
  const c=Math.cos(angle),s=Math.sin(angle);
  const project=([x,y,z=0])=>[285+65*(x*c-y*s),210+21*(x*s+y*c)-z];
  ctx.clearRect(0,0,570,320);
  function stroke(from,to,col,width){
    ctx.beginPath();ctx.moveTo(...from);ctx.lineTo(...to);
    ctx.strokeStyle=col;ctx.lineWidth=width;ctx.stroke();
  }
  ctx.setLineDash([3,5]);
  for(const [a,b] of [[[-3.7,-2.5],[3.75,-2.5]],[[-3.2,-3],[-3.2,3.13]],[[-3.2,-2.5],[-3.2,-2.5,100]],[[3.2,2.5],[3.2,-3]],[[3.2,2.5],[-3.7,2.5]]])
    stroke(project(a),project(b),"#a5e9cc88",.95);
  ctx.setLineDash([]);
  let prev;
  for(const row of mesh){
    const pts=row.map(project);
    if(prev){
      ctx.beginPath();
      for(const pt of pts)ctx.lineTo(...pt);
      for(let i=prev.length-1;i>=0;i--)ctx.lineTo(...prev[i]);
      ctx.fillStyle=shade;ctx.fill();
      ctx.beginPath();
      for(let i=0;i<pts.length;i+=2){ctx.moveTo(...prev[i]);ctx.lineTo(...pts[i])}
      ctx.strokeStyle=lines;ctx.lineWidth=.68;ctx.stroke();
    }
    ctx.beginPath();
    for(const pt of pts)ctx.lineTo(...pt);
    ctx.strokeStyle=lines;ctx.lineWidth=.95;ctx.stroke();
    prev=pts;
  }
  for(const [x,y,,,k] of peaks){
    const top=project([x,y,height(x,y)]);
    ctx.setLineDash([3,4]);stroke(top,project([x,y]),"#ffd48ab5",1);
    ctx.setLineDash([]);
    ctx.fillStyle="#ffe2a1";ctx.shadowColor="#ffbd58";ctx.shadowBlur=14;
    ctx.beginPath();ctx.arc(...top,3.6,0,Math.PI*2);ctx.fill();
    ctx.shadowBlur=0;ctx.font="italic 17px Georgia, serif";
    ctx.fillText("μ"+k,top[0]+7,top[1]-10);
  }
}
let spinning=false,phase=0,last=0,animation;
function animate(now){
  if(!spinning)return;
  if(now-last>32){
    phase+=Math.min(now-last,60)*.00065;
    surface(.56+.38*Math.sin(phase));last=now;
  }
  animation=requestAnimationFrame(animate);
}
function diagram(kind){
  let s='<g fill="none" stroke-linecap="round" stroke-linejoin="round">';
  if(kind==="density"){
    const peaks=[[63,54,16],[111,89,19],[163,40,12]];
    const bell=(x,[a,h,b])=>h*gaussian(x,0,a,0,b);
    const curve=f=>seq(193,i=>[16+i,119-f(16+i)]);
    s+=line([[13,119],[211,119]],"#8aaca1");
    for(const peak of peaks)s+=line(curve(x=>bell(x,peak)),green,1.25,'fill="currentColor" fill-opacity=".11" stroke-dasharray="3 3"');
    s+=line(curve(x=>peaks.reduce((sum,v)=>sum+bell(x,v),0)),green,2.2);
    for(const [x,h] of peaks)s+=dot([x,119-h],3);
  }else if(kind==="circle"||kind==="hex"){
    const n=kind==="circle"?11:12,cx=kind==="circle"?89:112;
    const pts=seq(n,i=>[cx+54*Math.cos(i*2*Math.PI/n),72+54*Math.sin(i*2*Math.PI/n)]);
    s+=`<circle cx="${cx}" cy="72" r="54" stroke="${green}"/>`;
    pts.forEach((a,i)=>{
      s+=line([a,pts[(i+4)%n]],green,.85,'opacity=".72"');
      if(kind==="circle"&&i%2===0)s+=line([a,[189,36]],rust,1);
      if(kind==="hex")s+=line([a,pts[(i+5)%n]],rust,.8);
    });
    s+=pts.map(a=>dot(a,2.7,green)).join("")+(kind==="circle"?dot([189,36],4):"");
  }else if(kind==="wave"){
    for(let j=0;j<8;j++)s+=line(seq(184,i=>[20+i,72+45*Math.sin(i/20+j/2)*Math.cos(i/55)]),j===3?rust:green,1.25);
  }else if(kind==="cut"){
    const nodes=seq(9,i=>[i<5?53:171,23+(i%5)*24+(i<5?0:12)]);
    nodes.slice(0,5).forEach((a,i)=>nodes.slice(5).forEach((b,j)=>{if(i!==j)s+=line([a,b],green,.9)}));
    s+=line([[112,12],[112,132]],rust,1.5,'stroke-dasharray="4 4"')+nodes.map(a=>dot(a,4,green)).join("");
  }else if(kind==="sieve"){
    // A small Ulam spiral: accent the prime positions.
    let x=0,y=0,dx=1,dy=0;
    const points=[];
    for(let k=1;k<=169;k++){
      const pos=[112+x*9.6,72+y*9.6];
      points.push(pos);
      let prime=k>1;
      for(let i=2;i*i<=k;i++)if(k%i===0)prime=false;
      s+=dot(pos,prime?2.9:1.15,prime?(k%4===1?rust:green):"#8eacca");
      if(x===-y && x>0 || x===y && x<0 || x===y+1 && x>0 && y>=0 || x===-y && x<0)
        [dx,dy]=[dy,-dx];
      x+=dx;y+=dy;
    }
    s+=line(points,green,.6,'opacity=".28"');
  }else{
    for(let i=-6;i<=6;i++)for(let j=-4;j<=4;j++){
      const a=[112+13*i+6*j,72+12*j];
      const hit=(i+j*2)%4===0;
      s+=dot(a,hit?3.3:1.65,hit?rust:green);
    }
  }
  return `<svg class="art" viewBox="0 0 224 144" aria-hidden="true">${s}</g></svg>`;
}
const $=id=>document.getElementById(id);
let zh=new URLSearchParams(location.search).get("lang")==="zh";
let topic="all";
const text=pair=>pair[zh?1:0];
const icon=name=>`<svg class="i" aria-hidden="true"><use href="#${name}"/></svg>`;
const normalize=s=>s.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f#]/g,"");
function render(){
  const words=normalize($("query").value).trim().split(/\s+/);
  const selected=projects.filter(p=>{
    const haystack=normalize([p.id,...p.area,...p.title,...p.summary,...p.status,p.keywords,...p.links.flat()].join(" "));
    return (topic==="all"||p.topics.includes(topic))&&words.every(w=>haystack.includes(w));
  });
  $("empty").hidden=selected.length>0;
  $("count").textContent=zh?`共 ${selected.length} 个项目`:`${selected.length} ${selected.length===1?"project":"projects"}`;
  $("entries").innerHTML=selected.map(p=>{
    const links=[...p.links,["book","References","参考文献",`bibliography/${p.id}.md`]];
    const title=text(p.title);
    return `<article class="row" id="${p.id}"><div class="visual" data-id="N° 0${projects.indexOf(p)+1}">${diagram(p.art)}</div>
      <div class="info"><div class="category">${text(p.area)} <b>${text(p.status)}</b></div>
      <h3><a href="${source(p.path)}">${title}</a></h3><p>${text(p.summary)}</p>
      <div class="links">${links.map(([sym,en,cn,url=p.path])=>`<a href="${url.startsWith("https:")?url:source(url)}">${icon(sym)}${zh?cn:en}</a>`).join("")}</div></div>
      <span class="open" aria-hidden="true">${icon("external")}</span></article>`;
  }).join("");
  document.querySelectorAll("[data-topic]").forEach(b=>b.setAttribute("aria-pressed",b.dataset.topic===topic));
}
function language(){
  document.documentElement.lang=zh?"zh":"en";
  document.title=zh?"Proof Atlas · 研究档案":"Proof Atlas · Research archive";
  document.querySelector(".filters").setAttribute("aria-label",zh?"按主题筛选":"Topics");
  document.querySelectorAll("[data-zh]").forEach(el=>{
    el.dataset.en??=el.textContent;
    el.textContent=zh?el.dataset.zh:el.dataset.en;
  });
  $("query").placeholder=zh?"搜索项目或题号":"Search projects";
  $("query").setAttribute("aria-label",$("query").placeholder);
  for(const [id,label] of [["grid-view",["Grid view","卡片视图"]],["list-view",["List view","列表视图"]],["rotate-view",["Rotate graph","旋转图形"]]]){
    $(id).title=text(label);$(id).setAttribute("aria-label",text(label));
  }
  render();
}
$("rotate-view").onclick=()=>{
  spinning=!spinning;
  $("rotate-view").setAttribute("aria-pressed",spinning);
  $("rotate-view").innerHTML=icon(spinning?"pause":"rotate");
  if(spinning)animation=requestAnimationFrame(animate);
  else cancelAnimationFrame(animation);
};
function view(compact){
  $("entries").classList.toggle("compact",compact);
  $("grid-view").setAttribute("aria-pressed",!compact);
  $("list-view").setAttribute("aria-pressed",compact);
}
$("grid-view").onclick=()=>view(false);
$("list-view").onclick=()=>view(true);
$("language").onclick=()=>{
  zh=!zh;language();
  const url=new URL(location.href);
  if(zh)url.searchParams.set("lang","zh");else url.searchParams.delete("lang");
  history.replaceState(null,"",url);
};
document.querySelectorAll("[data-topic]").forEach(b=>b.onclick=()=>{topic=b.dataset.topic;render()});
$("query").oninput=render;
$("reset").onclick=()=>{topic="all";$("query").value="";render();$("query").focus()};
document.addEventListener("keydown",e=>{
  if(e.key==="/"&&!e.ctrlKey&&!e.metaKey&&document.activeElement!==$("query")){
    e.preventDefault();$("query").focus();
  }
});
surface();
language();
