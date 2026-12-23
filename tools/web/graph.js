"use strict";
(() => {
  const {by, clean, root, element} = window.BGG;
  const nodes=window.BGG_GRAPH, labels=Object.keys(nodes);
  const own=label=>Object.hasOwn(nodes,label);
  const field=by("graph-search"), chapter=by("chapter-filter"), scope=by("edge-filter");
  const hits=by("graph-results"), network=by("network"), lines=by("connections");
  const full=by("full"), map=by("map"), picture=by("map-svg");
  const tab=by("focus-tab"), atlas=by("map-tab");
  const words=Object.fromEntries(labels.map(id=>{
    const d=nodes[id];
    return [id,clean([d.title,d.section,d.number,id,...d.lean].join(" "))];
  }));
  const dep=id=>scope.value==="both"?[...new Set(nodes[id].statement.concat(nodes[id].proof))]:nodes[id][scope.value];
  const users=id=>nodes[id].dependents.filter(u=>dep(u).includes(id));
  const section=id=>nodes[id].section.split(".")[0];
  const ns="http://www.w3.org/2000/svg";
  function svg(kind, attrs={}, parent, text) {
    const n=document.createElementNS(ns,kind);
    for(const [k,v] of Object.entries(attrs))n.setAttribute(k,String(v));
    if(text!==undefined)n.textContent=text;
    parent.append(n);return n;
  }
  function arrowHeads(el,key) {
    const defs=svg("defs",{},el);
    const m=svg("marker",{id:key,viewBox:"0 0 8 8",markerWidth:7,markerHeight:7,refX:7,refY:4,orient:"auto"},defs);
    svg("path",{d:"M0 0L8 4L0 8Z",fill:"#72938b"},m);
  }
  function hyperlink(url,text,cls) {
    const a=element("a",cls,text); a.href=url;return a;
  }
  let focus=own(location.hash.slice(1))?location.hash.slice(1):"proj_reciprocity";
  let matched=new Set(labels), queryActive=false, displayed=false, scale=1, centered=false;
  function change(id) {
    if(!own(id))return;
    if(location.hash!=="#"+id)location.hash=id;
    else refresh();
  }
  function filter() {
    const terms=clean(field.value).split(" ").filter(Boolean);
    queryActive=Boolean(chapter.value||terms.length);
    matched=new Set(labels.filter(id=>(!chapter.value||chapter.value===section(id))&&terms.every(w=>words[id].includes(w))));
    hits.replaceChildren();
    by("graph-count").textContent=String(matched.size)+" / "+labels.length;
    for(const id of matched) {
      const row=hyperlink("#"+id,"","node-select");
      row.dataset.id=id;
      row.append(element("span","secno",nodes[id].section),element("span","",nodes[id].title));
      if(id===focus)row.setAttribute("aria-current","true");
      hits.append(row);
    }
    if(!matched.size)hits.append(element("p","muted small","No matches. Clear a filter or search a shorter phrase."));
    if(displayed)highlight();
  }
  function box(id,area) {
    const x=nodes[id], ownCh=section(focus)===section(id);
    const row=hyperlink("#"+id,"","graph-node"+(ownCh?"":" outside"));
    const dest=area==="prev"?focus:id, src=area==="prev"?id:focus;
    const types=["statement","proof"].filter(k=>nodes[dest][k].includes(src));
    row.append(element("small","", "§"+x.section+" · "+types.join(" + ")),element("span","",x.title));
    return row;
  }
  function drawLocal() {
    if(displayed || !network.offsetWidth)return;
    const frame=network.getBoundingClientRect();
    const center=by("center-card").getBoundingClientRect();
    lines.replaceChildren();
    if(getComputedStyle(network).display!=="grid" || frame.width<510)return;
    lines.setAttribute("viewBox","0 0 "+frame.width+" "+frame.height);
    arrowHeads(lines,"near-arrow");
    const cy=center.y+center.height/2-frame.y;
    for(const area of ["prev","next"]) {
      for(const row of by(area+"-nodes").querySelectorAll(".graph-node")) {
        const rect=row.getBoundingClientRect();
        const incoming=area==="prev";
        const holder=row.parentElement.getBoundingClientRect();
        if(rect.top>holder.bottom-4 || rect.bottom<holder.top+4)continue;
        const ry=(Math.max(rect.top,holder.top)+Math.min(rect.bottom,holder.bottom))/2-frame.y;
        const x1=(incoming?rect.right:center.right)-frame.x;
        const x2=(incoming?center.left:rect.left)-frame.x;
        const y1=incoming?ry:cy,y2=incoming?cy:ry;
        const mid=(x1+x2)/2;
        svg("path",{d:"M"+x1+" "+y1+" C"+mid+" "+y1+" "+mid+" "+y2+" "+(x2-2)+" "+y2,
          fill:"none",stroke:"#72938b","stroke-width":1.25,"marker-end":"url(#near-arrow)"},lines);
      }
    }
  }
  function refresh() {
    const d=nodes[focus], prev=dep(focus), next=users(focus);
    hits.querySelectorAll("[aria-current]").forEach(e=>e.removeAttribute("aria-current"));
    const pick=hits.querySelector('[data-id="'+focus+'"]');
    if(pick){
      pick.setAttribute("aria-current","true");
      const b=pick.getBoundingClientRect(), c=hits.getBoundingClientRect();
      if(b.top<c.top||b.bottom>c.bottom)hits.scrollTop+=b.top-c.top-c.height/3;
    }
    const label=element("div","active-heading");
    label.append(element("p","eyebrow","§"+d.section+" · "+d.number),element("h2","",d.title));
    const links=element("div","links");
    links.append(hyperlink(root+d.href,"Read statement →"));
    if(d.proofHref)links.append(hyperlink(root+d.proofHref,"Proof"));
    links.append(hyperlink(root+d.native,"Verso ↗"));
    label.append(links);
    by("active").replaceChildren(label);
    for(const [k,items] of [["prev",prev],["next",next]]) {
      const holder=by(k+"-nodes"); holder.replaceChildren(); holder.scrollTop=0;
      holder.previousElementSibling.textContent=(k==="prev"?"Prerequisites":"Used by")+" · "+items.length;
      for(const id of items)holder.append(box(id,k));
      if(!items.length)holder.append(element("p","muted small",k==="prev"?"No declared prerequisites.":"No further uses in this view."));
    }
    const midpoint=hyperlink(root+d.href,"","graph-node selected");
    midpoint.id="center-card";
    midpoint.append(element("small","",d.number),element("strong","",d.title),
      element("small","",String(d.lean.length)+" Lean "+(d.lean.length===1?"declaration":"declarations")+" ↗"));
    by("focus-node").replaceChildren(midpoint);
    if(displayed){highlight();locate();}
    else requestAnimationFrame(drawLocal);
  }

  // Columns follow the longest path from a root. Adjacent columns are ordered by
  // the mean positions of connected vertices, using stable forward/backward passes.
  const columns=[];
  for(const id of labels)(columns[nodes[id].rank]??=[]).push(id);
  const count=Math.max(...columns.map(c=>c.length));
  const points={}, WIDTH=252,HEIGHT=75,dx=326,dy=101;
  const canvasW=columns.length*dx+12,canvasH=count*dy+42;
  function position() {
    columns.forEach((col,i)=>col.forEach((id,j)=>{
      points[id]={x:38+i*dx,y:23+((count-col.length)/2+j)*dy};
    }));
  }
  position();
  for(let turn=0;turn<6;turn++) {
    const forward=turn%2===0;
    for(const col of (forward?columns:[...columns].reverse())) {
      const score=id=>{
        const adj=forward?nodes[id].proof.concat(nodes[id].statement):nodes[id].dependents;
        return adj.length?adj.reduce((s,n)=>s+points[n].y,0)/adj.length:points[id].y;
      };
      col.sort((a,b)=>score(a)-score(b));
    }
    position();
  }
  const glyphs={}, edges=[];
  function prepareMap() {
    if(picture.childElementCount)return;
    picture.setAttribute("viewBox","0 0 "+canvasW+" "+canvasH);
    arrowHeads(picture,"far-arrow");
    for(const id of labels) {
      const dest=points[id];
      for(const depId of new Set(nodes[id].statement.concat(nodes[id].proof))) {
        const src=points[depId],x1=src.x+WIDTH,y1=src.y+HEIGHT/2,x2=dest.x-3,y2=dest.y+HEIGHT/2;
        const path=svg("path",{d:"M"+x1+" "+y1+" C"+(x1+53)+" "+y1+" "+(x2-53)+" "+y2+" "+x2+" "+y2,
          "class":"graph-edge", "marker-end":"url(#far-arrow)"},picture);
        edges.push([depId,id,path]);
      }
    }
    for(const id of labels) {
      const n=nodes[id], p=points[id];
      const g=svg("a",{href:"#"+id,transform:"translate("+p.x+" "+p.y+")",
        "aria-label":"Section "+n.section+" "+n.title,"class":"glyph"},picture);
      glyphs[id]=g;
      svg("title",{},g,"§"+n.section+" · "+n.title);
      svg("rect",{width:WIDTH,height:HEIGHT,rx:9},g);
      svg("text",{x:12,y:19,"class":"glyph-note"},g,"§"+n.section+"  ·  "+n.number);
      const parts=[],t=n.title;
      for(const word of t.split(" ")){
        if(!parts.length || parts.at(-1).length+word.length>32)parts.push(word);
        else parts[parts.length-1]+=" "+word;
      }
      parts.slice(0,2).forEach((line,i)=>svg("text",{x:12,y:42+19*i,"class":"glyph-name"},g,
        line+(i===1 && parts.length>2?"…":"")));
    }
  }
  function highlight() {
    const adj=new Set(dep(focus).concat(users(focus)));
    for(const [id,g] of Object.entries(glyphs)){
      g.setAttribute("class","glyph"+(id===focus?" pin":section(id)!==section(focus)?" outside":"")
        + (adj.has(id)?" adjacent":"")+(queryActive&&!matched.has(id)&&!adj.has(id)&&id!==focus?" faded":""));
    }
    for(const [a,b,path] of edges) {
      const current=a===focus||b===focus;
      path.setAttribute("class","graph-edge"+(current?" highlight":""));
      path.style.display=dep(b).includes(a)?"":"none";
    }
  }
  function zoom(value,keep=true) {
    const mx=(map.scrollLeft+map.clientWidth/2)/scale,my=(map.scrollTop+map.clientHeight/2)/scale;
    scale=Math.max(.015,Math.min(value,2));
    picture.style.width=canvasW*scale+"px";picture.style.height=canvasH*scale+"px";
    if(keep)map.scrollTo(mx*scale-map.clientWidth/2,my*scale-map.clientHeight/2);
  }
  function locate() {
    const {x,y}=points[focus];
    if(scale<.28)zoom(.82,false);
    map.scrollTo((x+WIDTH/2)*scale-map.clientWidth/2,(y+HEIGHT/2)*scale-map.clientHeight/2);
  }
  function mode(all) {
    displayed=all;
    tab.setAttribute("aria-pressed",String(!all));atlas.setAttribute("aria-pressed",String(all));
    by("focus").hidden=all;full.hidden=!all;
    if(all) {
      prepareMap();
      if(!centered){zoom(Math.min(.96,Math.max(.5,map.clientWidth/(3*dx))),false);centered=true;}
    }
    refresh();
  }
  let drag, ignore=false;
  map.addEventListener("pointerdown",e=>{
    if(e.pointerType==="mouse"&&e.button===0){
      ignore=false;drag=[e.clientX,e.clientY,map.scrollLeft,map.scrollTop];
    }
  });
  map.addEventListener("pointermove",e=>{
    if(!drag)return;
    const x=e.clientX-drag[0],y=e.clientY-drag[1];
    if(!ignore&&Math.abs(x)+Math.abs(y)<6)return;
    if(!ignore)map.setPointerCapture(e.pointerId);
    ignore=true;map.scrollTo(drag[2]-x,drag[3]-y);
  });
  map.addEventListener("dragstart",e=>e.preventDefault());
  map.addEventListener("click",e=>{if(ignore){e.preventDefault();ignore=false;}},true);
  addEventListener("pointerup",()=>{drag=undefined;});
  addEventListener("pointercancel",()=>{drag=undefined;ignore=false;});
  by("fit").onclick=()=>zoom(Math.min((map.clientWidth-2)/canvasW,(map.clientHeight-2)/canvasH),false);
  by("smaller").onclick=()=>zoom(scale*.75);
  by("larger").onclick=()=>zoom(scale*1.35);
  by("center").onclick=locate;
  tab.onclick=()=>mode(false);
  atlas.onclick=()=>{mode(true);document.querySelector(".graph-control").scrollIntoView({block:"start"});};
  for(const k of ["prev","next"])by(k+"-nodes").addEventListener("scroll",drawLocal,{passive:true});
  addEventListener("hashchange",()=>{
    if(!own(location.hash.slice(1)))return;
    focus=location.hash.slice(1);refresh();
    if(by("active").getBoundingClientRect().top<80 || by("active").getBoundingClientRect().top>window.innerHeight/2)by("active").scrollIntoView({block:"start"});
  });
  const resize=new ResizeObserver(()=>requestAnimationFrame(drawLocal));resize.observe(network);
  scope.addEventListener("change",refresh);
  chapter.addEventListener("change",filter);
  field.addEventListener("input",filter);
  field.addEventListener("keydown",e=>{if(e.key==="Enter"&&matched.size)change(matched.values().next().value);});
  filter();refresh();
  if(own(location.hash.slice(1)))by("active").scrollIntoView({block:"start"});
})();
