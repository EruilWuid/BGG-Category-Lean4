"use strict";
(() => {
  const {by, clean, root, element} = window.BGG;
  const area=by("area"), kind=by("kind"), search=by("api-search"), chapter=by("chapter-filter");
  const rows = window.BGG_API.map(r => [...r, clean(r[1]+" "+r[2])]);
  const list=by("api-list"), more=by("more");
  let end=0, matches=[];
  function append() {
    for(const [tag,name,mod,url] of matches.slice(end,end+60)) {
      const a=element("a","api-row"); a.href=root+url;
      a.append(element("span","kind",tag),element("code","",name),element("small","muted",mod));
      list.append(a);
    }
    end=list.childElementCount;
    more.hidden = end>=matches.length;
    by("match-count").textContent=matches.length ? String(end)+" of "+matches.length : "No matching declarations";
  }
  function update() {
    const text=clean(search.value), active=!!(area.value || kind.value || text || chapter.value);
    by("api-results").hidden=!active; by("api-browse").hidden=active;
    if(!active)return;
    const words=text.split(" ").filter(Boolean);
    matches=rows.filter(([t,n,m,u,c,value])=>
      (!area.value || m.split(".")[1]===area.value) && (!kind.value || kind.value===t)
      && (!chapter.value || c.includes(chapter.value)) && words.every(w=>value.includes(w)));
    if(text) matches.sort((a,b)=>Number(clean(b[1]).endsWith(text))-Number(clean(a[1]).endsWith(text))
      || a[1].length-b[1].length);
    end=0;list.replaceChildren();append();
  }
  [area,kind,chapter].forEach(s=>s.addEventListener("change",update));
  search.addEventListener("input",update);
  more.addEventListener("click",append);
  by("reset").addEventListener("click",()=>{search.value=area.value=kind.value=chapter.value="";update();search.focus();});
  update();
})();
