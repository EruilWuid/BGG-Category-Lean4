"use strict";
(() => {
  const root = document.documentElement.dataset.root;
  const by = id => document.getElementById(id);
  const finder = by("finder"), input = by("omni"), results = by("results"), status = by("feedback");
  const clean = s => s.normalize("NFKD").toLowerCase().replace(/[\u0300-\u036f]/g,"")
    .replace(/[’']/g,"").replace(/[\s_–-]+/g," ").trim();
  const element = (tag, cls, value) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (value !== undefined) e.textContent = value;
    return e;
  };
  window.BGG = {clean, by, root, element};
  let index, script, active = -1;
  function refresh() {
    if (!index) return;
    let query = clean(input.value), terms = query.split(/\s+/).filter(Boolean);
    let list = [];
    if (!terms.length) {
      list = index.filter(x => x[0].startsWith("Chapter ") || x[0].startsWith("Appendix "));
    } else {
      for (const row of index) {
        const [type,,, ,value, haystack] = row;
        if (!terms.every(s => haystack.includes(s))) continue;
        const begins = clean(type).startsWith("§" + query + " ") || type === "§" + query;
        const score = value === query || begins ? 0
          : value.startsWith(query) || value.endsWith("." + query) ? 1
          : value.includes(query) && type.startsWith("§") ? 2
          : value.includes(query) ? 3 : type.startsWith("§") ? 4 : 5;
        list.push([score, row]);
      }
      list.sort((a,b) => a[0]-b[0] || a[1][1].length-b[1][1].length);
      list = list.map(x => x[1]);
    }
    active = -1; results.replaceChildren();
    status.textContent = !terms.length ? "Chapters and supporting proofs" :
      !list.length ? "No matches. Try a section number or a shorter name." :
      String(list.length) + (list.length === 1 ? " match" : " matches") + (list.length>60 ? " · first 60 shown" : "");
    for (const [type,title,url] of list.slice(0,60)) {
      const row = element("a","result");
      row.href = root + url;
      row.append(element("span","result-kind",type), element("span","result-text",title));
      row.addEventListener("click", () => {finder.close();});
      results.append(row);
    }
    results.scrollTop = 0;
  }
  function show() {
    if (finder.open) return;
    finder.showModal(); input.focus(); input.select();
    if (index) {refresh();return;}
    status.textContent = "Loading the local index…";
    if (script) return;
    script = document.createElement("script"); script.src = root + "assets/search-index.js";
    script.onload = () => {
      index = window.BGG_SEARCH.map(r => [...r, clean(r[1]), clean(r[0]+" "+r[1]+" "+r[3])]);
      refresh();
    };
    script.onerror = () => {status.textContent = "The search index is missing. Open the full website folder."; script=null;};
    document.head.append(script);
  }
  by("search-open").addEventListener("click",show);
  by("search-close").addEventListener("click",() => finder.close());
  finder.addEventListener("click", e => {
    if (e.target !== finder) return;
    const r = finder.getBoundingClientRect();
    if (e.clientX<r.left || e.clientX>r.right || e.clientY<r.top || e.clientY>r.bottom) finder.close();
  });
  document.addEventListener("keydown", e => {
    if (e.defaultPrevented || finder.open || e.ctrlKey || e.metaKey || e.altKey || e.key!=="/" ||
        e.target.matches("input,textarea,select") || e.target.isContentEditable) return;
    e.preventDefault(); show();
  });
  input.addEventListener("input",refresh);
  input.addEventListener("keydown", e => {
    const items = results.children;
    if (!items.length) return;
    if (e.key==="Enter") { e.preventDefault(); items[Math.max(active,0)].click(); }
    if (e.key!=="ArrowUp" && e.key!=="ArrowDown") return;
    e.preventDefault();
    if (active>=0) items[active].classList.remove("chosen");
    active = Math.max(0,Math.min(items.length-1,active+(e.key==="ArrowUp"?-1:1)));
    items[active].classList.add("chosen");
    items[active].scrollIntoView({block:"nearest"});
  });
  const toggle = by("proof-toggle");
  if (toggle) toggle.addEventListener("click", () => {
    const fold = toggle.getAttribute("aria-pressed") !== "true";
    toggle.setAttribute("aria-pressed", String(fold));
    toggle.textContent = fold ? "Expand proofs" : "Fold proofs";
    document.querySelectorAll("details.proof").forEach(d => {d.open = !fold;});
  });
  function reveal() {
    if (!location.hash) return;
    let dest;
    try { dest = by(decodeURIComponent(location.hash.slice(1))); } catch { return; }
    if (!dest) return;
    if (dest.tagName==="DETAILS") dest.open=true;
    let p=dest.parentElement;
    while(p) {if (p.tagName==="DETAILS") p.open=true; p=p.parentElement;}
  }
  reveal(); addEventListener("hashchange", reveal);
  const sectionLinks = [...document.querySelectorAll(".toc .toc-line")];
  const sections = sectionLinks.map(a => by(decodeURIComponent(a.hash.slice(1))));
  if (sections.length && sections.every(Boolean)) {
    let last = -1, waiting = false;
    function observe() {
      waiting=false;
      let pos=0;
      while(pos+1<sections.length && sections[pos+1].getBoundingClientRect().top<172) pos++;
      if (pos===last) return;
      if (last>=0) sectionLinks[last].removeAttribute("aria-current");
      const a = sectionLinks[pos]; a.setAttribute("aria-current","location");
      const menu = a.closest(".book-aside");
      if (getComputedStyle(menu).position==="sticky") {
        const b = a.getBoundingClientRect(), c = menu.getBoundingClientRect();
        if (b.bottom>c.bottom || b.top<c.top) menu.scrollTop += b.top - c.top - c.height/3;
      }
      last=pos;
    }
    addEventListener("scroll",() => {if (!waiting) {waiting=true;requestAnimationFrame(observe);}}, {passive:true});
    observe();
  }
  const compact = matchMedia("(max-width: 880px)");
  document.querySelectorAll(".book-aside details.toc").forEach(t => {
    if(compact.matches) t.open=false;
    compact.addEventListener("change", e=>{t.open=!e.matches;});
    t.querySelectorAll("a").forEach(a=>a.addEventListener("click",()=>{if(compact.matches)t.open=false;}));
  });
  const wrap = by("wrap");
  if(wrap) wrap.addEventListener("click", () => {
    const pre = document.querySelector("pre.source");
    const on = pre.classList.toggle("wrapped");
    wrap.setAttribute("aria-pressed",String(on));
    wrap.textContent = on ? "Unwrap lines" : "Wrap lines";
  });
  for (const b of document.querySelectorAll("[data-copy]")) {
    b.addEventListener("click",async() => {
      const old=b.textContent;
      try {
        await navigator.clipboard.writeText(b.dataset.copy); b.textContent="Copied";
      } catch {
        const code = b.parentElement.querySelector("code");
        if(code) {const r=document.createRange();r.selectNodeContents(code);
          getSelection().removeAllRanges();getSelection().addRange(r);}
        b.textContent="Text selected";
      }
      setTimeout(()=>{b.textContent=old;},1900);
    });
  }
})();
