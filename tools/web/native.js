"use strict";
if (location.protocol==="file:") {
  document.documentElement.classList.add("bgg-offline");
  function reveal() {
    let id;
    try{id=decodeURIComponent(location.hash.slice(1));}catch{return;}
    const target=document.getElementById(id);
    if(!target)return;
    for(let p=target;p;p=p.parentElement)if(p.tagName==="DETAILS")p.open=true;
  }
  window.addEventListener("hashchange",reveal);
  reveal();
}
