function focusedG1Audits(I,P,U){
 const c=[];const check=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail?{detail}: {})});
 for(const[i,key]of[[1,"original21"],[2,"original23"]]){
   const m=I.sources[i],old=I.parents[key],a=U.examples(m.audit),p=U.examples(old.audit),d=U.decl(m.body,P.modules[i].endpoints[0]);
   check("two named/expanded examples "+key,a.length===2&&p.length===2);
   check("full named example equals entire public type "+key,U.norm(a[0].type)===U.norm(d.type));
   check("all four public headers unchanged "+key,a.every(x=>U.norm(x.header)===U.norm(d.header))&&p.every(x=>U.norm(x.header)===U.norm(d.header)));
   check("literal entire expanded parent "+key,U.strip(U.proj(a[1].result,[1]))===U.strip(p[1].result),{characters:U.strip(p[1].result).length});
   check("expanded added conclusion exact "+key,U.norm(U.proj(a[1].result,[2]))===U.norm(U.proj(d.result,[2])));
   check("both complete examples call exact public endpoint "+key,(m.audit.match(new RegExp("exact "+m.module.replace(/\./g,"\\.")+"\\."+P.modules[i].endpoints[0]+" ","g"))||[]).length===2);
 }
 return{schema:"incoming-g1-full-audit-focused-completion-v1",initial_observation:"7a75565476c76949d633dd9917ff47002db568b5",correction:"The initial observer assumed one actual audit example. Both selected actual audits contain a named full example and an independently expanded full example. No source/audit body changed; no original successful observation rerun.",checks:c,passed:c.filter(x=>x.pass).length,total:c.length,native:0,Lean_parser:0};
}
