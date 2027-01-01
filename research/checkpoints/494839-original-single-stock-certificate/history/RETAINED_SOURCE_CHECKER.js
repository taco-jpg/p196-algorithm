function checkSingleStock(input,H){
 const checks=[];const check=(label,pass)=>checks.push({label,pass:!!pass});
 const same=(a,b)=>H.canonical(a)===H.canonical(b);
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const get=k=>input.texts[input.refs[k].git_blob];
 const json=k=>JSON.parse(get(k));
 const mask=function maskComments(s){let out="",i=0,depth=0,str=false;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){out+="  ";depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){out+="  ";depth--;i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(str){out+=s[i];if(s[i]==="\\"&&i+1<s.length){out+=s[i+1];i+=2;}else{if(s[i]==='"')str=false;i++;}}else if(s.slice(i,i+2)==="/-"){out+="  ";depth=1;i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else{if(s[i]==='"')str=true;out+=s[i++];}}if(depth)throw Error("unclosed comment");return out;};
 for(const [name,p] of Object.entries(input.refs))check("input hash "+name,same(pin(H.textPin(get(name))),pin(p)));
 const source=get("source"),driver=get("driver"),D=json("declarations"),T=json("full_types"),C=json("contracts"),S=json("standard"),G=json("closure"),A=json("addition_inverse"),X=json("growth_inverse"),pool=json("actual77");
 check("eleven full declarations",D.declarations.length===11);
 check("five private declarations",D.declarations.filter(x=>x.private).length===5);
 check("six public types",T.types.length===6);
 check("six source audits",source.match(/^#print axioms /gm)?.length===6);
 check("six imported audits",driver.match(/^#print axioms /gm)?.length===6);
 check("no admitted or unsupported proof token",! /\b(sorry|admit|axiom|unsafe|native_decide|by_contra|run_tac)\b/.test(mask(source)));
 check("fixed autoImplicit false",source.includes("set_option autoImplicit false"));
 check("full driver noncomputable scope",driver.includes("noncomputable section"));
 for(const d of D.declarations){
  check(d.name+" current owner",same(pin(d.source),pin(input.refs.source)));
  check(d.name+" complete body",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  check(d.name+" complete header",d.full_declaration.startsWith(d.full_header+" := by"));
  check(d.name+" body identity",same(H.textPin(d.full_declaration),d.declaration_identity));
  check(d.name+" header identity",same(H.textPin(d.full_header),d.header_identity));
 }
 for(const t of T.types){
  const d=D.declarations.find(x=>x.name===t.name);
  check(t.name+" public source declaration",!!d&&!d.private&&t.complete_header===d.full_header);
  check(t.name+" exact complete type",t.complete_type===d.full_header.slice(("theorem "+d.name).length).trimStart()&&t.full_type===t.complete_type);
  check(t.name+" full expected example",t.full_example===d.full_header.replace("theorem "+d.name,"example")+" :=\n  "+d.qualified_name);
  check(t.name+" driver extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example);
  check(t.name+" literal imported example",t.full_imported_example===t.full_example);
  check(t.name+" example identity",same(H.textPin(t.full_example),t.example_identity));
  check(t.name+" no cofinal premise",! /ActualProfile|GreatestActual|hLow/.test(t.complete_header));
  check(t.name+" same supplied n",t.complete_header.includes("(n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)"));
  check(t.name+" full return",t.complete_header.includes("(hReturn : iterate profileSuccessor p c=c)"));
 }
 const names=T.types.map(t=>t.name),qn=T.types.map(t=>t.qualified_name);
 check("source audit order",same([...source.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1]),names));
 check("driver audit order",same([...driver.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1]),qn));
 check("no finite-dominance premise in final certificate",!T.types.at(-1).complete_header.includes("hDominates"));
 check("final certificate exact numeric/phase guards",["hCanonical","hColumns","hPrefix","hFinite","Decimal196Conjecture"].every(s=>T.types.at(-1).complete_header.includes(s)));
 const general=T.types.find(t=>t.name==="supplied_nondepleting_period_growth");
 check("general growth no rank upper bound",!general.complete_header.includes("hRank"));
 check("general growth explicit signs",general.complete_header.includes("(hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)"));
 check("general growth reserve lower bound",general.complete_header.includes("4≤p ∧ 11≤2*p+3"));
 let forward=X.source_before.full_utf8;
 for(const e of X.source_edits){check("unique source inverse before "+checks.length,forward.split(e.before).length===2);forward=forward.replace(e.before,e.after);}
 check("whole general-addition forward",forward===X.source_after.full_utf8&&forward===source);
 let reverse=source;
 for(const e of X.source_edits.slice().reverse()){check("unique source inverse after "+checks.length,reverse.split(e.after).length===2);reverse=reverse.replace(e.after,e.before);}
 check("whole general-addition inverse",reverse===X.source_before.full_utf8&&reverse===get("source_initial"));
 check("whole initial driver saved",X.driver_before.full_utf8===get("driver_initial"));
 check("whole current driver saved",X.driver_after.full_utf8===driver);
 for(const t of T.types.filter(t=>t.name!=="supplied_nondepleting_period_growth"))check("initial expected type retained "+t.name,get("driver_initial").includes(t.full_example));
 for(const d of D.declarations.filter(d=>d.name!=="supplied_nondepleting_period_growth"))check("initial declaration retained "+d.name,get("source_initial").includes(d.full_declaration));
 check("whole addition source",A.source.before_utf8===""&&A.source.after_utf8===source);
 check("whole addition driver",A.driver.before_utf8===""&&A.driver.after_utf8===driver);
 check("38 complete project contracts",C.contracts.length===38);
 check("18 complete defining suppliers",C.whole_suppliers.length===18);
 for(const w of C.whole_suppliers)check("whole owner "+w.module,same(pin(H.textPin(w.complete_source_utf8)),pin(w.source)));
 for(const c of C.contracts){
  const w=C.whole_suppliers.find(x=>x.source.git_blob===c.source.git_blob);
  check(c.qualified_name+" defining extent",!!w&&w.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  check(c.qualified_name+" full header prefix",c.full_declaration.startsWith(c.full_header));
  check(c.qualified_name+" declaration hash",same(H.textPin(c.full_declaration),c.declaration_identity));
  check(c.qualified_name+" header hash",same(H.textPin(c.full_header),c.header_identity));
  const p=pool.providers.find(x=>x.module===c.module);
  if(p){check(c.qualified_name+" qualified source",same(pin(p.source),pin(c.source)));check(c.qualified_name+" qualification locator",pool.providers[c.current_qualification.path[1]].module===c.module);}
  else{const p=G.pending_parent_qualifications.find(x=>x.module===c.module);check(c.qualified_name+" exact pending owner",!!p&&same(pin(p.source),pin(c.source)));}
 }
 check("eight official standard contracts",S.contracts.length===8);
 for(const w of S.whole_sources)check("official whole "+w.url,same(pin(H.textPin(w.complete_source_utf8)),pin(w.source))&&w.url.includes("/v4.19.0/"));
 for(const c of S.contracts){const w=S.whole_sources.find(x=>x.source.git_blob===c.source.git_blob);check(c.qualified_name+" official source extent",w.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);check(c.qualified_name+" official full identity",same(H.textPin(c.full_declaration),c.declaration_identity));}
 check("76 module cone",G.modules.length===76);
 check("71 qualified parents",G.modules.filter(x=>x.object).length===71);
 check("four pending parents",G.pending_parent_qualifications.length===4);
 check("own source-only",G.modules.at(-1).status==="OWN_SOURCE_ONLY_NATIVE_PENDING");
 check("112 exact project edges",G.edges.length===112);
 const order=new Map(G.topological_order.map((m,i)=>[m,i]));
 check("unique complete topological order",order.size===76&&G.topological_order.length===76);
 const derived=[];
 for(const r of G.modules){
  const raw=get("closure_source_"+r.module);
  check(r.module+" source identity",same(pin(H.textPin(raw)),pin(r.source)));
  const im=[...mask(raw).matchAll(/^\s*import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));
  check(r.module+" exact imports",same(im,r.imports.filter(x=>x.startsWith("P196."))));
  for(const to of im){derived.push({from:r.module,to});check(r.module+" topo "+to,order.has(to)&&order.get(to)<order.get(r.module));}
  if(r.object){const p=pool.providers.find(x=>x.module===r.module);check(r.module+" original source scope",!!p&&same(pin(p.source),pin(r.source)));check(r.module+" original object scope",!!p&&same(pin(p.object),pin(r.object)));check(r.module+" whole original qualification",same(r.original_scope_record,p));}
 }
 const sortEdges=a=>a.map(x=>x.from+" -> "+x.to).sort();
 check("derived project graph equals closure",same(sortEdges(derived),sortEdges(G.edges)));
 for(const p of G.pending_parent_qualifications){
  const a=json("parent_API_"+p.module),r=json("parent_peer_"+p.module);
  for(const field of ["source","driver"]){check(p.module+" author "+field,same(pin(a.subject[field]),pin(p[field])));check(p.module+" peer "+field,same(pin(r.subject[field]),pin(p[field])));}
  check(p.module+" peer API",same(pin(r.subject.API),pin(p.API)));
  check(p.module+" closed source-only status",r.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 }
 return {schema:"P196_SINGLE_STOCK_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{Lean:0,native:0,source:0,driver:0,original_endpoints:0,refs:0},scope:"Pure text/identity/type/graph/inverse checks. No Lean elaboration or native theorem credit."};
}
