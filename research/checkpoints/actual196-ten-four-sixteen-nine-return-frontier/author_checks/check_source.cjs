"use strict";
function declarations(s){const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();return{name:m[3],private:!!m[1],kind:m[2],text,index:m.index};});}
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function extract(source,audit,moduleName){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>moduleName+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at),es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
 r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
 r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
 r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
 const body=audit.slice(ee,next).split(/^#print axioms/m)[0].split(/^end /m)[0].trim(),c=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
 if(!c)throw Error("Missing complete imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }return r;
}
function run(input,H){
 const checks=[],check=(id,pass,detail="")=>checks.push({id,pass:!!pass,detail});
 const R=Object.fromEntries(input.records.map(r=>[r.name,r]));
 const C=n=>{if(!R[n])throw Error("Missing complete input "+n);return R[n].content;};
 const J=n=>JSON.parse(C(n));
 for(const r of input.records)check("input:"+r.name,r.complete===true&&pinEq(H(r.content),r.pin));
 const source=C("core:sources/TenFourSixteenNineReturnFrontier.lean.txt"),audit=C("core:sources/ImportedAudit.lean.txt");
 const api=J("binding:API_BINDINGS.json"),binding=J("binding:ACTUAL_SOURCE_BINDING.json");
 const mod="P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier",ex=extract(source,audit,mod),by=Object.fromEntries(ex.declarations.map(d=>[d.name,d]));
 check("actual.source.pin",pinEq(H(source),api.source)&&pinEq(H(source),binding.source));
 check("actual.audit.pin",pinEq(H(audit),api.audit)&&pinEq(H(audit),binding.audit));
 check("actual.origins",["source_origin","audit_origin","source_origin_commit","audit_origin_commit","reviewed_commit"].every(k=>api[k]===input.source_commit&&binding[k]===input.source_commit));
 check("actual.source.audit.paths",api.source.path===R["core:sources/TenFourSixteenNineReturnFrontier.lean.txt"].path&&api.audit.path===R["core:sources/ImportedAudit.lean.txt"].path);
 check("status",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&binding.native_acceptance===false);
 check("public.count",ex.endpoints.length===2&&api.explicit_imported_types===2&&api.full_endpoint_count===2);
 check("private.count",ex.declarations.length===39&&ex.declarations.filter(d=>d.private).length===37);
 check("imports",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier"]));
 check("audit.import",audit.startsWith("import "+mod+"\n"));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
 check("api.map:"+k,same(api[k],ex[k]));check("binding.map:"+k,same(binding[k],ex[k]));
 }
 for(const n of ex.endpoints){
 check("full.raw.type:"+n,ex.raw_public_types[n]===ex.raw_expanded_types[n]);
 check("full.trimmed.type:"+n,ex.full_public_types[n]===ex.full_expanded_types[n]);
 check("caller:"+n,ex.calls[n].name===n&&same(ex.calls[n].args,["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&same(ex.argument_order[n],ex.calls[n].args));
 check("prints:"+n,source.split("#print axioms "+n).length===2&&audit.split("#print axioms "+n).length===2);
 }
 check("raw.lengths",same(ex.endpoints.map(n=>H(ex.raw_public_types[n]).bytes),[1168,3326]));
 check("no.placeholders",!/\b(?:sorry|admit)\b/.test(source)&&!/^\s*axiom\b/m.test(source)&&!source.includes("by_contra")&&!source.includes("norm_num"));
 const donors=J("core:DONOR_BINDINGS.json"),old=Object.fromEntries(declarations(C("supplier")).map(d=>[d.name,d.text]));
 check("literal.count",donors.literal.length===24);
 for(const d of donors.literal)check("literal:"+d.name,by[d.name].text===old[d.name]&&pinEq(H(old[d.name]),d.declaration_pin)&&d.origin.commit===R.supplier.ref&&d.origin.path===R.supplier.path);
 const ad=donors.adapted[0];let f=ad.old;for(const [a,b]of ad.frames)f=f.split(a).join(b);
 check("adapted.forward",ad.old===old.one_five_eleven_nine_physical&&ad.new===f&&by[ad.name].text===f);
 let inv=f;for(const [a,b]of [...ad.frames].reverse())inv=inv.split(b).join(a);
 check("adapted.inverse",inv===ad.old);
 const gr=J("supplier_genuine");
 check("donor.genuine",gr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&gr.source_origin===R.supplier.ref&&pinEq(gr.source,H(C("supplier"))));
 const dep=J("core:DEPENDENCY_BINDINGS.json"),da=J("dependency_api");
 const dex=extract(C("dependency"),C("dependency_audit"),dep.research_import.module);
 const ep=dep.research_import.endpoint;
 check("dependency.type",dep.research_import.raw_type===dex.raw_public_types[ep]&&dex.raw_public_types[ep]===dex.raw_expanded_types[ep]);
 check("dependency.api",da.raw_public_types[ep]===dex.raw_public_types[ep]&&same(da.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2"]));
 check("dependency.source",dep.research_import.source.commit===R.dependency.ref&&pinEq(dep.research_import.source,H(C("dependency"))));
 check("dependency.pending",dep.research_import.current_genuine===null&&dep.research_import.status.includes("pending"));
 const status=J("core:SOURCE_STATUS.json");
 check("zero.operations",Object.values(status.operations).every(x=>x===0)&&status.independent_review==="PENDING");
 const history=J("core:SAME_HISTORY_REDUCTION.json");
 check("history.scope",same(history.target,[10,4,16,9])&&history.coverage_claim===false&&history.closed_return_family===false&&history.occurrence_claim===false);
 check("history.rows",same(history.rows.map(r=>r.prefix),[[5,2,8,4],[2,11,3,12],[1,5,11,15],["10","4+9*a","7+9*b","8+9*c"]]));
 check("history.clocks",same(history.rows.map(r=>r.clock),["k-1","k-2","k-3","k-4"]));
 check("history.widths",same(history.rows.map(r=>r.width),["W","W","W","L=W-1"]));
 check("history.remaining",same(history.remaining_prefixes,[[10,4,7,8],[10,4,7,17],[10,4,16,8],[10,4,16,17],[10,13,7,8],[10,13,7,17]]));
 const main=by.actual196_ten_four_sixteen_nine_return_frontier.text,mainType=ex.raw_public_types[mod+".actual196_ten_four_sixteen_nine_return_frontier"];
 for(const [v,k]of [["p",1],["q",2],["r",3],["s",4]])check("canonical:"+v,mainType.includes("Canonical (orbit 196 (k-"+k+")) "+v+" "+(v==="s"?"L":"W")));
 for(const [v,to]of [["p","d"],["q","p"],["r","q"]])check("whole.join:"+v,mainType.includes("nextColumns (columnSum "+v+" W) W i = columnSum "+to+" W i"));
 check("whole.join:s",mainType.includes("nextColumns (columnSum s L) L i = columnSum r W i"));
 for(const row of history.rows.slice(0,3)){
 const token="["+row.prefix.join(",")+"]",lo="["+row.low.join(",")+"]",hi="["+row.high.join(",")+"]";
 check("retained.row:"+row.name,mainType.includes(token)&&mainType.includes(lo)&&mainType.includes(hi));
 }
 check("strict.clocks",mainType.includes("k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3")&&main.includes("fourth_clock_steps k hkR"));
 check("same.actual.predecessors",main.split("actual_predecessor ").length===4&&main.includes("actual196_one_five_eleven_fifteen_incoming (k-3) W r hcanR hW"));
 check("ng.width.identification",["P","Q","R"].every(v=>main.includes("hwidth"+v+".symm.trans hnext"+v)));
 check("no.growing.alternative.omitted",by.ten_four_sixteen_forces_nongrowing.text.includes("(14+carry p (L-2))%10 ≤ 5")&&by.incoming_five_two_eight_four_profile.text.includes("five_two_forces_nongrowing")&&by.incoming_two_eleven_three_twelve_profile.text.includes("two_eleven_small_third_forces_nongrowing p L 3"));
 check("fourth.fifteen.complete",by.one_five_eleven_fifteen_fourth_scalar.text.includes("x = 8+9*c ∧ (x+b)/10 = c")&&by.one_five_eleven_fifteen_fourth_scalar.text.includes("rcases hb01 with rfl | rfl <;> rcases hc01 with rfl | rfl"));
 check("physical.boundaries",["L = 7 → c = 0 ∧ t = b","L = 8 → c = t","have hcases : L = 4 ∨ L = 5 ∨ L = 6"].every(x=>by.one_five_eleven_fifteen_physical.text.includes(x)));
 check("same.growing.selection",by.actual196_one_five_eleven_fifteen_incoming.text.includes("(k-1) L p hcanP hL5 hcols.1 hp1 hp2")&&by.actual196_one_five_eleven_fifteen_incoming.text.includes("hcols.2.2.2.symm.trans hbad"));
 check("selected.bits.retained",ex.endpoints.every(n=>ex.raw_public_types[n].endsWith("a+b ≤ 1 "))&&main.includes("h7,h8,hselected"));
 const failures=checks.filter(c=>!c.pass),pinChecks=checks.filter(c=>c.id.startsWith("input:")).length;
 return{schema:"p196-ten-four-sixteen-nine-source-author-checks-v1",status:failures.length?"FAIL":"PASS",source_checks:checks.length-pinChecks,input_checks:pinChecks,passed:checks.length-failures.length,failed:failures.length,checks,failures,qualification:"Pure source/API/provenance checks only; Lean, scalar enumeration, original/native/archive/parser and old-suite invocations all zero."};
}
module.exports={run,extract,declarations};
