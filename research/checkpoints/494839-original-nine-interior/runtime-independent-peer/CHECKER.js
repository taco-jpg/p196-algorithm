function checkNine(C,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v}),p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),ws=x=>x.replace(/\s+/g," ").trim();
const A=C.api,S=C.source,D=C.driver,M=new Map(C.closure.modules.map(x=>[x.module,x])),P=new Map(C.providers.map(x=>[x.module,x]));
eq("whole source",H.textPin(S),p(A.subject.source));eq("API source bytes",S,A.subject.source_text);eq("whole driver",H.textPin(D),p(A.imported_type_driver.source));eq("API driver bytes",D,A.imported_type_driver.source_text);
eq("counts",[A.own_declarations.length,A.public_types.length,A.ordered_audits.length,A.direct_defining_contracts.length,M.size,C.authority.rows.length],[12,11,8,26,17,15]);
eq("private helper only",A.own_declarations.filter(x=>x.visibility==="private").map(x=>x.name),["path_append"]);
const ready=new Set(),edges=[];for(const m of C.closure.modules){
eq(m.module+" full source",H.textPin(m.source_text),p(m.source));
const imports=[...m.source_text.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));eq(m.module+" imports",imports,m.imports);ok(m.module+" topological",imports.every(x=>ready.has(x)||["Std","Lean"].includes(x)));ready.add(m.module);
for(const x of imports)edges.push({from:m.module,to:x,kind:M.has(x)?"project":"sdk"});
if(P.has(m.module)){eq(m.module+" accepted source",p(m.source),p(P.get(m.module).source));eq(m.module+" accepted object",p(m.object),p(P.get(m.module).object));}
else{ok(m.module+" pending only",[A.subject.module,A.current_pending_parent.module].includes(m.module));ok(m.module+" no accepted object",m.object==null);}
}
eq("whole graph edges",edges,C.closure.edges);eq("edge counts",edges.reduce((a,e)=>(a[e.kind]++,a),{project:0,sdk:0}),{project:19,sdk:1});
for(const r of C.authority.rows){ok(r.module+" actual supplier",P.has(r.module));if(P.has(r.module)){eq(r.module+" authority source",p(r.source),p(P.get(r.module).source));eq(r.module+" authority object",p(r.object),p(P.get(r.module).object));}}
eq("parent source peer",C.parentPeer.source,A.current_pending_parent.source);eq("parent API peer",C.parentPeer.api,A.current_pending_parent.api);eq("parent native status",C.parentPeer.status,"CLOSED_UNCHANGED_SOURCE_ONLY_UNCOMPILED");
const parent=new Map([...C.parentApi.own_declarations,...C.parentApi.direct_defining_contracts].map(d=>[d.qualified_name,d]));
for(const d of [...A.own_declarations,...A.direct_defining_contracts]){const m=M.get(d.module);ok(d.qualified_name+" supplier",!!m);if(m){eq(d.qualified_name+" complete extent",m.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);eq(d.qualified_name+" source",p(d.source),p(m.source));}
eq(d.qualified_name+" header identity",H.textPin(d.full_header),p(d.header_identity));eq(d.qualified_name+" body identity",H.textPin(d.full_declaration),p(d.declaration_identity));
if(d.module!==A.subject.module){const q=parent.get(d.qualified_name);ok(d.qualified_name+" retained contract",!!q);if(q){eq(d.qualified_name+" retained header",d.full_header,q.full_header);eq(d.qualified_name+" retained body",d.full_declaration,q.full_declaration);}}}

const examples=[...D.matchAll(/^example : ([\s\S]*?) :=\n  ([A-Za-z0-9_.]+)\s*$/gm)];eq("all11 examples",examples.length,11);
for(let i=0;i<A.public_types.length;i++){const t=A.public_types[i],d=A.own_declarations.find(x=>x.qualified_name===t.qualified_name);ok("public declaration "+i,!!d&&d.visibility==="public");if(d){eq("type header "+i,t.full_header,d.full_header);eq("complete type "+i,t.full_type,d.full_type);}if(examples[i]){eq("driver complete type "+i,ws(examples[i][1]),ws(t.full_type));eq("driver declaration "+i,examples[i][2],t.qualified_name);}}
eq("source local labels",S.split("\n").filter(x=>x.startsWith("#print axioms ")),A.ordered_audits.map(x=>"#print axioms "+x.replace(A.subject.module+".","")));
eq("driver full labels",D.split("\n").filter(x=>x.startsWith("#print axioms ")),A.ordered_audits.map(x=>"#print axioms "+x));
eq("driver declared counts",[A.imported_type_driver.public_types,A.imported_type_driver.ordered_audits],[11,8]);
ok("child namespace",D.includes("namespace "+A.subject.module+".ImportedPublicTypes"));ok("no bare Word",!/(?<![A-Za-z0-9_.])Word\b/.test(D));ok("no proof escape/eval",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(S+"\n"+D));
const v=C.inverse;eq("inverse before hash",H.textPin(v.before.source_text),p(v.before.pin));eq("inverse after hash",H.textPin(v.after.source_text),p(v.after.pin));eq("inverse current bytes",v.after.source_text,S);eq("one nine_path region",v.edits.map(e=>e.name),["nine_path"]);
let f=v.before.source_text;for(const e of v.edits){eq("unique forward region",f.split(e.before).length,2);f=f.replace(e.before,e.after);ok("header not edited",!e.before.includes("theorem ")&&!e.after.includes("theorem "));}eq("whole forward",f,S);
let r=S;for(const e of [...v.edits].reverse()){eq("unique reverse region",r.split(e.after).length,2);r=r.replace(e.after,e.before);}eq("whole reverse",r,v.before.source_text);
const headers=t=>[...t.matchAll(/^(?:private )?(?:def|theorem)\s+[A-Za-z0-9_.]+[\s\S]*?:=/gm)].map(x=>x[0]);
eq("all12 full headers preserved",headers(S),headers(v.before.source_text));eq("header count",headers(S).length,12);
ok("explicit low bound",S.includes("(hs : s.low ≤ 1) (he : Transition s 9 t)"));ok("all three transfer bounds",S.includes("(hb : b ≤ 1) (hl : low ≤ 1) (hh : high ≤ 1)"));ok("zero case",S.includes("| zero => exact PairPath.nil _"));ok("actual terminal",S.includes("(actual_terminal L q ha)"));ok("no noncomputable data",!/^noncomputable\s+(?:def|abbrev)/m.test(S));
return{schema:"P196_RUNTIME_ORIGINAL_NINE_INTERIOR_WHOLE_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,driver_execution:0,provider_execution:0,trajectory_evaluation:0,original_endpoint_requests:0};
}
