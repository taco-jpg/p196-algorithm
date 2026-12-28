(function verifyQ13Source02(B,G,H){
"use strict";
const I=JSON.parse(B.inputs),checks=[];
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function check(name,value,detail){checks.push({name,status:value?"PASS":"FAIL",...(detail===undefined?{}:{detail})});}
for(const r of I.roles){const p=G.textPin(B[r.role]||"");check("full ordinary identity "+r.role,eq(p,r.pin),p);}
const j=x=>JSON.stringify(x,null,2)+"\n",parse=eval(B.parser),old=B.oldSource,S=B.source,A=JSON.parse(B.api),OA=JSON.parse(B.oldAPI),D=JSON.parse(B.dependencies),OD=JSON.parse(B.oldDependencies),R=JSON.parse(B.required105),M=JSON.parse(B.actualMap),inv=JSON.parse(B.sourceInverse);
const generated=eval(B.sourceGenerator)({inputs:B.sourceGeneratorInputs,oldSource:old},G);
check("whole source generation",generated.source===S);check("whole source inverse generation",generated.inverse===B.sourceInverse);
const MB={inputs:B.metadataGeneratorInputs,oldSource:old,source:S,oldAPI:B.oldAPI,oldDependencies:B.oldDependencies,sourceInverse:B.sourceInverse,parser:B.parser};
const mg=eval(B.metadataGenerator)(MB,G);
for(const key of ["api","dependencies","apiInverse","dependenciesInverse"])check("whole metadata reproduction "+key,mg[key]===B[key]);
check("exactly two source groups",inv.groups.length===2);
let f=old;for(const e of inv.groups){check("unique forward region "+e.name,f.indexOf(e.old)===e.offset_utf16&&f.indexOf(e.old,e.offset_utf16+1)===-1);f=f.slice(0,e.offset_utf16)+e.new+f.slice(e.offset_utf16+e.old.length);}
check("complete independent forward equality",f===S);
let rev=S;for(const e of [...inv.groups].reverse()){check("exact reverse region "+e.name,rev.slice(e.offset_utf16,e.offset_utf16+e.new.length)===e.new);rev=rev.slice(0,e.offset_utf16)+e.old+rev.slice(e.offset_utf16+e.new.length);}
check("complete independent inverse equality",rev===old);
function metadataInverse(role,beforeText,afterText){const v=JSON.parse(B[role]),before=JSON.parse(beforeText),after=JSON.parse(afterText);function apply(doc,reverse){const o=JSON.parse(JSON.stringify(doc));for(const e of reverse?[...v.groups].reverse():v.groups){check(role+" current key "+e.path.join("."),e.path.length===1);const pres=reverse?e.before_present:e.after_present;if(pres)o[e.path[0]]=reverse?e.before:e.after;else delete o[e.path[0]];}return o;}check(role+" before pin",eq(v.before,G.textPin(beforeText)));check(role+" after pin",eq(v.after,G.textPin(afterText)));check(role+" full forward",j(apply(before,false))===afterText);check(role+" full reverse",j(apply(after,true))===beforeText);}
metadataInverse("apiInverse",B.oldAPI,B.api);metadataInverse("dependenciesInverse",B.oldDependencies,B.dependencies);
const oldDs=parse(old),newDs=parse(S);check("24 declarations",oldDs.length===24&&newDs.length===24);check("API complete declaration count",A.own_declarations.length===24);
for(let n=0;n<newDs.length;n++){const d=newDs[n],o=oldDs[n],a=A.own_declarations[n];check("declaration identity "+d.name,o.name===d.name&&o.kind===d.kind&&o.private===d.private);for(const k of ["name","kind","private","start_utf16","end_utf16","header_start_utf16","header_end_utf16","text","header"])check("own "+d.name+" "+k,eq(a[k],d[k]));check("own body hash "+d.name,eq(a.complete_body_computed_pin,G.textPin(d.text)));check("own header hash "+d.name,eq(a.complete_header_computed_pin,G.textPin(d.header)));const expectedBodyChange=["q13_last_three_specialization","returning_phase_eleven_nine_fifth_low_twelve_zero"].includes(d.name);check("exact changed-body set "+d.name,(o.text!==d.text)===expectedBodyChange);check("exact changed-header set "+d.name,(o.header!==d.header)===(d.name==="q13_last_three_specialization"));if(d.name.startsWith("returning_"))check("byte-exact public type "+d.name,o.header===d.header);}
check("public endpoint names exact",eq(A.public_endpoint_names,OA.public_endpoint_names)&&A.public_endpoint_names.length===2);
check("public definitions exact",eq(A.public_definitions,OA.public_definitions)&&A.public_definitions.every(name=>newDs.find(x=>x.name===name).text===oldDs.find(x=>x.name===name).text));
check("literal imports exact",eq(S.match(/^import .+$/gm),old.match(/^import .+$/gm))&&eq(A.imports,OA.imports));
check("literal options exact",eq(S.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&eq(A.options,OA.options));
check("no source shortcut",!/^\s*(axiom|opaque|unsafe|sorry|admit)\b/m.test(S)&&!/\bnative_decide\b/.test(S));
check("no linter disabling",!/\bset_option\s+linter\./.test(S));
check("unused binder renamed only",newDs.find(x=>x.name==="q13_last_three_specialization").text===oldDs.find(x=>x.name==="q13_last_three_specialization").text.replace("(exit19 :","(_exit19 :"));
check("original private exit19 is genuinely unused",([...oldDs.find(x=>x.name==="q13_last_three_specialization").text.matchAll(/\bexit19\b/g)]).length===1);
check("public phase11 body changes only qualified name",newDs.find(x=>x.name==="returning_phase_eleven_nine_fifth_low_twelve_zero").text===oldDs.find(x=>x.name==="returning_phase_eleven_nine_fifth_low_twelve_zero").text.replace("have ht := even_edge_last_output","have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output"));
check("one fully qualified terminal call",([...S.matchAll(/NeutralNineCap\.EightBulkEvenTerminalBoundary\.even_edge_last_output/g)]).length===1);
check("accepted terminal namespace exists",B.provider_EvenTerminal.includes("namespace NeutralNineCap.EightBulkEvenTerminalBoundary"));
const terminal=parse(B.provider_EvenTerminal).find(x=>x.name==="even_edge_last_output");
check("accepted terminal public",terminal&&!terminal.private);
check("same terminal supplier exact",A.supplier_declarations.find(x=>x.role==="EvenTerminal"&&x.name==="even_edge_last_output").text===terminal.text);
const frameLines=B.provider_Frames.split("\n").filter(x=>/^\s*\{\s*lowIn\s*:=/.test(x));
check("actual frame table76",frameLines.length===76);
for(const token of ["highIn := 1","lowHead0 := [0]","highLeft0 := [0]","targetLeft := []","targetRight := [5]"])check("phase20 literal "+token,frameLines[20].includes(token));
const interp=JSON.parse(B.interpretation);
check("actual phase20 frame interpretation exact",interp.terminal_application.frame20_literal===frameLines[20]);
check("terminal application text exact",S.includes(interp.terminal_application.complete_text)&&eq(G.textPin(interp.terminal_application.complete_text),interp.terminal_application.computed_pin));
const op=oldDs.find(x=>x.name==="returning_phase_eleven_nine_fifth_low_twelve_zero").text;
check("terminal existing arguments retained",interp.terminal_application.complete_text.replace("NeutralNineCap.EightBulkEvenTerminalBoundary.","")===op.slice(op.indexOf("  have term20 :"),op.indexOf("  have exit19 :")));
check("same accepted94 supplier metadata",A.supplier_declarations.length===94&&eq(A.supplier_declarations,OA.supplier_declarations));
check("same26 alias metadata",A.private_aliases.length===26&&eq(A.private_aliases,OA.private_aliases));
check("same16 full provider identities",A.complete_supplier_files.length===16&&eq(A.complete_supplier_files,OA.complete_supplier_files));
const providers={};
for(const row of A.complete_supplier_files){const text=B["provider_"+row.role];providers[row.module]=text;check("provider full identity "+row.role,eq(G.textPin(text),row.pin));const accepted=R.records[row.module];check("provider accepted source "+row.role,accepted&&accepted.source_sha256===row.pin.sha256);check("provider imports "+row.role,eq((text.match(/^import .+$/gm)||[]).map(l=>l.slice(7).trim()),row.imports));}
for(const d of A.supplier_declarations){const text=providers[d.module];check("supplier full body "+d.module+"."+d.name,text.slice(d.start_utf16,d.end_utf16)===d.text);check("supplier exact header "+d.module+"."+d.name,text.slice(d.header_start_utf16,d.header_end_utf16)===d.header);check("supplier body pin "+d.module+"."+d.name,eq(G.textPin(d.text),d.complete_body_computed_pin));check("supplier header pin "+d.module+"."+d.name,eq(G.textPin(d.header),d.complete_header_computed_pin));}
for(const x of A.private_aliases){const defining=x.defining_module===A.module?S:providers[x.defining_module];const d=parse(defining).find(d=>d.name===x.alias),target=parse(providers[x.supplier_module]).find(d=>d.name===x.supplier_declaration);check("alias complete body "+x.alias,d&&eq(G.textPin(d.text),x.complete_alias_computed_pin));check("alias private supplier "+x.alias,target&&target.private&&eq(G.textPin(target.text),x.supplier_body_computed_pin));check("alias exact private name "+x.alias,d&&d.text.includes(String.fromCharCode(96)+x.private_name));}
check("required105 complete records",Object.keys(R.records).length===105&&R.order.length===105);
check("actual625 map count",Object.keys(M).length===625);
check("required target absent",!M[A.module]&&!R.records[A.module]);
for(const [name,record]of Object.entries(R.records)){check("entire accepted record "+name,eq(record,M[name]));for(const imp of record.imports||[])if(R.records[imp])check("dependency first "+name+" <- "+imp,R.order.indexOf(imp)<R.order.indexOf(name));}
const seen=new Set(),dfs=[];function visit(name){if(seen.has(name))return;seen.add(name);const r=R.records[name];if(!r)throw Error("missing accepted dependency "+name);for(const imp of r.imports||[])if(imp.startsWith("P196."))visit(imp);dfs.push(name);}for(const imp of A.imports)visit(imp);
check("complete exact DFS prerequisite order",eq(dfs,R.order));
check("dependencies retain actual required bytes",eq(D.required_accepted,G.textPin(B.required105))&&eq(D.required_accepted,OD.required_accepted));
check("dependencies retain all accepted order",eq(D.accepted_order,OD.accepted_order)&&eq(D.accepted_order,R.order));
check("logical106 includes only new source",D.logical_order.length===106&&eq(D.logical_order,[...R.order,A.module]));
check("zero pending imports",D.pending_imports.length===0&&A.accepted_provider_route.pending_imports.length===0);
check("current record source binding",D.current_record.source===JSON.parse(B.namespace).source_path&&D.current_record.source_git_blob===G.textPin(S).git_blob&&D.current_record.source_sha256===G.textPin(S).sha256);
check("current record endpoints unchanged",eq(D.current_record.endpoints,OD.current_record.endpoints));
check("current target object null",D.current_record.object===null);
check("new source runtime identities null",Object.values(D.runtime).filter(v=>v===null).length===6&&D.runtime.recompile_accepted===false);
const sr=JSON.parse(B.strictReceipt),tr=JSON.parse(B.targetReceipt),guard=JSON.parse(B.originalGuard);
check("original strict receipt source exact",tr.source_sha256===G.textPin(old).sha256&&tr.module===A.module);
check("same strict receipt nested",eq(sr,tr.build));
check("strict failure no timeout",sr.exit_code===1&&sr.status==="failed"&&sr.wall_timeout===false);
check("strict diagnostic exact digest",sr.log_sha256===G.textPin(B.strictLog).sha256);
check("unused binder diagnostic",B.strictLog.includes(":350:5: error: unused variable `exit19`"));
check("missing identifier diagnostic",B.strictLog.includes(":616:15: error: unknown identifier 'even_edge_last_output'"));
check("error-generated sorryAx unaccepted",B.strictLog.includes("sorryAx")&&tr.stage==="strict_compile"&&tr.status==="failed");
check("permanent original guard",guard.status==="CONSUMED_FOREVER_NO_REPEAT"&&guard.producer.commit==="e5151a17f421238aab93e39c2b565b3806787cd2");
check("strict resource limits unchanged",sr.cpu_limit_seconds===1200&&sr.wall_limit_seconds===1210&&sr.address_space_limit_bytes===8589934592&&sr.LEAN_NUM_THREADS==="1");
check("historical source root authority binding",JSON.parse(B.oldSourceRoot).source.git_blob===G.textPin(old).git_blob);
check("current API source binding",eq(A.source,G.textPin(S)));
for(const r of A.actual_attachment_reuse)check("current full attachment span "+r.endpoint,eq(G.textPin(S.slice(r.current_start_utf16,r.current_end_utf16)),r.body));
check("author interpretation source",eq(interp.source,G.textPin(S)));
check("no compiler action",A.compile_executed===false&&A.source_repair.compile_executed===false);
return{schema:"p196.e8-thirteen-late-carry-source02.author-static-checks.v1",status:checks.every(x=>x.status==="PASS")?"PASS_SOURCE_REPAIR_UNCOMPILED":"FAIL",source:G.textPin(S),passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks,finite_enumerations:0,compiler_invocations:0,accepted_proof_replays:0,original_requests:0,ref_actions:0};
})
