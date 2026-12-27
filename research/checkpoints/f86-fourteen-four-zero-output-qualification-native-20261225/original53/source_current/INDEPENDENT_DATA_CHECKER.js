function independentFourFifteenth(input, fp) {
"use strict";
const F=input.files, E=input.evidence, checks=[], names=new Set();
const check=(name,pass)=>{if(names.has(name))throw Error("Duplicate check "+name);names.add(name);checks.push({name,pass:!!pass});};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const text=p=>{if(typeof F[p]!=="string")throw Error("Missing complete file "+p);return F[p];};
const j=p=>JSON.parse(text(p)), compact=s=>s.replace(/\s+/g," ").trim();
const rows=E.rows, actual=E.actual_tree.tree.filter(r=>r.type==="blob"), byPath=new Map(actual.map(r=>[r.path,r]));
const con=j("SOURCE_CONTRACT.json"), source=text(con.source.file), audit=text(con.audit.file);
const endpoint=con.endpoint.split(".").at(-1), module=con.module;
check("actual candidate commit",E.commit.sha==="82be700eac045dd95701d657bbb0c2463ad88db1");
check("actual sole early parent",E.commit.parents.length===1&&E.commit.parents[0].sha==="8313a23de78b00af38b079d42cd8668cbc92c4ae");
check("actual whole tree",E.commit.tree.sha==="50d3e838f228ebd1b2b9b389b5248d76c2355566");
check("actual packet tree",E.actual_tree.sha==="1516be083e15c4417b47ff3750759c4f4156b562"&&!E.actual_tree.truncated);
check("actual root-to-packet chain",E.root_to_packet.complete===true&&E.root_to_packet.root===E.commit.tree.sha&&E.root_to_packet.packet===E.actual_tree.sha);
check("34 complete candidate files",rows.length===34&&actual.length===34&&Object.keys(F).length===34);
check("complete local byte count",rows.reduce((n,r)=>n+r.bytes,0)===1547160);
for(const row of rows){
 const h=fp(text(row.path)),a=byPath.get(row.path);
 for(const k of ["bytes","sha256","git_blob_sha1"])check("complete body "+row.path+" "+k,h[k]===row[k]);
 check("actual blob "+row.path,!!a&&a.sha===h.git_blob_sha1);
 check("actual size "+row.path,!!a&&a.size===h.bytes);
 check("actual mode "+row.path,!!a&&a.mode==="100644");
}
const manifest=j("SOURCE_MANIFEST.json");
check("manifest excludes only itself",manifest.self_excluded==="SOURCE_MANIFEST.json"&&manifest.actual_file_count===34&&manifest.files.length===33);
check("manifest exact leaf set",same(manifest.files.map(r=>r.path).sort(),rows.map(r=>r.path).filter(p=>p!=="SOURCE_MANIFEST.json").sort()));
for(const row of manifest.files){
 const current=rows.find(r=>r.path===row.path);
 for(const k of ["bytes","sha256","git_blob_sha1"])check("manifest "+row.path+" "+k,!!current&&current[k]===row[k]);
 check("manifest mode "+row.path,row.mode==="100644");
}
check("exact 29-addition candidate delta",E.delta.files.length===29&&E.delta.files.every(r=>r.status==="added"&&r.filename.startsWith(E.root+"/"))&&E.delta.ahead_by===1&&E.delta.behind_by===0);
check("candidate delta exact current additions",same(E.delta.files.map(r=>r.filename.slice(E.root.length+1)).sort(),rows.map(r=>r.path).filter(p=>!E.early_tree.tree.some(t=>t.path===p)).sort()));
check("five early whole files",E.early_tree.tree.length===5&&!E.early_tree.truncated);
for(const row of E.early_tree.tree){const now=byPath.get(row.path);check("unchanged early row "+row.path,!!now&&same({mode:now.mode,type:now.type,size:now.size,sha:now.sha},{mode:row.mode,type:row.type,size:row.size,sha:row.sha}));}
const early=j("EARLY_READBACK.json");
for(const [p,r] of Object.entries(early.bindings)){const h=fp(text(p));for(const k of ["bytes","sha256","git_blob_sha1"])check("early complete identity "+p+" "+k,h[k]===r[k]);}
check("source exact published identity",fp(source).sha256==="355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c"&&fp(source).bytes===16321);
check("audit exact published identity",fp(audit).sha256==="fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1"&&fp(audit).bytes===8295);

function theoremType(body,name){const start=body.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const begin=start+("theorem "+name).length,end=body.indexOf(" := by",begin);if(end<0)throw Error("Missing proof delimiter");return body.slice(begin,end);}
function auditType(body){const start=body.indexOf("\nexample")+("\nexample").length,end=body.indexOf(" :=\n",start);if(start<8||end<0)throw Error("Missing literal audit");return body.slice(start,end);}
const old=text("pending/Pruning/Source.lean.txt"),oldAudit=text("pending/Pruning/Audit.lean.txt"),oldName="actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning";
const currentType=theoremType(source,endpoint),priorType=theoremType(old,oldName),currentAuditType=auditType(audit),priorAuditType=auditType(oldAudit);
check("source type is actual extracted bytes",currentType===con.full_public_type);
check("literal audit type is actual extracted bytes",currentAuditType===con.full_literal_audit_type);
check("old source type actual extracted bytes",priorType===con.original_public_type);
check("old audit type actual extracted bytes",priorAuditType===con.original_literal_audit_type);
for(const [name,t] of [["source",currentType],["audit",currentAuditType],["prior source",priorType],["prior audit",priorAuditType]])check(name+" initial LF exact",t.startsWith("\n"));
const arrowEnd="columnSum d L 9 = 17 →\n",split=t=>{const e=t.indexOf(arrowEnd);if(e<0)throw Error("Missing five-implication boundary");return[t.slice(0,e+arrowEnd.length),t.slice(e+arrowEnd.length)];};
const [prefix,newBody]=split(currentType),[oldPrefix,oldBody]=split(priorType),[auditPrefix,newAuditBody]=split(currentAuditType),[oldAuditPrefix,oldAuditBody]=split(priorAuditType);
check("entire original telescope and five implications unchanged",prefix===oldPrefix&&prefix===auditPrefix&&prefix===oldAuditPrefix);
const binderNames=[...prefix.matchAll(/\((\w+) : /g)].map(m=>m[1]);
check("exact 17 binders",same(binderNames,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
check("exact 14 proposition binders",binderNames.filter(x=>!["t","d","L"].includes(x)).length===14);
check("five conclusion implications unchanged",prefix.slice(prefix.indexOf("    columnSum d L 4 = 9")).split("→").length-1===5);
const sourceWrapper="    (\n"+oldBody+"\n    ) ∧\n",auditWrapper="    (\n"+oldAuditBody+"\n    ) ∧\n";
check("complete old source conclusion literal subexpression",newBody.startsWith(sourceWrapper));
check("complete old literal audit conclusion subexpression",newAuditBody.startsWith(auditWrapper));
const defStart=source.indexOf("def FourFourFifteenthSupport"),defEnd=source.indexOf("\n\nprivate theorem",defStart),definition=source.slice(defStart,defEnd);
const defBody=definition.slice(definition.indexOf(":=\n")+4).trimEnd(),nospace=s=>s.replace(/\s/g,"");
const expectedNew="(columnSum d L 10 = 14 → columnSum d L 14 = 4 → FourFourFifteenthSupport (columnSum d L) L)";
check("new conditional source conclusion only",nospace(newBody.slice(sourceWrapper.length))===nospace(expectedNew));
const literalDef=defBody.replace(/\bU\b/g,"(columnSum d L)");
check("new literal audit definition exact expansion",nospace(newAuditBody.slice(auditWrapper.length))===nospace("(columnSum d L 10 = 14 → columnSum d L 14 = 4 → ("+literalDef+"))"));
check("no support row deletion claimed",con.original_support_rows_deleted===0&&con.no_new_universal_premise===true);
const delta=j("PUBLIC_TYPE_DELTA.json");
check("all four recorded type strings independently extracted",delta.source_type_before===priorType&&delta.source_type_after===currentType&&delta.literal_type_before===priorAuditType&&delta.literal_type_after===currentAuditType);
check("full current definition recorded exactly",delta.full_definition.trimEnd()===definition);
const declarations=[...source.matchAll(/^(?:private )?(?:theorem|def)\s+(\S+)/gm)].map(m=>m[1]);
check("exact current declaration set",same(declarations,["FourFourFifteenthSupport","first_eight_coordinates","grand_width_fifteen","actual_width_seventeen","four_fifteenth_scalar","physical_four_fifteenth",endpoint]));
check("one public endpoint",same([...source.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),[endpoint]));
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"];
check("source exact options",same([...source.matchAll(/^set_option.*$/gm)].map(m=>m[0]),options));
check("audit exact options",same([...audit.matchAll(/^set_option.*$/gm)].map(m=>m[0]),options));
for(const [label,body] of [["source",source],["audit",audit]]){
 check(label+" no proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(body));
 check(label+" no warning suppression",!/^set_option\s+(?:linter|warning)/m.test(body));
 check(label+" prints exactly endpoint axioms",(body.match(/^#print axioms /gm)||[]).length===1&&body.includes("#print axioms "+(label==="source"?endpoint:con.endpoint)));
}
check("audit direct exact endpoint application",audit.endsWith("#print axioms "+con.endpoint+"\n")&&audit.includes(" :=\n  "+con.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
check("audit no duplicate binder intro",!/^\s*intro\s/m.test(audit));
check("old full result returned intact",source.includes("refine ⟨hOld, ?_⟩"));
check("private width derived inside original context",source.includes("have hL17 : 17 ≤ L := actual_width_seventeen\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n    hUfour hUfive hUseven"));

const copies=j("COPIED_PRIVATE_SPANS.json"),apis=j("API_BINDINGS.json");
check("three unchanged copied private declarations",copies.exact_private_copies.length===3);
for(const row of copies.exact_private_copies){
 const h=fp(row.body);
 for(const k of ["bytes","sha256","git_blob_sha1"])check("private copy binding "+row.name+" "+k,h[k]===row[k]);
 check("private copy exact old body "+row.name,old.includes(row.body));
 check("private copy exact new single body "+row.name,source.split(row.body).length-1===1);
 check("private copy original provider "+row.name,row.provider_commit==="b7289d7408a3ec8b7ec3b8a90bc07bdb506d6c01");
}
const carrySpan=copies.exact_carry_span,fourth=text("prior_fourth/OuterElevenTenEightSeventeenFourteenFourthColumn.lean");
for(const k of ["bytes","sha256","git_blob_sha1"])check("carry span identity "+k,fp(carrySpan.body)[k]===carrySpan[k]);
check("carry span original and destination exact",fourth.includes(carrySpan.body)&&source.split(carrySpan.body).length-1===1&&carrySpan.bytes===1959);
check("carry span original immutable provider",carrySpan.provider_commit==="363357c48db1515fbefd12f348633f98bf5a5e4d");
check("eight actual API headers",apis.headers.length===8);
for(const row of apis.headers){
 const provider=text(row.file),h=fp(provider),hh=fp(row.header);
 for(const k of ["bytes","sha256","git_blob_sha1"]){check("API provider binding "+row.name+" "+k,h[k]===row.provider[k]);check("API header binding "+row.name+" "+k,hh[k]===row[k]);}
 const at=provider.indexOf(row.header);
 check("API exact header content "+row.name,at>=0&&new RegExp("^(?:theorem|def) "+row.name+"(?:\\s|\\()").test(row.header));
 check("API exact UTF8 position "+row.name,at>=0&&fp(provider.slice(0,at)).bytes===row.utf8_offset&&row.occurrence===0);
}
for(const row of E.origins){
 const body=row.file==="reference/ThirdOriginal.lean"?input.third_source:text(row.file),h=fp(body);
 for(const k of ["bytes","sha256","git_blob_sha1"])check("authenticated origin "+row.file+" "+k,h[k]===row[k]);
 check("origin complete-body comparison "+row.file,row.complete_origin_read===true);
}
check("accepted Third source full body",fp(input.third_source).sha256==="3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31"&&fp(input.third_source).bytes===35489);
const thirdDefinition=input.third_source.slice(input.third_source.indexOf("def FourteenThirdColumn"),input.third_source.indexOf("\n\n",input.third_source.indexOf("def FourteenThirdColumn")));
check("Third exact U/T/R13 state",thirdDefinition.includes("U 13 = 9 ∧ T U L 13 = 9 ∧ R U L 13 = 9"));
check("Third reflected U/T cut orientation",thirdDefinition.includes("carry U (L - 14) = 0 ∧ carry (T U L) (L - 14) = 0"));
check("Third correlated R-cut branches",thirdDefinition.includes("Q U L 9 = 1 ∧ Q U L 13 = 9 ∧ carry (R U L) (L - 14) = 0")&&thirdDefinition.includes("Q U L 9 = 2 ∧ Q U L 13 = 0 ∧ carry (R U L) (L - 14) = 1"));
const accepted=j("authority/accepted_source_inputs51.json"),old50=j("authority/accepted_imports50.json"),cl=j("EXACT_SOURCE_CLOSURE.json"),histCl=j("historical/Fifth_EXACT_SOURCE_CLOSURE.json");
check("51 accepted complete records",accepted.accepted_count===51&&accepted.imports.length===51&&new Set(accepted.imports.map(r=>r.module)).size===51);
check("original50 complete records including unknown fields unchanged",same(accepted.imports.slice(0,50),old50.imports)&&old50.imports.length===50);
for(let i=0;i<50;i++)check("original accepted row exact "+i,same(accepted.imports[i],old50.imports[i]));
const third=j("authority/Third_ROOT_NATIVE_ACCEPTANCE.json"),fourteen=j("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json"),last=accepted.imports.at(-1),t=third.targets[0];
check("Third explicit original admission",third.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&third.accepted_modules===1&&third.accepted_endpoints===1&&third.targets.length===1);
check("Third original count 50 to51",third.accepted_inputs_before===50&&third.branch_closure_count_after===51&&third.global_union_count_claimed===false);
check("Third current source identity matches receipt",last.module===t.module&&same(last.source,t.source));
for(const k of ["bytes","sha256","git_blob_sha1"])check("Third current object matches original receipt "+k,last.object[k]===t.object[k]);
check("Third complete original target retained",same(last.original_acceptance.original_target,t));
check("Third actual admission commit",last.original_acceptance.commit==="d2bba2f512ddcb61104cb56683a7eb53519301fb");
check("Third receipt full current binding",fp(text("authority/Third_ROOT_NATIVE_ACCEPTANCE.json")).sha256===last.original_acceptance.sha256);
check("Third original null trace and replay key retained",t.trace_sha256===null&&t.canonical_replay_key===null&&last.original_acceptance.trace_sha256===null&&last.original_acceptance.canonical_replay_key===null);
check("Third physical Git and original mode distinguished",t.source.mode==="100644"&&t.source.original_zip_mode===420&&t.object.mode==="100644"&&t.object.original_zip_mode===420&&last.object.original_mode===420);
const row14=accepted.imports.find(r=>r.module.endsWith("FourteenPlateauSupport")),t14=fourteen.targets[0];
check("Fourteen already admitted exact source",row14.source.sha256===t14.source_sha256&&row14.source.bytes===t14.source_bytes);
check("Fourteen already admitted exact object",row14.object.sha256===t14.object.sha256&&row14.object.bytes===t14.object.bytes);
check("Fourteen exact admission identity",row14.original_acceptance.commit==="3da1c21b85a2ad7f3228dd405ad931fafb62840c"&&fourteen.status==="ACCEPTED_REPAIRED_FOURTEEN_ORIGINAL_THREE_STAGE_NATIVE");
const pd=j("PENDING_DEPENDENCIES.json");
check("exact two pending imports",pd.dependencies.length===2);
for(const dep of pd.dependencies){
 const rev=j(dep.genuine_source_review.file);
 for(const [kind,row] of [["source",dep.source],["audit",dep.audit],["review",dep.genuine_source_review]]){
  const h=fp(text(row.file));for(const k of ["bytes","sha256","git_blob_sha1"])check("pending "+dep.module+" "+kind+" "+k,h[k]===row[k]);
 }
 check("pending review actual schema "+dep.module,rev.schema===1&&rev.status==="PASS_UNCOMPILED"&&rev.module===dep.module&&rev.candidate.commit===dep.source_commit);
 check("pending review exact source and audit "+dep.module,rev.source.sha256===dep.source.sha256&&rev.audit.sha256===dep.audit.sha256);
 check("pending review no blocker "+dep.module,rev.blocking_findings.length===0);
 check("pending dependency object and admission remain null "+dep.module,dep.native_acceptance===null&&dep.object===null);
 check("pending direct imports source-derived "+dep.module,same([...text(dep.source.file).matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),cl.pending_graph[dep.module]));
}

check("accepted graph unchanged from authenticated historical closure",same(cl.accepted_graph,histCl.accepted_graph));
check("pending graph unchanged from authenticated historical closure",same(cl.pending_graph,histCl.pending_graph));
for(const row of accepted.imports)check("accepted graph exact imports "+row.module,same(cl.accepted_graph[row.module],row.imports));
check("target imports exactly Pruning",same([...source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning"]));
check("audit imports only exact target",same([...audit.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),[module]));
check("single target graph",same(Object.keys(cl.target_graph),[module])&&same(cl.target_graph[module],[pd.dependencies[1].module]));
check("exact graph union",same(cl.graph,{...cl.accepted_graph,...cl.pending_graph,...cl.target_graph}));
const order=cl.topological_order,graph=cl.graph;
check("54 unique topological nodes",order.length===54&&new Set(order).size===54&&same([...order].sort(),Object.keys(graph).sort()));
let project=0,std=0;
for(const [node,deps] of Object.entries(graph))for(const dep of deps){
 if(dep==="Std"||dep.startsWith("Std.")){std++;check("explicit standard edge "+node+" "+dep,dep==="Std");}
 else{project++;check("closed project edge "+node+" "+dep,Object.hasOwn(graph,dep));check("topological project edge "+node+" "+dep,order.indexOf(dep)<order.indexOf(node));}
}
check("exact project and standard edge counts",project===90&&std===5&&cl.project_edges===90&&cl.standard_edges===5);
const reachable=new Set();function visit(n){if(reachable.has(n))return;reachable.add(n);for(const d of graph[n])if(Object.hasOwn(graph,d))visit(d);}visit(module);
check("every graph node is needed by target",reachable.size===54);
const scope=j("SOURCE_SCOPE.json");
for(const [k,v] of Object.entries({accepted_inputs:51,pending_imports:2,new_modules:1,endpoints:1,total_nodes:54,project_edges:90,standard_edges:5,original_binders:17,original_premises:14,conclusion_implications:5}))check("operative scope "+k,scope[k]===v);
check("source-only current acceptance and object",scope.native_acceptance===null&&scope.new_object===null&&scope.independent_source_review===null&&cl.native_acceptance===null&&cl.new_object===null&&con.native_acceptance===null&&con.object===null);
const qual=j("HISTORICAL_REUSE_QUALIFICATION.json"),resolution=j("NATIVE_ADMISSION_RESOLUTION.json"),reuse=j("EXACT_PRIOR_REUSE.json"),priorManifest=j("historical/Fifth_SOURCE_MANIFEST.json");
check("historical admission resolution explicitly qualified",qual.current_module===module&&qual.admission_resolution_file==="NATIVE_ADMISSION_RESOLUTION.json"&&qual.qualification.includes("historical Fifth packet")&&resolution.early_source_commit!=="8313a23de78b00af38b079d42cd8668cbc92c4ae");
check("historical correct admission is still Third only",resolution.status==="THIRD_ONLY_GENUINE_ADMISSION_RESOLVED"&&resolution.admission.commit===last.original_acceptance.commit);
for(const row of reuse.exact_reuses){const h=fp(text(row.current_file));for(const k of ["bytes","sha256","git_blob_sha1"])check("historical reused body "+row.current_file+" "+k,h[k]===row[k]);for(const p of row.prior_files){const before=priorManifest.files.find(r=>r.path===p);check("authenticated historical record "+row.current_file+" "+p,!!before&&["bytes","sha256","git_blob_sha1"].every(k=>before[k]===row[k]));}}
function section(name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(source);if(!m)throw Error("Missing declaration "+name);const rest=source.slice(m.index+m[0].length),n=/\n(?:private theorem |theorem |def |#print|end )/.exec(rest);return source.slice(m.index,m.index+m[0].length+(n?n.index:rest.length));}
const physical=section("physical_four_fifteenth"),scalar=section("four_fifteenth_scalar"),width=section("actual_width_seventeen"),publicProof=source.slice(source.indexOf("theorem "+endpoint));
check("width uses single actual predecessor package",width.includes("OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation")&&width.includes("a, _p, V, W, ha, _hp, hVeight, hWV, hLW"));
check("width specializes actual U7 into grandparent prefix",width.includes("simpa only [hUseven] using hGrand")&&width.includes("[9,16,11,9,7,2,9,11]"));
check("width uses actual canonical ancestor",width.includes("canonical_admissible (orbit 196 (t - 2)) a V ha"));
check("all seven short widths explicitly ruled out",section("grand_width_fifteen").includes("V = 8 ∨ V = 9 ∨ V = 10 ∨ V = 11 ∨\n        V = 12 ∨ V = 13 ∨ V = 14"));
check("scalar no model or finite checker",!/(?:decide|native_decide|#eval|Finset|List\.range)/.test(scalar));
check("scalar obtains exact low bounds before splitting",scalar.includes("have hza : z + a ≤ 9 := by omega")&&scalar.includes("have hvb : v + b ≤ 9 := by omega")&&scalar.includes("have hv : v = 2 * z + a := by omega")&&scalar.includes("have hzBound : z ≤ 4 := by omega"));
check("scalar modular simplification is explicitly bounded",scalar.includes("Nat.mod_eq_of_lt hzLt, Nat.mod_eq_of_lt hzaLt"));
check("scalar exhaustive z and actual bit splits",scalar.includes("z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4")&&["a","b","c"].every(x=>scalar.includes(x+" = 0 ∨ "+x+" = 1")));
check("scalar split tactic structure only four cases commands",(scalar.match(/all_goals rcases/g)||[]).length===4&&(scalar.match(/all_goals omega/g)||[]).length===1);
check("all column accesses internally bounded",physical.includes("(hL : 17 ≤ L)")&&physical.includes("have hi13 : 13 < L := by omega")&&physical.includes("have hi15 : 15 < L := by omega"));
check("physical regular branch selected using U14=4",physical.includes("have hwrong : U 14 = 3 := hThree.1")&&physical.includes("(hUfourteen : U 14 = 4)"));
check("physical low15 carries are 011",physical.includes("have hULow15 : carry U 15 = 0")&&physical.includes("have hTLow15 : carry (T U L) 15 = 1")&&physical.includes("have hRLow15 : carry (R U L) 15 = 1"));
for(const [row,ctx] of [["U","hU"],["(T U L)","hT"],["(R U L)","hR"]]){
 check("same row reflected recurrence "+row,physical.includes("(folded_carry_transition "+row+" L 15 hi15 "+ctx+".2.2.2.1).2"));
 check("same row reflected bit bound "+row,physical.includes("(carry_bounded "+row+" L "+ctx+".2.2.1 (L - 16) (Nat.sub_le L 16))"));
}
check("scalar q is actual Q15",physical.includes("(T U L 15) (R U L 15) (Q U L 15) (carry (R U L) (L - 15))"));
check("all scalar equations joined in exact orientation",physical.includes("hURec15.symm hT15form hTRec15.symm hR15form hRRec15 hQ15form"));
check("prior correlated Q9 cut branches retained",physical.includes("rcases hJoinFour")&&physical.includes("have hd : carry (R U L) (L - 15) = 0")&&physical.includes("have hd : carry (R U L) (L - 15) = 1"));
check("same canonical U,T,R constructed",publicProof.includes("canonical_admissible (orbit 196 t) d L hcan")&&publicProof.includes("admissible_next (columnSum d L) L hUad")&&publicProof.includes("admissible_next (T (columnSum d L) L) L hTad"));
check("same exact Third and Fourth projections",publicProof.includes("(hOld.1.1.2 hUten) (hOld.1.2 hUten) hUfourteen"));
check("same exact all17 public call arguments",publicProof.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine"));
const author=j("AUTHOR_DATA_CHECKS.json");
check("author exact independent reproduction",same(E.author_reproduction,author)&&author.check_count===672&&author.failed_count===0);
check("no original or proof execution in reproduction",E.author_reproduction.native_processes===0&&E.author_reproduction.model_processes===0&&E.author_reproduction.original_provider_requests===0);
const failed=checks.filter(r=>!r.pass);
return {schema:1,status:failed.length?"FAIL_INDEPENDENT_SOURCE_DATA":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",candidate_commit:E.commit.sha,check_count:checks.length,failed_count:failed.length,failed,checks,coverage:{current_complete_files:34,current_bytes:1547160,origin_whole_comparisons:E.origins.length,accepted_records:51,pending_dependencies:2,total_nodes:54,project_edges:90,standard_edges:5},author_reproduction:{check_count:672,exact_records:JSON.stringify(E.author_reproduction)===JSON.stringify(author)},execution:{Lean:0,model:0,controller:0,helper:0,original_provider:0,ref:0},qualification:"String, JSON, exact-type, hash and graph verification supports the separately recorded complete mathematical source review. It does not execute the Lean proof or assert kernel acceptance."};
}

