function verifyNative285QualifierPeer(I) {
"use strict";
const J=I.author_input,U=Function(J.byte_utility.source+";return P196RawDataBytes;")();
const id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const checks=[],check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
const F=J.files,O=J.old_files,b=O.source.content,s=F.source.content;
const bad="NormalizationBridge.outer_large_overflow",good="OverflowNormalizationNine.outer_large_overflow";
const M="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput";
const A=JSON.parse(F.api.content),OA=JSON.parse(O.api.content),C=JSON.parse(F.closure.content),OC=JSON.parse(O.closure.content),X=JSON.parse(F.inverse.content);
const E=A.endpoints.find(e=>e.module===M),OE=OA.endpoints.find(e=>e.module===M),f=J.sources["P196.Foundations.LychrelDigitSums"];
check("byte utility exact",id(J.byte_utility.source).computed_git_blob===J.byte_utility.git_blob);
for(const [kind,files]of [["selected",F],["historical",O]])for(const [k,r]of Object.entries(files)){const z=id(r.content);check(kind+" complete "+k,z.bytes===r.bytes&&z.sha256===r.sha256&&z.computed_git_blob===r.git_blob);}
check("independent selected readback",s===I.repaired_source&&id(s).computed_git_blob==="d109976d9f33b38c40453a4758911400c616c729");
check("held historical source exact",b===I.held_source&&id(b).computed_git_blob==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d");
check("held accepted Foundation exact",f===I.held_foundation&&id(f).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("only one qualified identifier changes",b.split(bad).length===2&&s.split(good).length===2&&b.replace(bad,good)===s&&s.replace(good,bad)===b);
check("exact observed247:4 site",b.split("\n")[246].indexOf(bad)===4&&s.split("\n")[246]===b.split("\n")[246].replace(bad,good));
check("six byte increase and unchanged lines",id(s).bytes-id(b).bytes===6&&s.split("\n").length===b.split("\n").length);
check("imports options namespace openings literal",eq(b.match(/^(?:import|open|set_option) .+$/gm),s.match(/^(?:import|open|set_option) .+$/gm)));
const at=f.indexOf("theorem outer_large_overflow "),ns=[];
for(const line of f.slice(0,at).split("\n")){const n=line.match(/^namespace\s+(\S+)/),e=line.match(/^end(?:\s+(\S+))?\s*$/);if(n)ns.push(n[1]);if(e){if(e[1]){const j=ns.lastIndexOf(e[1]);if(j>=0)ns.splice(j);}else ns.pop();}}
check("unique public helper in correct namespace",at>=0&&f.indexOf("theorem outer_large_overflow ",at+1)<0&&eq(ns,["OverflowNormalizationNine"]));
check("accepted exact four-input type",f.slice(at).startsWith("theorem outer_large_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1 := by"));
check("SAME r admissibility already derived",s.includes("NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr"));
check("existing ten equality supplies helper bound",s.includes("have hRZero : columnSum r W 0 = 10 := by omega\n  have hrG : carry (columnSum r W) W = 1 :=\n    "+good+" (columnSum r W) W hrAdm (by omega)"));
check("full13 callers unchanged",E.arity===13&&eq(E.argument_order,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"])&&eq(E.argument_order,OE.argument_order));
check("whole public header and result unchanged",E.full_header===OE.full_header&&E.full_result===OE.full_result&&s.includes(E.full_header+E.header_delimiter));
check("full header matches held cohort boundary",E.full_header+E.header_delimiter===I.held_endpoint.source_header+I.held_endpoint.source_proof_delimiter);
check("full audit literal and exact identity",F.audit.content===I.held_audit&&id(F.audit.content).computed_git_blob==="3ae30c13466874cec9561ea5b670835c3e824ac6");
check("complete audit header and application",F.audit.content.split(E.full_example_header+E.header_delimiter).length===2&&F.audit.content.includes("exact "+E.endpoint+"\n    "+E.argument_order.join(" ")));
check("source and audit axiom declarations retained",s.includes("#print axioms "+E.theorem_name)&&F.audit.content.includes("#print axioms "+E.endpoint));
check("generic companion and support literals unchanged",eq(A.endpoints.filter(x=>x.module!==M),OA.endpoints.filter(x=>x.module!==M))&&eq(A.full_support_definitions,OA.full_support_definitions));
check("API only identity propagation",F.api.content===O.api.content.split(O.source.git_blob).join(F.source.git_blob).replace('"bytes": 19149','"bytes": 19155').replace(O.source.sha256,F.source.sha256));
check("types only source pin propagation",F.types.content===O.types.content.replace(O.source.git_blob,F.source.git_blob));
check("four full inverse pairs",X.files.length===4&&X.file_count===4);
let stages=0,positions=0;
for(const file of X.files){check("whole before/after "+file.key,file.before===O[file.key].content&&file.after===F[file.key].content);let cur=file.before;
 for(const q of file.stages){stages++;positions+=q.occurrences;check("forward "+file.key+"/"+q.label,cur===q.before&&cur.split(q.find).length-1===q.occurrences&&cur.split(q.find).join(q.replace)===q.after);cur=q.after;}
 check("complete forward "+file.key,cur===file.after);
 for(const q of [...file.stages].reverse()){check("inverse "+file.key+"/"+q.label,cur===q.after&&cur.split(q.replace).join(q.find)===q.before);cur=q.before;}
 check("complete reverse "+file.key,cur===file.before);
}
check("eight stages nine positions",stages===8&&positions===9&&X.stage_count===8&&X.position_count===9);
check("one source stage",X.files.find(x=>x.key==="source").stages.length===1);
check("same22-source closure and order",C.rows.length===22&&C.module_count===22&&eq(C.roots,OC.roots)&&eq(C.ordered,OC.ordered));
let changed=0;
for(const row of C.rows){const old=OC.rows.find(x=>x.module===row.module),raw=J.sources[row.module],z=id(raw);
 check("source identity and actual imports "+row.module,z.computed_git_blob===row.computed_git_blob&&z.sha256===row.sha256&&z.bytes===row.bytes&&eq([...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),row.imports));
 if(!eq(row,old)){changed++;check("only repaired closure row changes",row.module===M&&eq(row.imports,old.imports));}
}
check("exactly one closure row changed",changed===1);
const R=JSON.parse(I.original285_report);
check("complete saved285 report identity",id(I.original285_report).computed_git_blob==="e0f4c7b44be2f2d25fcbdc1d4a33be8117fa5fe2");
check("observed failed build without replay or axiom phase",R.status==="failed"&&eq(Object.keys(R.phases).sort(),["build","rules"])&&R.phases.build.returncode===1&&R.phases.rules.status==="passed");
check("exact unknown-identifier diagnosis and historical source",R.phases.build.diagnostic_tail.includes("ZeroGapActualSource35NextGrowingOutput.lean:247:4: unknown identifier '"+bad+"'")&&R.source_modules_sha256[M]===O.source.sha256);
check("author157 exact once execution recorded",I.author_reproduction.executions===1&&I.author_reproduction.byte_exact===true&&I.author_reproduction.result_raw===I.author_checks&&id(I.author_checks).computed_git_blob==="376d693e80fd53f5c48e5900ce36eead09572c1b"&&JSON.parse(I.author_checks).checks_passed===157);
check("author executable exact",id(I.author_verifier).computed_git_blob==="fbde6cb305dbf90162dab498eeb1f71eaea45dc8");
check("no new proof bypass",!/\b(?:sorry|admit|native_decide|run_tac|implemented_by)\b/.test(s));
check("native and runtime pending",A.native===null&&A.runtime_admission===null&&I.native===null&&I.provider_acquisitions===0);
return {schema:"p196-native285-qualifier-independent-source-peer-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,scope:{sources_changed:1,identifier_replacements:1,full_actual_arguments:13,source_closure:22,inverse_pairs:4,inverse_stages:8,inverse_positions:9},author157_reproduced_once:true,native:null,provider_acquisitions:0};
}