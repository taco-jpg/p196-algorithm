"use strict";
const {H}=require("./hash_runtime.js");
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
const SPEC={"core":"c5de7bedfc04f42525c383222aef38fa60c7c1ad","final":"5e472c96a69c8ccb177be5a1dad209e82c6ab27c","module":"P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound","endpoints":["P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound.incoming_one_six_high_third_bounds","P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound.actual196_one_six_high_third_bounds"],"suffix":"\n#print axioms P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound.incoming_one_six_high_third_bounds\n#print axioms P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound.actual196_one_six_high_third_bounds\n","source_pin":{"commit":"c5de7bedfc04f42525c383222aef38fa60c7c1ad","path":"research/checkpoints/actual196-one-six-high-third-axiom-print-adapter/sources/OneSixHighThirdIncomingBound.lean.txt","bytes":8922,"sha256":"f5177705c4091b6354c5d31355870364621c0a673cb4da4f935974b24013e42e","git_blob":"720c153ab31597de61dcff9d4520c359810de728"},"audit_pin":{"commit":"c5de7bedfc04f42525c383222aef38fa60c7c1ad","path":"research/checkpoints/actual196-one-six-high-third-axiom-print-adapter/sources/ImportedAudit.lean.txt","bytes":1204,"sha256":"5ca02dc1033a66eb74e8723a50c41add4816dcaa2c338efe0876fb564b86a5fb","git_blob":"eec62273e0100cb46a47aa7c3ef69f09e203cc1f"}};
function checkAdapter(manifest,files){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),j=k=>JSON.parse(files[k]);
 const add=(id,passed)=>checks.push({id,passed:passed===true});
 add("Exact current adapter authority",manifest.schema==="p196-one-six-axiom-print-adapter-independent-inputs-v1"&&manifest.reviewed_commit===SPEC.core&&manifest.author_final===SPEC.final);
 add("Exact13 complete ordinary inputs",manifest.reference_count===13&&Object.keys(manifest.references).length===13&&Object.keys(files).length===13);
 let bytes=0;for(const[k,r]of Object.entries(manifest.references)){add("Whole ordinary reference "+k,/^[0-9a-f]{40}$/.test(r.commit)&&!r.path.startsWith("/")&&!r.path.split("/").includes("..")&&!/\.(olean|gz|zip|tar|log)$/.test(r.path)&&typeof files[k]==="string"&&eq(H(files[k]),pin(r)));bytes+=H(files[k]).bytes;}
 add("Exact complete272188 bytes",bytes===272188&&bytes===manifest.total_reference_bytes);
 const cur=extractNative119(files.source,files.audit,SPEC.module),old=extractNative119(files.original_source,files.original_audit,SPEC.module),api=j("API_BINDINGS.json"),d=j("ADAPTER.json"),od=j("adapter_core"),prior=j("prior_report");
 add("Actual adapted source pin",eq(H(files.source),pin(SPEC.source_pin)));
 add("Actual adapted audit pin",eq(H(files.audit),pin(SPEC.audit_pin)));
 add("Source exactly original8698 plus224",files.source===files.original_source+SPEC.suffix&&H(files.original_source).bytes===8698&&H(files.source).bytes===8922);
 add("Audit exactly original980 plus224",files.audit===files.original_audit+SPEC.suffix&&H(files.original_audit).bytes===980&&H(files.audit).bytes===1204);
 add("Exact common224 suffix",H(SPEC.suffix).bytes===224&&d.exact_source_suffix===SPEC.suffix&&d.exact_audit_suffix===SPEC.suffix&&SPEC.suffix==="\n"+SPEC.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
 const commands=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("Both originals contain zero diagnostic commands",commands(files.original_source).length===0&&commands(files.original_audit).length===0);
 add("Source exact two complete endpoint commands",eq(commands(files.source),SPEC.endpoints));
 add("Audit exact two complete endpoint commands",eq(commands(files.audit),SPEC.endpoints));
 add("Source commands are after closed namespace",files.source.indexOf("#print axioms ")>files.source.lastIndexOf("end "+SPEC.module));
 add("Exactly14 declarations12private2public",Object.keys(cur.blocks).length===14&&cur.private_names.length===12&&eq(cur.public_names,SPEC.endpoints));
 for(const[n,b]of Object.entries(old.blocks))add("Whole literal proof declaration "+n,cur.blocks[n]===b);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])add("Current original API and genuine map "+k,eq(cur[k],old[k])&&eq(cur[k],api[k])&&eq(cur[k],prior[k]));
 add("Both complete imported types equal public types",eq(cur.raw_public_types,cur.raw_expanded_types)&&cur.example_count===2);
 for(let i=0;i<2;i++){const n=SPEC.endpoints[i];add("Exact caller and lengths "+n,eq(cur.calls[n],old.calls[n])&&cur.explicit_argument_counts[n]===[6,7][i]&&H(cur.raw_public_types[n]).bytes===[227,239][i]&&H(cur.full_public_types[n]).bytes===[221,233][i]);}
 add("Current API numeric2 and exact schema",api.schema==="p196-full-source-api-bindings-v1"&&api.full_type_count===2&&api.full_endpoint_count===2&&typeof api.explicit_imported_types==="number"&&api.explicit_imported_types===2&&api.native_acceptance===false);
 for(const role of ["source","audit"]){add("Current API "+role+" whole identity",eq(pin(api[role]),H(files[role])));add("Original "+role+" authority preserved",d["original_"+role].commit==="4752fac4016e45aad500d10cc0aeb0f637393463"&&d["original_"+role].path===manifest.references["original_"+role].path&&eq(pin(d["original_"+role]),H(files["original_"+role])));add("Current "+role+" origin and core leaf",manifest.references[role].commit===SPEC.core&&manifest.authority.core_delta.files.some(f=>f.path===manifest.references[role].path&&f.git_blob===manifest.references[role].git_blob));}
 add("Current adapter complete after pins",eq(d.source_after,H(files.source))&&eq(d.audit_after,H(files.audit)));
 add("Actual documentary binding changes only two identity fields",od.source_core===null&&od.source_identity_binding_pending===true&&d.source_core===SPEC.core&&d.source_identity_binding_pending===false&&eq({...d,source_core:null,source_identity_binding_pending:true},od));
 add("Core exactly5ADD under adapter prefix",manifest.authority.core.sha===SPEC.core&&eq(manifest.authority.core.parents,["8b1eb08fb0707dc6063cb8063fc76ff85f65dd90"])&&manifest.authority.core_delta.files.length===5&&manifest.authority.core_delta.files.every(f=>f.status==="added"&&f.path.startsWith("research/checkpoints/actual196-one-six-high-third-axiom-print-adapter/")));
 add("Author final sole core parent and exact2file delta",manifest.authority.final.sha===SPEC.final&&eq(manifest.authority.final.parents,[SPEC.core])&&manifest.authority.final_delta.files.length===2&&manifest.authority.final_delta.files.some(f=>f.path.endsWith("/ADAPTER.json")&&f.status==="modified")&&manifest.authority.final_delta.files.some(f=>f.path.endsWith("/PUBLICATION_READBACK.json")&&f.status==="added"));
 add("Original whole mathematical genuine130 remains authority",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit==="4752fac4016e45aad500d10cc0aeb0f637393463"&&prior.checks_passed===130&&prior.checks_failed===0&&prior.complete_declaration_count===14&&prior.independent_findings===15&&prior.blockers.length===0);
 add("Historical130 and actual returned receipt separately attributed",j("prior_checks").checks_passed===130&&j("prior_receipt").whole_returned_runner.checks_passed===130&&j("prior_receipt").whole_returned_runner.checks_failed===0&&manifest.prior_mathematical_review.counts_separately_attributed===true&&manifest.prior_mathematical_review.reexecuted===false);
 add("Root author8 separately attributed",j("AUTHOR_CHECKS.json").checks_passed===8&&j("AUTHOR_CHECKS.json").checks_failed===0&&j("AUTHOR_CHECKS.json").checks.length===8);
 add("Existing native harness demands both axiom sets",files.native_controller.includes('assert set(compile_axioms)==set(target["endpoints"])')&&files.native_controller.includes('assert set(audit_axioms)==set(target["endpoints"])')&&files.native_controller.includes('assert audit_axioms==compile_axioms'));
 add("No proof native stage or acceptance changes",d.new_declarations===0&&d.proof_changes===0&&d.native_stage_changes===0&&d.native_acceptance===false&&d.original196_status==="UNDECIDED");
 add("Ordinary-only zero-operation boundary",manifest.boundary.ordinary_complete_text_only===true&&["original_requests","opaque_body_reads","native_processes","accepted_replays","census_executions","ref_mutations","workflow_changes"].every(k=>manifest.boundary[k]===0));
 const bad=checks.filter(c=>!c.passed);return{schema:"p196-one-six-axiom-print-adapter-independent-checks-v1",status:bad.length?"FAIL":"PASS",reviewed_commit:SPEC.core,checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,prior_mathematical_checks_separately_attributed:130,author_checks_separately_attributed:8,full_type_count:2,raw_type_bytes:[227,239],trimmed_type_bytes:[221,233],explicit_callers:[6,7],source_suffix_bytes:224,audit_suffix_bytes:224,native_acceptance:false};
}
if(typeof module!=="undefined")module.exports={checkAdapter};
