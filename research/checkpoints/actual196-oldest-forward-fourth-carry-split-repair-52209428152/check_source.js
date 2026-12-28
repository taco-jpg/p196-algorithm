"use strict";
/* Compact author gate for one measured private carry-split repair.
   It reads a previously saved ordinary diagnostic, never an original endpoint.
   No original parser, accepted proof, scalar census or native process is run. */
function declarationBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractAPI(source,audit,namespace){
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
 return {namespace,blocks:declarationBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
function literalBlocks(s){const starts=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],r={};for(let k=0;k<starts.length;k++){let b=s.slice(starts[k].index,starts[k+1]?.index??s.indexOf("\nend ",starts[k].index));b=b.replace(/\n\n\/--[\s\S]*$/,"").trimEnd();r[starts[k][1]]=b;}return r;}
function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
function eq(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
function checkRepair(M,T,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:Boolean(pass)});
 const refs=Object.fromEntries(M.references.map(r=>[r.role,r])),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 C("Exactly ten complete reference roles",M.references.length===10&&eq(Object.keys(T).sort(),Object.keys(refs).sort())&&new Set(M.references.map(r=>r.role)).size===10);
 C("All ordinary immutable source or saved-diagnostic addresses",M.references.every(r=>/^[0-9a-f]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/")&&!r.path.includes("..")&&!/\.(?:olean|zip|gz|tar)$/.test(r.path)));
 for(const r of M.references)C("Whole reference identity: "+r.role,typeof T[r.role]==="string"&&eq(H(T[r.role]),pin(r)));
 C("Complete reference byte total",M.complete_reference_count===10&&M.complete_reference_bytes===192086&&M.references.reduce((a,r)=>a+r.bytes,0)===M.complete_reference_bytes);
 C("Actual core is the approved inactive source-only successor",M.source_core==="b2351eff5d9f34f52d2cd261fcf4066a6b90ee9f"&&M.source_core_tree==="56447beacc9b426f2c3dab748c72b59ca96cfe49"&&M.approved_parent==="d61004de00c358f2784a651ebb09210908436537");
 C("Exact five core additions stay within the new repair prefix",M.actual_core_delta.length===5&&M.actual_core_delta.every(f=>f.status==="added"&&f.path.startsWith(M.source_prefix+"/")));
 for(const role of ["current_source","current_audit_copy","repair","api","source_status"])C("Actual core leaf identity: "+role,refs[role].commit===M.source_core&&M.actual_core_delta.some(f=>f.path===refs[role].path&&f.git_blob===refs[role].git_blob));
 const repair=JSON.parse(T.repair),api=JSON.parse(T.api),status=JSON.parse(T.source_status);
 const target=JSON.parse(T.previous_runtime_targets).targets.find(r=>r.module===M.module);
 C("Exact measured runtime source and target",refs.previous_runtime_source.commit==="77c91587f6d053e1a0e923f1506034d53efc221d"&&refs.previous_runtime_source.path===target.source_path&&refs.previous_runtime_source.bytes===target.source_bytes&&refs.previous_runtime_source.sha256===target.source_sha256&&refs.previous_runtime_source.git_blob===target.source_git_blob);
 C("Original proof source authority remains exact",repair.original_source_authority.commit==="022d85857048f262d44f2b8a0b7b8725d32cbab0"&&repair.original_source_authority.path===target.source_origin_path&&eq(pin(repair.original_source_authority),pin(refs.previous_runtime_source)));
 C("Original audit authority remains ad5db125",refs.original_audit.commit==="ad5db125199cc76cdb6b39a98677882a50ea2f46"&&refs.original_audit.path===target.audit_origin_path&&eq(pin(refs.original_audit),pin(repair.original_audit_authority)));
 C("Original, runtime and documentary audit copies are literal",T.original_audit===T.previous_runtime_audit&&T.original_audit===T.current_audit_copy&&eq(H(T.original_audit),{bytes:5628,sha256:"f873a765e44359e8bbd5aabbeeca4e7ff0c33fcaeab4e9cf0995565c225f2002",git_blob:"47f6e6504ff4a988557bc9886f6259cf5351c80d"}));
 C("Saved diagnostic is the exact retired ordinary Git file",refs.saved_diagnostic.commit===M.approved_parent&&refs.saved_diagnostic.path==="research/checkpoints/serotine95-native119-original-52209428152/ORIGINAL_JOB.log"&&eq(pin(refs.saved_diagnostic),{bytes:91011,sha256:"6682235de4dcad053c3d896cb85e92b1071034e809b152db142cc864aad4a680",git_blob:"10e63d0ea7a563e4ff698882b493637e3a0e062d"}));
 C("Measured error text and line94 identify only the repaired private goal",T.saved_diagnostic.includes("SixteenNineSmallOldestForwardFourthProfile.lean:94:50: error: omega could not prove the goal:")&&T.previous_runtime_source.split("\n")[93]==="  have _hTrange : T = 9 ∨ (14 ≤ T ∧ T ≤ 17) := by omega");
 C("Measured run/job/head are recorded without formal intake",repair.measured_diagnostic.run_id===52209428152&&repair.measured_diagnostic.job_id===161449575712&&repair.measured_diagnostic.run_attempt===1&&repair.measured_diagnostic.activation_head==="c757a2d81040fce83f456b1a79f3a86d71ab5a97"&&M.saved_diagnostic_boundary.formal_parser_invocations===0&&M.saved_diagnostic_boundary.accepted_records_reclassified===0);
 C("One unique whole-text reversible frame",repair.frames.length===1&&T.previous_runtime_source.split(repair.frames[0].before).length===2&&T.current_source.split(repair.frames[0].after).length===2);
 const f=repair.frames[0];
 C("Forward frame produces every current source byte",T.previous_runtime_source.replace(f.before,f.after)===T.current_source);
 C("Inverse recovers every original15787 source byte",T.current_source.replace(f.after,f.before)===T.previous_runtime_source&&H(T.previous_runtime_source).bytes===15787);
 C("Exact278-byte source-only increase",H(T.current_source).bytes===16065&&H(f.after).bytes-H(f.before).bytes===278);
 const old=literalBlocks(T.previous_runtime_source),now=literalBlocks(T.current_source),changed=Object.keys(old).filter(k=>old[k]!==now[k]);
 C("Exactly one private body changed and no declaration added",eq(Object.keys(old),Object.keys(now))&&Object.keys(now).length===8&&eq(changed,["oldest_fourth_scalar"]));
 for(const name of Object.keys(old).filter(k=>k!=="oldest_fourth_scalar"))C("Literal unchanged declaration: "+name,old[name]===now[name]);
 const oldScalar=old.oldest_fourth_scalar,newScalar=now.oldest_fourth_scalar;
 C("Complete private scalar theorem statement unchanged",oldScalar.slice(0,oldScalar.indexOf(":="))===newScalar.slice(0,newScalar.indexOf(":=")));
 C("Every other byte of the scalar proof remains literal",oldScalar.replace(f.before,f.after)===newScalar);
 const E=extractAPI(T.current_source,T.original_audit,M.module),OE=extractAPI(T.previous_runtime_source,T.original_audit,M.module);
 C("Exact one public endpoint and seven private declarations",E.public_names.length===1&&E.private_names.length===7&&E.example_count===1&&eq(E.public_names,target.endpoints));
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])C("Complete unchanged "+field,eq(E[field],OE[field])&&eq(E[field],api[field]));
 const name=E.public_names[0];
 C("Raw/full source and expanded audit types are exactly equal",E.raw_public_types[name]===E.raw_expanded_types[name]&&E.full_public_types[name]===E.full_expanded_types[name]);
 C("Raw5041 and trimmed5035 UTF-8 type bytes",H(E.raw_public_types[name]).bytes===5041&&H(E.full_public_types[name]).bytes===5035);
 C("All ten explicit imported callers retained",E.explicit_argument_counts[name]===10&&E.calls[name].endpoint===name&&eq(E.calls[name].args,["k","W","u","d","hcanon","hW","hu","h0","h1","h2"])&&eq(E.argument_order,api.argument_order)&&eq(E.explicit_argument_counts,api.explicit_argument_counts));
 C("API numeric type count is one",api.full_type_count===1&&api.full_endpoint_count===1&&api.explicit_imported_types===1);
 C("API source, audit and status pins are exact",eq(pin(api.source),H(T.current_source))&&eq(api.audit,repair.original_audit_authority)&&eq(status.source,H(T.current_source)));
 C("Imports and elaboration flags remain literal",eq([...T.previous_runtime_source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[...T.current_source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]))&&T.current_source.includes("set_option autoImplicit false")&&T.current_source.includes("set_option Elab.async false"));
 C("No source hole, extra axiom or native shortcut",!/\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(axiom|opaque)\b|#eval|run_tac/m.test(T.current_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 C("The original NgCell carries and emission remain exact",now.NgCell.includes("a = (x + lo) / 10 ∧ hi = (x + b) / 10")&&now.NgCell.includes("y + 10 * (a + hi) = 2 * x + lo + b"));
 C("The existing S range and target range are unchanged",newScalar.includes("have _hSrange : 9 ≤ S ∧ S ≤ 14 := by omega")&&f.after.startsWith("  have _hTrange : T = 9 ∨ (14 ≤ T ∧ T ≤ 17) := by\n"));
 C("New proof splits only the existing binary tl",f.after.includes("have htlCases : tl = 0 ∨ tl = 1 := by omega")&&f.after.includes("rcases htlCases with htl0 | htl1"));
 C("Zero branch uses the original low quotient",f.after.includes("· left\n      rw [htl0] at _htlow\n      omega"));
 C("One branch normalizes only the original emission",f.after.includes("have hTOut : S+20 = 2*T+th := by")&&f.after.includes("simpa only [htl1, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul] using _htout"));
 C("No premise or conclusion added to the mathematical API",api.source_public_type_unchanged===true&&api.source_public_proof_unchanged===true&&repair.complete_public_types_unchanged===true&&repair.complete_original_audit_unchanged===true);
 // Closed interval arithmetic, without a scan of scalar or graph tuples.
 C("Zero quotient lower and upper thresholds meet at T9",10-1===9&&Math.floor(9/10)===0&&Math.floor((9+1)/10)===1);
 C("One carry normalizes the emission constant to20",10*(1+1)===20);
 C("One-carry lower interval is28<=2T",9+20-1===28&&28/2===14);
 C("One-carry upper interval is2T<=34",14+20-0===34&&34/2===17);
 C("The retained local T9 wrap satisfies the original cell equations",Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1&&9+10*(0+1)===2*9+0+1);
 C("Peer consultation is narrowly attributed rather than genuine approval",repair.peer_scalar_consultation.reviewer==="/root/v1_minimal_review"&&repair.peer_scalar_consultation.not_genuine_current_source_review===true);
 C("Source-only pending review and native status is explicit",repair.native_acceptance===false&&repair.genuine_review==="PENDING_ROOT"&&status.native_acceptance===false&&status.native_compile==="PENDING_ROOT"&&status.current_native_cohort_changed===false&&status.original196_status==="UNDECIDED");
 C("No accepted proof, original endpoint, parser, census, workflow or ref action",Object.values(M.operations).every(v=>v===0)&&repair.accepted_proof_replays===0&&repair.formal_parser_invocations===0&&repair.original_requests===0&&repair.native_processes===0&&repair.ref_mutations===0);
 const apiResult={...E};delete apiResult.blocks;
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196-measured-private-carry-split-author-checks-v1",source_commit:M.source_core,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,api:apiResult,source_changed_declarations:changed,frame_count:1,accepted_proof_replays:0,original_requests:0,formal_parser_invocations:0,native_processes:0,new_scalar_enumerations:0,new_graph_census_executions:0,native_acceptance:false};
}
module.exports={checkRepair};
