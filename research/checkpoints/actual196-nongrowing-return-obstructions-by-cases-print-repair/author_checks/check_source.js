const {H}=require('./hash_runtime.js');
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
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


function checkTask19Repair(files){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),get=k=>{if(typeof files[k]!=="string")throw Error("Missing complete reference "+k);return files[k];},eq=(a,b)=>canonical(a)===canonical(b),pin=(text,p)=>["bytes","sha256","git_blob"].every(k=>H(text)[k]===p[k]);
 const before=get("original/source"),originalAudit=get("original/audit"),proof=get("current/proof-only/NongrowingReturnObstructions.lean.txt"),source=get("current/sources/NongrowingReturnObstructions.lean.txt"),audit=get("current/sources/ImportedAudit.lean.txt"),delta=JSON.parse(get("current/REPAIR_DELTA.json")),adapter=JSON.parse(get("current/ADMISSION_ADAPTER.json")),api=JSON.parse(get("current/API_BINDINGS.json")),oldAPI=JSON.parse(get("original/API_BINDINGS.json")),status=JSON.parse(get("current/SOURCE_STATUS.json"));
 const a=extractNative119(source,audit,api.module),b=extractNative119(before,originalAudit,api.module),p=extractNative119(proof,originalAudit,api.module);
 ok("original source whole pin",pin(before,delta.original_source));ok("original audit whole authority",pin(originalAudit,delta.original_audit_authority));ok("proof-only whole pin",pin(proof,delta.proof_only_source));ok("adapted source whole pin",pin(source,adapter.source_after));ok("adapted audit whole pin",pin(audit,adapter.audit_after));
 ok("two exact proof frames",delta.frames.length===2);let forward=before,inverse=proof;
 for(const fr of delta.frames){ok("unique before frame "+fr.id,forward.split(fr.before).length===2);forward=forward.replace(fr.before,fr.after);const oldBlock=b.blocks[fr.declaration],newBlock=p.blocks[fr.declaration],i=oldBlock.indexOf(fr.before),j=newBlock.indexOf(fr.after);
  ok("same declaration frame position "+fr.id,i>=0&&i===j);ok("whole changed declaration "+fr.id,oldBlock.replace(fr.before,fr.after)===newBlock);ok("literal declaration prefix "+fr.id,oldBlock.slice(0,i)===newBlock.slice(0,j)&&pin(oldBlock.slice(0,i),fr.unchanged_declaration_prefix_pin));ok("literal negative and remaining public tail "+fr.id,oldBlock.slice(i+fr.before.length)===newBlock.slice(j+fr.after.length)&&pin(oldBlock.slice(i+fr.before.length),fr.unchanged_negative_and_remaining_tail_pin));ok("same-proposition by_cases wrapper "+fr.id,/by_cases (hsmall : 6 ≤ W|hn : carry \(columnSum p L\) L = 0)\n/.test(fr.after)&&/· exact (hsmall|hn)\n\s+apply False\.elim\n$/.test(fr.after));}
 for(const fr of [...delta.frames].reverse()){ok("unique inverse frame "+fr.id,inverse.split(fr.after).length===2);inverse=inverse.replace(fr.after,fr.before);}ok("all original proof bytes forward",forward===proof);ok("all original proof bytes inverse",inverse===before);ok("exact112 proof bytes added",H(proof).bytes-H(before).bytes===112&&delta.proof_byte_delta===112);
 ok("all23 declaration names",Object.keys(b.blocks).length===23&&eq(Object.keys(b.blocks),Object.keys(p.blocks)));
 for(const n of Object.keys(b.blocks)){ok("literal declaration header "+n,b.blocks[n].split(":=")[0]===p.blocks[n].split(":=")[0]);if(!delta.frames.some(fr=>fr.declaration===n))ok("literal unaffected declaration "+n,b.blocks[n]===p.blocks[n]);}
 ok("twenty-one other declarations literal",delta.unchanged_declarations.length===21&&eq(delta.unchanged_declarations,Object.keys(b.blocks).filter(n=>!delta.frames.some(fr=>fr.declaration===n))));
 ok("same exact print suffix",source===proof+adapter.same_exact_suffix&&audit===originalAudit+adapter.same_exact_suffix);ok("573-byte suffix identity",H(adapter.same_exact_suffix).bytes===573&&pin(adapter.same_exact_suffix,adapter.suffix_pin));
 ok("five fully qualified print commands",adapter.same_exact_suffix==="\n"+a.public_names.map(n=>"#print axioms "+n+"\n").join(""));
 ok("zero original print commands",!/^#print axioms\b/m.test(before)&&!/^#print axioms\b/m.test(originalAudit));ok("five current source prints",(source.match(/^#print axioms /gm)||[]).length===5);ok("five current audit prints",(audit.match(/^#print axioms /gm)||[]).length===5);
 ok("original audit exact prefix",audit.slice(0,originalAudit.length)===originalAudit);ok("source adapter no proof changes",eq(a.blocks,p.blocks));ok("original audit is explicitly modified only by adapter",adapter.original_audit_preserved_as_prefix_not_claimed_byte_identical===true&&delta.audit_unchanged_by_proof_repair===true);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ok("old and repaired complete API "+key,eq(a[key],b[key]));ok("proof-only complete API "+key,eq(a[key],p[key]));ok("current API binding "+key,eq(a[key],api[key]));ok("original API binding "+key,eq(b[key],oldAPI[key]));}
 ok("all five public endpoints",a.public_names.length===5&&a.example_count===5&&api.explicit_imported_types===5);
 ok("all exact raw lengths",eq(a.public_names.map(n=>H(a.raw_public_types[n]).bytes),[197,147,211,165,1125]));
 ok("all exact caller counts",eq(a.public_names.map(n=>a.explicit_argument_counts[n]),[7,6,8,7,8]));
 for(const n of a.public_names){ok("full raw source audit equality "+n,a.raw_public_types[n]===a.raw_expanded_types[n]);ok("exact full caller "+n,a.calls[n].endpoint===n&&eq(a.calls[n].args,a.argument_order[n]));}
 ok("two original unavailable tactics",(before.match(/\bby_contra\b/g)||[]).length===2);ok("zero current unavailable tactics",!/\bby_contra\b|\bnorm_num\b/.test(source));ok("no proof holes",!/^\s*(?:axiom|constant)\b|\b(?:sorry|admit)\b/m.test(source));
 const pre=s=>s.slice(0,[...s.matchAll(/^(?:private )?(?:theorem|def)\b/gm)][0].index);ok("imports options and prefix literal",pre(before)===pre(proof));ok("dependency bindings literal",eq(api.dependencies,oldAPI.dependencies));ok("two accepted direct imports only",api.dependencies.direct_imports.length===2&&api.dependencies.direct_imports.every(x=>/^ACCEPTED_/.test(x.status)));
 ok("old genuine whole authority",pin(get("historical/COMBINED_REVIEW.json"),delta.historical_genuine));ok("old reviewer not new approval",status.current_genuine===null&&status.native_acceptance===false&&/Native117.*now authors/.test(status.author_disclosure));
 const source26=get("closure/task26/source"),audit26=get("closure/task26/audit"),api26=extractNative119(source26,audit26,"P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"),binding26=JSON.parse(get("closure/task26/CURRENT_BINDING.json"));
 ok("Task26 sealed current source pin",pin(source26,binding26.source_origin));ok("Task26 original audit pin",pin(audit26,binding26.audit_origin));ok("Task26 no unavailable tactics",!/\bby_contra\b|\bnorm_num\b/.test(source26));ok("Task26 source/audit admission prints",(source26.match(/^#print axioms /gm)||[]).length===1&&(audit26.match(/^#print axioms /gm)||[]).length===1);
 const source42=get("closure/task42/source"),audit42=get("closure/task42/audit"),review42=JSON.parse(get("closure/task42/COMBINED_REVIEW.json")),api42=extractNative119(source42,audit42,"P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier");
 ok("Task42 exact current reviewed source",review42.source_origin_commit==="1b0d188edbf6a724f2689e5874ebd00dd5b2b655"&&pin(source42,review42.source));
 ok("Task42 no known unavailable tactics",!/\bby_contra\b|\bnorm_num\b/.test(source42));ok("Task42 eight source/audit prints",(source42.match(/^#print axioms /gm)||[]).length===8&&(audit42.match(/^#print axioms /gm)||[]).length===8);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok("Task42 current genuine interface "+key,eq(api42[key],review42[key]));
 ok("Task42 one same-name current Task26 supplier",source42.includes("import P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier")&&source42.includes("FiveTwoNineReturnFrontier.actual196_five_two_nine_return_frontier"));
 ok("Task26 one same-name current Task19 supplier",source26.includes("import P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions")&&source26.includes("NongrowingReturnObstructions.actual196_one_five_twelve_fourth_ge_seven"));
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-task19-std-wrapper-print-author-checks-v1",source_core:"d4dd47094b774c9f434dda4784121108ee850c91",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,old_arithmetic_suites:0,native_processes:0,original_or_parser_invocations:0,workflow_or_ref_actions:0,qualification:"Exact compatibility, admission suffix and existing supplier-interface checks only; no mathematical suite, native proof or original transcript is executed. R134's existing Task42 genuine is attributed, not repeated."};
}
module.exports={checkTask19Repair};
