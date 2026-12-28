const {H}=require("./hash_runtime.js");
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


function checkTask30Binder(input){
 const f=input.files,m=input.metadata,checks=[],test=(id,p)=>checks.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const get=k=>{if(typeof f[k]!=="string")throw Error("Missing whole input "+k);return f[k];};
 const old=get("original/source.lean.txt"),now=get("current/sources/TenThirteenEightReturnObstruction.lean.txt"),audit=get("original/sources/ImportedAudit.lean.txt"),copy=get("current/sources/ImportedAudit.lean.txt");
 const delta=JSON.parse(get("current/REPAIR_DELTA.json")),api=JSON.parse(get("current/API_BINDINGS.json")),oldApi=JSON.parse(get("original/API_BINDINGS.json")),status=JSON.parse(get("current/SOURCE_STATUS.json")),prior=JSON.parse(get("historical/COMBINED_REVIEW.json")),donorDelta=JSON.parse(get("donor/REPAIR_DELTA.json"));
 const namespace="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction",before=zeroBranchBlocks(old),after=zeroBranchBlocks(now),a=extractNative119(now,copy,namespace),b=extractNative119(old,audit,namespace),frame=delta.frames[0];
 test("Actual original source pin",H(old).bytes===24986&&H(old).git_blob==="d5abe424c150c7308e6fa93909ee158ddc0e4c1f"&&H(old).sha256==="c09babdcabb1776b100f78a062427628b5897be08575cbef4ddeb7c33d99d145");
 test("Actual current source pin",H(now).bytes===24987&&H(now).git_blob==="99a4028594fe561ca267fd2181ab9eb228a1334a"&&H(now).sha256==="85337e5f04613c3942404704d812481a2f06bcbb98f0c7b934cbd9ce00c9a756");
 test("Exact original audit remains literal",copy===audit&&H(copy).bytes===3433&&H(copy).git_blob==="edd9eb22704517bf4a62e1634d7bae54f13c558d");
 test("Exactly one reversible frame",delta.frames.length===1&&frame.count===1&&old.split(frame.before).length===2&&now.split(frame.after).length===2);
 test("Exact whole forward",old.replace(frame.before,frame.after)===now);
 test("Exact whole inverse",now.replace(frame.after,frame.before)===old);
 test("Single underscore byte addition",H(now).bytes===H(old).bytes+1&&delta.source_byte_delta===1&&H(frame.before).bytes===195&&H(frame.after).bytes===196);
 test("Only private unused binder spelling changes",frame.before===before.one_six_second_scalar&&frame.after===after.one_six_second_scalar&&frame.after===frame.before.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)")&&frame.before.split("(ha : a ≤ 1)").length===2);
 test("Private proposition and binder position retained",frame.before.replace("(ha : a ≤ 1)","(BOUND_NAME : a ≤ 1)")===frame.after.replace("(_ha : a ≤ 1)","(BOUND_NAME : a ≤ 1)"));
 test("Private scalar proof body remains literal",frame.before.slice(frame.before.indexOf(":= by"))===frame.after.slice(frame.after.indexOf(":= by")));
 test("All31 declarations remain in the same order",Object.keys(before).length===31&&eq(Object.keys(before),Object.keys(after)));
 for(const name of Object.keys(before)){
  if(name!=="one_six_second_scalar")test("Whole literal declaration "+name,before[name]===after[name]);
  test("Literal proof or definition body "+name,before[name].slice(before[name].indexOf(":="))===after[name].slice(after[name].indexOf(":=")));
 }
 test("Exactly30 other declarations literal",Object.keys(before).filter(n=>before[n]===after[n]).length===30&&delta.all_other_declarations_literal===30&&delta.all_declarations===31);
 test("Old measured Task16 donor declaration exact",zeroBranchBlocks(get("donor/before.lean.txt")).one_six_second_scalar===frame.before);
 test("Current repaired Task16 donor declaration exact",zeroBranchBlocks(get("donor/after.lean.txt")).one_six_second_scalar===frame.after);
 const donorFrame=donorDelta.frames.find(x=>x.name==="one_six_second_scalar");
 test("Exact same Root donor repair frame",!!donorFrame&&donorFrame.before===frame.before&&donorFrame.after===frame.after);
 test("Measured donor evidence remains donor-scoped",delta.measured_donor_run===52224972507&&delta.measured_donor_job===161499370511&&donorDelta.source_failed_run===delta.measured_donor_run&&donorDelta.source_failed_job===delta.measured_donor_job&&delta.task30_native_attempt_claimed===false);
 test("Same namespace and four public declarations",api.module===namespace&&a.public_names.length===4&&eq(a.public_names,b.public_names)&&eq(api.endpoints,a.public_names));
 test("Numeric full endpoint and audit counts four",api.full_type_count===4&&api.full_endpoint_count===4&&api.explicit_imported_types===4&&a.example_count===4);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  test("Literal original actual "+key,eq(a[key],b[key]));
  test("Complete current published "+key,eq(a[key],api[key]));
  test("Complete original published "+key,eq(a[key],oldApi[key]));
  test("Historical genuine complete "+key,eq(a[key],prior[key]));
 }
 test("Exact four raw type byte lengths",eq(a.public_names.map(n=>H(a.raw_public_types[n]).bytes),[197,211,244,1225]));
 test("Exact explicit caller counts",eq(a.public_names.map(n=>a.explicit_argument_counts[n]),[7,8,11,9]));
 for(const ep of a.public_names){
  test(ep+" complete raw audit equality",a.raw_public_types[ep]===a.raw_expanded_types[ep]);
  test(ep+" complete trimmed audit equality",a.full_public_types[ep]===a.full_expanded_types[ep]);
  test(ep+" exact imported caller",a.calls[ep].endpoint===ep&&eq(a.calls[ep].args,a.argument_order[ep])&&a.calls[ep].args.length===a.explicit_argument_counts[ep]);
  const short=ep.split(".").at(-1);test(ep+" whole public proof literal",before[short]===after[short]);
 }
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),options=s=>[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
 test("Exact three imports retained",eq(imports(old),imports(now))&&eq(imports(now),api.direct_imports)&&eq(imports(now),oldApi.dependencies.direct_imports.map(x=>x.module))&&imports(now).length===3);
 test("Strict source options literal",eq(options(old),options(now))&&now.includes("set_option autoImplicit false")&&now.includes("set_option Elab.async false")&&!/set_option\s+(?:warningAsError|linter\.\S+)\s+false/.test(now));
 test("All four source axiom commands literal",eq(prints(old),prints(now))&&eq(prints(now),a.public_names));
 test("All four imported audit axiom commands literal",eq(prints(copy),prints(audit))&&eq(prints(audit),a.public_names));
 test("Original private positional caller remains exact",old.includes("have hp1 := one_six_second_scalar (p 1) a b hx1 hab hbb hback1 he1")&&now.includes("have hp1 := one_six_second_scalar (p 1) a b hx1 hab hbb hback1 he1")&&(now.match(/\bone_six_second_scalar\b/g)||[]).length===2);
 test("No proof escape or new axiom",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(now));
 test("Current API source and audit pins",eq(api.source,{file:"sources/TenThirteenEightReturnObstruction.lean.txt",...H(now)})&&eq(api.audit,{file:"sources/ImportedAudit.lean.txt",...H(copy)}));
 test("Original source and audit provenance exact",delta.source_before.commit===m.original_core&&delta.source_before.path===m.original_prefix+"/sources/TenThirteenEightReturnObstruction.lean.txt"&&delta.audit_origin.commit===m.original_core&&eq(api.audit_authority,m.original_audit_origin));
 test("Historical dependency record clearly qualified",api.historical_dependency_binding_origin.commit===m.original_core&&api.historical_dependency_binding_origin.git_blob===H(get("original/API_BINDINGS.json")).git_blob&&api.donor_qualification.includes("only the unused private binder spelling differs"));
 test("Original parent type extension is unchanged authority",api.unchanged_parent_type_extension_origin.commit===m.original_core&&api.unchanged_parent_type_extension_origin.git_blob===H(get("original/TYPE_EXTENSION.json")).git_blob);
 test("Historical genuine applies to original snapshot only",prior.reviewed_commit===m.original_core&&prior.source_origin_commit===m.original_core&&prior.audit_origin_commit===m.original_core&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.checks_passed===220&&prior.checks_failed===0&&m.historical_genuine_final==="137256773d142b7e791ec784c88399ccd3540a0b");
 test("Repaired source explicitly requires fresh genuine",api.current_genuine_review==="PENDING"&&status.independent_source_api_review==="PENDING_CURRENT_REPAIR"&&api.native_acceptance===false&&status.native_acceptance===false&&status.status==="SOURCE_ONLY_UNCOMPILED");
 test("Actual current core and sole approved parent",m.source_core==="8c71b5b9163fae7428ad1f5730aec0255dab859c"&&m.source_tree==="f26a3029e5b768969f43288da8d99d68c39ed335"&&m.source_commit_metadata.sha===m.source_core&&m.source_commit_metadata.tree.sha===m.source_tree&&eq(m.source_commit_metadata.parents.map(x=>x.sha),["af2ddd35418dce5e7d653f6fb3161d2a1fe985b2"]));
 test("Exactly five new subject files",m.actual_source_changes.length===5&&m.actual_source_changes.every(x=>x.status==="added"&&x.path.startsWith(m.source_prefix+"/")));
 for(const row of m.actual_source_changes){const name=row.path.slice(m.source_prefix.length+1);test("Actual current source Git leaf "+name,H(get("current/"+name)).git_blob===row.sha);}
 test("No original native or ref action",delta.original_log_reads===0&&delta.original_requests===0&&delta.native_processes===0&&delta.ref_mutations===0);
 const failures=checks.filter(x=>!x.passed);
 return{schema:"p196-task30-unused-binder-author-checks-v1",status:failures.length?"FAIL":"AUTHOR_PASS_CURRENT_GENUINE_AND_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,scope:"One private binder rename with literal proof/public/audit inheritance; no new mathematical proof or graph census.",historical_genuine:{report:m.historical_genuine_origin.commit,final:m.historical_genuine_final,checks_passed:220,reviewed_source:m.original_core,current_repair_approval:false},original_requests:0,original_log_reads:0,archive_requests:0,opaque_body_reads:0,lean_processes:0,native_processes:0,accepted_proof_replays:0,graph_census:0,ref_mutations:0,original196_status:"UNDECIDED"};
}
module.exports={checkTask30Binder};
