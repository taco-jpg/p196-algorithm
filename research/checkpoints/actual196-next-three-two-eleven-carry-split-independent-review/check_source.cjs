"use strict";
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

function declarationBody(s,n){
 const ds=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];const i=ds.findIndex(d=>d[1]===n);if(i<0)throw Error(n);
 let end=i+1<ds.length?ds[i+1].index:s.length;let b=s.slice(ds[i].index,end);
 b=b.split(/^#print axioms/m)[0].split(/^end /m)[0];
 b=b.replace(/\n\/--[\s\S]*?-\/\s*$/,"");return b.trimEnd();
}
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function run(input,H) {
 const checks=[],outputs={};function ck(name,value){checks.push({name,ok:!!value});}
 function eq(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
 const changed="two_eleven_growing_second_scalar",bodies=[];
 ck("exact three-module selected cohort",input.modules.length===3);
 ck("current source identity provided",/^[a-f0-9]{40}$/.test(input.current_source_commit));
 for(const unit of input.modules){
  const label=unit.module.split(".").pop(),before=unit.before.content,after=unit.after.content,audit=unit.audit.content;
  for(const [role,r]of Object.entries({before:unit.before,after:unit.after,audit:unit.audit,prior_genuine:unit.prior_genuine,current_audit:unit.current_audit})){
   const h=H(r.content);ck(label+" "+role+" complete text",r.complete===true&&typeof r.content==="string");
   ck(label+" "+role+" full pin",["bytes","sha256","git_blob"].every(k=>h[k]===r.hash[k]));
   ck(label+" "+role+" immutable origin",/^[a-f0-9]{40}$/.test(r.ref)&&typeof r.path==="string");
  }
  ck(label+" current source core",unit.after.ref===input.current_source_commit);
  ck(label+" audit literal to original",unit.current_audit.content===audit);
  const oldDecls=[...before.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)].map(x=>x[1]);
  const newDecls=[...after.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)].map(x=>x[1]);
  ck(label+" all declaration names/order",eq(oldDecls,newDecls));
  for(const n of oldDecls){
   const ob=declarationBody(before,n),nb=declarationBody(after,n);
   ck(label+" exact header "+n,ob.slice(0,ob.indexOf(":="))===nb.slice(0,nb.indexOf(":=")));
   if(n!==changed)ck(label+" complete unchanged declaration "+n,ob===nb);
  }
  const ob=declarationBody(before,changed),nb=declarationBody(after,changed);bodies.push(nb);
  ck(label+" exact former failure body",ob.endsWith("  constructor <;> omega"));
  ck(label+" unique old complete frame",before.split(ob).length===2);
  ck(label+" unique new complete frame",after.split(nb).length===2);
  ck(label+" whole forward replacement",before.replace(ob,nb)===after);
  ck(label+" whole inverse replacement",after.replace(nb,ob)===before);
  ck(label+" exact eighty-seven-byte addition",H(after).bytes-H(before).bytes===87);
  const proof=nb.slice(nb.indexOf(":= by")+5);
  ck(label+" binary split of original a",proof.includes("have haCases : a = 0 ∨ a = 1 := by omega"));
  ck(label+" explicit exhaustive substitution",proof.includes("rcases haCases with rfl | rfl"));
  ck(label+" original bounded scalar type",nb.includes("(_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)")&&nb.includes("(_hback : a = (x+b)/10)")&&nb.includes("(_hemit : 11 = (x+1)%10+(11+a)%10)")&&nb.includes("x = 18 ∧ a = 1"));
  ck(label+" branch conjunction discharged",proof.includes("all_goals constructor <;> omega"));
  ck(label+" no placeholder or unsupported tactics",!(/\b(?:sorry|admit|by_contra|norm_num|native_decide)\b|^\s*axiom\s/m.test(after+audit)));
  const A=extractNative119(after,audit,unit.module),B=extractNative119(before,audit,unit.module);
  ck(label+" all full public types unchanged",eq(A.full_public_types,B.full_public_types)&&eq(A.raw_public_types,B.raw_public_types));
  ck(label+" endpoint order unchanged",eq(A.public_names,B.public_names));
  for(const n of A.public_names){
   ck(label+" full imported type "+n,A.full_public_types[n]===A.full_expanded_types[n]);
   ck(label+" raw imported type "+n,A.raw_public_types[n]===A.raw_expanded_types[n]);
   ck(label+" exact complete callers "+n,A.calls[n].endpoint===n&&eq(A.calls[n].args,A.argument_order[n]));
   ck(label+" current axiom commands "+n,after.includes("#print axioms "+n.slice(unit.module.length+1))||after.includes("#print axioms "+n));
  }
  const prior=JSON.parse(unit.prior_genuine.content);
  ck(label+" prior source review status retained",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.native_acceptance===false&&prior.checks_failed===0);
  ck(label+" prior exact whole mathematical scope",prior.module===unit.module&&eq(prior.endpoints,A.public_names)&&eq(prior.full_public_types,A.full_public_types)&&eq(prior.full_expanded_types,A.full_expanded_types));
  for(const [role,r]of [["source",unit.before],["audit",unit.audit]]){
   const keys=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
   const values=keys.filter(k=>k in prior).map(k=>prior[k]);if("commit"in prior[role])values.push(prior[role].commit);
   ck(label+" prior "+role+" origin",values.length>0&&values.every(v=>v===r.ref)&&prior[role].path===r.path&&["bytes","sha256"].every(k=>prior[role][k]===r.hash[k]));
  }
  const u=unit.author_binding;
  ck(label+" current author before pin",u.source_before.commit===unit.before.ref&&u.source_before.path===unit.before.path&&["bytes","sha256","git_blob"].every(k=>u.source_before[k]===unit.before.hash[k]));
  ck(label+" current author after pin",u.source_after.path===unit.after.path&&["bytes","sha256","git_blob"].every(k=>u.source_after[k]===unit.after.hash[k]));
  ck(label+" current author original audit authority",u.audit_origin.commit===unit.audit.ref&&u.audit_origin.path===unit.audit.path&&["bytes","sha256","git_blob"].every(k=>u.audit_origin[k]===unit.audit.hash[k]));
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
   ck(label+" author complete "+key,eq(u.public_api[key],A[key]));
  ck(label+" author no public or audit change",u.public_types_changed===false&&u.audit_changed===false&&u.proof_patch_occurrences===1);
  outputs[unit.module]=A;
 }
 ck("same exact new proof body in all three modules",bodies.every(b=>b===bodies[0]));
 ck("all fourteen complete public/imported types",Object.values(outputs).reduce((n,a)=>n+a.public_names.length,0)===14);
 const failed=checks.filter(x=>!x.ok);
 return {schema:"p196-independent-measured-delta-checks-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,outputs};
}
module.exports={run};
