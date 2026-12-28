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


function checkTask26Repair(files){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),get=k=>{if(typeof files[k]!=="string")throw Error("Missing complete reference "+k);return files[k];},eq=(a,b)=>canonical(a)===canonical(b),pin=(a,b)=>{const p=H(a);return["bytes","sha256","git_blob"].every(k=>p[k]===b[k]);};
 const before=get("original/source"),audit=get("original/audit"),after=get("current/sources/FiveTwoNineReturnFrontier.lean.txt"),newAudit=get("current/sources/ImportedAudit.lean.txt"),delta=JSON.parse(get("current/REPAIR_DELTA.json")),api=JSON.parse(get("current/API_BINDINGS.json")),oldAPI=JSON.parse(get("original/API_BINDINGS.json")),oldReview=JSON.parse(get("historical/COMBINED_REVIEW.json")),status=JSON.parse(get("current/SOURCE_STATUS.json"));
 ok("actual original source pin",pin(before,delta.original_source));ok("actual current source pin",pin(after,delta.current_source_pin));ok("original audit authority",pin(audit,delta.audit_authority));ok("audit copy literal",audit===newAudit);
 const a=extractNative119(after,newAudit,api.module),b=extractNative119(before,audit,api.module),oldBlocks=b.blocks,newBlocks=a.blocks;
 ok("exact twenty-two declaration names",Object.keys(oldBlocks).length===22&&eq(Object.keys(oldBlocks),Object.keys(newBlocks)));
 let forward=before,inverse=after;
 ok("exact two distinct private frames",delta.frames.length===2&&eq(delta.frames.map(x=>x.id),["five_two_forces_nongrowing","two_eleven_small_third_forces_nongrowing"]));
 for(const fr of delta.frames){ok("unique old frame "+fr.id,forward.split(fr.before).length===2);forward=forward.replace(fr.before,fr.after);ok("same theorem header "+fr.id,fr.before.slice(0,fr.before.indexOf(":= by"))===fr.after.slice(0,fr.after.indexOf(":= by")));ok("positive equality branch "+fr.id,fr.after.endsWith("  by_cases hn : carry p L = 0\n  · exact hn\n  apply False.elim\n"));const oldTail=oldBlocks[fr.id].slice(fr.before.length),newTail=newBlocks[fr.id].slice(fr.after.length);ok("complete negative arithmetic tail "+fr.id,oldTail===newTail);ok("negative arithmetic tail bound "+fr.id,pin(oldTail,fr.unchanged_negative_tail_pin));ok("full private-body wrapper substitution "+fr.id,oldBlocks[fr.id].replace(fr.before,fr.after)===newBlocks[fr.id]);}
 for(const fr of [...delta.frames].reverse()){ok("unique new frame "+fr.id,inverse.split(fr.after).length===2);inverse=inverse.replace(fr.after,fr.before);}
 ok("whole source forward exact",forward===after);ok("whole source inverse exact",inverse===before);ok("exact ninety-six added bytes",H(after).bytes-H(before).bytes===96&&delta.byte_delta===96);
 for(const name of Object.keys(oldBlocks)){ok("literal declaration header "+name,oldBlocks[name].split(":=")[0]===newBlocks[name].split(":=")[0]);if(!delta.frames.some(fr=>fr.id===name))ok("literal unaffected proof "+name,oldBlocks[name]===newBlocks[name]);}
 ok("twenty unaffected declarations",delta.literal_declarations.length===20&&eq(delta.literal_declarations,Object.keys(oldBlocks).filter(n=>!delta.frames.some(fr=>fr.id===n))));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ok("original complete API "+key,eq(a[key],b[key]));ok("current bound complete API "+key,eq(a[key],api[key]));ok("original bound complete API "+key,eq(b[key],oldAPI[key]));}
 ok("one complete public endpoint",a.public_names.length===1&&a.example_count===1&&api.explicit_imported_types===1);
 const endpoint=a.public_names[0];ok("full raw public type1906 bytes",H(a.raw_public_types[endpoint]).bytes===1906);ok("public and imported raw type exact",a.raw_public_types[endpoint]===a.raw_expanded_types[endpoint]);ok("eleven explicit callers",a.explicit_argument_counts[endpoint]===11&&a.calls[endpoint].args.length===11&&eq(a.calls[endpoint].args,a.argument_order[endpoint])&&a.calls[endpoint].endpoint===endpoint);
 ok("complete public proof literal",newBlocks[endpoint.split(".").at(-1)]===oldBlocks[endpoint.split(".").at(-1)]);
 ok("exact two old unavailable tactics",(before.match(/\bby_contra\b/g)||[]).length===2);ok("zero new unavailable tactics",!/\bby_contra\b/.test(after));ok("no proof holes",!/^\s*(?:axiom|constant)\b|\b(?:sorry|admit)\b/m.test(after));
 const pre=s=>s.slice(0,[...s.matchAll(/^(?:private )?(?:theorem|def)\b/gm)][0].index);ok("imports options namespace prefix literal",pre(before)===pre(after));ok("all axiom print commands literal",eq(before.split("\n").filter(x=>x.startsWith("#print")),after.split("\n").filter(x=>x.startsWith("#print"))));
 ok("historical genuine exact authority",pin(get("historical/COMBINED_REVIEW.json"),delta.historical_genuine));ok("historical genuine refers original source",oldReview.source_origin_commit===delta.original_source.commit||oldReview.reviewed_commit===delta.original_source.commit);ok("historical approval not current approval",status.current_genuine===null&&status.native_acceptance===false&&delta.status==="SOURCE_ONLY_CURRENT_GENUINE_AND_NATIVE_PENDING");
 ok("fresh recorded assignment",status.coordination.root_assignment_seen===true&&status.coordination.R134_confirmed_unclaimed===true);
 const failed=checks.filter(c=>!c.pass);return{schema:"p196-task26-std-wrapper-repair-author-checks-v1",source_core:"2e8dd3d3ec053d2c1427aba330f128dc55ee0b2a",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,old_arithmetic_suite_replays:0,native_processes:0,original_or_parser_invocations:0,workflow_or_ref_actions:0,qualification:"Exact proof-script compatibility repair only; mathematical tails and full public API are inherited literally. Fresh independent source review and future native compilation remain pending."};
}
module.exports={checkTask26Repair};
