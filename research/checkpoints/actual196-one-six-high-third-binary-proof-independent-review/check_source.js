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

function checkTask16BinaryRepair(input){
 const files=input.files,metadata=input.metadata||{},checks=[],failures=[];
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const get=k=>{if(typeof files[k]!=="string")throw Error("Missing complete ordinary text "+k);return files[k];};
 const parse=k=>JSON.parse(get(k)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 function check(id,ok,detail){const row={id,passed:!!ok};if(detail!==undefined)row.detail=detail;checks.push(row);if(!row.passed)failures.push(row);}
 const source=get("current/sources/OneSixHighThirdIncomingBound.lean.txt"),audit=get("current/sources/ImportedAudit.lean.txt"),old=get("baseline/source.lean.txt"),oldAudit=get("baseline/audit.lean.txt");
 const api=parse("current/API_BINDINGS.json"),delta=parse("current/REPAIR_DELTA.json"),authorInput=parse("current/AUTHOR_INPUTS.json"),authorChecks=parse("current/AUTHOR_CHECKS.json");
 const mathReview=parse("baseline/ORIGINAL_MATH_REVIEW.json"),printReview=parse("baseline/PRINT_REVIEW.json");
 const namespace="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound";
 const current=extractNative119(source,audit,namespace),prior=extractNative119(old,oldAudit,namespace);
 const blocks=zeroBranchBlocks(source),oldBlocks=zeroBranchBlocks(old);
 const changed=["one_six_second_scalar","one_six_third_cap","one_six_third_maximal"];
 const names=["GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition","growing_head_small","canonical_clock_width_upper","actual_positive_clock","one_six_second_scalar","one_six_third_cap","one_six_third_maximal","incoming_one_six_high_third_bounds","actual196_one_six_high_third_bounds"];
 const sourceExpected={bytes:9292,sha256:"da8fe0ef9a934ec6567ed4deebd746c4828b7c9595543fe7a657bf0c731f353c",git_blob:"8fe0dbff216d9a2a97768cdc50a6e756c04ae15e"};
 const auditExpected={bytes:1204,sha256:"5ca02dc1033a66eb74e8723a50c41add4816dcaa2c338efe0876fb564b86a5fb",git_blob:"eec62273e0100cb46a47aa7c3ef69f09e203cc1f"};
 check("Current actual source whole pin",eq(H(source),sourceExpected));
 check("Current audit whole pin and original authority",eq(H(audit),auditExpected)&&delta.audit_origin.commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad");
 check("Original printed source pin",eq(H(old),pin(delta.source_before))&&delta.source_before.commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad");
 check("Original printed audit remains byte literal",audit===oldAudit&&eq(H(audit),pin(delta.audit_origin)));
 check("Current source metadata agrees",eq(api.source_pin,sourceExpected)&&eq(delta.source_after_pin,sourceExpected));
 check("Audit metadata agrees",eq(api.audit_pin,auditExpected));
 check("Actual core and retired sole parent",metadata.source_commit?.sha==="31142d47cb053264f0baf435107dcfe16ec932f3"&&metadata.source_commit.tree.sha==="2ba0afba475ca5dc5b49e8cb39963862190890cb"&&eq(metadata.source_commit.parents.map(p=>p.sha),["d77b47599e2ddc99e47886164531cf28776eff1c"]));
 check("Exactly three declared private frames",eq(delta.frames.map(f=>f.name),changed)&&delta.frames.length===3);
 let forward=old,inverse=source;
 for(const frame of delta.frames){
  check("Unique forward frame "+frame.name,forward.split(frame.before).length===2);
  check("Complete current body frame "+frame.name,blocks[frame.name]===frame.after);
  check("Complete original body frame "+frame.name,oldBlocks[frame.name]===frame.before);
  forward=forward.replace(frame.before,frame.after);
 }
 for(const frame of [...delta.frames].reverse()){
  check("Unique inverse frame "+frame.name,inverse.split(frame.after).length===2);
  inverse=inverse.replace(frame.after,frame.before);
 }
 check("Complete forward reconstruction",forward===source);
 check("Complete inverse reconstruction",inverse===old);
 check("Exact fourteen declarations and order",eq(Object.keys(blocks),names)&&eq(Object.keys(oldBlocks),names));
 check("Exact twelve private declarations",current.private_names.length===12&&eq(current.private_names,prior.private_names));
 for(const name of names)check("Declaration boundary and change scope "+name,changed.includes(name)?blocks[name]!==oldBlocks[name]:blocks[name]===oldBlocks[name]);
 const imports=s=>s.split("\n").filter(l=>l.startsWith("import "));
 const expectedImports=["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
 check("Literal two accepted direct imports",eq(imports(source),expectedImports)&&eq(imports(old),expectedImports));
 check("Strict autoImplicit and async settings",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 check("No warning or linter weakening",!/set_option\s+(?:linter|warningAsError|diagnostics)/.test(source));
 check("No admitted theorem or new axiom command",!/\b(?:sorry|admit|sorryAx)\b/.test(source)&&!/^(?:axiom|unsafe)\b/m.test(source));
 check("Exact private rename and unchanged mathematical premises",blocks.one_six_second_scalar===oldBlocks.one_six_second_scalar.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)"));
 for(const name of ["one_six_third_cap","one_six_third_maximal"])check("Unchanged private theorem statement "+name,blocks[name].split(":=")[0]===oldBlocks[name].split(":=")[0]);
 const cap=blocks.one_six_third_cap,maximal=blocks.one_six_third_maximal;
 check("Cap keeps arbitrary Nat x and original residue bound",cap.includes("(x a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)")&&cap.includes("have _hmod : (x+a)%10 < 10 := Nat.mod_lt _ (by decide)"));
 for(const bit of ["a","b"])check("Cap explicit bounded binary split "+bit,cap.includes("have h"+bit+"01 : "+bit+" = 0 ∨ "+bit+" = 1 := by omega")&&cap.includes("rcases h"+bit+"01 with rfl | rfl"));
 check("Cap closes every branch with omega",cap.endsWith("rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega"));
 for(const bit of ["a","b","c"])check("Maximal explicit bounded binary split "+bit,maximal.includes("have h"+bit+"01 : "+bit+" = 0 ∨ "+bit+" = 1 := by omega")&&maximal.includes("rcases h"+bit+"01 with rfl | rfl"));
 check("Maximal retains source bound and reflected transition",maximal.includes("(hx : x ≤ 18)")&&maximal.includes("(hback : b = (x+c)/10)"));
 check("Maximal proves all four conjunction fields",maximal.includes("a = 0 ∧ b = 1 ∧ x = 9 ∧ c = 1 := by")&&maximal.endsWith("rcases hc01 with rfl | rfl <;> refine ⟨?_,?_,?_,?_⟩ <;> omega"));
 const residueCases=[{a:0,b:0,residue:5,upper:14},{a:0,b:1,residue:6,upper:15},{a:1,b:0,residue:4,upper:13},{a:1,b:1,residue:5,upper:14}];
 for(const row of residueCases)check("Algebraic reflected residue for a="+row.a+",b="+row.b,(5+9*row.a+row.b)%10===row.residue&&row.upper===9+row.residue&&row.upper<=15);
 check("Only maximal residue branch reaches15",eq(residueCases.filter(r=>r.upper===15).map(r=>[r.a,r.b]),[[0,1]]));
 check("Remaining third remainder equals9",15-6===9);
 check("Source upper18 excludes next residue representative19",9+10>18);
 check("Same reflected quotient forces c1 at x9",Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1);
 check("Second-cell surviving scalar roots preserve wrap distinction",5===5+9*0&&14===5+9*1&&Math.floor((5+1)/10)===0&&Math.floor((14+0)/10)===1);

 const endpoints=[namespace+".incoming_one_six_high_third_bounds",namespace+".actual196_one_six_high_third_bounds"];
 check("Exact two public endpoints",eq(current.public_names,endpoints)&&eq(api.endpoints,endpoints)&&current.example_count===2);
 check("Numeric two explicit imported types",typeof api.explicit_imported_types==="number"&&api.explicit_imported_types===2);
 for(const field of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"]){
  check("Reconstructed current API map "+field,eq(current[field],api[field]));
  check("Preserved original API map "+field,eq(current[field],prior[field]));
  check("Prior whole genuine API map "+field,eq(current[field],mathReview[field]));
  check("Prior printed genuine API map "+field,eq(current[field],printReview[field]));
 }
 for(let i=0;i<endpoints.length;i++){
  const name=endpoints[i],expectedCount=[6,7][i];
  check("Exact raw public byte length "+i,H(current.raw_public_types[name]).bytes===[227,239][i]);
  check("Exact full public byte length "+i,H(current.full_public_types[name]).bytes===[221,233][i]);
  check("Full imported statement equals public "+i,current.full_expanded_types[name]===current.full_public_types[name]);
  check("Raw imported statement equals public "+i,current.raw_expanded_types[name]===current.raw_public_types[name]);
  check("Exact fully qualified explicit caller "+i,current.calls[name].endpoint===name&&eq(current.calls[name].args,current.argument_order[name])&&current.explicit_argument_counts[name]===expectedCount);
 }
 const printLines=s=>s.split("\n").filter(l=>l.startsWith("#print axioms "));
 check("Literal two source axiom-print commands",eq(printLines(source),endpoints.map(n=>"#print axioms "+n))&&eq(printLines(source),printLines(old)));
 check("Literal two audit axiom-print commands",eq(printLines(audit),endpoints.map(n=>"#print axioms "+n))&&eq(printLines(audit),printLines(oldAudit)));
 const suffix="\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
 check("Retained exact224-byte diagnostic suffix",H(suffix).bytes===224&&source.endsWith(suffix)&&audit.endsWith(suffix));
 check("Printed baseline recovers original mathematical source",eq(H(old.slice(0,-suffix.length)),pin(mathReview.source)));
 check("Printed baseline recovers original original audit",eq(H(oldAudit.slice(0,-suffix.length)),pin(mathReview.audit)));
 check("Prior whole mathematics130 attributed separately",mathReview.reviewed_commit==="4752fac4016e45aad500d10cc0aeb0f637393463"&&mathReview.checks_passed===130&&mathReview.checks_failed===0);
 check("Prior adapter66 attributed separately",printReview.reviewed_commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad"&&printReview.checks_passed===66&&printReview.checks_failed===0);
 check("Original physical same-port proof unchanged",blocks.incoming_one_six_high_third_bounds===oldBlocks.incoming_one_six_high_third_bounds&&blocks.incoming_one_six_high_third_bounds.includes("let a := carry p (L-1)")&&blocks.incoming_one_six_high_third_bounds.includes("let b := carry p (L-2)")&&blocks.incoming_one_six_high_third_bounds.includes("let c := carry p (L-3)"));
 check("Original same actual predecessor lift unchanged",blocks.actual196_one_six_high_third_bounds===oldBlocks.actual196_one_six_high_third_bounds&&(blocks.actual196_one_six_high_third_bounds.match(/actual_predecessor k W d/g)||[]).length===1);
 check("Conditional fourth bound and same all-column join retained",blocks.actual196_one_six_high_third_bounds.includes("hjoin2.trans hthird")&&blocks.actual196_one_six_high_third_bounds.includes("simpa only [hjoin3] using hprev3")&&blocks.actual_predecessor.includes("nextWidth (columnSum a L) L = W"));
 const diagnostics=get("current/DIAGNOSTICS.txt");
 check("Saved diagnostic covers unused original ha",diagnostics.includes(":123:33: error: unused variable \x60ha\x60"));
 check("Saved diagnostic covers original cap and maximal",diagnostics.includes(":133:2: error: omega could not prove the goal:")&&diagnostics.includes(":141:27: error: omega could not prove the goal:"));
 check("Original failed-run source binding",delta.source_failed_run===52224972507&&delta.source_failed_job===161499370511&&delta.saved_failure_commit==="d77b47599e2ddc99e47886164531cf28776eff1c"&&delta.original_requests_for_repair===0);
 check("Author47 is attributed and not replayed",authorChecks.passed===47&&authorChecks.failed===0);
 check("Complete author input literal sources",authorInput.old_source===old&&authorInput.old_audit===oldAudit&&authorInput.source===source&&authorInput.audit===audit);
 check("Complete author input API and delta",eq(authorInput.api,api)&&eq(authorInput.delta,delta));
 check("Current source status does not claim native acceptance",api.native_acceptance===false&&api.source_status==="REPAIRED_SOURCE_UNCOMPILED"&&authorChecks.native_acceptance===false);
 return{schema:"p196-one-six-high-third-binary-repair-independent-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.filter(x=>x.passed).length,checks_failed:failures.length,checks,failures,scope:"Current exact three-private-declaration repair and full preserved source/API contract. Original whole mathematical130 and print-adapter66 checks are separately attributed, not replayed.",operations:{original_endpoint_requests:0,original_log_reads:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0},native_acceptance:false,original196_status:"UNDECIDED"};
}

module.exports={checkTask16BinaryRepair};
