function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractZeroBranch(source,audit){
 const namespace="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection";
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
  const body=audit.slice(ee,next).split(/^#print/m)[0].trim();
  const m=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
export function checkZeroBranchRepair(I,api,H){
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,condition){checks.push({id,passed:!!condition});}
 const f=k=>I.files[k].content;
 const expectedKeys=["baseline_source","baseline_audit","authority_source","authority_audit","targets","saved_log","current_source","current_audit","repair","notes","source_contract"];
 check("complete-input-key-set",eq(Object.keys(I.files),expectedKeys));
 for(const k of expectedKeys){const r=I.files[k];check("whole-identity:"+k,eq(H(r.content),r.pin));check("immutable-origin:"+k,/^[0-9a-f]{40}$/.test(r.origin.commit)&&r.origin.path.startsWith("research/"));}
 const target=JSON.parse(f("targets")).targets[1],repair=JSON.parse(f("repair"));
 const before=extractZeroBranch(f("baseline_source"),f("baseline_audit")),after=extractZeroBranch(f("current_source"),f("current_audit"));
 check("packet-source-equals-authority",f("baseline_source")===f("authority_source"));
 check("packet-audit-equals-authority",f("baseline_audit")===f("authority_audit"));
 check("current-audit-literal",f("current_audit")===f("authority_audit"));
 check("baseline-source-target-pin",target.source_bytes===H(f("baseline_source")).bytes&&target.source_sha256===H(f("baseline_source")).sha256&&target.source_git_blob===H(f("baseline_source")).git_blob);
 check("baseline-audit-target-pin",target.audit_bytes===H(f("baseline_audit")).bytes&&target.audit_sha256===H(f("baseline_audit")).sha256&&target.audit_git_blob===H(f("baseline_audit")).git_blob);
 check("authority-source-origin",target.source_origin_commit===I.files.authority_source.origin.commit&&target.source_origin_path===I.files.authority_source.origin.path);
 check("authority-audit-origin",target.audit_origin_commit===I.files.authority_audit.origin.commit&&target.audit_origin_path===I.files.authority_audit.origin.path);
 check("exact-module",api.module===target.module&&api.module===after.namespace);
 check("actual-source-core",api.reviewed_commit===api.source_origin_commit&&api.source.commit===I.files.current_source.origin.commit&&api.reviewed_commit===api.source.commit);
 check("actual-source-path",api.source.path===I.files.current_source.origin.path);
 check("actual-source-pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,api.source[k]])),H(f("current_source"))));
 check("original-audit-origin-retained",api.audit_origin_commit===target.audit_origin_commit&&api.audit.commit===target.audit_origin_commit&&api.audit.path===target.audit_origin_path);
 check("original-audit-pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,api.audit[k]])),H(f("authority_audit"))));
 check("documentary-audit-core",api.documentary_audit_copy.commit===api.reviewed_commit&&api.documentary_audit_copy.path===I.files.current_audit.origin.path);
 check("documentary-audit-pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,api.documentary_audit_copy[k]])),H(f("current_audit"))));
 check("exact-seven-frames",repair.frames.length===7&&eq(repair.frames.map(x=>x.id),["abstract-three-measured-cell-triples","unused-plus-seven-private-binders","first-ng-cell-carry-ports","second-ng-cell-carry-ports","zero-output-ng-cell-carry-ports","unused-one-four-second-private-binder","unused-one-four-third-private-binders"]));
 let forward=f("baseline_source");
 for(const r of repair.frames){check("unique-before:"+r.id,forward.split(r.before).length===2);forward=forward.replace(r.before,r.after);}
 check("whole-forward-repair",forward===f("current_source"));
 let inverse=f("current_source");
 for(const r of [...repair.frames].reverse()){check("unique-after:"+r.id,inverse.split(r.after).length===2);inverse=inverse.replace(r.after,r.before);}
 check("whole-inverse-repair",inverse===f("baseline_source"));
 check("source-byte-delta-407",H(f("current_source")).bytes-H(f("baseline_source")).bytes===407);
 check("all-old-declarations-retained",Object.keys(before.blocks).every(n=>n in after.blocks)&&Object.keys(before.blocks).length===26);
 check("exact-new-private-lemmas",eq(Object.keys(after.blocks).filter(n=>!(n in before.blocks)),["ng_zero_one_sixteen","ng_one_zero_three","ng_zero_one_zero"]));
 check("exact-five-edited-private-declarations",eq(Object.keys(before.blocks).filter(n=>before.blocks[n]!==after.blocks[n]),["growing_plus_seven_second_scalar","incoming_nine_sixteen_three_six","incoming_two_nine_zero_eleven","one_four_second_scalar","one_four_third_scalar"]));
 for(const n of ["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition","growing_head_small","growing_outer_at_most_ten","ng_zero_zero","canonical_clock_width_upper","actual_positive_clock","growing_plus_seven_third_ge_six","incoming_four_eighteen_one_three","incoming_one_four_ten_five_impossible","actual_one_four_ten_five_impossible","actual_two_nine_zero_eleven_impossible","actual_four_eighteen_one_three_impossible","actual196_nine_sixteen_three_six_impossible","actual196_two_fourteen_fourteen_zero_branch_fourth_selection"])check("literal-old-declaration:"+n,before.blocks[n]===after.blocks[n]);
 check("new-scalar-helper-text",f("current_source").includes("private theorem ng_zero_one_sixteen\n    (x a b : Nat) (hn : NgCell x 0 1 16 a b) :\n    x = 18 ∧ a = 1 ∧ b = 0 := by\n  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩\n  refine ⟨?_,?_,?_⟩ <;> omega\n\nprivate theorem ng_one_zero_three\n    (x a b : Nat) (hn : NgCell x 1 0 3 a b) :\n    x = 1 ∧ a = 0 ∧ b = 0 := by\n  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩\n  refine ⟨?_,?_,?_⟩ <;> omega\n\nprivate theorem ng_zero_one_zero\n    (x a b : Nat) (hn : NgCell x 0 1 0 a b) :\n    x = 10 ∧ a = 1 ∧ b = 0 := by\n  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩\n  refine ⟨?_,?_,?_⟩ <;> omega\n\n"));
 check("same-first-carry-witness",after.blocks.incoming_nine_sixteen_three_six.includes("ng_zero_one_sixteen _ _ _ hc1"));
 check("same-second-carry-witness",after.blocks.incoming_nine_sixteen_three_six.includes("ng_one_zero_three _ _ _ hc2"));
 check("same-zero-output-carry-witness",after.blocks.incoming_two_nine_zero_eleven.includes("ng_zero_one_zero _ _ _ hc2"));
 const renamePairs=[["growing_plus_seven_second_scalar",["hy0","hy9","ha"]],["one_four_second_scalar",["ha"]],["one_four_third_scalar",["ha","hb"]]];
 for(const [n,names] of renamePairs){let normalized=after.blocks[n];for(const v of names)normalized=normalized.replace("(_"+v+" :","("+v+" :");check("only-private-binder-renames:"+n,normalized===before.blocks[n]);}
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  check("baseline-current-api:"+k,eq(before[k],after[k]));check("bound-complete-api:"+k,eq(api[k],after[k]));
 }
 check("two-complete-public-endpoints",eq(api.endpoints,target.endpoints)&&eq(api.endpoints,after.public_names)&&after.example_count===2);
 check("exact-imported-type-count",api.explicit_imported_types===2&&typeof api.explicit_imported_types==="number");
 for(const n of after.public_names){
  check("full-source-audit-type:"+n,after.full_public_types[n]===after.full_expanded_types[n]);
  check("raw-source-audit-type:"+n,after.raw_public_types[n]===after.raw_expanded_types[n]);
  check("exact-nine-argument-caller:"+n,after.calls[n].endpoint===n&&eq(after.calls[n].args,after.argument_order[n])&&after.explicit_argument_counts[n]===9);
  check("complete-public-proof-literal:"+n,before.blocks[n.split(".").at(-1)]===after.blocks[n.split(".").at(-1)]);
 }
 check("raw-type-lengths",eq(after.public_names.map(n=>H(after.raw_public_types[n]).bytes),[222,2686]));
 check("full-type-lengths",eq(after.public_names.map(n=>H(after.full_public_types[n]).bytes),[216,2680]));
 const imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 const options=s=>[...s.matchAll(/^set_option .*$/gm)].map(x=>x[0]);
 check("all-imports-literal",eq(imports(f("current_source")),imports(f("baseline_source")))&&eq(imports(f("current_source")),target.imports)&&eq(api.imports,target.imports));
 check("all-options-literal",eq(options(f("current_source")),options(f("baseline_source"))));
 check("source-axiom-commands-literal",eq([...f("current_source").matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),target.source_axiom_commands));
 check("audit-axiom-commands-literal",eq([...f("current_audit").matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),target.audit_axiom_commands));
 check("no-proof-bypass",!(/\b(?:sorry|admit|axiom|unsafe|native_decide|norm_num)\b/.test(f("current_source"))));
 check("no-linter-suppression",!f("current_source").includes("linter.unusedVariables false"));
 const log=f("saved_log"),diagnostics=log.split("\n").slice(243,309).join("\n");
 const errors=[...diagnostics.matchAll(/TwoFourteenFourteenZeroBranchFourthSelection\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:Number(m[1]),column:Number(m[2]),message:m[3]}));
 check("exact-twelve-measured-diagnostics",errors.length===12&&eq(errors.map(e=>[e.line,e.column]),repair.measured_errors.map(e=>[e.line,e.column])));
 check("exact-six-unused-binders",errors.filter(e=>e.message.startsWith("unused variable")).length===6);
 check("exact-six-carry-proof-failures",errors.filter(e=>e.message.startsWith("omega could not prove")).length===6);
 const stageLine=log.split("\n").find(l=>l.includes('R95_HEAD117_STAGE {"name": "02-compile"'));
 const stage=JSON.parse(stageLine.slice(stageLine.indexOf("{")));
 check("failed-stage-current-target",stage.module===api.module&&stage.name==="02-compile"&&stage.kind==="compile"&&stage.status==="FAILED"&&stage.returncode===1);
 check("saved-stage-source-pin",stage.source_hashes_before[api.module]===H(f("baseline_source")).sha256&&stage.source_hashes_after[api.module]===H(f("baseline_source")).sha256);
 check("diagnostic-origin-literal",eq(repair.saved_diagnostic,{...I.files.saved_log.origin,...I.files.saved_log.pin}));
 check("repair-current-source-pin",eq(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,repair.repaired_source[k]])),H(f("current_source"))));
 check("repair-original-audit-authority",eq(repair.original_audit,{...I.files.authority_audit.origin,...I.files.authority_audit.pin}));
 check("ordinary-saved-file-boundary",I.files.saved_log.origin.commit==="f8d946b2f4c283aae872d963b1d5230b37ab8495"&&I.files.saved_log.origin.path.endsWith("/ORIGINAL_JOB_LOG.txt"));
 check("future-standard-map-representation",api.required_genuine_representation==="standard-endpoint-maps-trimmed"&&f("source_contract").includes("81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b"));
 check("source-only-status",api.status===repair.status&&api.status==="SOURCE_ONLY_UNCOMPILED"&&api.current_genuine_status==="PENDING_ROOT_REVIEW");
 check("no-new-execution-or-acquisition",["new_scalar_enumerations","native_processes","accepted_proof_replays","original_endpoint_requests","artifact_requests","ref_mutations"].every(k=>repair[k]===0));
 check("mathematical-qualification",f("notes").includes("not an independent review of this source")&&f("notes").includes("source-only")&&f("notes").includes("accepted proof is not rerun"));
 const failed=checks.filter(c=>!c.passed);
 return {schema:"p196-zero-branch-repair-author-checks-v1",source_commit:api.reviewed_commit,passed:checks.length-failed.length,failed:failed.length,checks};
}
