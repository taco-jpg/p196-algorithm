return function(H,T,raw){
"use strict";
const pins={"ACTUAL":{"bytes":1047339,"sha256":"43f06c980d769162d80224cb19452a0e33fcd42c8f11bfea633f4a4a1674f63a","git_blob":"cca7574c3ac8f560d5d19f8bfc6426e9570f3749"},"fresh-providers":{"bytes":235989,"sha256":"95c246ffbe1862784752ea7c2a293d174d92f77a783df71fe5502e341b57c8d5","git_blob":"c729aad4cb5a95bd814e99d1791972a2411d924a"},"fourth-plan":{"bytes":4395,"sha256":"5befa0c0b04a1486323b3ed69ecf70a481f03f060e44978d540de57b6a13bc39","git_blob":"565d38f66d226f4f87fd8381d287cfca30892edd"},"fourth-source-0":{"bytes":1548,"sha256":"de98f625ac83ed5d5ba1b857aef197c11a0d884e76ac523716768137460f1754","git_blob":"d925df22edbde9816aa1ce099faf4c409379a274"},"fourth-English-0":{"bytes":2136,"sha256":"fbf41035fc40498b417d58d2281a6aa8dc00323a5b2c8ba01925a13fe078262b","git_blob":"82182418a9737550c5179e789138d435f7d3c5ba"},"fourth-reading-membership":{"bytes":6989,"sha256":"b03ddb7ab7e0966bd157012be2f611c72a3819075d7d360865cbb8552fae397f","git_blob":"1c3fadd00cb3784828f3d3ca16cb076e12638eb0"},"table-1":{"bytes":24228,"sha256":"eddd3a9defb2b96627a4096c7d1c3d4397f24569b969e8f3650e27a9aac1ffbe","git_blob":"12a0eb8097d63a7fbfe6ed9026dcc632a1807bcd"},"table-2":{"bytes":17915,"sha256":"064bc36c08bb53d9151d1eba29ada9083cadc3679e863590c2917d488617725f","git_blob":"c22854446d84649034579063b2dcdfa32531114f"},"table-3":{"bytes":16482,"sha256":"ea06775cb18683792b76fb32d6061b3000a88466fc998533615008f0a2b2c853","git_blob":"0426072cfaa3f8bbf52df16f7d29bc69972ecb7d"},"table-4":{"bytes":23332,"sha256":"d5db1bc936cbdb25474a35725b3737be8851ffa446665becd1ce17708628c167","git_blob":"592c538ea0830162d395c6f096b39e160ea834ed"},"correspondence-three":{"bytes":2453,"sha256":"7ad82688cbf921c5cc38e0de88f8090fe543b9fb4a67127f96a8ffe085cb452e","git_blob":"cd0ebae3308eeca624d068f46327b64ebfa0f328"},"A9-table":{"bytes":467840,"sha256":"c072a96c037d268c67673a415945c90e05fced2dfbe3b8131ab0af28161a72d9","git_blob":"9a49b1b35f189f718d2d6f270654112a6f9adfdf"},"historical-README-A-table":{"bytes":791937,"sha256":"4d26839bb1fa54c2c3a8a357086b670f1af47cf5ccf352714c30031c783eac8f","git_blob":"4e7b131ee2c3d53490e940e756ea14c0efad5aa1"},"body-d52e7ac7e72ec2556f977a9b32e7c9e819d1a163":{"bytes":117096,"sha256":"02d8e16916bbe5fc761dd7e0a81c1be67bd8436ba3c1a262a969c6049e6dddcc","git_blob":"d52e7ac7e72ec2556f977a9b32e7c9e819d1a163"},"body-8ffa3bee9eea8232c3da3fee19b6806e56ad9079":{"bytes":120534,"sha256":"63498d902d930cdd8e3cede20c8f078b757b95157cc3e6a7e09d01af399ca3e1","git_blob":"8ffa3bee9eea8232c3da3fee19b6806e56ad9079"},"body-fad3615e359b41705f87575b327250b90e574c6e":{"bytes":7470,"sha256":"54b8c5b18bfb7d9c438f78c24aa001537ff9aca7b69bd384a9b430e192a2e20c","git_blob":"fad3615e359b41705f87575b327250b90e574c6e"},"body-4a3908da7fa48ce9ff7d2885a581ea3eebcae010":{"bytes":7590,"sha256":"b7bbaf6ba790695353ae0b7bdca2d90b829cfc69db0ffd651f3a934dc2b70eda","git_blob":"4a3908da7fa48ce9ff7d2885a581ea3eebcae010"},"body-a1dfe3fa7841762612ad48f7314b891cfd362838":{"bytes":121051,"sha256":"b3481cb42e9cda8a4fdc7dd686d27a1e60edc3032401d9ef27ea334560c49210","git_blob":"a1dfe3fa7841762612ad48f7314b891cfd362838"},"body-6725e75e1de20221c84fb0c81490b5bc4c6613be":{"bytes":121570,"sha256":"d5ac5119483ef6d999d4ffa3ba6efcc40db48eeffe3aac17fc3e6fbda66067af","git_blob":"6725e75e1de20221c84fb0c81490b5bc4c6613be"},"A9-SOURCE":{"bytes":252443,"sha256":"ebbcc53d45665775c33a8a0b6bddc6247a4ba0ee2661f70ffdd43cfc7c9dca74","git_blob":"10ff30d9d30a9e2717bbd17870cd09b26ef99d95"},"A9-ACTUAL":{"bytes":946094,"sha256":"2dd60680fc77dc50d8ec4bd96bbea476f9b8ecf6c89e03c74ebbab50ab44cfdb","git_blob":"91b89815dcf3aca94adbb212fb58188a7782ad1c"}},checks=[],forward=[],inverse=[],stageResults=[];
function need(id,ok){checks.push({id,pass:ok===true});if(ok!==true)throw Error(id);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinEq(a,b){return !!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function tuple(e){return{path:e.path,mode:e.mode,type:e.type,sha:e.sha};}
function order(v){return v.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);}
function tupleEq(a,b){return eq(order(a.map(tuple)),order(b.map(tuple)));}
function point(x){return{commit:x.commit,tree:x.tree};}
need("exact-whole-input-domain",eq(Object.keys(raw).sort(),Object.keys(pins).sort()));
for(const role of Object.keys(pins))need("whole-input/"+role,pinEq(H.pin(raw[role]),pins[role]));
const A=JSON.parse(raw.ACTUAL),F=JSON.parse(raw["fresh-providers"]),P=JSON.parse(raw["fourth-plan"]),A9=JSON.parse(raw["A9-table"]),S9=JSON.parse(raw["A9-SOURCE"]),X9=JSON.parse(raw["A9-ACTUAL"]),C=JSON.parse(raw["correspondence-three"]),tables=[1,2,3,4].map(i=>JSON.parse(raw["table-"+i])),fresh=new Map();
need("fresh-exact-domain",F.records.length===34&&F.records.filter(x=>x.kind==="commits").length===8&&F.records.filter(x=>x.kind==="trees").length===26);
for(const r of F.records){const key=r.kind+"/"+r.sha;need("fresh-unique/"+key,!fresh.has(key));need("fresh-whole/"+key,pinEq(H.pin(r.complete_provider_utf8),r.identity));const o=JSON.parse(r.complete_provider_utf8);need("fresh-identity/"+key,o.sha===r.sha);if(r.kind==="trees"){need("fresh-complete/"+r.sha,o.truncated===false&&Array.isArray(o.tree));need("fresh-raw-Git-tree/"+r.sha,T(H,o.tree).sha===r.sha);need("fresh-typed-immediate-tree/"+r.sha,o.tree.every(e=>e.path!==""&&!e.path.includes("/")&&!e.path.includes("\0")&&((e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&["100644","100755","120000"].includes(e.mode))||(e.type==="commit"&&e.mode==="160000"))));}fresh.set(key,{record:r,parsed:o});}
function provider(p,kind,id,label){need(label+"/whole",pinEq(H.pin(p.complete_provider_utf8),p.identity));const o=JSON.parse(p.complete_provider_utf8);need(label+"/parsed",eq(o,p.parsed)&&o.sha===id);const f=fresh.get(kind+"/"+id);need(label+"/fresh",!!f&&f.record.complete_provider_utf8===p.complete_provider_utf8);return o;}
function tree(id){const f=fresh.get("trees/"+id);need("required-fresh-tree/"+id,!!f);return f.parsed;}
function commit(id){const f=fresh.get("commits/"+id);need("required-fresh-commit/"+id,!!f);return f.parsed;}
need("exact-current-base",A.base.commit==="dd4c6b85379159c4daef9765a4c0a462b9a9bd45"&&A.base.tree==="2fba9b73a09174cb6312b2ed223414456a35ad23");
need("exact-current-target",A.target.commit==="42c41470136cb0efc4a1ef0f98b397f1c449b507"&&A.target.tree==="4d0720a35b09b2cdea111c757c24a3f64e40583a");
const baseCommit=provider(A.base.provider,"commits",A.base.commit,"base-commit");
need("base-commit-root",baseCommit.tree.sha===A.base.tree);
need("base-original-history",eq(baseCommit.parents.map(x=>x.sha),["13d9c5f9a1c35d4684abc57eded95b3cc8a08e2d","4cfd9baeb7432833719ed757632e27f784ff1c41"]));
need("four-stages-only",A.stages.length===4&&A.ordered_single_M_transitions===4&&A.added===0&&A.deleted===0);
need("A9-count-join",A9.counts.added===505&&A9.counts.modified===0&&A9.counts.deleted===0&&A9.counts.base_files===75634&&A9.counts.target_files===76139&&A.derived_files===76139&&A.base.derived_files===76139);
need("A9-target-join",eq(A9.source_target,point(A.base))&&S9.addition_candidate.commit===A.base.commit&&S9.addition_candidate.tree===A.base.tree&&X9.candidate.commit===A.base.commit&&X9.candidate.tree===A.base.tree);
need("A9-source-cut",S9.fixed_original.before.commit==="4bd03b54073c845ccef516bed599f01c7ae26339"&&S9.fixed_original.after.commit==="4cfd9baeb7432833719ed757632e27f784ff1c41");
need("original-plan-whole",pinEq(H.pin(raw["fourth-plan"]),A.original_fourth_plan));
const originalTables=[];
for(let i=0;i<4;i++){
 const s=A.stages[i],d=s.definition,t=tables[i],label="stage"+i,expectedBase=i===0?point(A.base):A.stages[i-1].target;
 need(label+"/current-chain-base",eq(s.base,expectedBase)&&eq(s.plan.base,s.base));
 need(label+"/current-chain-target",s.plan.tree===s.target.tree&&eq(t.source_base,s.base)&&eq(t.source_target,s.target));
 const parents=i<3?[s.base.commit,d.original_owner]:[s.base.commit],cp=provider(s.actual_commit,"commits",s.target.commit,label+"/commit");
 need(label+"/exact-parents",eq(cp.parents.map(x=>x.sha),parents)&&cp.tree.sha===s.target.tree);
 need(label+"/commit-request",s.commit_request.parent_sha===s.base.commit&&s.commit_request.tree_sha===s.target.tree&&(i<3?eq(s.commit_request.additional_parent_shas,[d.original_owner]):!Object.prototype.hasOwnProperty.call(s.commit_request,"additional_parent_shas")));
 need(label+"/single-M",eq(s.plan.delta,{added:0,modified:1,deleted:0})&&s.plan.operations.length===1);
 const op=s.plan.operations[0];need(label+"/operation",eq(op,{path:d.path,type:"blob",mode:"100644",before:d.before.git_blob,after:d.after.git_blob}));
 need(label+"/table-single-M",t.counts.added===0&&t.counts.modified===1&&t.counts.deleted===0&&t.counts.base_files===76139&&t.counts.target_files===76139&&t.new_files.length===0&&t.removed_files.length===0&&t.modified_files.length===1);
 const tm=t.modified_files[0];need(label+"/table-operation",tm.status==="M"&&tm.path===d.path&&tm.before.sha===d.before.git_blob&&tm.after.sha===d.after.git_blob&&tm.before.mode==="100644"&&tm.after.mode==="100644"&&tm.before.type==="blob"&&tm.after.type==="blob"&&tm.before.size===d.before.bytes&&tm.after.size===d.after.bytes&&pinEq(tm.before_identity,d.before)&&pinEq(tm.after_identity,d.after));
 need(label+"/whole-table-bodies",pinEq(t.whole_before,d.before)&&pinEq(t.whole_after,d.after));
 need(label+"/no-execution-authority",t.current_native===null&&t.current_Lean===null&&t.current_Python===null&&t.authority===null&&eq(t.ref_updates,[]));
 const pathparts=d.path.split("/"),ancestors=Array.from({length:pathparts.length},(_,j)=>pathparts.slice(0,j).join("/")).reverse();
 need(label+"/exact-ancestor-domain",eq(s.plan.records.map(r=>r.path),ancestors)&&eq(s.actual_directories.map(r=>r.path),ancestors));
 const recs=new Map(s.plan.records.map(r=>[r.path,r])),declaredAfter=new Map(s.actual_directories.map(r=>[r.path,r.readback])),allBoundaries=[];
 let expectedBeforeRoot=s.base.tree,expectedAfterRoot=s.target.tree;
 for(const r of s.plan.records){
  const q=label+"/"+r.path,b=provider(r.before,"trees",r.before.parsed.sha,q+"/before"),after=provider(declaredAfter.get(r.path),"trees",r.after_sha,q+"/after");
  need(q+"/same-entry-domain",eq(b.tree.map(e=>e.path).sort(),after.tree.map(e=>e.path).sort()));
  need(q+"/declared-after-entries",tupleEq(r.after_entries,after.tree)&&T(H,r.after_entries).sha===r.after_sha);
  const bm=new Map(b.tree.map(e=>[e.path,e])),am=new Map(after.tree.map(e=>[e.path,e])),diff=b.tree.filter(e=>!eq(tuple(e),tuple(am.get(e.path)))).map(e=>e.path);
  const childName=(r.path?d.path.slice(r.path.length+1):d.path).split("/")[0],childPath=r.path?r.path+"/"+childName:childName;
  need(q+"/only-selected-child-changes",eq(diff,[childName]));
  const old=bm.get(childName),now=am.get(childName);
  if(childPath===d.path){need(q+"/actual-leaf-before",old.type==="blob"&&old.mode==="100644"&&old.sha===d.before.git_blob&&old.size===d.before.bytes);need(q+"/actual-leaf-after",now.type==="blob"&&now.mode==="100644"&&now.sha===d.after.git_blob&&now.size===d.after.bytes);}
  else{const child=recs.get(childPath);need(q+"/child-complete-join",!!child&&old.type==="tree"&&now.type==="tree"&&old.mode==="040000"&&now.mode==="040000"&&old.sha===child.before.parsed.sha&&now.sha===child.after_sha);}
  const ch={name:childName,path:childPath,before:tuple(old),after:tuple(now)};
  need(q+"/exact-declared-diff",eq(r.changes,[ch]));
  const f=b.tree.map(e=>e.path===childName?tuple(now):tuple(e)),back=after.tree.map(e=>e.path===childName?tuple(old):tuple(e));
  need(q+"/complete-independent-forward",T(H,f).sha===after.sha&&tupleEq(f,after.tree));
  need(q+"/complete-independent-inverse",T(H,back).sha===b.sha&&tupleEq(back,b.tree));
  forward.push({stage:i,path:r.path,before:b.sha,after:after.sha,complete_entries:f});inverse.push({stage:i,path:r.path,before:after.sha,after:b.sha,complete_entries:back});
  for(const e of b.tree.filter(e=>e.path!==childName)){const n=am.get(e.path),full=r.path?r.path+"/"+e.path:e.path;need(q+"/literal-boundary/"+e.path,eq(tuple(e),tuple(n))&&e.size===n.size);allBoundaries.push({path:full,mode:e.mode,type:e.type,sha:e.sha});}
  if(r.path==="")need(q+"/exact-root-join",b.sha===expectedBeforeRoot&&after.sha===expectedAfterRoot);
 }
 need(label+"/complete-unchanged-boundary-domain",eq(order(allBoundaries),order(s.plan.boundaries))&&new Set(allBoundaries.map(e=>e.path)).size===allBoundaries.length);
 const before=raw["body-"+d.before.git_blob],after=raw["body-"+d.after.git_blob],v=d.inverse;
 need(label+"/whole-before-after",pinEq(H.pin(before),d.before)&&pinEq(H.pin(after),d.after));
 need(label+"/utf8-coordinate",H.utf8(before.slice(0,v.utf16_offset)).length===v.utf8_offset);
 if(typeof v.insert_utf8==="string"){
  need(label+"/whole-byte-forward",after===before.slice(0,v.utf16_offset)+v.insert_utf8+before.slice(v.utf16_offset));
  need(label+"/whole-byte-inverse",before===after.slice(0,v.utf16_offset)+after.slice(v.utf16_offset+v.insert_utf8.length));
  if(v.insert_identity)need(label+"/insert-identity",pinEq(H.pin(v.insert_utf8),v.insert_identity));
  const bj=JSON.parse(before),aj=JSON.parse(after),expected=i===0?[217,223]:i===2?[223,224]:[224,225];
  need(label+"/exact-exception-count",bj.exceptions.length===expected[0]&&aj.exceptions.length===expected[1]);
  need(label+"/prior-exceptions-literal",eq(aj.exceptions.slice(0,expected[0]),bj.exceptions));
  need(label+"/embedded-and-other-fields-literal",eq(Object.fromEntries(Object.entries(bj).filter(([k])=>k!=="exceptions")),Object.fromEntries(Object.entries(aj).filter(([k])=>k!=="exceptions"))));
  need(label+"/exact-new-exceptions",eq(aj.exceptions.slice(expected[0]),t.exact_exception_additions));
 }else{
  need(label+"/exact-old-substring",before.slice(v.utf16_offset,v.utf16_offset+v.old_utf8.length)===v.old_utf8);
  need(label+"/whole-byte-forward",after===before.slice(0,v.utf16_offset)+v.new_utf8+before.slice(v.utf16_offset+v.old_utf8.length));
  need(label+"/whole-byte-inverse",before===after.slice(0,v.utf16_offset)+v.old_utf8+after.slice(v.utf16_offset+v.new_utf8.length));
  need(label+"/old-new-span-identities",pinEq(H.pin(v.old_utf8),v.old_identity)&&pinEq(H.pin(v.new_utf8),v.new_identity));
 }
 if(i<3){
  need(label+"/literal-original-table",pinEq(H.pin(d.original_table.body),d.original_table.identity)&&t.original_metadata_table.complete_utf8===d.original_table.body&&pinEq(t.original_metadata_table.identity,d.original_table.identity));
  const old=JSON.parse(d.original_table.body);originalTables.push(old);
  need(label+"/original-owner-exists",old.source_target.commit===d.original_owner&&commit(d.original_owner).tree.sha===old.source_target.tree);
  need(label+"/original-inverse-literal",eq(old.whole_byte_inverse,d.inverse)&&eq(t.whole_byte_inverse,d.inverse));
  const rebound=["status","counts","stage","source_base","source_target","physical_proof"];need(label+"/exact-original-field-delta",eq(Object.keys(old).filter(k=>!eq(old[k],t[k])).sort(),rebound.sort()));
  for(const k of Object.keys(old).filter(k=>!rebound.includes(k)))need(label+"/literal-original-field/"+k,eq(old[k],t[k]));
  need(label+"/original-proof-retained",eq(t.original_physical_proof,old.physical_proof));
  need(label+"/current-A9-join",eq(t.current_A_join.target,point(A.base))&&pinEq(t.current_A_join.table,pins["A9-table"])&&t.current_A_join.Root_adoption===null&&t.original_A_tables_unchanged===true);
  const pf=t.physical_proof;need(label+"/table-current-physical-proof",pinEq(pf.actual,pins.ACTUAL)&&pf.stage_index===i&&eq(pf.base,s.base)&&eq(pf.target,s.target)&&eq(pf.ordered_parents,parents)&&pf.original_owner_parent===d.original_owner&&pf.complete_changed_directories===ancestors.length&&pf.unchanged_boundaries===allBoundaries.length&&pf.whole_tree_forward_inverse===true);
 }else{
  need(label+"/single-original-plan",d.original_owner===null&&d.original_plan.body===raw["fourth-plan"]&&pinEq(d.original_plan.identity,pins["fourth-plan"])&&t.original_metadata_plan.complete_utf8===raw["fourth-plan"]&&pinEq(t.original_metadata_plan.identity,pins["fourth-plan"])&&t.original_fourth_owner_existed===false&&t.materialization_owner==="Root"&&eq(t.ordered_parents,parents));
  need(label+"/exact-original-plan-inverse",P.active_path===d.path&&pinEq(P.before,d.before)&&pinEq(P.after,d.after)&&P.append.utf16_offset===v.utf16_offset&&P.append.utf8_offset===v.utf8_offset&&P.append.inserted_utf8===v.insert_utf8&&pinEq(H.pin(v.insert_utf8),P.append.inserted_identity));
  need(label+"/exact-table-inverse",t.whole_byte_inverse.utf16_offset===v.utf16_offset&&t.whole_byte_inverse.utf8_offset===v.utf8_offset&&t.whole_byte_inverse.insert_utf8===v.insert_utf8&&pinEq(t.whole_byte_inverse.insert_identity,P.append.inserted_identity));
  need(label+"/literal-prior-third-table",t.required_prior_metadata_table.complete_utf8===A.stages[2].definition.original_table.body&&pinEq(t.required_prior_metadata_table.identity,A.stages[2].definition.original_table.identity)&&pinEq(P.required_prior_transition.table,t.required_prior_metadata_table.identity));
  need(label+"/actual-third-table-join",pinEq(t.rebased_predecessor_table.identity,pins["table-3"])&&eq(t.rebased_predecessor_table.source_base,tables[2].source_base)&&eq(t.rebased_predecessor_table.source_target,s.base)&&eq(t.rebased_predecessor_table.current_A_join,tables[2].current_A_join)&&pinEq(tables[2].whole_after,d.before));
  need(label+"/A9-whole-input-join",t.required_addition_intake.commit===A.base.commit&&t.required_addition_intake.tree===A.base.tree&&t.required_addition_intake.derived_files===76139&&t.required_addition_intake.required_stage_count===9&&pinEq(t.required_addition_intake.table,pins["A9-table"])&&pinEq(t.required_addition_intake.source,pins["A9-SOURCE"])&&pinEq(t.required_addition_intake.actual,pins["A9-ACTUAL"]));
  const pf=t.physical_proof;need(label+"/current-proof-wholes",pinEq(pf.four_stage_actual,pins.ACTUAL)&&pinEq(pf.original_metadata_plan,pins["fourth-plan"])&&pinEq(pf.current_A9_source,pins["A9-SOURCE"])&&pinEq(pf.current_A9_actual,pins["A9-ACTUAL"])&&pinEq(pf.current_A9_table,pins["A9-table"])&&pf.unchanged_boundaries===156);
  need(label+"/exact-directory-proof-domain",eq(pf.directory_provider_proofs.map(x=>x.path),ancestors));
  for(const pr of pf.directory_provider_proofs){const r=recs.get(pr.path);need(label+"/proof-directory/"+pr.path,pr.before_tree===r.before.parsed.sha&&pr.after_tree===r.after_sha&&pinEq(pr.before_provider,r.before.identity)&&pinEq(pr.after_provider,declaredAfter.get(pr.path).identity));}
  need(label+"/proof-commit-providers",pinEq(pf.source_commit_provider,fresh.get("commits/"+s.base.commit).record.identity)&&pinEq(pf.target_commit_provider,fresh.get("commits/"+s.target.commit).record.identity));
 }
 stageResults.push({stage:i,label:d.label,base:s.base,target:s.target,ordered_parents:parents,modified_path:d.path,before:d.before,after:d.after,changed_directories:ancestors.length,unchanged_boundaries:allBoundaries.length,whole_forward:true,whole_inverse:true,derived_files:76139});
}
need("complete-four-chain-target",eq(A.stages[3].target,A.target));
need("cumulative-only-two-paths",eq(A.cumulative_unique_modified_paths,["docs/audit/documentation_language_exceptions.json","docs/history/migrations/first-hit163-terminal58-reconciliation/README.md"]));
need("complete14-directory-transitions",forward.length===14&&inverse.length===14);
need("complete527-unchanged-boundaries",stageResults.reduce((n,s)=>n+s.unchanged_boundaries,0)===527);
need("entire-body-language-chain",A.stages[0].definition.after.git_blob===A.stages[2].definition.before.git_blob&&A.stages[2].definition.after.git_blob===A.stages[3].definition.before.git_blob);
const baseRoot=tree(A.base.tree),finalRoot=tree(A.target.tree);need("all12-other-root-tuples-literal",tupleEq(baseRoot.tree.filter(e=>e.path!=="docs"),finalRoot.tree.filter(e=>e.path!=="docs"))&&baseRoot.tree.filter(e=>e.path!=="docs").length===12);
const hist=JSON.parse(raw["historical-README-A-table"]),readme=tables[1],oldrow=hist.new_files[631],nextrow={...oldrow,blob:A.stages[1].definition.after.git_blob,bytes:A.stages[1].definition.after.bytes,sha256:A.stages[1].definition.after.sha256};
need("whole-historical-A-table-immutable",pinEq(readme.prior_A_table,pins["historical-README-A-table"]));
need("exact-historical-README-row",eq(readme.exact_prior_A_row.field_pointer,["new_files",631])&&eq(readme.exact_prior_A_row.value,oldrow)&&oldrow.blob===A.stages[1].definition.before.git_blob);
need("only-current-README-row-body-fields-change",eq(readme.current_canonical_row,nextrow));
need("README-authority-vs-coverage",A.stages[1].definition.inverse.new_utf8.includes("docs/OPEN_PROBLEMS.md")&&A.stages[1].definition.inverse.new_utf8.includes("docs/FORMALIZATION_BACKLOG.md")&&A.stages[1].definition.inverse.new_utf8.includes("generated document and formalization coverage"));
const docsTree=tree(A.stages[3].plan.records.find(x=>x.path==="docs").after_sha);need("README-targets-present",["OPEN_PROBLEMS.md","FORMALIZATION_BACKLOG.md"].every(n=>docsTree.tree.some(e=>e.path===n&&e.type==="blob"&&e.mode==="100644")));
function walk(root,path){let sha=root,parts=path.split("/");for(let j=0;j<parts.length;j++){const p=tree(sha),e=p.tree.find(x=>x.path===parts[j]);need("membership/"+root+"/"+path+"/"+j,!!e);if(j===parts.length-1)return e;need("membership-directory/"+root+"/"+path+"/"+j,e.type==="tree"&&e.mode==="040000");sha=e.sha;}}
for(let i=0;i<P.english_readings.length;i++){
 const r=P.english_readings[i],source=raw["fourth-source-"+i],english=raw["fourth-English-"+i];need("fourth-reading-wholes/"+i,pinEq(H.pin(source),r.source)&&pinEq(H.pin(english),r.complete_reading));let converted=source;for(const tr of r.translation){const pieces=converted.split(tr.original);need("fourth-reading-exact-translation-count/"+tr.original,pieces.length-1===tr.count);converted=pieces.join(tr.english);}need("fourth-reading-complete-reversible-body/"+i,english===r.header_utf8+converted+r.footer_utf8);
 for(const [path,p] of [[r.canonical,r.source],[r.companion,r.complete_reading]])for(const root of [A.base.tree,A.stages[3].base.tree,A.target.tree]){const e=walk(root,path);need("fourth-reading-exact-leaf/"+root+"/"+path,e.mode==="100644"&&e.type==="blob"&&e.sha===p.git_blob&&e.size===p.bytes);}
 need("fourth-reading-status-retained/"+i,source.includes("All74 source outcomes remain UNKNOWN")&&english.includes("All74 source outcomes remain UNKNOWN")&&english.includes("The original Native59 run failed")&&source.includes("CLOSED_NO_AMENDMENT_NO_EXECUTION."));
 for(const [path,p] of [[r.canonical,r.source],[r.companion,r.complete_reading]]){const rows=A9.new_files.filter(x=>x.path===path);need("fourth-reading-A9-row/"+path,rows.length===1&&rows[0].blob===p.git_blob&&rows[0].bytes===p.bytes&&rows[0].sha256===p.sha256&&rows[0].mode==="100644");}
}
need("three-table-correspondence-current-wholes",pinEq(C.actual,pins.ACTUAL)&&pinEq(C.current_A_table,pins["A9-table"])&&eq(C.current_A_target,point(A.base))&&C.current_tables.every((p,i)=>pinEq(p,pins["table-"+(i+1)]))&&C.original_tables.every((p,i)=>pinEq(p,A.stages[i].definition.original_table.identity)));
need("no-claimed-runtime-or-owner",A.ledger_owner_admission===null&&A.ledger_composition===null&&A.current_native===null&&A.current_Python===null&&eq(A.ref_updates,[]));
return{schema:"p196.independent-four-metadata-rebase-complete-check.v1",status:"PASS_EXACT_FOUR_M_PHYSICAL_CHAIN_AND_TABLES_ONLY",reviewer:"/root/intake_actual_review",inputs:pins,conditions:checks.length,checks,base:point(A.base),target:A.target,stages:stageResults,fresh_provider_counts:{commits:8,trees:26,total:34},counts:{ordered_M:4,cumulative_modified_paths:2,added:0,deleted:0,changed_directories:14,unchanged_boundaries:527,derived_files:76139},complete_independent_forward:forward,complete_independent_inverse:inverse,qualification:"The file count is inherited from the exact current A9 table and source/actual join. This checker independently proves every physical M transition, full inverse, immutable boundary, body and table composition. It does not execute or independently re-acquire the A9 complete original-body universe. A9 adoption, ledger owner registration, metadata ledger composition and all final global/native gates remain separate.",A9_Root_adoption:null,ledger_owner_admission:null,metadata_ledger_composition:null,current_native:null,current_Python:null,ref_updates:[]};
};