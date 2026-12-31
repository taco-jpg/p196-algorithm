return function review(H,T,hi,I){
"use strict";
const checks=[],ok=(v,k)=>{if(v!==true)throw Error(k);checks.push(k);},pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const S=JSON.parse(I.SOURCE),F=Object.fromEntries(S.records.filter(r=>typeof r.complete_utf8==="string").map(r=>[r.role,r.complete_utf8]));
ok(H.pin(I.SOURCE).git_blob==="51873ab962c2114e3a1b747eaf0068f4f0e4dc3c","exact-source");
const maps={},roots={},treeCounts={};
for(const side of["base","candidate"]){const p=JSON.parse(I.providers[side]);ok(p.truncated===false,"complete-recursive:"+side);const map={};for(const e of p.tree){ok(!Object.hasOwn(map,e.path)&&["tree","blob"].includes(e.type),"typed-unique-entry:"+side+":"+e.path);if(e.type==="blob")map[e.path]={mode:e.mode,type:e.type,sha:e.sha,size:e.size};}const r=hi(H,T,map);ok(r.root===p.sha,"raw-root:"+side);for(const e of p.tree)if(e.type==="tree")ok(r.directories[e.path]?.sha===e.sha,"raw-directory:"+side+":"+e.path);maps[side]=map;roots[side]=r.root;treeCounts[side]=Object.keys(r.directories).length;}
ok(roots.base==="25d65c8c872419f094e711802feb8bfcec47ed9f"&&roots.candidate==="4ee85666cbd7e6244e947e0126c3610ae3dacadc","exact-roots");
ok(Object.keys(maps.base).length===295&&Object.keys(maps.candidate).length===389,"complete-leaf-counts");
const c=JSON.parse(I.providers["candidate-commit"]),b=JSON.parse(I.providers["parent-commit"]),ref=JSON.parse(I.providers.ref);
ok(c.sha===S.candidate.commit&&c.tree.sha===roots.candidate&&c.parents.length===1&&c.parents[0].sha===b.sha&&b.sha===S.candidate.parent&&b.tree.sha===roots.base,"actual-candidate-parent");
ok(ref.object.sha===b.sha&&ref.ref==="refs/heads/organization/synthetic-migration-fixtures-01","fresh-expected-ref");
const M=JSON.parse(F.manifest),SM=JSON.parse(F["source-map"]),workflow=".github/workflows/synthetic-migration-fixtures.yml";
const additions={};for(const r of M.files){ok(!Object.hasOwn(additions,r.path),"unique-fixture:"+r.path);additions[r.path]={mode:r.mode,type:"blob",sha:r.identity.git_blob,size:r.identity.bytes};}
for(const[p,role]of[["run_continuation144_fixtures.py","runner"],["continuation144_manifest.json","manifest"],["continuation144_source_maps.json","source-map"]]){const id=H.pin(F[role]);additions[p]={mode:"100644",type:"blob",sha:id.git_blob,size:id.bytes};}
const leafEq=(a,b)=>a&&b&&["mode","type","sha","size"].every(k=>a[k]===b[k]);let literal=0;
for(const[p,e]of Object.entries(maps.base)){if(p===workflow)continue;ok(leafEq(e,maps.candidate[p]),"literal-parent-leaf:"+p);literal++;}
ok(literal===294&&Object.keys(additions).length===94,"exact94-additions294-literal");
for(const[p,e]of Object.entries(additions))ok(!maps.base[p]&&leafEq(e,maps.candidate[p]),"exact-addition:"+p);
ok(leafEq(maps.candidate[workflow],{mode:"100644",type:"blob",sha:H.pin(F.workflow).git_blob,size:H.pin(F.workflow).bytes}),"whole-workflow");
const inverse={...maps.candidate};for(const p of Object.keys(additions))delete inverse[p];inverse[workflow]=maps.base[workflow];ok(hi(H,T,inverse).root===roots.base,"whole-tree-inverse");
ok(M.files.length===91&&new Set(M.files.map(r=>r.identity.git_blob)).size===40&&M.files.reduce((a,r)=>a+r.identity.bytes,0)===4941483,"complete-fixture-byte-domain");
const order=["batch","suffix","normalized","archive"];ok(JSON.stringify(SM.stage_order)===JSON.stringify(order)&&M.suites.length===4,"four-profile-domain");
for(let n=0;n<4;n++){const p=SM.profiles[n],m=JSON.parse(p.complete_utf8),suite=M.suites[n];ok(pinEq(H.pin(p.complete_utf8),p.identity)&&p.stage===order[n]&&m.stage===order[n],"whole-profile-map:"+n);ok(m.case_count===36&&suite.case_count===36&&JSON.stringify(suite.expected_methods)===JSON.stringify(m.required_case_names),"exact-method-domain:"+n);ok(JSON.stringify(suite.cli_fixed_arguments)===JSON.stringify(["--mode","cases","--suite","wrapper"])&&suite.output_argument==="--out"&&suite.wall_seconds===300&&suite.cpu_seconds===1200&&suite.address_space_bytes===8589934592,"literal-bounded-case-command:"+n);for(const[name,id]of Object.entries(m.files)){const path="continuation144/"+p.stage+"/"+name;ok(additions[path]?.sha===id.git_blob&&additions[path]?.size===id.bytes,"literal-profile-file:"+path);}ok(m.production_DATA===null&&m.authority===null&&m.original_requests===0,"inert-profile:"+n);}
const C=JSON.parse(F.correspondence);let text=C.before.complete_utf8;ok(pinEq(H.pin(text),C.before.identity)&&C.ordered_edits.length===12,"whole-runner-before");
ok(/^[\x00-\x7F]*$/.test(text)&&/^[\x00-\x7F]*$/.test(F.runner),"ASCII-offset-domain");
for(const e of C.ordered_edits){ok(pinEq(H.pin(text),e.source_before)&&text.slice(e.UTF8_offset,e.UTF8_offset+e.before.length)===e.before,"whole-span-before:"+e.label);const next=text.slice(0,e.UTF8_offset)+e.after+text.slice(e.UTF8_offset+e.before.length);ok(pinEq(H.pin(next),e.source_after),"whole-span-after:"+e.label);ok(next.slice(0,e.UTF8_offset)+e.before+next.slice(e.UTF8_offset+e.after.length)===text,"whole-span-inverse:"+e.label);text=next;}
ok(text===F.runner&&text===C.after.complete_utf8&&pinEq(H.pin(text),C.after.identity),"exact-runner-forward");
for(const e of [...C.ordered_edits].reverse())text=text.slice(0,e.UTF8_offset)+e.before+text.slice(e.UTF8_offset+e.after.length);
ok(text===C.before.complete_utf8,"complete-runner-inverse");
ok(F.workflow.includes("contents: read")&&F.workflow.includes("persist-credentials: false")&&!/GH_TOKEN|contents: write|recover_current95/.test(F.workflow),"read-only-fixture-workflow");
ok(F.workflow.includes("if: always()")&&F.workflow.includes("overwrite: false"),"complete-evidence-retention");
ok(M.production_authority===null&&M.production_input_admitted===false&&M.publication_from_job===false&&M.original_endpoint_requests===0,"manifest-scope");
const prior=JSON.parse(F["prior-custody-result"]);ok(prior.status==="PASS_ACTUAL_DATA_CUSTODY_ONLY"&&prior.commit==="0c6d666ed81e4d846fbfbdee3c4b617ba6ef4d70"&&prior.current_cases===32,"completed-custody-predecessor");
return {schema:"p196.continuation144.Root-independent-review.v1",status:"PASS_EXACT_FIXTURE_CANDIDATE",conditions:checks.length,checks,SOURCE:H.pin(I.SOURCE),candidate:S.candidate,root_hashes:roots,directories:treeCounts,complete_leaf_maps:{base:295,candidate:389},delta:{A:94,M:1,D:0},literal_leaves:294,whole_tree_inverse:true,whole_runner_inverse_spans:12,profiles:4,required_current_cases:144,manual_review:"Read the complete19415-byte runner,2260-byte workflow and19377-byte shared36-case fixture source. Exact cases-only commands retain source authentication, resource limits, complete reports, stripped credential environment and descendant cleanup. Production-wrapper approval remains separate.",actual_cases:null,original_endpoint_requests:0,ref_updates:0,production_INPUT:null,current_owner:null,native_acceptance:false};
};