return function review(H, inputRaw) {
"use strict";
const I=JSON.parse(inputRaw), checks=[];
function need(x,label){if(!x)throw Error(label);checks.push(label);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function omit(o,keys){const z=JSON.parse(JSON.stringify(o));for(const k of keys)delete z[k];return z;}
function pin(raw,w,label){need(eq(H.pin(raw),w),label);}
const pairs=JSON.parse(I.pairs).pairs;
need(pairs.length===5,"Exactly five complete operative pairs");
const beforePins=["c4605262b52577f0db1ed3f0dd51a310b6471a9b","9ea47237a7cac850a7a4ea1d6e078f21575fb01a","3913ed490fab612dbdae85a8da4fa803bbaa21d7","1eee6e9f7f3f1d9e0eb26698f653d0842103b4a0","26dad65d46e73f2544c1cba472861cca2cc1b562"];
const afterPins=["63df99e25cf0fef9b461860589125d4f7509de75","bea7a6f35554b8ebc66d2a7003b331ffcf9b5721","25a96299e5d74f1903deba4e9352ff14e6458c3d","35119c948d67357754393990b8d3859b501270ad","fa2707ec23599b91bbd6358bdeeb8d494bc9dc36"];
let spans=0;
for(let i=0;i<pairs.length;i++){
 const p=pairs[i];need(p.before.git_blob===beforePins[i]&&p.after.git_blob===afterPins[i],"Selected exact pair "+i);
 need(p.mode==="100644"&&p.type==="blob","Ordinary control mode "+i);
 pin(p.complete_before,p.before,"Whole before "+i);pin(p.complete_after,p.after,"Whole after "+i);
 let raw=p.complete_before;
 for(const s of p.spans){pin(raw,s.before_whole,"Intermediate before "+i+" "+spans);need(raw.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"Exact selected preimage "+spans);need(H.pin(raw.slice(0,s.offset_utf16)).bytes===s.offset_utf8,"UTF8 offset "+spans);raw=raw.slice(0,s.offset_utf16)+s.after+raw.slice(s.offset_utf16+s.before.length);pin(raw,s.after_whole,"Intermediate after "+spans);spans++;}
 need(raw===p.complete_after,"Complete forward "+i);
 for(const s of [...p.spans].reverse()){need(raw.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,"Inverse preimage "+i+" "+s.label);raw=raw.slice(0,s.offset_utf16)+s.before+raw.slice(s.offset_utf16+s.after.length);}
 need(raw===p.complete_before,"Complete inverse "+i);
}
need(spans===16,"Sixteen exact selected spans");
const old=JSON.parse(pairs[0].complete_before),cur=JSON.parse(pairs[0].complete_after);
const target={commit:"09ba20ed4e311a3aff58ee99c63c56d46b18230f",tree:"4786488432d04cc2d9b09577772a367b4ee2fea9",lean_tree:"5fa6e4f639ddea7b55ff360eb034c0b1af605d3f"};
need(eq(cur.snapshot,target),"Exact repaired snapshot");
need(eq(omit(old,["snapshot","current_source_join"]),omit(cur,["snapshot","current_source_join"])),"Only target and source-join fields change");
need(eq(cur.expected_counts,{expected_input_files:8228,expected_lean_files:8218,expected_modules:7525,expected_registry_fragments:688}),"Expectations remain finite and explicit");
need(cur.source_only===true&&cur.native_execution===false&&cur.Root_native_acceptance===null&&cur.original_product_admission===null,"Measurement grants no native or product acceptance");
const O=JSON.parse(I.observation),C=JSON.parse(I.core_source),M=JSON.parse(I.file_map);
pin(I.observation,cur.current_source_join.actual_target_observation,"Whole selected target observation");
need(eq(O.target,target)&&eq(M.target,target)&&eq(C.target,target),"All source target joins");
need(eq(cur.current_source_join.input,O.source_input)&&eq(cur.current_source_join.checker,O.source_checker)&&eq(cur.current_source_join.result,O.source_result),"Source interface join matches observation");
need(O.selected_route.fresh_from_common00===true&&O.selected_route.cross_run_restore===false&&O.selected_route.inherited_replay_credit===0&&O.selected_route.old_product_artifacts_selected.length===0,"Fresh route has no old product selection");
need(eq(C.complete_pairs,pairs.slice(0,2))&&eq(C.complete_file_map,M),"Core source carries complete current pairs and map");
need(M.files.length===13&&M.file_count===13&&M.predecessor_literal_files===11&&M.predecessor_owned_cases===65,"Thirteen controls and eleven unchanged predecessor controls");
const cb=JSON.parse(pairs[2].complete_before),ca=JSON.parse(pairs[2].complete_after);
need(eq(omit(cb,["snapshot","measurement_source","measurement_file_map","measurement_files"]),omit(ca,["snapshot","measurement_source","measurement_file_map","measurement_files"])),"Custody guards, limits, bridge, roles and case binding literal");
need(eq(ca.snapshot,target),"Custody snapshot joined");
pin(I.core_source,ca.measurement_source,"Whole core source pin");pin(I.file_map,ca.measurement_file_map,"Whole map pin");
let changed=0;for(const name of Object.keys(cb.measurement_files)){need(Object.hasOwn(ca.measurement_files,name),"Complete custody file domain "+name);if(!eq(cb.measurement_files[name],ca.measurement_files[name])){changed++;need(["measurement.json","measure_public_domain.py"].includes(name),"Only two selected file pins change");}}
need(changed===2&&Object.keys(ca.measurement_files).length===13,"Exactly two of thirteen custody measurement pins change");
for(const row of M.files)need(eq(row.identity,ca.measurement_files[row.path.split("/").pop()]),"Map/custody exact identity "+row.path);
for(const [i,label,j] of [[1,"MEASUREMENT_PIN",0],[3,"CONFIG_PIN",2]]){const p=pairs[i];need(p.spans.length===1&&p.spans[0].label===label,"Only caller pin "+label);need(p.spans[0].after===label+" = "+JSON.stringify(pairs[j].after),"Caller authenticates exact whole afterimage "+label);}
const wf=pairs[4],oldMaps=[...wf.complete_before.matchAll(/^          expected=(\{[^\n]+\})$/gm)].map(x=>JSON.parse(x[1])),newMaps=[...wf.complete_after.matchAll(/^          expected=(\{[^\n]+\})$/gm)].map(x=>JSON.parse(x[1]));
need(oldMaps.length===2&&newMaps.length===2,"Both complete workflow control maps");
const byPath=Object.fromEntries(pairs.map(p=>[p.path,p]));
for(let i=0;i<2;i++){need(Object.keys(newMaps[i]).length===(i===0?13:17),"Whole workflow map cardinality "+i);need(eq(Object.keys(oldMaps[i]),Object.keys(newMaps[i])),"Whole workflow path order literal "+i);for(const path of Object.keys(newMaps[i]))need(eq(newMaps[i][path],byPath[path]?byPath[path].after:oldMaps[i][path]),"Workflow identity closure "+i+" "+path);}
need(wf.spans.filter(s=>s.label==="exact_target_commit").length===2&&wf.spans.filter(s=>s.label.startsWith("complete_expected_map_")).length===2,"Workflow changes only concurrency, checkout and dependent maps");
need(wf.complete_after.includes("permissions:\n  contents: read")&&wf.complete_after.includes("      actions: read\n      contents: write"),"Existing read-only measurement and immutable publisher permission split");
need(wf.complete_after.includes("Require twelve local custody cases before API access")&&wf.complete_after.includes("Run literal sixty-five fixtures and measure complete current sources"),"Literal fixture gates remain selected");
const commit=JSON.parse(I.actual_commit),root=JSON.parse(I.actual_root);
need(commit.sha===target.commit&&commit.tree.sha===target.tree,"Previously independently read actual target commit");
need(root.sha===target.tree&&root.tree.find(x=>x.path==="lean").sha===target.lean_tree,"Previously independently read actual Lean root");
return JSON.stringify({schema:"p196.review.measurement09ba.bounded-source.v1",status:"PASS_BOUNDED_SOURCE_CORRESPONDENCE_ONLY",conditions:checks.length,checks,pairs:5,spans,unchanged_measurement_controls:11,existing_fixture_counts:[65,12],target,current_Python:null,current_measurement:null,native_acceptance:null,actual_CI_review:null,qualification:"Complete five-pair and caller/pin review. Prior unchanged mechanism evidence is reused explicitly; no new runtime outcome, complete author-package acceptance, CI mutation or endpoint acquisition is claimed."},null,2)+"\n";
};