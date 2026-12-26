function reviewThreeFinal(i,U,G,P) {
const r=reviewThreeControls(i,U,G,P),checks=r.checks,ck=(name,pass)=>checks.push({name,pass:!!pass});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=o=>JSON.stringify(o,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),same=(a,b)=>canon(a)===canon(b);
const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},cp=(name,s,p)=>{const a=pin(s);for(const k of ["bytes","sha256","git_blob"])ck(name+" "+k,a[k]===p[k]);};
const F=i.final_files,J=(k)=>JSON.parse(F[k].content),d=J("FINAL_BINDING_DELTA.json"),C=J("CONTROL_REVIEW_CONTRACT.json"),S=J("scope.json"),p=J("PUBLICATION_READBACK.json"),c=J("CORE_READBACK_RECEIPT.json"),a=J("PUBLICATION_ANCESTRY_AMENDMENT.json"),reach=J("REACHABILITY_REQUIREMENTS.json");
ck("actual binding exact sole current core parent",i.binding_metadata.sha===i.binding_commit&&i.binding_metadata.tree.sha==="82c5bd77ad9340a574d984aa6a66601e2f341be3"&&eq(i.binding_metadata.parents.map(x=>x.sha),[i.core]));
ck("actual final exact sole documentary parent",i.final_commit.sha===i.final&&i.final_commit.tree.sha==="10784ac290b5582cb31c23c31708f46c0541ae20"&&eq(i.final_commit.parents.map(x=>x.sha),[i.binding_commit]));
ck("current contract binds exact immutable core",C.reviewed_commit===i.core&&C.source_snapshot===i.core&&d.source_core===i.core&&d.source_core_tree===i.actual_commit.tree.sha);
ck("five complete documentary frames twenty leaves",d.frames.length===5&&d.primary_documentary_files===5&&d.changed_json_leaves===20&&d.frames.reduce((n,f)=>n+f.changes.length,0)===20);
const expectedFrameNames=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","REACHABILITY_REQUIREMENTS.json"];
ck("exact frame name scope",eq(d.frames.map(f=>f.path.slice(i.prefix.length+1)),expectedFrameNames));
function at(o,path){let x=o;for(let n=0;n<path.length-1;n++)x=x[path[n]];const key=path[path.length-1];return {owner:x,key,present:Object.prototype.hasOwnProperty.call(x,key),value:x[key]};}
function write(o,path,present,value){const x=at(o,path);if(present)x.owner[x.key]=value;else delete x.owner[x.key];}
for(const f of d.frames){const name=f.path.slice(i.prefix.length+1);cp("frame before "+name,f.before,f.before_pin);cp("frame after "+name,f.after,f.after_pin);
ck("whole current documentary bytes "+name,f.before===i.files[name].content&&f.after===F[name].content);
const before=JSON.parse(f.before),after=JSON.parse(f.after),forward=JSON.parse(f.before),inverse=JSON.parse(f.after);
const seen=new Set();
for(const change of f.changes){const key=JSON.stringify(change.path),b=at(before,change.path),n=at(after,change.path);
ck("unique exact complete JSON leaf "+name+" "+key,!seen.has(key)&&b.present===change.before_present&&n.present===change.after_present&&(!b.present||same(b.value,change.before))&&(!n.present||same(n.value,change.after)));
seen.add(key);write(forward,change.path,change.after_present,change.after);write(inverse,change.path,change.before_present,change.before);}
ck("complete forward and inverse "+name,same(forward,after)&&same(inverse,before));}
ck("actual eight documentary paths only",i.binding_compare.files.length===8&&eq(i.binding_compare.files.map(x=>x.filename).sort(),d.expected_core_to_binding_paths.slice().sort()));
for(const x of i.binding_compare.files){const name=x.filename.slice(i.prefix.length+1);ck("actual binding path SHA "+name,pin(F[name].content).git_blob===x.sha);}
ck("actual final only receipt replacement",i.receipt_compare.files.length===1&&i.receipt_compare.files[0].filename===i.prefix+"/PUBLICATION_READBACK.json"&&i.receipt_compare.files[0].status==="modified"&&i.receipt_compare.files[0].sha===pin(F["PUBLICATION_READBACK.json"].content).git_blob);
ck("two historical receipt replacements explicit",d.receipt_file_replacements.length===2);
for(const x of d.receipt_file_replacements){const name=x.path.slice(i.prefix.length+1);cp("historical receipt "+name,x.before_text,x.before_pin);ck("actual inherited historical receipt "+name,x.before_text===i.files[name].content&&!i.actual_compare.files.some(y=>y.filename===x.path));}
cp("exact current core receipt",F["CORE_READBACK_RECEIPT.json"].content,d.new_core_readback_receipt_pin);
cp("exact transparent ancestry amendment",F["PUBLICATION_ANCESTRY_AMENDMENT.json"].content,d.new_ancestry_amendment_pin);
ck("amendment explicitly declines old direct-seven completion",a.original_seven_parent_plan_fulfilled===false&&a.actual_required_source_and_review_ancestry_fulfilled===true&&a.runtime_and_source_bytes_changed===false&&a.ref_actions===0&&a.current_control_review_approvals_still_pending===true&&a.current_control_review_finals_must_be_actual_activation_ancestors===true);
ck("amendment binds actual core tree and parent order",a.source_core===i.core&&a.source_core_tree===i.actual_commit.tree.sha&&eq(a.actual_parent_order,i.actual_commit.parents.map(x=>x.sha)));
ck("all twelve ancestry records actually observed",a.git_commit_metadata.length===12&&Object.keys(i.ancestry).length===12);
for(const x of a.git_commit_metadata){const actual=i.ancestry[x.commit];ck("actual Git record "+x.commit,!!actual&&actual.sha===x.commit&&actual.tree.sha===x.metadata.tree.sha&&eq(actual.parents.map(x=>x.sha),x.metadata.parents.map(x=>x.sha)));}
const sourcePairs=JSON.parse(i.files["scope.json"].content).targets.map(x=>x.source_origin_commit),sourceReviews=JSON.parse(i.files["scope.json"].content).targets.map(x=>x.original_source_review.commit);
ck("three exact distinct source-review ancestry chains",a.actual_parent_chains.length===3);
for(let n=0;n<a.actual_parent_chains.length;n++){const chain=a.actual_parent_chains[n];ck("chain binds selected source and genuine report "+n,chain[chain.length-1]===sourcePairs[n]&&chain[1]===sourceReviews[n]&&i.actual_commit.parents.some(x=>x.sha===chain[0]));for(let j=0;j+1<chain.length;j++)ck("actual parent edge "+chain[j]+" -> "+chain[j+1],i.ancestry[chain[j]].parents.some(x=>x.sha===chain[j+1]));}
ck("source ancestor policy and future current control ancestry retained",reach.activation_policy.source_pair_direct_parents_required===false&&reach.activation_policy.source_pair_ancestors_required===true&&reach.activation_policy.require_both_current_control_reviews_as_ancestors===true&&reach.activation_policy.actual_freeze_parent_checks_required===true&&reach.current_control_review_commits_pending===true);
ck("documentary plan accurately records actual parents",eq(reach.actual_parent_order,i.actual_commit.parents.map(x=>x.sha))&&eq(reach.planned_additional_core_parents,a.actual_parent_order.slice(1))&&eq(reach.independently_observed_source_ancestry.actual_source_pair_ancestry_paths,a.actual_parent_chains)&&reach.independently_observed_source_ancestry.explicit_source_pair_parents_required.length===0);
ck("current core author64 complete versions",c.source_core===i.core&&c.source_core_tree===i.actual_commit.tree.sha&&c.status==="PASS"&&c.complete_read_count===64&&c.complete_text_reads.length===64&&c.all_complete_texts_exact===true);
for(const x of c.complete_text_reads){const name=x.path.slice(i.prefix.length+1);ck("author core readback actual "+name,x.commit===i.core&&x.complete_text_equal===true&&x.pins_equal===true&&x.path_metadata_bound===true);cp("actual core complete bytes "+name,i.files[name].content,x);}
ck("final receipt complete72 prior versions",p.status==="PASS"&&p.complete_file_version_read_count===72&&p.complete_file_version_reads.length===72&&p.core_full_reads===64&&p.binding_full_reads===8&&p.all_complete_readbacks_exact===true);
for(const x of p.complete_file_version_reads.filter(x=>x.commit===i.binding_commit)){const name=x.path.slice(i.prefix.length+1);cp("actual documentary readback "+name,F[name].content,x);}
ck("final receipt exact identities",p.required_reviewed_commit===i.core&&p.source_snapshot===i.core&&p.core_tree===i.actual_commit.tree.sha&&p.documentary_binding===i.binding_commit&&p.documentary_binding_tree===i.binding_metadata.tree.sha);
ck("fixed3/full3/stage9/old6/graft111/excluded39",same(p.counts,{new_modules:3,new_endpoints:3,new_native_stages:9,old_modules:6,old_grafts:111,accepted_exclusions:39}));
ck("final exactly preserves eight executable roles",same(C.roles,JSON.parse(i.files["CONTROL_REVIEW_CONTRACT.json"].content).roles));
ck("actual original-member subtree remains accepted",i.actual_listing.find(x=>x.path==="original-members").sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&!i.actual_compare.files.some(x=>x.filename.includes("/original-members/"))&&c.original_graft_payloads_read===0);
ck("current scope still unfrozen",S.status==="UNFROZEN"&&S.source_commit===i.core&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null&&p.status_scope==="UNFROZEN"&&p.activation_allowed===false);
ck("no executable or source change after core",d.source_audit_review_controller_workflow_changes===0&&d.native_or_original_actions===0&&p.final_child_scope.source_controller_workflow_audit_review_changes===0&&p.final_child_scope.only_changed_path===i.prefix+"/PUBLICATION_READBACK.json");
const failed=checks.filter(x=>!x.pass);r.status=failed.length?"BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING";r.checks_passed=checks.length-failed.length;r.checks_failed=failed.length;r.blockers=failed;r.documentary_final=i.final;
r.documentary_binding={commit:i.binding_commit,final:i.final,actual_core_paths:63,actual_binding_paths:8,actual_receipt_paths:1,primary_files:5,changed_json_leaves:20,actual_parent_count:4,source_pairs_and_reviews_are_actual_ancestors:true,original_direct_seven_plan_fulfilled:false,author_core_full_reads:64,author_binding_full_reads:8,root_core_full_versions:Object.keys(i.files).length,root_final_full_versions:Object.keys(F).length};
return r;
}