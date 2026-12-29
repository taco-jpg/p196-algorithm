"use strict";
module.exports=function checkBinding(input,H){
 const checks=[];const C=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b);
 const {core,files,leaves,binding,contract,coreContract,readiness}=input;
 C("actual core identity",leaves.source_commit===core.commit&&leaves.source_tree===core.tree&&leaves.actual_source_commit.sha===core.commit&&leaves.actual_source_commit.tree.sha===core.tree);
 C("actual sole DATA parent",leaves.actual_source_commit.parents.length===1&&leaves.actual_source_commit.parents[0].sha===core.data&&binding.sole_data_parent===core.data);
 C("complete current Git listing",leaves.complete_recursive_tree_truncated===false&&Object.keys(leaves.roles).length===93&&Object.keys(leaves.input_pins).length===90);
 function pathPass(p){let tree=core.tree;const path=[];for(let i=0;i<p.path_chain.length;i++){const e=p.path_chain[i];if(e.tree!==tree||e.path.includes("/"))return false;if(i+1<p.path_chain.length&&(e.type!=="tree"||e.mode!=="040000"))return false;path.push(e.path);tree=e.sha;}const leaf=p.path_chain.at(-1);return path.join("/")===p.path&&p.commit===core.commit&&p.root_tree===core.tree&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.expected.git_blob&&leaf.size===p.expected.bytes&&eq(p.leaf,leaf);}
 for(const [role,p]of Object.entries(leaves.roles))C("actual role full path "+role,pathPass(p)&&eq(p.expected,H(files[p.path.slice(core.prefix.length+1)])));
 for(const [p,pin]of Object.entries(leaves.input_pins))C("actual input pin "+p,eq(pin,H(files[p]))&&pathPass(leaves.files[p])&&eq(pin,leaves.files[p].expected));
 for(const [p,proof]of Object.entries(leaves.files))C("complete current file "+p,pathPass(proof)&&eq(proof.expected,H(files[p])));
 C("actual binding role map",eq(binding.source_roles,contract.roles)&&Object.keys(binding.source_roles).length===93);
 C("actual binding complete input map",eq(binding.source_input_pins,leaves.input_pins));
 C("actual binding source identity",binding.source_commit===core.commit&&binding.source_tree===core.tree&&binding.preparation_tree===leaves.preparation_tree);
 C("current contract exact core",contract.reviewed_commit===core.commit&&contract.source_identity_binding_pending===false&&contract.current_approval===false&&contract.required_report_schema==="p196-next-two-return-frontier-control-review-v1");
 const normalized={...contract};normalized.reviewed_commit=null;normalized.source_identity_binding_pending=true;normalized.status=coreContract.status;delete normalized.actual_source_tree;delete normalized.actual_preparation_tree;
 C("bound contract exact documentary derivative",eq(normalized,coreContract));
 C("current two controls exclude author",contract.controls_required.length===2&&contract.distinct_reviewer_strings_required===true&&contract.excluded_runtime_author_agent==="/root/verification_access");
 C("current exact fixed scope",eq(binding.scope,{new_modules:2,new_endpoints:3,new_native_stages:6,retained_providers:138,prospective_providers:140}));
 const scope=JSON.parse(files["scope.json"]);C("scope still unarmed",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 C("binding readiness current",readiness.current_source_commit===core.commit&&readiness.current_source_identity_binding_pending===false&&readiness.native_acceptance===false);
 C("all preparation action counters zero",["original_requests","archive_requests","opaque_body_reads","native_processes","parser_invocations","ref_mutations"].every(k=>binding[k]===0));
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-next-two-return-frontier-actual-binding-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed};
};
