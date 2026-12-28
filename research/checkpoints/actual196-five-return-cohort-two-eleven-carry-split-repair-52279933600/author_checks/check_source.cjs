"use strict";
/* Focused source preservation checks; no Lean, historical suite, parser, or census. */
function checkFiveCarryRepair(input,H,apiHelpers){
 const {manifest,texts,support}=input,checks=[];
 const add=(id,ok)=>checks.push({id,pass:!!ok});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const parse=id=>JSON.parse(texts[id]),origin=id=>manifest.references.find(r=>r.id===id);
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 function prints(s){const stack=[],out=[];for(const line of s.split("\n")){let m=/^namespace\s+(\S+)\s*$/.exec(line);if(m){stack.push(m[1]);continue;}if(/^end(?:\s+\S+)?\s*$/.test(line)){stack.pop();continue;}m=/^#print axioms\s+(\S+)\s*$/.exec(line);if(m)out.push(m[1].startsWith("P196.")?m[1]:[...stack,m[1]].join("."));}return out;}
 add("manifest.schema",manifest.schema==="p196-five-return-cohort-carry-split-author-inputs-v1");
 add("manifest.reference-count",manifest.references.length===25&&new Set(manifest.references.map(x=>x.id)).size===25);
 add("manifest.reference-bytes",manifest.reference_bytes===manifest.references.reduce((n,r)=>n+r.bytes,0));
 for(const r of manifest.references){add("reference."+r.id+".pin",typeof texts[r.id]==="string"&&equal(H(texts[r.id]),pin(r)));add("reference."+r.id+".ordinary-origin",/^[0-9a-f]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/")&&!/\.(olean|zip|gz|tar)$|ORIGINAL.*(?:log|txt)|\/original_job_/i.test(r.path));}
 for(const[n,p]of Object.entries(manifest.support_files))add("support."+n,typeof support[n]==="string"&&equal(H(support[n]),p));
 const core=manifest.groups.core,delta=parse(core["REPAIR_DELTA.json"]),inventory=parse(core["SOURCE_API_INVENTORY.json"]),status=parse(core["STATUS.json"]);
 const binding=JSON.parse(support["CURRENT_BINDING.json"]),git=JSON.parse(support["ACTUAL_GIT_METADATA.json"]);
 add("current.actual-core",binding.source_core===manifest.source_core&&git.core.sha===manifest.source_core&&git.core.tree.sha===binding.source_tree);
 add("current.sole-parent",git.core.parents.length===1&&git.core.parents[0].sha===binding.source_parent&&git.parent.sha===binding.source_parent);
 add("current.actual-tree",git.current_leaf_tree.sha===binding.source_subtree&&git.actual_delta.subtree===binding.source_subtree&&!git.current_leaf_tree.truncated);
 add("current.seven-add-only",git.actual_delta.added_files===7&&git.actual_delta.modified_files===0&&git.actual_delta.deleted_files===0&&git.current_leaf_tree.tree.filter(x=>x.type==="blob").length===7);
 for(const[n,id]of Object.entries(core)){const leaf=git.current_leaf_tree.tree.find(x=>x.path===n),p=H(texts[id]);add("current.leaf."+n,!!leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);add("current.reference."+n,origin(id).commit===binding.source_core&&origin(id).path===manifest.prefix+"/"+n);}
 add("scope.exact-five",inventory.modules.length===5&&inventory.order.length===5&&new Set(inventory.order).size===5);
 add("scope.fixed-counts",inventory.scope.modules===5&&inventory.scope.endpoints===12&&inventory.scope.prospective_native_stages===15&&inventory.scope.selected_retained_provider_count===124&&inventory.scope.activation_ready===false);
 add("scope.same-records",equal(inventory.scope,delta.scope)&&equal(inventory.scope,status.scope)&&equal(inventory.scope,binding.scope));
 add("scope.three-repairs",delta.frames.length===3&&status.changed_sources===3&&status.unchanged_sources===2&&status.current_source_commit===null);
 add("scope.genuine-pending",status.status==="SOURCE_ONLY_CURRENT_GENUINE_PENDING"&&binding.status==="SOURCE_ONLY_CURRENT_GENUINE_PENDING"&&status.native_acceptance===false);
 const donor=texts[manifest.groups.donor],donorBlocks=apiHelpers.zeroBranchBlocks(donor),donorReview=parse(manifest.groups.donor_review);
 add("donor.actual-source",origin(manifest.groups.donor).commit==="a4f09476a9f76f606b7750b5ff665245da360efa"&&equal(delta.measured_repair_donor.source,{commit:origin(manifest.groups.donor).commit,path:origin(manifest.groups.donor).path,...pin(origin(manifest.groups.donor))}));
 add("donor.current-genuine",origin(manifest.groups.donor_review).commit==="2f06833592152daba555b64aef546c2b7177cf0f"&&donorReview.reviewed_commit===origin(manifest.groups.donor).commit&&donorReview.status==="SOURCE_API_PASS_NATIVE_PENDING");
 const before="private theorem two_eleven_growing_second_scalar\n    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)\n    (_hback : a = (x+b)/10)\n    (_hemit : 11 = (x+1)%10+(11+a)%10) :\n    x = 18 ∧ a = 1 := by\n  constructor <;> omega";
 const after=before.replace("  constructor <;> omega","  have haCases : a = 0 ∨ a = 1 := by omega\n  rcases haCases with rfl | rfl\n  all_goals constructor <;> omega");
 add("donor.repaired-block",donorBlocks.two_eleven_growing_second_scalar===after&&equal(H(after),delta.measured_repair_donor.private_block_pin));
 add("donor.byte-delta",H(after).bytes-H(before).bytes===87);
 let endpointCount=0,changedCount=0;
 const expected=["Task44","Task49","Task52","lowFourth","low00"],counts=[3,2,4,1,2],callers=[[11,9,9],[15,9],[15,15,11,9],[13],[9,11]],affected=new Set(["Task44","Task52","low00"]);
 add("scope.exact-order",equal(inventory.modules.map(x=>x.id),expected)&&equal(inventory.order,inventory.modules.map(x=>x.module)));
 for(let i=0;i<inventory.modules.length;i++){
  const row=inventory.modules[i],g=manifest.groups.modules[row.id],old=texts[g.original_source],audit=texts[g.original_audit],current=g.current_source?texts[g.current_source]:old;
  const oa=apiHelpers.extractNative119(old,audit,row.module),ca=apiHelpers.extractNative119(current,audit,row.module),review=parse(g.prior_genuine),bound=binding.source_bindings[i],label=row.id+".";
  add(label+"affected-set",row.changed===affected.has(row.id));
  add(label+"original-source",equal(row.original_source,{commit:origin(g.original_source).commit,path:origin(g.original_source).path,...pin(origin(g.original_source))}));
  add(label+"audit-authority",equal(row.audit_origin,{commit:origin(g.original_audit).commit,path:origin(g.original_audit).path,...pin(origin(g.original_audit))})&&equal(bound.audit,row.audit_origin)&&bound.audit_origin===row.audit_origin.commit&&bound.audit_origin_path===row.audit_origin.path);
  add(label+"current-source-binding",bound.source_origin===bound.source.commit&&bound.source_origin_path===bound.source.path&&equal(pin(bound.source),H(current))&&bound.source.commit===(row.changed?manifest.source_core:row.original_source.commit));
  add(label+"declaration-order",equal(Object.keys(oa.blocks),Object.keys(ca.blocks)));
  if(row.changed){
   changedCount++;const f=delta.frames.find(x=>x.id===row.id);
   add(label+"exact-frame",!!f&&f.before===before&&f.after===after&&f.count===1&&f.byte_delta===87&&f.module===row.module);
   add(label+"unique-forward",old.split(before).length===2&&old.replace(before,after)===current);
   add(label+"unique-inverse",current.split(after).length===2&&current.replace(after,before)===old);
   add(label+"private-body",oa.blocks.two_eleven_growing_second_scalar===before&&ca.blocks.two_eleven_growing_second_scalar===after&&H(current).bytes-H(old).bytes===87);
   add(label+"genuine-unresolved",row.current_genuine===null&&bound.current_genuine===null&&bound.current_genuine_status==="CURRENT_DELTA_GENUINE_PENDING");
   add(label+"snapshot-pin",equal(pin(row.source_snapshot),H(current))&&row.source_snapshot.path===bound.source.path);
  }else{add(label+"no-private-copy",!Object.hasOwn(oa.blocks,"two_eleven_growing_second_scalar"));add(label+"whole-source-literal",current===old&&equal(row.source_snapshot,row.original_source));add(label+"unchanged-genuine",equal(row.current_genuine,row.prior_genuine)&&equal(bound.current_genuine,row.prior_genuine));}
  for(const[name,body]of Object.entries(oa.blocks))if(name!=="two_eleven_growing_second_scalar"||!row.changed)add(label+"literal."+name,ca.blocks[name]===body);
  for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){add(label+"preserved-"+k,equal(ca[k],oa[k]));add(label+"inventory-"+k,equal(ca[k],row[k]));add(label+"prior-genuine-"+k,equal(ca[k],review[k]));}
  add(label+"endpoint-count",ca.public_names.length===counts[i]&&row.endpoint_count===counts[i]&&bound.explicit_imported_types===counts[i]&&ca.example_count===counts[i]);
  add(label+"caller-counts",equal(ca.public_names.map(n=>ca.explicit_argument_counts[n]),callers[i]));
  add(label+"source-and-audit-prints",equal(prints(current),ca.public_names)&&equal(prints(audit),ca.public_names));
  add(label+"print-commands-literal",equal(row.source_axiom_commands,current.split("\n").filter(x=>x.startsWith("#print axioms")))&&equal(row.audit_axiom_commands,audit.split("\n").filter(x=>x.startsWith("#print axioms"))));
  add(label+"imports-literal",equal(imports(current),imports(old))&&equal(imports(current),row.imports));
  add(label+"known-std-compatibility",!/\b(?:by_contra|norm_num)\b/.test(current));
  add(label+"prior-genuine-source-pin",review.reviewed_commit===row.original_source.commit&&equal(pin(review.source),pin(row.original_source))&&review.source.path===row.original_source.path);
  add(label+"prior-genuine-audit-pin",equal(pin(review.audit),pin(row.audit_origin))&&review.audit.path===row.audit_origin.path);
  for(const name of ca.public_names){add(label+"full-imported-type."+name,ca.full_public_types[name]===ca.full_expanded_types[name]);add(label+"imported-caller."+name,ca.calls[name].endpoint===name&&equal(ca.calls[name].args,ca.argument_order[name]));add(label+"public-proof."+name,ca.blocks[name.split(".").at(-1)]===oa.blocks[name.split(".").at(-1)]);}
  endpointCount+=ca.public_names.length;
 }
 add("scope.twelve-endpoints",endpointCount===12&&changedCount===3);
 const union=parse(manifest.groups.union),closure=binding.dependency_closure,seen=new Set(union.order);
 add("dependency.literal-retained124",union.provider_count===124&&union.providers.length===124&&union.order.length===124&&new Set(union.order).size===124&&equal(union.order,union.providers.map(x=>x.module))&&equal(H(texts[manifest.groups.union]),closure.union_pin));
 add("dependency.no-current-three-assumption",inventory.order.every(x=>!seen.has(x))&&!seen.has("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 let edges=union.providers.reduce((n,x)=>n+x.imports.filter(y=>y.startsWith("P196.")).length,0);add("dependency.base-edge-count",edges===236&&closure.base_edges===236);
 for(const row of inventory.modules){add(row.id+".dependency-topological",row.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));edges+=row.imports.filter(x=>x.startsWith("P196.")).length;seen.add(row.module);}
 add("dependency.final-source-closure",seen.size===129&&edges===251&&closure.total_modules===129&&closure.total_edges===251&&closure.new_edges===15&&equal(closure.new_order,inventory.order));
 add("boundary.all-zero",Object.values(binding.zero_actions).every(x=>x===0)&&["original_requests","original_parser_invocations","archive_requests","opaque_body_reads","scalar_census_replays","accepted_proof_replays","native_processes","ref_mutations","workflow_mutations"].every(k=>status[k]===0));
 return {schema:"p196-five-return-cohort-carry-split-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Fresh preservation/API/dependency checks only; no old arithmetic suite, scalar census, transcript parser, Lean, accepted-proof replay, or native execution."};
}
module.exports={checkFiveCarryRepair};
