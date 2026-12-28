function reviewPostSevenIntake(b, G, H) {
 const checks=[], eq=(a,c)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(c));
 const check=(name,ok,detail)=>{checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);};
 const pin=(s,p)=>{const q=G.textPin(s);return q.git_blob===p.git_blob&&q.sha256===p.sha256&&q.bytes===p.bytes;};
 const body=p=>{const s=b.bodies[p.git_blob];if(typeof s!=="string")throw Error("Missing ordinary body "+p.git_blob);return s;};
 const parsed=p=>JSON.parse(body(p)), h=b.handoff, m=b.manifest, inv=b.inverse;
 for(const r of m.records)check("Complete ordinary identity "+r.pin.git_blob,pin(body(r.pin),r.pin),r.pin);
 check("Full ordinary inventory count",m.records.length===70&&m.primary_payloads===70,70);
 check("Full ordinary inventory bytes",m.records.reduce((s,r)=>s+r.pin.bytes,0)===15747537,15747537);
 for(const [name,d] of Object.entries(inv.text)){
  let s=body(d.before);
  for(const [j,g] of d.groups.entries()){
   check(name+" forward input "+j,pin(s,g.before),g.before.git_blob);
   const positions=[];for(let p=s.indexOf(g.old);p>=0;p=s.indexOf(g.old,p+g.old.length)){if(!g.old.length)throw Error("Empty substitution");positions.push(p);}
   check(name+" exact substituted regions "+j,positions.length===g.occurrences&&eq(positions,g.regions.map(x=>x.before_start_utf16)),positions.length);
   const next=s.split(g.old).join(g.new);check(name+" forward output "+j,pin(next,g.after),g.after.git_blob);
   let back=next;for(const r of [...g.regions].reverse()){const p=r.after_start_utf16;check(name+" reverse region "+j+":"+p,back.slice(p,p+g.new.length)===g.new,p);back=back.slice(0,p)+g.old+back.slice(p+g.new.length);}
   check(name+" exact inverse "+j,back===s,g.name);s=next;
  }
  check(name+" final complete body",s===body(d.after),d.after);
 }
 for(const [name,d] of Object.entries(inv.json)){
  const original=parsed(d.before), current=JSON.parse(JSON.stringify(original));
  for(const [j,g] of d.groups.entries()){
   let at=current;for(const k of g.path.slice(0,-1))at=at[k];const key=g.path[g.path.length-1],has=Object.prototype.hasOwnProperty.call(at,key);
   check(name+" JSON old path "+j,has===g.before_exists&&(!has||eq(at[key],g.before)),g.path);
   if(g.after_exists)at[key]=JSON.parse(JSON.stringify(g.after));else delete at[key];
  }
  check(name+" complete JSON derivation",eq(current,parsed(d.after)),d.after);
  for(const g of [...d.groups].reverse()){
   let at=current;for(const k of g.path.slice(0,-1))at=at[k];const key=g.path[g.path.length-1];
   if(g.before_exists)at[key]=JSON.parse(JSON.stringify(g.before));else delete at[key];
  }
  check(name+" complete JSON inverse",eq(current,original),d.before);
 }
 const w=body(h.controls.wrapper), old=body(inv.text.wrapper.before), wf=body(h.controls.workflow), outer=parsed(h.controls.outer_plan), result=parsed(h.controls.result_plan);
 const headers=s=>s.match(/^[ \t]*(?:async )?def [^\n]+/gm)||[];
 check("Every wrapper header preserved",eq(headers(w),headers(old))&&headers(w).length===34,headers(w).length);
 const functions=s=>{const matches=[...s.matchAll(/^def (\w+)\([^\n]*\):/gm)],out={};for(let i=0;i<matches.length;i++)out[matches[i][1]]=s.slice(matches[i].index,i+1<matches.length?matches[i+1].index:s.length);return out;};
 const a=functions(old),z=functions(w),changed=Object.keys(z).filter(k=>z[k]!==a[k]).sort();
 check("Only intended wrapper bodies changed",eq(changed,["common","result_contract","exact_native_bundle","intake_plan","original_recovered","restore","actual_intake","intake","pack"].sort()),changed);
 const actual=JSON.parse(b.bodies["3cc46da283f1806ef380d1b7051f1c139d3e2cbf"]), receipt=JSON.parse(b.bodies["00fa9f93454d352fcffd346f26af190c7c8b76c7"]),req=JSON.parse(b.bodies["df1440a3105848d6449d56b79163499401cfab14"]),accepted=JSON.parse(b.bodies["339fe22d3adcc049614feaa2eb2ba3b411c89bc7"]);
 const target="P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",transport=result.transport_artifact,selected=transport.accepted_targets[target];
 check("Exact parent624 map bound",Object.keys(actual).length===624&&receipt.pairs===624&&receipt.modules_sha256===outer.accepted_parent.modules_sha256,outer.accepted_parent);
 check("Exactly102 required original suppliers",req.record_count===102&&Object.keys(req.records).length===102,102);
 for(const [name,record] of Object.entries(req.records))check("Complete required parent record "+name,eq(record,actual[name]),name);
 check("PostSeven alone is new",!Object.prototype.hasOwnProperty.call(actual,target)&&eq(transport.accepted_target_order,[target])&&Object.keys(transport.accepted_targets).length===1,target);
 check("Original625 arithmetic",transport.baseline_pair_count===624&&transport.accepted_pair_count===625&&outer.expected_result.pairs===625,625);
 check("Selected source/object/target identities",selected.source_sha256===accepted.source.sha256&&selected.object_sha256===accepted.object.sha256&&selected.receipt_sha256===accepted.target_receipt.sha256,selected);
 check("Previously accepted exact two endpoints",accepted.module===target&&accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===2&&accepted.P196_status==="UNDECIDED",accepted.endpoints);
 check("Both original validators retain df79",result.intake_sha256==="e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55"&&outer.original_intake.controller_sha256===result.intake_sha256&&outer.result_intake.controller_sha256===result.intake_sha256,h.controls.intake_helper);
 check("c458 history retained",outer.helpers.historical_result_intake.sha256==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",h.controls.historical_intake);
 check("No Carry-specific helper substitution",!w.includes("20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8")&&h.controls.intake_helper.git_blob==="df79cd16ec1e326832c9e4a311bfd2c4f0b54cce",true);
 check("Original failed batch remains failed",transport.master_status==="failed"&&outer.expected_result.parent_master_status==="failed",transport.native_run_id);
 check("Failed Late remains excluded",eq(outer.expected_result.excluded_target_order,["P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"])&&eq(outer.expected_result.unaccepted_objects,{}),outer.expected_result.excluded_target_order);
 for(const token of [
 'all(modules[name] == item for name, item in old_modules.items())',
 'set(modules) == set(old_modules) | names and not set(old_modules) & names',
 'rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0',
 'rec["new_mathematical_results_in_this_intake"] == 0',
 'all(name not in modules for name in expected["excluded_target_order"])',
 'core["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"]',
 'ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19',
 'need(not os.path.lexists(out), "Preserve previous intake attempt")',
 'need(total <= 1 and len(rows) <= 1, "Prior branch run exists")'
 ])check("Exact runtime guard "+token,w.includes(token),true);
 check("Branch and workflow are narrowly bound",wf.includes("branches: [research/e8-postseven-after-foundation624-intake01]")&&wf.includes("github.ref == 'refs/heads/research/e8-postseven-after-foundation624-intake01'")&&outer.branch===h.branch,outer.branch);
 check("Resource limits remain fixed",eq(outer.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260,intake_wall_seconds:3600}),outer.limits);
 check("Success requires transport and receipt",wf.includes('test "$RECEIPT_OUTCOME" = success')&&wf.includes('test "$INTAKE_OUTCOME" = success')&&wf.includes('test "$ARCHIVE_OUTCOME" = success'),true);
 const metadata=b.whole.fresh_runtime_metadata,nodes=metadata.nodes;
 for(const [path,n] of Object.entries(nodes))check("Canonical runtime tree "+path,!n.complete_metadata.truncated&&n.complete_metadata.sha===n.sha&&G.treeHash(n.complete_metadata.tree)===n.sha,n.sha);
 check("Canonical runtime root",nodes[""].sha===h.candidate.tree,h.candidate.tree);
 for(const [path,n] of Object.entries(nodes)){if(!path)continue;const a=path.split("/"),name=a.pop(),parent=a.join("/"),entry=nodes[parent].complete_metadata.tree.find(x=>x.path===name);check("Canonical runtime ancestry "+path,entry?.type==="tree"&&entry.sha===n.sha,n.sha);}
 const checkout=b.runtime;
 check("Runtime130 complete binding count",checkout.count===130&&checkout.paths.length===130&&checkout.new_ordinary_leaves===15&&checkout.inherited_leaves===115,130);
 for(const p of checkout.paths){const a=p.path.split("/"),name=a.pop(),parent=a.join("/"),entry=nodes[parent].complete_metadata.tree.find(x=>x.path===name);check("Runtime actual leaf "+p.path,entry?.type===p.type&&entry.mode===p.mode&&entry.sha===p.git_blob&&entry.size===p.bytes,{git_blob:p.git_blob,bytes:p.bytes});}
 check("Canonical candidate addition review",b.canonical.status==="PASS"&&b.canonical.failures.length===0&&b.canonical.additions.length===67&&b.canonical.complete_nodes.length===10&&b.canonical.candidate===h.candidate.commit,b.canonical.check_count);
 check("Original graft inherited unchanged",b.whole.original_graft_reused&&h.physical_scope.original_graft.tree==="e331c876da61635d23ed4bdb405e951ce87bf5ec"&&h.physical_scope.graft_additions===0,h.physical_scope.original_graft);
 return {schema:"p196.e8.postseven625-independent-control-checks.v1",status:"PASS",checks,passed:checks.length,failed:0,canonical_checks_counted_separately:b.canonical.check_count,mathematical_credit:0,runtime_actions:0};
}
