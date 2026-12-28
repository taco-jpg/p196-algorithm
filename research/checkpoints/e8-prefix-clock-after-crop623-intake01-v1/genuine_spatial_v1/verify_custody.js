function verifyPrefixCustody(F,meta,extra,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),check=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const man=extra.manifest.value,cu=extra.custody.value,h=extra.handoff.value,old=extra.historical_handoff.value,cor=extra.correction.value,rb=extra.readback.value,pub=extra.publication.value,cf=extra.closure;
 check("custody.author-total",man.files.length===67&&man.ordinary_file_count===67&&man.unique_ordinary_payloads===67&&man.total_ordinary_bytes===15269846&&new Set(man.files.map(f=>f.pin.git_blob)).size===67&&man.files.reduce((n,f)=>n+f.pin.bytes,0)===15269846,{count:67,bytes:15269846});
 for(const row of man.files){
  const f=F[row.role],record=rb.records.find(x=>x.role===row.role);
  check("custody.full-payload."+row.role,!!f&&f.path===row.path&&pinEq(f.pin,row.pin)&&f.full_readback===true,{path:row.path,pin:row.pin});
  check("custody.author-readback."+row.role,!!record&&record.path===row.path&&pinEq(record.pin,row.pin)&&record.full_readback===true&&record.result==="PASS",{});
 }
 check("custody.exact-subject",cu.candidate===meta.commits.candidate.sha&&cu.tree===meta.predicted_root&&cu.parent===meta.commits.parent.sha&&man.candidate===cu.candidate&&man.tree===cu.tree&&man.parent===cu.parent,{candidate:cu.candidate,tree:cu.tree});
 for(const [key,pin]of Object.entries({source_packet:F.SOURCE_PACKET.pin,author:F.AUTHOR.pin,whole:F.WHOLE.pin,manifest:extra.manifest.pin,readback:extra.readback.pin}))check("custody.binding."+key,pinEq(cu[key],pin),{pin});
 check("custody.nonactivation",cu.actual_map624===null&&cu.activation===null&&cu.runtime_invoked===false&&cu.root_owns_activation===true&&h.root_retains_activation===true&&Object.values(cu.actions).every(x=>x===0),{});
 check("custody.hand-off-fixed-control",h.candidate.commit===cu.candidate&&h.candidate.tree===cu.tree&&pinEq(h.packet,F.SOURCE_PACKET.pin)&&pinEq(h.api,F.API.pin)&&pinEq(h.inverse,F.INVERSE.pin)&&pinEq(h.manifest,extra.manifest.pin)&&pinEq(h.custody,extra.custody.pin),{});
 check("custody.original-readback-count",rb.file_count===67&&rb.total_bytes===15269846&&rb.identity_checks===201&&rb.opaque_body_reads===0,{});
 for(let i=0;i<3;i++)check("custody.part-receipt."+i,pinEq(cf["readback"+i].pin,rb.part_receipts[i]),{pin:cf["readback"+i].pin});
 const keys=[...new Set([...Object.keys(old),...Object.keys(h)])].filter(k=>!eq(old[k],h[k])).sort();
 check("metadata.handoff-exact-four-roots",eq(keys,["handoff_metadata_correction","historical_handoff","original_source_tuple","source_and_object"]),{keys});
 check("metadata.historical-source-tuple",eq(old.source_and_object,cor.root_changes[0].before)&&eq(h.source_and_object,cor.root_changes[0].after)&&eq(h.original_source_tuple,cor.root_changes[1].after)&&eq(h.original_source_tuple,F.ACCEPTED_PREFIX_ROOT.value.original_source),{});
 check("metadata.current-source-object",pinEq(h.source_and_object.source,F.ACCEPTED_SOURCE.pin)&&pinEq(h.source_and_object.object,F.ACCEPTED_PREFIX_ROOT.value.object)&&pinEq(h.source_and_object.root_acceptance,F.ACCEPTED_PREFIX_ROOT.pin),h.source_and_object);
 check("metadata.correction-authority",pinEq(h.handoff_metadata_correction,extra.correction.pin)&&pinEq(h.historical_handoff,extra.historical_handoff.pin)&&cor.candidate_change===false&&cor.executable_change===false&&cor.source_change===false&&cor.scope_change===false,{});
 check("closure.commit",cf.commit.sha===pub.detached_commit&&cf.commit.tree.sha===pub.detached_tree&&eq(cf.commit.parents.map(x=>x.sha),[cu.candidate])&&pub.candidate===cu.candidate&&pub.sole_parent===cu.candidate,{commit:cf.commit.sha,tree:cf.commit.tree.sha});
 check("closure.evidence-only",pub.additions.length===11&&pub.additions.every(x=>x.path.startsWith("research/checkpoints/e8-prefix-clock-after-crop623-intake01-v1/evidence/"))&&pub.source_and_control_bytes_unchanged_from_candidate===true&&pub.ref_actions===0&&pub.runtime===false,{count:pub.additions.length});
 const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),norms=es=>es.map(norm).sort((a,b)=>a.path.localeCompare(b.path));
 const fresh=new Map(pub.complete_fresh_nodes.map((x,i)=>[x.directory,cf["node"+i]]));
 for(const n of pub.complete_prediction.nodes){
  const actual=fresh.get(n.directory),before=meta.trees[n.before_sha]?.tree??n.before_entries;
  check("closure.node."+n.directory,actual&&actual.sha===n.after_sha&&G.treeHash(actual.tree)===actual.sha&&eq(norms(actual.tree),norms(n.after_entries))&&eq(norms(before),norms(n.before_entries)),{before:n.before_sha,after:n.after_sha});
 }
 for(const a of pub.additions){
  const dir=a.path.slice(0,a.path.lastIndexOf("/")),name=a.path.slice(a.path.lastIndexOf("/")+1),tree=fresh.get(dir),entry=tree?.tree.find(x=>x.path===name);
  check("closure.leaf."+name,entry?.sha===a.sha&&entry.mode==="100644"&&entry.type==="blob",{path:a.path,sha:a.sha});
 }
 check("closure.readback-pin",pinEq(h.detached.publication,extra.publication.pin),{publication:extra.publication.pin});
 const p=extra.crop_receipt.value;
 check("checkout.retained-crop-receipt",extra.crop_receipt.pin.sha256===F.CROP_PARTS_MANIFEST.value.pack_receipt_binding.pack_receipt.sha256&&extra.crop_receipt.pin.bytes===1326&&p.status==="EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS"&&eq(p.accepted_input,F.CURRENT_OUTER_PLAN.value.accepted_parent),{pin:extra.crop_receipt.pin});
 return{schema:"p196.prefix-clock-crop624.independent-full-custody.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks};
}