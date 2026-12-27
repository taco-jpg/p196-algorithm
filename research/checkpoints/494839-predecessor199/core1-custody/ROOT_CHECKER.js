function reviewCoreCustody(c){
 const checks=[];function ck(name,v){checks.push({name,pass:!!v});if(!v)throw Error(name);}
 const e=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,size:x.size});
 const same=(a,b)=>JSON.stringify(e(a))===JSON.stringify(e(b));
 ck("commit sha",c.commit.sha===c.handoff.commit);ck("sole parent",c.commit.parents.length===1&&c.commit.parents[0].sha===c.handoff.sole_parent);ck("tree",c.commit.tree.sha===c.handoff.tree);
 for(const [path,allow] of [["","research"],["research","checkpoints"],["research/checkpoints","494839-code1-head-core-source-verification"]]){
  const a=c.trees.parent[path],b=c.trees.current[path];ck("complete "+path,!a.truncated&&!b.truncated);const bm=new Map(b.tree.map(x=>[x.path,x]));ck("same sibling count "+path,a.tree.length===b.tree.length);
  for(const x of a.tree)if(x.path!==allow)ck("unchanged sibling "+path+"/"+x.path,bm.has(x.path)&&same(x,bm.get(x.path)));
 }
 const p="research/checkpoints/494839-code1-head-core-source-verification",a=c.trees.parent[p],b=c.trees.current[p];ck("owned complete",!a.truncated&&!b.truncated);
 const am=new Map(a.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),bm=new Map(b.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("old197",am.size===197);ck("current228",bm.size===228);for(const[k,v]of am)ck("preserved "+k,bm.has(k)&&same(v,bm.get(k)));
 const added=[...bm].filter(([k])=>!am.has(k));ck("31 additions",added.length===31);ck("no modified/deleted",c.boundary.modified_paths===0&&c.boundary.deleted_paths===0);
 for(const f of c.index.files){const k=f.path.slice(p.length+1),v=bm.get(k);ck("index exact "+k,!!v&&v.sha===f.pin.git_blob&&v.size===f.pin.bytes&&v.mode==="100644");ck("only new owned inline "+k,k.startsWith("evidence/52094752183/inline/")&&!am.has(k));}
 ck("index31",c.index.files.length===31);ck("author full readbacks",c.readbacks.all_complete_pins_match===true&&c.readbacks.counts.total===31&&c.readbacks.counts.utf8===30&&c.readbacks.counts.gzip_base64===1);
 ck("original PASS",c.result.status==="CODE1_HEAD_CORE_OFFICIAL_VERIFICATION_PASS"&&c.result.native_invocations===1&&c.result.subjects.length===1);
 const s=c.result.subjects[0];ck("subject exact",s.module==="P196.W20ScalarT240.Terminal22Selected16CodeOneHeadObstruction"&&s.source_git_blob==="dbbe3504d0d80c2a81fb0f2c705e4791f94ae7d6"&&s.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
 ck("authentication139",c.auth.checks.length===139&&c.auth.checks.every(x=>x.pass===true));ck("authentication3",c.auth.counts.printed_axioms===3&&c.auth.counts.current_first_invocations===1&&c.auth.counts.restored_originals===55);
 ck("no canonical adoption",c.result.canonical_acceptance===false&&c.result.ledger_changed===false&&c.result.native195_raw_objects_adopted===0);
 ck("raw reuse pending",c.handoff.raw_reuse.decoded===false&&c.handoff.raw_reuse.installed===false);
 return {schema:"p196-core1-custody-root-independent-boundary-review-v1",status:"PASS",checks,counts:{checks:checks.length,additions:31,preserved:197,current_owned:228},qualification:"Independent actual commit/tree/metadata peer only. Original log and compressed-byte intake were delegated to runtime; no repeated original request, decode, or compilation.",candidate:c.handoff.commit,tree:c.handoff.tree,sole_parent:c.handoff.sole_parent,proposed_reference:c.handoff.proposed_reference};
}
