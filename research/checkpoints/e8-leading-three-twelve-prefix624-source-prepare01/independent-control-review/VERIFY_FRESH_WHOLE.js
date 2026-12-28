function verifyLeading312FreshWhole(I,G,H){
 const rows=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const test=(id,ok,detail=null)=>rows.push({id,pass:!!ok,...(detail===null?{}:{detail})});
 const E=e=>({path:e.path,type:e.type,mode:e.mode,sha:e.sha});
 const checkTree=sha=>{const t=I.trees[sha];if(!t)throw Error("Missing complete tree "+sha);test("tree."+sha,t.sha===sha&&t.truncated===false&&G.treeHash(t.tree)===sha);return t.tree;};
 for(const sha of Object.keys(I.trees))checkTree(sha);
 test("candidate.identity",I.candidate.sha==="b3d872538feb59ea0b80a5a578d9ca49d4607058");
 test("candidate.sole_parent",I.candidate.parents.length===1&&I.candidate.parents[0].sha===I.parent.sha);
 test("candidate.tree",I.candidate.tree.sha==="f378084932bd9dabd40e307c5e4b3a03efae9a66");
 test("parent.fixed",I.parent.sha==="e46bcbb9418d402b3a57fd15c2abf9d7b1104299"&&I.parent.tree.sha==="2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601");
 const wanted=Object.fromEntries(I.files.map(x=>[x.path,x])),found=[],changed=[];
 const graft=I.graft;
 function walk(path,bs,as,expect,additions,changedNodes,label){
  if(bs===as)return;
  if(path===graft.path&&label==="candidate"){test(label+".graft_prior_absent",bs===null);test(label+".graft_exact",as===graft.tree&&graft.files===151);additions.push({path,type:"tree",sha:as});return;}
  const before=bs?checkTree(bs):[],after=checkTree(as);changedNodes.push({path,before:bs,after:as});
  const b=Object.fromEntries(before.map(x=>[x.path,x])),a=Object.fromEntries(after.map(x=>[x.path,x]));
  for(const e of before){const x=a[e.path],full=path?path+"/"+e.path:e.path;
   test(label+".preserve."+full,!!x&&x.mode===e.mode&&x.type===e.type&&(x.sha===e.sha||e.type==="tree"));
  }
  for(const e of after){const prev=b[e.path],full=path?path+"/"+e.path:e.path;
   if(prev&&prev.sha===e.sha&&prev.mode===e.mode&&prev.type===e.type)continue;
   if(e.type==="tree"){if(prev&&prev.type!=="tree"){test(label+".tree_type."+full,false);continue;}walk(full,prev?.sha??null,e.sha,expect,additions,changedNodes,label);}
   else {const wanted=expect[full];test(label+".addition."+full,!prev&&e.type==="blob"&&e.mode==="100644"&&!!wanted&&wanted.git_blob===e.sha&&wanted.bytes===e.size,{path:full,sha:e.sha,bytes:e.size});additions.push({path:full,type:e.type,sha:e.sha,bytes:e.size});}
  }
 }
 walk("",I.parent.tree.sha,I.candidate.tree.sha,wanted,found,changed,"candidate");
 test("candidate.exact_ordinary_set",eq(found.filter(x=>x.type==="blob").map(x=>x.path).sort(),Object.keys(wanted).sort()));
 test("candidate.exact_counts",found.filter(x=>x.type==="blob").length===78&&found.filter(x=>x.type==="tree").length===1&&changed.length===34,{ordinary:found.filter(x=>x.type==="blob").length,grafts:found.filter(x=>x.type==="tree").length,changed_nodes:changed.length});
 const resolve=(root,path)=>{let s=root;const parts=path.split("/");for(let i=0;i<parts.length;i++){const n=I.trees[s];if(!n)throw Error("Unretained resolution node "+path);const e=n.tree.find(x=>x.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")return null;s=e.sha;}return null;};
 const ck=I.checkout;test("runtime.counts",ck.inherited.length===23&&ck.graft.length===68&&ck.current.length===30&&ck.exact_paths.length===121);
 const all=[...ck.inherited,...ck.graft,...ck.current];
 for(const f of all){const a=resolve(I.candidate.tree.sha,f.path);test("runtime."+f.path,!!a&&a.type==="blob"&&a.mode==="100644"&&a.sha===f.git_blob&&a.size===f.bytes,{path:f.path,sha:a?.sha,bytes:a?.size,opaque:!!f.opaque});}
 test("runtime.exact_set",eq(all.map(x=>x.path).sort(),[...ck.exact_paths].sort()));
 for(const f of ck.inherited){const a=resolve(I.parent.tree.sha,f.path);test("runtime.inherited_parent."+f.path,!!a&&a.sha===f.git_blob&&a.size===f.bytes);}
 const authority=I.root_original_audit;test("graft.authority",authority.status==="PASS"&&authority.entries.length===151&&I.root_original_audit_pin.git_blob===graft.ordinary_root_audit.git_blob);
 const originalRoot=authority.complete_nodes.find(x=>x.path===graft.path);test("graft.authority_root",originalRoot.actual_sha===graft.tree&&G.treeHash(originalRoot.actual_entries)===graft.tree);
 test("graft.complete_same_root",eq(originalRoot.actual_entries.map(E),I.trees[graft.tree].tree.map(E)));
 for(const f of ck.graft){const r=authority.entries.find(x=>x.path===f.path);test("graft.exact_prior_record."+f.path,!!r&&r.sha===f.git_blob&&r.bytes===f.bytes);}
 test("baseline.execution",I.baseline.sha==="8d179bdb1a6bafc63f926a0f25d8b027e798a494"&&I.baseline.tree.sha==="c56fc1b46f1478e0e608325eb9bfeee2029083de");
 for(const[k,f]of Object.entries(I.baseline_controls)){const e=resolve(I.baseline.tree.sha,f.path);test("baseline.selected."+k,!!e&&e.type==="blob"&&e.sha===f.git_blob&&e.size===f.bytes);}
 test("author.detached_parent",I.detached.parents.length===1&&I.detached.parents[0].sha===I.candidate.sha);
 test("author.detached_identity",I.detached.sha==="f3ed1bc0ab3101e819c4bfe1735826d003f80cc8"&&I.detached.tree.sha==="5b1a5590e35fd6fc8252995b0bfbbd6f4b23e510");
 const dx=Object.fromEntries(I.detached_files.map(x=>[x.path,x])),da=[],dn=[];walk("",I.candidate.tree.sha,I.detached.tree.sha,dx,da,dn,"author_evidence");
 test("author.detached_exact_set",eq(da.map(x=>x.path).sort(),Object.keys(dx).sort()));
 test("author.detached_count",da.length===10&&dn.length===5,{additions:da.length,changed_nodes:dn.length});
 test("author.manifest_count",I.readbacks.length===85&&I.readbacks.reduce((s,x)=>s+x.pin.bytes,0)===14113149);
 for(const f of I.manifest.payloads){const r=I.readbacks.find(x=>x.path===f.path);test("author.fullbody."+f.path,!!r&&r.full_readback&&r.pin.git_blob===f.git_blob&&r.pin.sha256===f.sha256&&r.pin.bytes===f.bytes);}
 test("author.manifest_subject",I.manifest.candidate.commit===I.candidate.sha||I.manifest.candidate===I.candidate.sha||I.manifest.candidate?.head===I.candidate.sha);
 const errors=rows.filter(x=>!x.pass);return{schema:"p196.e8-leading312-independent-fresh-whole-checks.v1",status:errors.length?"FAIL":"PASS",count:rows.length,failed:errors,checks:rows,observed_candidate_additions:found,observed_changed_nodes:changed,observed_author_evidence_additions:da,observed_author_evidence_nodes:dn,original_acquisitions:0,opaque_reads:0,local_source_gets:0,compiler_calls:0,ref_writes:0};
}
