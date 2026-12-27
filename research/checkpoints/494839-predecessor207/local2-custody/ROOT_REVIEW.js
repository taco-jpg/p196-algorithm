function custodyPublicationReview(input,H,treeHash){
 const checks=[];function ck(label,ok,detail){checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Object.assign(Error(label),{checks});}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pineq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const h=input.handoff.value,b=input.boundary.value,idx=input.index.value,m=input.manifest.value,c=input.actualCommit,p=input.parentCommit;
 for(const [label,z]of Object.entries({handoff:input.handoff,boundary:input.boundary,index:input.index,manifest:input.manifest}))ck(label+" full byte identity",pineq(H.pin(z.text),z.pin));
 for(const key of ["boundary","index","manifest"])ck(key+" handoff binding",pineq(h[key],input[key].pin));
 ck("candidate exact commit and root",c.sha===h.commit&&c.tree.sha===h.tree);
 ck("candidate exact sole parent",c.parents.length===1&&c.parents[0].sha===h.sole_parent);
 ck("parent exact commit and root",p.sha===h.sole_parent&&p.tree.sha===b.parent_tree);
 ck("boundary candidate agrees",b.candidate===h.commit&&b.tree===h.tree&&b.sole_parent===h.sole_parent);
 ck("54 additive files only",b.additions===54&&b.modifications===0&&b.deletions===0&&b.workflow_changes===0);
 const nodeMap=b.actual_trees;
 for(const [sha,t]of Object.entries(nodeMap)){ck("tree complete "+sha,t.sha===sha&&t.truncated===false);ck("tree byte identity "+sha,treeHash(H,t.tree)===sha);}
 ck("17 complete candidate trees",Object.keys(nodeMap).length===17);
 let oldSha=p.tree.sha,newSha=c.tree.sha;
 for(const boundary of b.parent_boundaries){
  const old=boundary.tree,now=nodeMap[newSha];ck("parent ancestry "+boundary.target_child,oldSha===boundary.tree_sha&&old.sha===oldSha&&old.truncated===false);
  ck("parent tree identity "+boundary.target_child,treeHash(H,old.tree)===oldSha);
  const a=old.tree.filter(x=>x.path!==boundary.target_child).map(x=>[x.path,x.mode,x.type,x.sha]).sort();
  const z=now.tree.filter(x=>x.path!==boundary.target_child).map(x=>[x.path,x.mode,x.type,x.sha]).sort();
  ck("unchanged siblings "+boundary.target_child,same(a,z));
  const previous=old.tree.find(x=>x.path===boundary.target_child)||null,next=now.tree.find(x=>x.path===boundary.target_child);
  ck("exact ancestor entry "+boundary.target_child,same(previous,boundary.existing_entry)&&next?.type==="tree"&&next.mode==="040000");
  oldSha=previous?.sha;newSha=next.sha;
 }
 ck("owned prefix previously absent",oldSha===undefined);
 const actualLeaves=[];
 function walk(sha,prefix){for(const e of nodeMap[sha].tree){if(e.type==="tree")walk(e.sha,prefix+e.path+"/");else actualLeaves.push({path:prefix+e.path,mode:e.mode,type:e.type,sha:e.sha});}}
 walk(newSha,h.owned_prefix+"/");
 const expected=idx.files.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.pin.git_blob}));
 expected.push({path:h.owned_prefix+"/INDEX.json",mode:"100644",type:"blob",sha:input.index.pin.git_blob});
 const norm=a=>a.map(x=>[x.path,x.mode,x.type,x.sha]).sort((x,y)=>x[0].localeCompare(y[0]));
 ck("exact 54 owned leaves",actualLeaves.length===54&&same(norm(actualLeaves),norm(expected)));
 ck("manifest 52 payloads",m.payload_file_count===52&&m.files.length===52);
 ck("manifest index binding",m.files.every(x=>idx.files.some(y=>x.path===y.path&&pineq(x.pin,y.pin))));
 ck("original auth and result retained",pineq(m.authentication,h.authentication)&&pineq(m.result,h.result));
 ck("exact two subject scope",b.source_process_scope.subjects===2&&b.source_process_scope.imports===25&&b.source_process_scope.total_modules===27&&b.source_process_scope.prints===6);
 ck("six qualified prints",h.qualified_prints===6&&h.original_run.run_id===52115208889&&h.original_run.job_id===161147108029&&h.original_run.run_attempt===1);
 ck("raw object gates remain pending",m.qualification.new_two_raw_objects==="PENDING_REQUIRED_BEFORE_INSTALL"&&h.raw_decode_and_installation==="PENDING_MANDATORY_BEFORE_REUSE");
 ck("Forward qualification preserved",m.qualification.inherited_forward_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&h.inherited_forward_qualification==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY");
 ck("Late original exact before install",m.qualification.reused_late_raw_identity==="EXACT_BEFORE_INSTALL"&&h.late_original_raw_identity==="EXACT_BEFORE_INSTALL");
 ck("no canonical adoption",m.qualification.canonical_acceptance===false&&m.qualification.ledger_adoption===false&&h.canonical_acceptance===false&&h.ledger_adoption===false);
 ck("no repeated processes",h.old_proof_replays===0&&h.custody_original_acquisitions===0&&b.subject_invocations_during_custody===0&&b.fixture_invocations_during_custody===0&&b.parser_reinvocations_during_custody===0);
 ck("full author readbacks retained",b.complete_readbacks.length===54&&h.full_text_files===52&&h.full_compressed_binary_files===2);
 for(const f of expected)ck("retained readback "+f.path,b.complete_readbacks.some(x=>x.path===f.path&&x.pin.git_blob===f.sha&&x.status==="COMMITTED_FULL_READBACK_EXACT"));
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 for(const obj of input.binaryReads){
  const s=obj.content.replace(/[\r\n]/g,"");ck("binary strict base64 "+obj.file.relative_path,s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s));
  let bytes=[];for(let i=0;i<s.length;i+=4){let a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);bytes.push((a<<2)|(b>>4));if(s[i+2]!=="=")bytes.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")bytes.push(((c&3)<<6)|d);}
  const f=obj.file,pin=f.pin;const header=H.utf8("blob "+bytes.length+"\0"),gitBytes=new Uint8Array(header.length+bytes.length);gitBytes.set(header);gitBytes.set(bytes,header.length);
  ck("binary exact compressed byte length "+f.relative_path,bytes.length===pin.bytes);
  ck("binary exact compressed Git identity "+f.relative_path,H.sha1Bytes(gitBytes)===pin.git_blob&&obj.sha===pin.git_blob);
  ck("binary exact compressed SHA256 "+f.relative_path,H.sha256Bytes(bytes)===pin.sha256);
  ck("original envelope retained "+f.relative_path,idx.files.some(x=>x.pin.git_blob===f.original_envelope.git_blob));
 }
 ck("two original compressed objects independently read",input.binaryReads.length===2);
 return {schema:"p196-live118-two-root-custody-review-v1",status:"PASS_EXACT_METADATA_PUBLICATION_ONLY",candidate:h.commit,tree:h.tree,sole_parent:h.sole_parent,reserved_reference:h.reserved_reference,checks,checked:checks.length,failed:0,original_endpoint_acquisitions:0,source_invocations:0,fixture_invocations:0,parser_reinvocations:0,raw_gzip_decodes:0,canonical_acceptance:false,ledger_adoption:false,qualification:h.inherited_forward_qualification,new_raw_object_gates:"PENDING_MANDATORY_BEFORE_REUSE",author_610_check_review_reused:true};
}
