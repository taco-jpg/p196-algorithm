function parseFixedSourceFailureData05(joblog,scope,H,expected){
 const checks=[],ok=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
 const prefix="P196_EXISTING_FAILURE_DATA_V1 ",rows=[];
 for(const line of joblog.split("\n")){const at=line.indexOf(prefix);if(at<0)continue;const raw=line.slice(at+prefix.length);ok("bounded record "+rows.length,H.utf8(raw).length<=65536);rows.push(JSON.parse(raw));}
 ok("complete framing",rows.length>=5&&rows[0].kind==="META"&&rows.at(-1).kind==="DONE");
 const meta=rows[0],done=rows.at(-1),names=["LEAN_VERIFICATION.public.json","BOOTSTRAP.public.json","INVENTORY.json"];
 ok("exact scope and three documents",meta.scope===scope&&meta.documents.length===3&&meta.documents.every((x,i)=>x.path===names[i]));
 ok("same bundle and scope throughout",rows.every(x=>x.scope===scope&&x.bundle_id===meta.bundle_id));
 ok("single META and DONE with exact count",rows.filter(x=>x.kind==="META").length===1&&rows.filter(x=>x.kind==="DONE").length===1&&done.document_count===3&&done.prior_records===rows.length-1);
 ok("data only completion",done.native_calls===0&&done.provider_calls===0&&done.git_writes===0&&done.component_admission===false);
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",parts=rows.slice(1,-1),files=[];
 let cursor=0;
 for(const doc of meta.documents){
  ok("bound "+doc.path,Number.isInteger(doc.bytes)&&doc.bytes>0&&doc.bytes<=16777216&&doc.parts===Math.ceil(doc.bytes/32768));
  const raw=new Uint8Array(doc.bytes);let offset=0;
  for(let i=0;i<doc.parts;i++){
   const p=parts[cursor++];ok("ordered part "+doc.path+"/"+i,!!p&&p.kind==="PART"&&p.path===doc.path&&p.index===i&&p.offset===offset&&p.bytes===Math.min(32768,doc.bytes-offset));
   const s=p.base64;ok("canonical base64 shape "+cursor,typeof s==="string"&&s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s));
   const out=[];for(let j=0;j<s.length;j+=4){const a=abc.indexOf(s[j]),b=abc.indexOf(s[j+1]),c=s[j+2]==="="?0:abc.indexOf(s[j+2]),d=s[j+3]==="="?0:abc.indexOf(s[j+3]);const v=(a<<18)|(b<<12)|(c<<6)|d;out.push((v>>16)&255);if(s[j+2]!=="=")out.push((v>>8)&255);if(s[j+3]!=="=")out.push(v&255);if(s[j+2]==="=")ok("canonical padbits2 "+cursor,(b&15)===0);else if(s[j+3]==="=")ok("canonical padbits1 "+cursor,(c&3)===0);}
   const b=new Uint8Array(out),head=H.utf8("blob "+b.length+"\0"),all=new Uint8Array(head.length+b.length);all.set(head);all.set(b,head.length);
   ok("whole chunk "+doc.path+"/"+i,b.length===p.bytes&&H.sha256bytes(b)===p.sha256&&H.sha1bytes(all)===p.git_blob_sha1);raw.set(b,offset);offset+=b.length;
  }
  let percent="";for(const b of raw)percent+="%"+b.toString(16).padStart(2,"0");const text=decodeURIComponent(percent),pin=H.fingerprint(text);
  ok("whole UTF8 document "+doc.path,offset===doc.bytes&&pin.bytes===doc.bytes&&pin.sha256===doc.sha256&&pin.git_blob_sha1===doc.git_blob_sha1);
  files.push({path:doc.path,...pin,content:text});
 }
 ok("no extra frames",cursor===parts.length);
 const inventory=JSON.parse(files[2].content),receipt=JSON.parse(files[0].content),bootstrap=JSON.parse(files[1].content);
 ok("inventory is bundle identity",files[2].sha256===meta.bundle_id);
 ok("exact original artifact",meta.artifact_id===inventory.spec.artifact_id&&inventory.original_archive.bytes===inventory.spec.artifact_bytes&&inventory.original_archive.sha256===inventory.spec.artifact_sha256);
 for(const doc of inventory.public_documents){const f=files.find(x=>x.path===doc.path),original=inventory.members.find(x=>x.path===doc.original_member);ok("public-original join "+doc.path,!!f&&f.bytes===doc.public.bytes&&f.sha256===doc.public.sha256&&f.git_blob_sha1===doc.public.git_blob_sha1&&!!original&&original.bytes===doc.original.bytes&&original.sha256===doc.original.sha256&&original.git_blob_sha1===doc.original.git_blob_sha1);}
 ok("fixed original source-failure scope",scope==="b3410-repair03"&&H.canon(inventory.spec)===H.canon(expected));
 const leaf=receipt.stages.filter(s=>s.role==="leaf");
 ok("exact source-failure stage prefix",receipt.stages.length===3&&leaf.length===1&&leaf[0].kind==="compile"&&leaf[0].status==="FAILED_ACTUAL_STAGE"&&leaf[0].returncode===1&&leaf[0].stage_elapsed_ns===expected.source_stage_elapsed_ns&&leaf[0].log.bytes===expected.source_log_bytes&&receipt.stages.slice(0,2).every(s=>s.role==="tooling"&&s.status==="PASS"&&s.returncode===0));
 ok("retained failed source no-admission",receipt.accepted_modules.length===0&&receipt.component_verified_prefix.length===0&&!receipt.canonical_pool_admission&&receipt.modules.length===1&&receipt.modules[0].accepted===false&&receipt.modules[0].status==="FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED");
 ok("partial generated object never admitted",!Object.hasOwn(receipt,"generated_objects_preserved")||receipt.generated_objects_preserved.every(x=>x.component_accepted===false));
 ok("exact two tooling plus one source counts",receipt.controlled_subprocesses_started===3&&receipt.p196_verification_subprocesses_started===1);
 ok("all original provider process counters zero",["accepted_provider_stage_reruns_started","accepted_source_recompilations_started","accepted_provider_replays_started","provider_reconstruction_attempts"].every(k=>receipt[k]===0));
 ok("original exact run binding",receipt.github.GITHUB_SHA===inventory.spec.head&&receipt.github.GITHUB_RUN_ID===String(inventory.spec.run_id)&&receipt.github.GITHUB_RUN_ATTEMPT==="1"&&receipt.github.GITHUB_REPOSITORY==="taco-jpg/p196-algorithm");
 ok("actual original failed status",receipt.status.startsWith("FAILED_")&&receipt.failure&&bootstrap.status==="BOOTSTRAP_EXACT_FILES_READY"&&bootstrap.native_started===false);
 ok("exact nanosecond charge string",Number.isSafeInteger(receipt.current_runner_charge_ns)&&/^\d+\.\d{9}$/.test(receipt.current_runner_charge_seconds)&&BigInt(receipt.current_runner_charge_seconds.replace(".",""))===BigInt(receipt.current_runner_charge_ns));
 ok("current DATA no admission",inventory.native_calls===0&&inventory.provider_calls===0&&inventory.git_writes===0&&inventory.component_admission===false&&inventory.original_runtime_inputs_unchanged===(Object.hasOwn(receipt,"runtime_inputs_unchanged")?receipt.runtime_inputs_unchanged:null));
 return{schema:"p196-root797-fixed-data-intake-v1",status:"PASS_COMPLETE_ORIGINAL_FAILURE_DATA_RECOVERY",scope,checks,files,inventory,receipt,bootstrap,meta,done};
}