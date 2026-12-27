function checkRecoveredReceiving(input,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const batch=JSON.parse(input.batch.body),bpin=H(input.batch.body);
 ck("batch whole body",same(bpin,input.batch.pin));
 ck("fixed batch counts",batch.status==="VERIFIED"&&batch.group_count===4&&batch.selected_module_count===7&&batch.selected_member_count===61&&batch.full_endpoint_count===9&&batch.original_stage_receipts===21&&batch.received_original_requests===4);
 ck("no new native processes or ref updates",batch.native_processes===0&&batch.accepted_proof_processes===0&&batch.ref_mutations===0);
 ck("completed receiver",input.run.status==="completed"&&input.run.conclusion==="success"&&input.run.head_sha===input.activation&&input.run.run_attempt===1&&input.run.id===52143266515);
 ck("completed receive job",input.jobs.jobs.length===1&&input.jobs.jobs[0].id===161236929874&&input.jobs.jobs[0].conclusion==="success"&&input.jobs.jobs[0].steps.every(x=>x.conclusion==="success"));
 for(let i=1;i<input.chain.length;i++){const c=input.commits[input.chain[i]];ck("sole parent "+c.sha,c.sha===input.chain[i]&&c.parents.length===1&&c.parents[0].sha===input.chain[i-1]);}
 let memberCount=0,stageCount=0,fullCount=0;const modules=[];
 for(const g of batch.groups){
  const rec=input.descriptors[g.case_id],d=JSON.parse(rec.body),pin=H(rec.body),v=input.records[g.case_id].validation,cust=input.records[g.case_id].custody;
  ck(g.case_id+" descriptor whole body",["bytes","sha256","git_blob"].every(k=>pin[k]===g.descriptor_origin[k]));
  ck(g.case_id+" descriptor identity",d.status==="VERIFIED"&&d.carrier.commit===g.data_core_commit&&d.carrier.tree===input.commits[g.data_core_commit].tree.sha&&same(d.module_order,g.module_order)&&d.receiver.run_id===52143266515&&d.receiver.head===input.activation);
  for(const row of [v,cust]){const p=H(row.body);ck(g.case_id+" "+row.name+" body",p.git_blob===row.actual.sha&&p.bytes===row.actual.size);}
  const vv=JSON.parse(v.body),cc=JSON.parse(cust.body);
  ck(g.case_id+" one original request",cc.original_download_requests===1&&cc.original_bytes_verified&&cc.selected_members_verified&&same(cc.original,d.original));
  ck(g.case_id+" original byte pins",cc.actual_zip.bytes===d.original.zip_bytes&&cc.actual_zip.sha256===d.original.zip_sha256&&cc.actual_tar_gzip.bytes===d.original.tar_bytes&&cc.actual_tar_gzip.sha256===d.original.tar_sha256);
  ck(g.case_id+" saved validation",vv.status==="VERIFIED"&&vv.native_processes===0&&vv.accepted_proof_processes===0&&same(vv.providers,d.providers)&&same(vv.module_order,d.module_order)&&vv.selected_member_count===d.selected_member_count&&Object.keys(vv.selected_members).length===d.selected_member_count);
  for(const [role,o]of Object.entries(d.carrier.members)){const p=input.paths.find(x=>x.case_id===g.case_id&&x.role===role);const s=vv.selected_members[o.original_member];ck(g.case_id+" member "+role,p&&p.origin.commit===g.data_core_commit&&p.leaf.type==="blob"&&p.leaf.mode==="100644"&&p.leaf.sha===o.git_blob&&p.leaf.size===o.bytes&&s&&["bytes","sha256","git_blob"].every(k=>s[k]===o[k]));memberCount++;}
  for(const r of d.accepted_records){ck(g.case_id+" historical acceptance "+r.module,r.status==="STANDALONE_ACCEPTED_MODULE"&&d.module_order.includes(r.module)&&r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS")&&r.explicit_imported_types===r.endpoints.length);fullCount+=r.endpoints.length;stageCount+=r.stage_receipts.length;}
  modules.push(...d.module_order);
 }
 ck("exact fixed consumer partition",same(modules,batch.module_order)&&memberCount===61&&stageCount===21&&fullCount===9&&batch.composition_provider_modules.length===6&&batch.remaining_five_provider_modules.length===1&&same([...batch.composition_provider_modules,...batch.remaining_five_provider_modules],modules));
 for(const p of input.paths){const root=input.commits[p.origin.commit].tree.sha;let t=root;let valid=p.chain.length===p.path.split("/").length;const parts=p.path.split("/");for(let i=0;i<p.chain.length;i++){const e=p.chain[i];valid=valid&&e.tree===t&&e.entry.path===parts[i];t=e.entry.sha;}ck("actual path chain "+p.case_id+"/"+p.role,valid&&p.leaf.sha===p.origin.git_blob&&p.leaf.size===p.origin.bytes);}
 ck("exact received Git delta",input.delta.length===90&&input.delta.every(x=>x.before===null&&x.after.type==="blob"&&x.path.startsWith(input.received_prefix+"/")));
 ck("received directory pin",input.received_directory.leaf.sha==="865f72c38693e2e35a91c5cc52ba14743f06e844"&&input.received_directory.leaf.type==="tree");
 ck("mathematical author directory pin",input.math_directory.leaf.sha==="63f5faf9f970875de0cb273ae26952cac74101a0"&&input.math_directory.leaf.type==="tree");
 return {schema:"p196-recovered-receiving-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,originals_requested:0,terminal_parses:0,native_processes:0,qualification:"Fresh checks of saved immutable Git metadata and whole ordinary UTF-8 evidence after the exec store reset. No original terminal parser or original payload was replayed."};
}
