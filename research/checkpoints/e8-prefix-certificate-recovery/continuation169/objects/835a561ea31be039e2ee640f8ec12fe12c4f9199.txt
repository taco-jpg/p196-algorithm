function DeriveUpperTailNativeFirstCollector(cfg,oldcfg,bp,bw,G) {
 const need=(p,s)=>{if(!p)throw Error(s);};
 need(cfg.status==="ROOT_TERMINAL_AND_ORIGINAL_IDENTITIES_BOUND","PENDING_ROOT_TERMINAL_AND_ORIGINAL_IDENTITIES");
 need(cfg.fixed_parent&&/^[0-9a-f]{40}$/.test(cfg.fixed_parent.commit)&&/^[0-9a-f]{40}$/.test(cfg.fixed_parent.tree),"fixed parent missing");
 const p=cfg.producer;
 need(p.head==="5514f70848a9672a3a3ef08b9fcf729fb74a41fc"&&p.tree==="0a0dfd9cd50625018a3e6fe9c71ce0122927adf2"&&p.run===52296117766&&p.job===161731230625&&p.attempt===1,"producer identity");
 need(p.branch==="research/e8-hosted-upper-tail-ten-sixth625-01"&&p.workflow===".github/workflows/research-e8-hosted-upper-tail-ten-sixth625-01.yml","producer paths");
 need(p.terminal&&/^[0-9a-f]{40}$/.test(p.terminal.git_blob)&&/^[0-9a-f]{64}$/.test(p.terminal.sha256)&&Number.isSafeInteger(p.terminal.bytes)&&p.terminal.bytes>0,"terminal authority missing");
 need(p.terminal_status==="completed"&&["success","failure"].includes(p.conclusion),"terminal conclusion missing");
 need(cfg.slug==="e8-upper-tail-ten-sixth625-native01-first-result-collector01"&&cfg.branch==="research/"+cfg.slug&&cfg.workflow_path===".github/workflows/research-"+cfg.slug+".yml","collector paths");
 need(cfg.control_dir==="research/ci/e8_upper_tail_ten_sixth625_native01_first_result_collector01_v1"&&cfg.publisher_path===cfg.control_dir+"/publish_original_artifacts.py","control paths");
 need(cfg.output_prefix==="reports/research/EightUpperTailTenSixth625Native01/52296117766","output prefix");
 need(Array.isArray(cfg.originals)&&cfg.originals.length===2&&new Set(cfg.originals.map(x=>x.id)).size===2,"two distinct originals required");
 for(const a of cfg.originals){
  need(Number.isSafeInteger(a.id)&&a.id>0&&Number.isSafeInteger(a.bytes)&&a.bytes>0&&/^[0-9a-f]{64}$/.test(a.sha256),"complete original identity");
  need(["original_upload_receipt","original_output"].includes(a.label),"original role");
  need(a.name==="e8-hosted-upper-tail-ten-sixth625-01"+(a.label==="original_upload_receipt"?"-receipt":"")+"-52296117766-1","exact original name");
 }
 need(new Set(cfg.originals.map(x=>x.label)).size===2,"receipt and data roles");
 const order=cfg.originals.map(x=>x.id).sort((a,b)=>a-b);
 need(JSON.stringify(order)===JSON.stringify(cfg.download_order),"unchanged sorted(EXPECTED) order");
 for(const [key,value]of Object.entries(oldcfg.limits))need(cfg.limits[key]===value,"unchanged resource "+key);
 need(G.textPin(bp).git_blob==="102f3dd190441c9f5f2d515065703ff6bf995d03"&&G.textPin(bw).git_blob==="ec2687d3e07317c4999dbb468748e73e5c0b1387","executed baseline bytes");
 const pg=[],wg=[],identity=[];
 function apply(s,name,before,after,groups){
  need(typeof before==="string"&&before.length>0&&typeof after==="string","replacement type "+name);
  const positions=[];let at=0;while((at=s.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}
  need(positions.length>0,"missing exact region "+name);
  if(before===after){identity.push({name,count:positions.length});return s;}
  let result="",cursor=0;const outpos=[];
  for(const pos of positions){result+=s.slice(cursor,pos);outpos.push(result.length);result+=after;cursor=pos+before.length;}
  result+=s.slice(cursor);groups.push({name,before,after,count:positions.length,before_positions_utf16:positions,after_positions_utf16:outpos});return result;
 }
 function expected(c){return "EXPECTED = {\n"+c.originals.map(a=>"    "+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";}
 function inverse(s,groups){for(const g of [...groups].reverse())for(let i=g.after_positions_utf16.length-1;i>=0;i--){const pos=g.after_positions_utf16[i];need(s.slice(pos,pos+g.after.length)===g.after,"inverse "+g.name);s=s.slice(0,pos)+g.before+s.slice(pos+g.after.length);}return s;}
 let publisher=bp,workflow=bw;
 const ppGroups=[
 ["description","Preserve exact successful Fifth native03 two-endpoint result artifacts as immutable Git objects only.","Preserve exact UpperTail native01 two-endpoint original-result artifacts as immutable Git objects only."],
 ["collector_slug",oldcfg.slug,cfg.slug],
 ["producer_slug",oldcfg.producer.branch.slice(9),cfg.producer.branch.slice(9)],
 ["original_run","ORIGINAL_RUN = "+oldcfg.producer.run,"ORIGINAL_RUN = "+p.run],
 ["original_job","ORIGINAL_JOB = "+oldcfg.producer.job,"ORIGINAL_JOB = "+p.job],
 ["original_head",'ORIGINAL_HEAD = "'+oldcfg.producer.head+'"','ORIGINAL_HEAD = "'+p.head+'"'],
 ["expected_originals",expected(oldcfg),expected(cfg)],
 ["output_prefix",'PREFIX = "'+oldcfg.output_prefix+'"','PREFIX = "'+cfg.output_prefix+'"'],
 ["observed_run_conclusion",'original["conclusion"] == "success"','original["conclusion"] == "'+p.conclusion+'"'],
 ["observed_job_conclusion",'jobs["jobs"][0]["conclusion"] == "success"','jobs["jobs"][0]["conclusion"] == "'+p.conclusion+'"']
 ];
 for(const [name,before,after]of ppGroups)publisher=apply(publisher,name,before,after,pg);
 const pp=G.textPin(publisher);
 const wfGroups=[
 ["description","E8 immutable original successful Fifth native03 two-endpoint result publication","E8 immutable original UpperTail native01 two-endpoint result publication"],
 ["collector_slug",oldcfg.slug,cfg.slug],
 ["control_directory",oldcfg.control_dir,cfg.control_dir],
 ["publisher_size_guard","assert p.stat().st_size == "+G.textPin(bp).bytes,"assert p.stat().st_size == "+pp.bytes],
 ["publisher_sha256_guard",G.textPin(bp).sha256,pp.sha256]
 ];
 for(const [name,before,after]of wfGroups)workflow=apply(workflow,name,before,after,wg);
 need(inverse(publisher,pg)===bp&&inverse(workflow,wg)===bw,"complete inverse");
 return{publisher,workflow,inverse:{schema:"p196.e8.upper-tail-native01-first-result-collector-exact-derivation.v1",baseline:{publisher:G.textPin(bp),workflow:G.textPin(bw)},current:{publisher:pp,workflow:G.textPin(workflow)},publisher:pg,workflow:wg,identity_regions:identity,producer_conclusion:p.conclusion,download_order:order,order_rule:"UNCHANGED_SORTED_EXPECTED",forward_and_reverse_exact:true,archive_loop_changes:0,generic_function_changes:0,limits_changes:0}};
}

