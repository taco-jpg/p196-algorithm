function DeriveSeventhNative01Collector(cfg,oldcfg,bp,bw,G){
 function apply(s,name,before,after,groups){if(!before||before===after)throw Error("empty/identity "+name);const positions=[];let at=0;while((at=s.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}if(!positions.length)throw Error("missing "+name);let result="",cursor=0;const outpos=[];for(const p of positions){result+=s.slice(cursor,p);outpos.push(result.length);result+=after;cursor=p+before.length;}result+=s.slice(cursor);groups.push({name,before,after,count:positions.length,before_positions_utf16:positions,after_positions_utf16:outpos});return result;}
 function invert(s,groups){for(const g of [...groups].reverse()){for(let i=g.after_positions_utf16.length-1;i>=0;i--){const p=g.after_positions_utf16[i];if(s.slice(p,p+g.after.length)!==g.after)throw Error("inverse "+g.name);s=s.slice(0,p)+g.before+s.slice(p+g.after.length);}}return s;}
 function expected(c){return "EXPECTED = {\n"+c.originals.map(a=>`    ${a.id}: (${a.bytes}, "${a.sha256}", "${a.label}"),`).join("\n")+"\n}";}
 const pg=[],wg=[];let p=bp,w=bw;
 p=apply(p,"description","Preserve exact successful Leading7/16 native02 two-endpoint result artifacts as immutable Git objects only.","Preserve exact failed Seventh native01 two-endpoint result artifacts as immutable Git objects only.",pg);
 p=apply(p,"collector_slug",oldcfg.slug,cfg.slug,pg);
 p=apply(p,"producer_slug",oldcfg.producer.branch.slice("research/".length),cfg.producer.branch.slice("research/".length),pg);
 p=apply(p,"original_run","ORIGINAL_RUN = "+oldcfg.producer.run,"ORIGINAL_RUN = "+cfg.producer.run,pg);
 p=apply(p,"original_job","ORIGINAL_JOB = "+oldcfg.producer.job,"ORIGINAL_JOB = "+cfg.producer.job,pg);
 p=apply(p,"original_head",'ORIGINAL_HEAD = "'+oldcfg.producer.head+'"','ORIGINAL_HEAD = "'+cfg.producer.head+'"',pg);
 p=apply(p,"expected_originals",expected(oldcfg),expected(cfg),pg);
 p=apply(p,"output_prefix",'PREFIX = "'+oldcfg.output_prefix+'"','PREFIX = "'+cfg.output_prefix+'"',pg);
 p=apply(p,"receipt_first_order","        for aid in ("+oldcfg.download_order.join(", ")+"):","        for aid in ("+cfg.download_order.join(", ")+"):",pg);
 p=apply(p,"producer_conclusion",'original["status"] == "completed" and original["conclusion"] == "success"','original["status"] == "completed" and original["conclusion"] == "failure"',pg);
 p=apply(p,"producer_job_conclusion",'jobs["jobs"][0]["conclusion"] == "success"','jobs["jobs"][0]["conclusion"] == "failure"',pg);
 const pp=G.textPin(p);
 w=apply(w,"description","E8 immutable original successful Leading7/16 native02 two-endpoint result publication","E8 immutable original failed Seventh native01 two-endpoint result publication",wg);
 w=apply(w,"collector_slug",oldcfg.slug,cfg.slug,wg);
 w=apply(w,"control_directory",oldcfg.control_dir,cfg.control_dir,wg);
 w=apply(w,"publisher_size_guard","assert p.stat().st_size == "+G.textPin(bp).bytes,"assert p.stat().st_size == "+pp.bytes,wg);
 w=apply(w,"publisher_sha256_guard",G.textPin(bp).sha256,pp.sha256,wg);
 if(invert(p,pg)!==bp||invert(w,wg)!==bw)throw Error("complete reverse");
 return{publisher:p,workflow:w,inverse:{schema:"p196.e8.seventh-carry625-native01-first-result-collector-exact-derivation.v1",baseline:{publisher:G.textPin(bp),workflow:G.textPin(bw)},current:{publisher:pp,workflow:G.textPin(w)},publisher:pg,workflow:wg,publisher_group_count:pg.length,publisher_region_count:pg.reduce((n,g)=>n+g.count,0),workflow_group_count:wg.length,workflow_region_count:wg.reduce((n,g)=>n+g.count,0),forward_and_reverse_exact:true,algorithm_changes:0,archive_loop_header_changes:1,archive_loop_body_changes:0,limits_changes:0,qualified_order:"Explicit receipt-first tuple IDs change from the successful baseline; all archive-loop body bytes and guard algorithms remain exact."}};
}
