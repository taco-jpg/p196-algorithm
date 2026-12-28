function compareKernelOnlySuccessors437(I,U){
 const out=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256});
 const need=(x,m)=>{if(!x)throw Error(m);};
 const check=(key,topic,f)=>{try{const detail=f();out.push({key,topic,pass:true,detail:detail??"Exact"});}catch(e){out.push({key,topic,pass:false,error:String(e.message??e)});}};
 const get=k=>I.pool[I.roles[k]],auth=w=>need(same(U.rawIdentity(U.utf8Encode(w.body,33554432)),id(w.record)),"Whole body identity");
 const V=JSON.parse(get("inverse").body),F=JSON.parse(get("first").body),B=JSON.parse(get("bindings").body);
 const cfg=[{key:"d17",prefix:"row_",count:196,donor:"1e606f99e5a0557494220b9b41c226db6003ee0b",audit:"b4f85ef7d4d5b3555ef78161784434fda8b2584c",selected:"f4c84c0b3b263479c576b8db2a6defa1757f4e41"},{key:"f16",prefix:"fast_row_",count:134,donor:"f3a177a6c28947cbb2b4db916fe9aab3b059fc3a",audit:"edc8534a69119a36e411af990b6f12e441c11a6f",selected:"c2a51c552087a630bd36cb7ea0005e318cd7b1c1"}];
 const rows=(s,c,kernel)=>[...s.matchAll(new RegExp("^private theorem ("+c.prefix+"\\d{3}) :\\n    (checkRow rankTree SevenColumn\\.fastPrefixPredecessors \\[[^\\n]*\\] \\d+ = true) := by\\n  decide"+(kernel?" \\+kernel":"")+"(?=\\n)","gm"))];
 check("01","All18 complete bounded input bodies",()=>{need(I.body_count===18&&Object.keys(I.pool).length===18,"Body count");for(const [sha,w]of Object.entries(I.pool)){auth(w);need(w.record.computed_git_blob===sha,"Pool key");}});
 check("02","Exact fixed donor/successor/audit selections",()=>{for(const c of cfg){need(I.roles[c.key+"_source"]===c.donor&&I.roles[c.key+"_selected"]===c.selected&&I.roles[c.key+"_audit"]===c.audit,"Selected pins");}need(I.scope.task==="p196-r179-437-kernel-only-rank142-and-F16-successors"&&I.scope.fence===1,"Scope");});
 check("03","Exactly196/134 permitted private tactic changes",()=>{
  for(const c of cfg){const old=get(c.key+"_source").body,next=get(c.key+"_selected").body,a=rows(old,c,false),b=rows(next,c,true);need(a.length===c.count&&b.length===c.count,"Target count");for(let i=0;i<c.count;i++){need(a[i][1]===c.prefix+String(i).padStart(3,"0")&&b[i][1]===a[i][1],"Private name");need(a[i][2]===b[i][2]&&b[i][0]===a[i][0]+" +kernel","Private proposition/body");}need((next.match(/\bdecide \+kernel\b/g)??[]).length===c.count,"Extra kernel tactic");}
  return{D17:196,F16:134,total:330};
 });
 check("04","Every non-target source byte remains literal",()=>{
  for(const c of cfg){const old=get(c.key+"_source").body,next=get(c.key+"_selected").body,m=rows(next,c,true);let restored=next;for(let i=m.length-1;i>=0;i--){const at=m[i].index+m[i][0].length-8;need(restored.slice(at,at+8)===" +kernel","Restoration target");restored=restored.slice(0,at)+restored.slice(at+8);}need(restored===old,"Unexpected source change");need(get(c.key+"_selected").record.bytes-get(c.key+"_source").record.bytes===8*c.count,"Byte delta");}
  return "Imports, options, names, data, trees, roots, public declarations/proofs and all non-row private proofs retained.";
 });
 check("05","Unchanged full audit bodies and first selection",()=>{
  for(const c of cfg){const a=get(c.key+"_audit");need(F.unchanged_audits[c.key].body===a.body&&same(id(F.unchanged_audits[c.key].record),id(a.record)),"Audit bytes");need(F.sources[c.key+"_before"].body===get(c.key+"_source").body&&F.sources[c.key+"_after"].body===get(c.key+"_selected").body,"First source bodies");}
 });
 check("06","Exact two-pair330-position inverse and all four bodies",()=>{
  need(same(V.counts,{pairs:2,stages:2,positions:330,whole_bodies:4}),"Inverse count");for(const[sha,w]of Object.entries(V.pool)){auth(w);need(w.record.computed_git_blob===sha,"Inverse pool");}
  const apply=(body,edits)=>{let result=body,last=Infinity;for(const e of edits){need(e.position<last,"Descending edit positions");last=e.position;need(result.slice(e.position,e.position+e.delete_text.length)===e.delete_text,"Deleted text");result=result.slice(0,e.position)+e.insert_text+result.slice(e.position+e.delete_text.length);}return result;};
  for(let i=0;i<2;i++){const pair=V.pairs[i],c=cfg[i];need(pair.initial===c.donor&&pair.final===c.selected&&pair.stages.length===1&&pair.private_rows===c.count,"Inverse pair");const s=pair.stages[0];need(s.before===c.donor&&s.after===c.selected&&s.forward.length===c.count&&s.reverse.length===c.count,"Inverse stage");need(s.forward.every(e=>e.delete_text===""&&e.insert_text===" +kernel")&&s.reverse.every(e=>e.delete_text===" +kernel"&&e.insert_text===""),"Only allowed edit text");need(apply(V.pool[s.before].body,s.forward)===V.pool[s.after].body&&apply(V.pool[s.after].body,s.reverse)===V.pool[s.before].body,"Both full inverse directions");}
 });
 check("07","Previous author/peer assurance binds exact donors",()=>{
  for(const c of cfg)for(const suffix of ["author_review","peer_review"]){const r=JSON.parse(get(c.key+"_"+suffix).body);need(r.selected.source.computed_git_blob===c.donor&&r.selected.audit.computed_git_blob===c.audit,"Assurance donor binding");}
  return "Existing assurance retained without invocation, rewriting or mathematical reproof.";
 });
 check("08","Prior kernel evidence is preserved with its status boundary",()=>{
  need(same(B.reports.map(r=>r.seq),[14551,14556]),"Report events");
  need(B.reports[0].text.includes("`decide +kernel`")&&B.reports[0].text.includes("Init/Tactics.lean"),"Reported tactic availability");
  need(B.reports[1].verification.commit==="559bff35cbdfa7183b14478c395c9fb3b76fefa9"&&B.prior_native_report_actual==="c60db56b3f1560f0d6d3aedffeeb85dbf9397f20","Prior evidence binding");
  need(B.new_source_status.startsWith("UNCOMPILED_NATIVE0"),"New native qualification");
  return "Previous reported compiler/kernel/audit evidence is not replayed or claimed as new successor compilation.";
 });
 check("09","Historical annotations and preparation retained",()=>{
  need(get("d17_selected").body.includes("Ordinary decide checks private rows")&&get("d17_source").body.includes("Ordinary decide checks private rows"),"Historical comment");
  need(I.preparation_history.length===1&&I.preparation_history[0].outcome==="ABORTED_BEFORE_DISPATCH","Preparation history");
  need(F.operations.source_comparison===0&&F.operations.native===0,"First-complete prior counters");
 });
 check("10","Focused source-only author scope",()=>{
  need(I.manual_topics.length===8&&Object.values(I.operations).every(x=>x===0),"Manual/operation bounds");
  need(I.comparison_invocations===0,"Frozen pre-comparison input");
  return "One focused comparison only; no data generator, row evaluation, predecessor inverse, rank propagation, old checker, ancestor proof or native run.";
 });
 const passed=out.filter(x=>x.pass).length;
 return{schema:"P196_KERNEL_ONLY_RANK142_F16_FOCUSED_AUTHOR_OBSERVATIONS_V1",status:passed===out.length?"PASS_PROOF_ONLY_SOURCE_DELTA":"FAIL_SOURCE_DELTA",summary:{total:out.length,passed,failed:out.length-passed},observations:out,selected:cfg.map(c=>({source:get(c.key+"_selected").record,audit:get(c.key+"_audit").record,private_rows:c.count})),operations:{focused_source_comparison:1,row_evaluation:0,native:0,inverse_evaluation:0,rank_propagation:0,generator:0,old_checker:0,ancestor_replay:0},qualification:"Both new sources are uncompiled; this result authenticates only the exact proof-text successor and retained interfaces."};
}