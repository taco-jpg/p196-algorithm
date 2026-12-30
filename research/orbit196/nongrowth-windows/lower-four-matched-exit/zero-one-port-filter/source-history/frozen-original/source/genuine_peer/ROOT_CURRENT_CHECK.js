function reviewCore257(H,fullSource,fullAudit,source,audit,delta){
 const checks=[]; const add=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw new Error(name);};
 const pin=(s,p,name)=>{const a=H.fingerprint(s);add(name,["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]),a);};
 pin(fullSource,delta.source.before,"full source exact preimage");pin(fullAudit,delta.audit.before,"full literal exact preimage");pin(source,delta.source.after,"core source exact image");pin(audit,delta.audit.after,"core literal exact image");
 for(const [name,before,after,d] of [["source",fullSource,source,delta.source],["audit",fullAudit,audit,delta.audit]]){
  let cursor=0,result="",inverse="",newCursor=0;
  for(const [i,g] of d.groups.entries()){
   add(name+" delta "+i+" ordered",g.start>=cursor&&g.end>=g.start&&g.end<=before.length,{start:g.start,end:g.end});
   const old=before.slice(g.start,g.end);pin(old,g.old_span_pin,name+" delta "+i+" original span");pin(g.after,g.after_pin,name+" delta "+i+" replacement");
   add(name+" delta "+i+" UTF8 offsets",H.utf8(before.slice(0,g.start)).length===g.old_utf8_start&&H.utf8(before.slice(0,g.end)).length===g.old_utf8_end,null);
   result+=before.slice(cursor,g.start);add(name+" delta "+i+" new offset",result.length===g.new_start&&g.new_end===g.new_start+g.after.length,null);result+=g.after;cursor=g.end;
   inverse+=after.slice(newCursor,g.new_start)+old;newCursor=g.new_end;
  }result+=before.slice(cursor);inverse+=after.slice(newCursor);
  add(name+" complete forward",result===after,null);add(name+" complete inverse",inverse===before,null);
 }
 const names=[...source.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)];add("exact fourteen declarations",names.length===14,names.map(x=>x[1]));
 for(let i=0;i<names.length;i++){const stop=i+1<names.length?names[i+1].index:source.indexOf("\n#check ",names[i].index);const block=source.slice(names[i].index,stop).trim();add("whole unchanged declaration "+names[i][1],fullSource.includes(block),H.fingerprint(block));}
 const litStart=audit.indexOf("theorem literal_"),litEnd=audit.indexOf("\n#check ",litStart);add("whole unchanged twelve-binder literal",fullAudit.includes(audit.slice(litStart,litEnd).trim()),H.fingerprint(audit.slice(litStart,litEnd).trim()));
 const im=s=>[...s.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]);
 add("sole selected dependency",JSON.stringify(im(source))===JSON.stringify(["OneEightLow111GlobalSmallFourImmediateExitCore"]),im(source));
 add("sole audit dependency",JSON.stringify(im(audit))===JSON.stringify(["OneEightLow111GlobalSmallZeroOnePortFilterCore"]),im(audit));
 add("original export namespace",source.includes("\nnamespace P196.Research.OneEightLow111GlobalSmallZeroOnePortFilter\n"),null);
 add("exact source queries",JSON.stringify(source.match(/^#(?:check|print axioms).*$/gm))===JSON.stringify(["#check same_growing_eleven_eighteen_excludes_middle","#print axioms same_growing_eleven_eighteen_excludes_middle"]),null);
 add("exact full-literal queries",JSON.stringify(audit.match(/^#(?:check|print axioms).*$/gm))===JSON.stringify(["#check literal_same_growing_eleven_eighteen_excludes_middle","#print axioms literal_same_growing_eleven_eighteen_excludes_middle"]),null);
 const live=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no prohibited proof commands",![source,audit].some(s=>/\b(sorry|admit|native_decide|unsafe|run_elab)\b|^\s*axiom\b/m.test(live(s))),null);
 const rows=[];for(const q of [3,4,12,13])for(const a of [0,1])for(const b of [0,1])for(const c of [0,1]){
  const B=(q+1)%10+(18+Math.floor((q+a)/10))%10,C=(B+1)%10+(B+b)%10,D=C%10+(C+c)%10;
  rows.push({q,reflectedQ:a,reflectedB:b,reflectedC:c,B,C,D,pass:(B===12||B===13)&&C>=5&&C<=8&&D>=10});
 }
 add("thirty-two independent scalar contradiction rows",rows.length===32&&rows.every(x=>x.pass),{cases:32,predicate:"q in {3,4,12,13}; a,b,c in {0,1}; B=(q+1)%10+(18+(q+a)/10 floor)%10; C=(B+1)%10+(B+b)%10; D=C%10+(C+c)%10; assert B in {12,13},5<=C<=8,D>=10",rows});
 return {schema:"p196-core257-root-independent-extraction-and-scalar-review-v1",status:"PASS_SOURCE_DATA_ONLY_NATIVE_PENDING",reviewer:797,author:951,checks,check_count:checks.length,source:H.fingerprint(source),audit:H.fingerprint(audit),no_native_execution:true,no_provider_replay:true,author_checks_repeated:false,full31_attachment_reviewed_or_admitted:false};
}