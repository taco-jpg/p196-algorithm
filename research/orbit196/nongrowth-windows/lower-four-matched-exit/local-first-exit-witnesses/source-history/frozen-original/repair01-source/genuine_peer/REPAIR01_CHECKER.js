function focused255RepairReview(before,after,audit,delta,foundation,small,lower,H){
  const rows=[];const check=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)throw Error(name)};
  check("exact baseline source",H.fingerprint(before).git_blob_sha1===delta.baseline.git_blob_sha1);
  check("exact current source",H.fingerprint(after).git_blob_sha1===delta.current.git_blob_sha1);
  check("exact retained full audit",H.fingerprint(audit).git_blob_sha1==="ab42d934f9093ad4b5256b24cdccc67db4f24b88");
  check("seven edit groups",delta.groups.length===7);
  let f=before;for(const [i,g]of delta.groups.entries()){check("unique forward group "+i,f.split(g.before).length===2);f=f.replace(g.before,g.after)}
  check("whole source forward",f===after);let inv=after;for(const [i,g]of [...delta.groups].reverse().entries()){check("unique inverse group "+i,inv.split(g.after).length===2);inv=inv.replace(g.after,g.before)}
  check("whole source inverse",inv===before);
  function decls(s){const a=Array.from(s.matchAll(/^(private theorem|theorem|def)\s+(\w+)/gm),m=>({kind:m[1],name:m[2],at:m.index}));return a.map((x,n)=>{const raw=s.slice(x.at,a[n+1]?.at??s.indexOf("#check ",x.at));return {...x,raw,header:raw.slice(0,raw.indexOf(":="))}})}
  const bs=decls(before),as=decls(after);check("same26 declarations",bs.length===26&&as.length===26);
  const changed=new Set(["caller_zero","selected_zero","caller_one","selected_one","caller_four","selected_four"]);let kept=0;
  for(let i=0;i<bs.length;i++){check("unchanged header "+bs[i].name,bs[i].name===as[i].name&&bs[i].header===as[i].header);if(!changed.has(bs[i].name)){check("unchanged complete declaration "+bs[i].name,bs[i].raw===as[i].raw);kept++}}
  check("twenty other complete declarations",kept===20);
  const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));check("imports unchanged",JSON.stringify(lines(before,/^import /))===JSON.stringify(lines(after,/^import /)));
  check("settings unchanged",JSON.stringify(lines(before,/^set_option /))===JSON.stringify(lines(after,/^set_option /)));
  check("source six queries unchanged",lines(after,/^#(?:check|print axioms) /).length===6&&JSON.stringify(lines(before,/^#(?:check|print axioms) /))===JSON.stringify(lines(after,/^#(?:check|print axioms) /)));
  check("audit six queries",lines(audit,/^#(?:check|print axioms) /).length===6);
  check("one explicit normalization open",(after.match(/^open NormalizationBridge$/gm)||[]).length===1);
  for(const n of ["canonical_admissible","admissible_next"]){const at=foundation.indexOf("theorem "+n+" ");check("actual NormalizationBridge API "+n,at>=0&&foundation.lastIndexOf("namespace NormalizationBridge",at)>foundation.lastIndexOf("end NormalizationBridge",at))}
  check("canonical calls retained",(after.match(/canonical_admissible /g)||[]).length===3);
  check("next admissibility calls retained",(after.match(/admissible_next /g)||[]).length===6);
  check("entry unfold sites three",(after.match(/unfold SmallLow110SurvivingAt SmallLow110Survivor Matched/g)||[]).length===3);
  check("frame unfold sites three",(after.match(/unfold LowerFourRunState LowerMismatch/g)||[]).length===3);
  check("fixed exit unfolds three",(after.match(/^    unfold Matched$/gm)||[]).length===3);
  check("direct matched unfolds three",(after.match(/\(by unfold Matched; decide\)/g)||[]).length===3);
  check("entry predicates actual declared",["def SmallLow110Survivor ","def SmallLow110SurvivingAt\n","def SmallLow110SurvivingEntry\n"].every(x=>small.includes(x)));
  check("run and exit predicates actual declared",["def LowerFourRunState ","def LowerFourMatchedExit "].every(x=>lower.includes(x)));
  check("no classical decidability workaround",!after.includes("Classical.propDecidable")&&!/\bclassical\b/.test(after));
  check("no unchecked proof syntax",!/^\s*(?:axiom|opaque)\s/m.test(after)&&!/(?:\bsorry\b|\badmit\b|\bnative_decide\b)/.test(after));
  check("exact478 byte increase",H.fingerprint(after).bytes-H.fingerprint(before).bytes===478);
  return {schema:"genuine-focused255repair01-comparisons-v1",count:rows.length,failed:0,rows};
}
