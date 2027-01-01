function checkPortNative9Repair(I){
 const H=I.textPin,P=I.parseLean,W=I.documents,R=JSON.parse(W.inverse.raw),K=JSON.parse(W.contracts.raw),C=[],F=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(name,b)=>{C.push({name,pass:!!b});if(!b)F.push({name});};
 for(const [k,w]of Object.entries(W))ck("exact whole immutable "+k,pin(H(w.raw),w.pin));
 ck("before pin",pin(R.before,W.before.pin));ck("after pin",pin(R.after,W.source.pin));
 ck("complete before text",R.before_whole_utf8===W.before.raw);
 ck("complete after text",R.after_whole_utf8===W.source.raw);
 ck("exact two regions",R.regions.length===2);
 let f=W.before.raw;
 for(let i=0;i<R.regions.length;i++){
   const r=R.regions[i],at=f.indexOf(r.before);
   ck("region "+i+" unique before",at>=0&&f.indexOf(r.before,at+1)<0);
   ck("region "+i+" sequential offset",at===r.sequential_start_utf16);
   ck("region "+i+" original offset",W.before.raw.indexOf(r.before)===r.original_start_utf16);
   ck("region "+i+" before identity",pin(H(r.before),r.before_identity));
   ck("region "+i+" after identity",pin(H(r.after),r.after_identity));
   f=f.replace(r.before,r.after);
 }
 ck("whole forward exact",f===W.source.raw);
 let b=W.source.raw;
 for(let i=R.regions.length-1;i>=0;i--){
   const r=R.regions[i],at=b.indexOf(r.after);
   ck("region "+i+" unique after",at>=0&&b.indexOf(r.after,at+1)<0);
   b=b.replace(r.after,r.before);
 }
 ck("whole reverse exact",b===W.before.raw);
 const old=P(W.before.raw,"P196.OriginalMotifPortBalance","P196.OriginalMotifPortBalance",W.before.pin,H);
 const now=P(W.source.raw,"P196.OriginalMotifPortBalance","P196.OriginalMotifPortBalance",W.source.pin,H);
 ck("nine declarations",old.length===9&&now.length===9);
 const changed=["transition_mass_balance","nonconstant_pair_loop"];
 for(let i=0;i<old.length;i++){
  ck("declaration "+i+" identity",old[i].name===now[i].name&&old[i].kind===now[i].kind&&old[i].private===now[i].private);
  ck("declaration "+i+" literal complete header",old[i].full_header===now[i].full_header);
  if(!changed.includes(old[i].name))ck("declaration "+i+" literal complete body",old[i].full_declaration===now[i].full_declaration);
 }
 ck("exact changed bodies",same(old.filter((r,i)=>r.full_declaration!==now[i].full_declaration).map(r=>r.name),changed));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 ck("one unchanged import",same(imports(W.before.raw),imports(W.source.raw))&&imports(W.source.raw).length===1);
 ck("seven unchanged source audits",same(audits(W.before.raw),audits(W.source.raw))&&audits(W.source.raw).length===7);
 ck("unchanged driver pin",pin(R.unchanged_driver,W.driver.pin));
 ck("eight full examples retained",(W.driver.raw.match(/^example\b/gm)||[]).length===8);
 ck("seven complete driver audits",same(audits(W.driver.raw),audits(W.source.raw)));
 const rec=JSON.parse(W.receipt.raw);
 ck("measured rejected identity",pin(rec.source,W.before.pin)&&rec.status==="REJECTED"&&rec.exit_code===1);
 ck("exact saved diagnostic",rec.stdout.bytes===W.diagnostic.pin.bytes&&rec.stdout.sha256===W.diagnostic.pin.sha256);
 ck("inverse binds receipt",pin(R.measured_evidence.receipt,W.receipt.pin));
 ck("inverse binds diagnostic",pin(R.measured_evidence.stdout,W.diagnostic.pin));
 ck("diagnostic expected State equality",W.diagnostic.raw.includes("t = nextState s q t.high")&&W.diagnostic.raw.includes("t = s : Prop"));
 ck("diagnostic expected literal output",W.diagnostic.raw.includes("[emit t 12 s.high]")&&W.diagnostic.raw.includes("[4]"));
 const next=K.contracts.find(r=>r.qualified_name==="Agent107.FoldedTransducer.nextState");
 const path=K.contracts.find(r=>r.qualified_name==="P196.OriginalForwardImage.PairPath");
 const emit=K.contracts.find(r=>r.qualified_name==="Agent107.FoldedTransducer.emit");
 ck("exact original nextState projection",next.full_declaration.includes("⟨s.overflow, (q + s.low) / 10, b,"));
 ck("projection first inferred then changed",W.source.raw.includes("have h := congrArg State.overflow hnext\n    change t.overflow = s.overflow at h\n    exact h"));
 ck("exact constructor output contract",path.full_declaration.includes("(emit s q t.high :: ys)"));
 ck("raw constructor inferred before output",W.source.raw.includes("have hpRaw := PairPath.cons h6 (PairPath.cons h12 (PairPath.nil s))"));
 ck("exact first literal emission",W.source.raw.includes("have he6 : emit s 6 t.high = 14 := by decide"));
 ck("exact second literal emission",W.source.raw.includes("have he12 : emit t 12 s.high = 4 := by decide"));
 ck("only two fixed output transports",W.source.raw.includes("simpa only [he6, he12] using hpRaw"));
 ck("original nonoverflow emission retained",emit.full_declaration.includes("(q + s.low) % 10 + (q + b) % 10"));
 ck("fresh source differs from consumed",W.source.pin.git_blob!==W.before.pin.git_blob);
 ck("no added source commands",same([...W.source.raw.matchAll(/^#\w+/gm)].map(x=>x[0]),[...W.before.raw.matchAll(/^#\w+/gm)].map(x=>x[0])));
 ck("old whole peer identity",W.prior_peer.pin.git_blob==="dd536899df877ddfe5ba1b7407ecdca279546443");
 return{schema:"P196_FRONTIER_NATIVE9_PORT_REPAIR_CORE_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,findings:F,checks:C,scope:"Static immutable source/driver/diagnostic delta; no native execution."};
}
