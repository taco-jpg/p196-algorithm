function checkMotifPrefixBody(d,H){
 const source=d.source,prior=d.prior,inv=d.inverse,driver=d.driver,di=d.driver_inverse;
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p});
 eq("source entire pin",H.textPin(source.raw),source.pin);eq("prior source entire pin",H.textPin(prior.raw),prior.pin);
 eq("whole inverse source before",inv.before_source_utf8,prior.raw);eq("whole inverse source after",inv.after_source_utf8,source.raw);
 eq("source inverse before identity",inv.before_source,prior.pin);eq("source inverse after identity",inv.after_source,source.pin);
 let forward=inv.before_source_utf8;
 for(const r of inv.source_edits){eq("forward exact region "+r.index,forward.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);}
 eq("whole forward reconstruction",forward,source.raw);
 let reverse=source.raw;
 for(const r of [...inv.source_edits].reverse()){eq("reverse exact region "+r.index,reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 eq("whole reverse reconstruction",reverse,prior.raw);
 eq("driver source binding",di.source,source.pin);eq("whole final driver",di.after_full_utf8,driver.raw);eq("driver pin",H.textPin(driver.raw),driver.pin);
 eq("intermediate driver whole pin",H.textPin(di.before_full_utf8),di.before_driver);eq("first inverse intermediate driver",inv.after_driver,di.before_driver);
 eq("first inverse whole intermediate driver",inv.after_driver_utf8,di.before_full_utf8);
 eq("first inverse prior driver pin",H.textPin(inv.before_driver_utf8),inv.before_driver);
 const dr=di.region;
 eq("driver forward exact",di.before_full_utf8.slice(0,dr.start_utf16)+dr.after+di.before_full_utf8.slice(dr.start_utf16+dr.before.length),driver.raw);
 eq("driver reverse exact",driver.raw.slice(0,dr.start_utf16)+dr.before+driver.raw.slice(dr.start_utf16+dr.after.length),di.before_full_utf8);
 eq("full type count",(driver.raw.match(/^example\s*:/gm)||[]).length,12);
 const sourceAudits=[...source.raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>"P196.OriginalMotifPrefixCycle."+m[1]);
 const driverAudits=[...driver.raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 eq("five exact ordered audits",sourceAudits,driverAudits);eq("source audit count",sourceAudits.length,5);
 const pattern=/^(?:private\s+)?(?:theorem|def|structure)\s+([A-Za-z_][A-Za-z0-9_.]*)/gm;
 function decls(s){const ms=[...s.matchAll(pattern)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("#print axioms",m.index));x=x.replace(/\s*\/--[\s\S]*$/,"").trim();return{name:m[1],text:x};});}
 const now=decls(source.raw),old=decls(prior.raw);
 eq("source declaration names",now.map(r=>r.name),["MotifDynamics","certificateDynamics","certificateState","motifPower_add","frame_pairs_add","frame_prefix_stable","initial_copies_le","certificate_iterPairs_frame","fold_pairs_getD","certificate_return_initial_columns","supplied_motif_no_six_return","motif_certificate_no_six_frame_return"]);
 for(const r of old){const n=now.find(v=>v.name===r.name);eq("literal prior body/header transport "+r.name,n?.text,r.text.replaceAll("(C : MotifCertificate p)","(C : MotifDynamics p)"));}
 const donor=d.motif_supplier.raw,a=donor.indexOf("private theorem motifPower_add"),b=donor.indexOf("/--",a);
 eq("credited private motifPower_add literal",now.find(r=>r.name==="motifPower_add").text,donor.slice(a,b).trim());
 const dyn=now.find(r=>r.name==="MotifDynamics").text;
 eq("exact three-field carrier",dyn,"structure MotifDynamics (p : Nat) where\n  frame : Fin p → Frame\n  next : Fin p → Fin p\n  edge : ∀ i, MotifEdge (frame i) (frame (next i))");
 ok("actual iteration supplier retained",source.raw.includes("stepWord_foldPrefix (CarryHistory.iterPairs_admissible q L t ha), ih"));
 ok("actual NoSix supplier retained",source.raw.includes("apply actual_no_six_return q L ha hL"));
 ok("no safety fields in dynamics",!/(safe_base|safety_loop)/.test(dyn));
 ok("no native or decide command",!/\b(native_decide|run_tac|unsafe|axiom|sorry|admit)\b/.test(source.raw.replace(/\/\-[\s\S]*?\-\//g,"")));
 return{schema:"P196_MOTIF_PREFIX_CYCLE_INDEPENDENT_BODY_CHECKS_V1",status:checks.every(r=>r.pass)?"BODY_AND_FULL_TYPE_READ_CLEAR_API_JOIN_PENDING":"BODY_STATIC_FINDING",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,native_invocations:0,original_endpoint_requests:0,enumerations:0};
}