function checkLeadingAliasRepair(inputs,H){
 const out=[]; const add=(id,pass,detail)=>out.push({id,pass:Boolean(pass),detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=inputs.baseline.raw,cur=inputs.source.raw,d=inputs.delta.obj,log=inputs.log.raw,f=inputs.failure.obj;
 add("current-source-exact-fingerprint",eq(H.fingerprint(cur),d.current),d.current);
 add("baseline-exact-fingerprint",eq(H.fingerprint(old),d.baseline),d.baseline);
 add("full-audit-exact-fingerprint",eq(H.fingerprint(inputs.audit.raw),d.full_literal_audit),d.full_literal_audit);
 add("delta-three-spans",d.groups.length===3,d.groups.map(g=>g.label));
 let forward=old;for(let i=0;i<d.groups.length;i++){const g=d.groups[i];add("forward-span-"+(i+1),forward.split(g.old_text).length-1===1&&g.occurrences===1,g.label);forward=forward.replace(g.old_text,g.new_text);}
 add("whole-forward-exact",forward===cur,"All source bytes reconstructed");
 let inverse=cur;for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];add("inverse-span-"+(i+1),inverse.split(g.new_text).length-1===1,g.label);inverse=inverse.replace(g.new_text,g.old_text);}
 add("whole-inverse-exact",inverse===old,"Complete failed baseline recovered");
 function decls(s){const m=[...s.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)];return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:s.indexOf("\n#check",x.index);if(end<0)end=s.length;const raw=s.slice(x.index,end);const at=raw.search(/:=\s*by(?:\s|$)/);return {name:x[1],raw,header:at<0?null:raw.slice(0,at)};});}
 const a=decls(old),b=decls(cur);
 add("declaration-order-and-names",eq(a.map(x=>x.name),b.map(x=>x.name)),a.map(x=>x.name));
 const changed=a.filter((x,i)=>x.raw!==b[i].raw).map(x=>x.name);
 add("sole-private-declaration-changed",eq(changed,["physical_leading_boundary"]),changed);
 add("all-theorem-headers-exact",a.every((x,i)=>x.header===b[i].header),a.filter(x=>x.header!==null).length);
 add("all-other-complete-declarations-exact",a.every((x,i)=>x.name==="physical_leading_boundary"||x.raw===b[i].raw),a.length-1);
 const cmds=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)/.test(x));
 add("ordered-four-source-queries-unchanged",eq(cmds(old),cmds(cur))&&cmds(cur).length===4,cmds(cur));
 add("ordered-four-audit-queries-retained",cmds(inputs.audit.raw).length===4,cmds(inputs.audit.raw));
 const prefix=s=>s.slice(0,s.indexOf("\ndef "));
 add("imports-options-namespace-prefix-exact",prefix(old)===prefix(cur),"Exact original prefix");
 add("typed-current-C-low-alias",cur.includes("have low : C b≤9 := firstC.2.2 b before\n      simpa only [currentRow] using low"),"C is the existing let alias nextColumns B N");
 add("typed-previous-C-low-alias",cur.includes("have low : C p≤9 := firstC.2.2 p pC\n      simpa only [previousRow] using low"),"Same p=b-1 and same original firstC premise");
 add("typed-current-C-endpoint-transitivity",cur.includes("change C b=9\n    exact currentRow.trans fourteen.2"),"C b=row; row=9");
 add("no-new-proof-escape",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom\s)/m.test(cur),"No sorry/admit/custom axiom/native_decide");
 add("failure-log-full-pin",H.fingerprint(log).git_blob_sha1===f.complete_compile_log.git_blob_sha1&&H.fingerprint(log).sha256===f.complete_compile_log.sha256&&H.fingerprint(log).bytes===f.complete_compile_log.bytes,f.complete_compile_log);
 const errs=[...log.matchAll(/\.lean:(\d+):(\d+): error:/g)].map(x=>x[1]+":"+x[2]);
 add("exact-three-measured-error-sites",eq(errs,["184:8","185:8","192:8"]),errs);
 add("failure-binds-exact-original-source-audit",f.source.git_blob_sha1===d.baseline.git_blob_sha1&&f.full_literal_audit.git_blob_sha1===d.full_literal_audit.git_blob_sha1,{source:f.source.git_blob_sha1,audit:f.full_literal_audit.git_blob_sha1});
 add("old-claim-failure-and-once-charge-retained",f.source_claim_consumed===true&&f.claim_refunded===false&&f.mathematical_admission===false&&f.whole_charge_added_once==="44.897588491",{claim_consumed:f.source_claim_consumed,whole_charge:f.whole_charge_added_once});
 add("independent-prior-review-retained",inputs.prior_peer.pin.git_blob_sha1==="866f6801b16226f7ddf1db05319bdbc9f303c0bf","Existing140/18 reading is referenced without rerun");
 return {schema:"P196_LEADING_BOUNDARY_ALIAS_REPAIR01_CURRENT_COMPARISONS_V1",count:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),comparisons:out};
}
