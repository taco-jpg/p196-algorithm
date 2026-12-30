function review273Repair(i,H){
 const cs=[],eq=(label,a,b)=>cs.push({label,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(label,x)=>cs.push({label,pass:!!x});
 const old=i.original.raw,cur=i.current.raw,d=i.delta.doc;
 eq("Original source whole pin",H.fingerprint(old),d.original);eq("Current source whole pin",H.fingerprint(cur),d.candidate);eq("Unchanged whole audit pin",H.fingerprint(i.audit.raw),d.unchanged_audit);eq("Exact2 edits",d.edits.length,2);
 let forward=old;for(const e of d.edits){eq("Unique original span "+e.label,forward.split(e.before).length-1,1);forward=forward.replace(e.before,e.after);}
 eq("Whole forward exact",forward,cur);
 let inverse=cur;for(const e of [...d.edits].reverse()){eq("Unique current span "+e.label,inverse.split(e.after).length-1,1);inverse=inverse.replace(e.after,e.before);}
 eq("Whole inverse exact",inverse,old);eq("Current byte increase",H.fingerprint(cur).bytes-H.fingerprint(old).bytes,76);
 const declarations=s=>{const a=[...s.matchAll(/^(?:private )?(?:theorem|def) ([^\s(:]+)/gm)].map(m=>({name:m[1],start:m.index}));return a.map((x,k)=>{const raw=s.slice(x.start,a[k+1]?.start??s.length),cut=raw.indexOf(":=");if(cut<0)throw Error("missing body "+x.name);return{name:x.name,header:raw.slice(0,cut),raw};});};
 const a=declarations(old),b=declarations(cur);eq("Original declaration inventory count",a.length,27);eq("All declaration names/order",a.map(x=>x.name),b.map(x=>x.name));
 for(let k=0;k<a.length;k++){eq("Exact original header "+a[k].name,a[k].header,b[k].header);if(a[k].name!=="same_selected_base_one_five_nonzero_next_ports")eq("Exact unaffected declaration "+a[k].name,a[k].raw,b[k].raw);}
 const cmds=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
 eq("Source queries unchanged",cmds(old),cmds(cur));eq("Source2 queries",cmds(cur).length,2);eq("Audit2 queries retained",cmds(i.audit.raw).length,2);
 eq("Import list unchanged",old.match(/^import .+$/gm),cur.match(/^import .+$/gm));eq("Namespace unchanged",old.match(/^namespace .+$/gm),cur.match(/^namespace .+$/gm));
 eq("Options unchanged",old.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm));
 const e1=d.edits[0],e2=d.edits[1];
 eq("Ordered modulo bound precedes qHigh",e1.after,"    rw [qLowJ,Nat.add_zero,Nat.mod_eq_of_lt qDigit,qHigh] at row\n    simpa only [Nat.add_assoc] using row");
 eq("Explicit same successor index",e2.after,"    rw [row_ng C N n hC nN hcC] at small\n    change (C n+carry C n)%10+(C n+carry C (N-j))%10≤9 at small\n    simpa only [cLowN,cHigh] using small");
 ok("j remains n+1 local definition",cur.includes("  let j := n+1\n"));
 ok("qDigit is original unreplaced expression",cur.includes("have qDigit : Q n+carry Q (L-j)<10"));
 ok("row original modulus exactly matches bound",cur.includes("change B j=(Q j+carry Q j)%10+(Q n+carry Q (L-j))%10 at row"));
 ok("qHigh exact original carry equality",cur.includes("have qHigh : carry Q (L-j)=(Q j+d)/10"));
 ok("cHigh exact same N-j index",cur.includes("have cHigh : carry C (N-j)=(C j+f)/10"));
 ok("smallBefore derives actual hsmall n",cur.includes("have small := hsmall n nN\n    rw [row_ng C N n hC nN hcC] at small"));
 eq("No new native/axiom escape terms in added spans",d.edits.some(e=>/\bsorry\b|\badmit\b|\baxiom\b|native_decide|set_option/.test(e.after)),false);
 eq("Original failed run binding",d.actual_failed_run,52739544591);eq("Original failed job binding",d.actual_failed_job,163229022966);
 return{schema:"p196-source273-repair01-current-independent-comparisons-v1",comparison_count:cs.length,passed:cs.filter(x=>x.pass).length,failed:cs.filter(x=>!x.pass),checks:cs,unchanged_original_headers:a.length,unchanged_other_declarations:a.length-1,current_source_only:true,prior_source201_plus8_cells_16_assessments_reused:true,execution:{native:0,source_suite:0,old_suite:0,provider:0,ref:0},failure_log_qualification:i.failure_observation};
}
