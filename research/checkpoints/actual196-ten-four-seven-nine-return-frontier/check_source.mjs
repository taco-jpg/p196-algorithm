import fs from "node:fs";
import { createHash } from "node:crypto";
const H = text => {
  const b = Buffer.from(text, "utf8");
  return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
    git_blob:createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};
};
function checkTask44(source,audit,api,prov,donor,scalars,H){
 const C=[], ck=(name,pass)=>{C.push({name,pass:pass===true});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=o=>({bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob});
 const ns=api.module,eps=prov.public_endpoints.map(n=>n.slice(ns.length+1));
 const ds=s=>[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:def|theorem|lemma)\s+([A-Za-z0-9_'.]+)/gm)].map(m=>({name:m[1],at:m.index}));
 function block(s,n){const d=ds(s),i=d.findIndex(v=>v.name===n);if(i<0)throw Error(n);let z=s.slice(d[i].at,i+1<d.length?d[i+1].at:s.indexOf("\nend ",d[i].at));let t=z.lastIndexOf("\n/--");if(t>=0)z=z.slice(0,t);return z.trimEnd()+"\n";}
 const raw=n=>{const m="theorem "+n,i=source.indexOf(m);if(i<0||source.indexOf(m,i+1)>=0)throw Error(n);return source.slice(i+m.length,source.indexOf(":=",i));};
 ck("whole_source",eq(H(source),pin(api.source)));ck("whole_audit",eq(H(audit),pin(api.audit)));ck("whole_donor",eq(H(donor),pin(prov.donor)));
 ck("source_only",api.source_status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false);
 ck("three_apis",api.full_type_count===3&&api.full_endpoint_count===3&&api.explicit_imported_types===3&&eps.length===3);
 ck("two_imports",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("no_proof_holes",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source+"\n"+audit));
 ck("36_declarations",ds(source).length===36);ck("three_publics",(source.match(/^theorem /gm)||[]).length===3);
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
 for(const m of maps)ck("complete_set_"+m,Object.keys(api[m]).sort().join()===prov.public_endpoints.slice().sort().join());
 const examples=[...audit.matchAll(/^example/gm)].map(m=>m.index);ck("three_examples",examples.length===3);
 for(let z=0;z<eps.length;z++){
  const n=eps[z],k=ns+"."+n,r=raw(n),param=r.slice(0,r.indexOf(" :\n"));
  for(const m of maps)ck(m+"_"+n,api[m][k]===(m.startsWith("raw")?r:r.trim()));
  ck("audit_type_"+n,audit.slice(examples[z]+7,audit.indexOf(":=",examples[z]))===r);
  let depth=0,start=0,g=[];for(let i=0;i<param.length;i++){if(param[i]==="("){if(depth===0)start=i+1;depth++;}else if(param[i]===")"){depth--;if(depth===0)g.push(param.slice(start,i));}}
  const args=g.flatMap(t=>t.slice(0,t.indexOf(":")).trim().split(/\s+/));
  ck("call_order_"+n,eq(args,api.argument_order[k]));ck("call_count_"+n,args.length===(z===0?11:9)&&api.explicit_argument_counts[k]===args.length);
  ck("audit_call_"+n,audit.includes("exact "+k+" "+args.join(" ")+"\n"));
  ck("source_axioms_"+n,source.includes("#print axioms "+k+"\n"));ck("audit_axioms_"+n,audit.includes("#print axioms "+k+"\n"));
 }
 ck("twenty_donors",Object.keys(prov.literal_private_declarations).length===20);
 for(const[n,p]of Object.entries(prov.literal_private_declarations)){const d=block(donor,n);ck("literal_"+n,d===block(source,n));ck("pin_"+n,eq(H(d),p));}
 const i=raw(eps[1]),f=raw(eps[2]);
 ck("whole_parent_retained",f.startsWith(i.trimEnd()+" ∧\n"));
 ck("both_incoming_widths",i.includes("L = W ∧ carry (columnSum p L) L = 0")&&i.includes("L+1 = W ∧ carry (columnSum p L) L = 1"));
 ck("first_ng_vectors",i.includes("[5,2,3,9+5*e]")&&i.includes("[0,0,0,0,e]")&&i.includes("[0,0,0,1,1]"));
 ck("first_g_vectors",i.includes("[9,14,2+9*a,7+9*b]")&&i.includes("[0,0,1,a,b]")&&i.includes("[1,1,a,b,c]"));
 ck("same_binary_parameter",f.includes("∀ e : Nat, e ≤ 1 → columnSum p L 3 = 9+5*e →")&&f.includes("[2,11,1,4+3*e]")&&f.includes("[1,5,10,11+2*e]")&&f.includes("[10,4+9*a,6+9*b,5+2*e+9*c]"));
 ck("four_joins",(f.match(/∀ i : Nat, i < W →/g)||[]).length===4);
 ck("four_width_equations",(f.match(/nextWidth /g)||[]).length===4);
 ck("five_canonical_rows",(f.match(/Canonical \(orbit 196/g)||[]).length===5);
 ck("width7_guard",raw(eps[0]).includes("(W = 8 → c = 1)")&&f.includes("(W = 8 → c = 1)"));
 ck("seven_new_scalar_diagnostics",scalars.length===7&&scalars.every(x=>x.failed===0)&&scalars.reduce((n,x)=>n+x.valid.length,0)===35);
 let t=block(donor,prov.terminal_donor);
 for(const e of prov.terminal_derivation_frames){ck("derivation_frame_"+C.length,t.split(e.before).length-1===e.count);t=t.split(e.before).join(e.after);}
 ck("complete_terminal_derivation",t===block(source,eps[0]));
 return {checks:C,checks_passed:C.length,checks_failed:0,native_acceptance:false,original196_status:"UNDECIDED"};
}
const read = name => fs.readFileSync(new URL(name, import.meta.url), "utf8");
if (!process.argv[2]) throw Error("Provide the complete pinned Task43 donor source file as argv[2]; see PROVENANCE.json.");
const result = checkTask44(read("sources/TenFourSevenNineReturnFrontier.lean.txt"),
  read("sources/ImportedAudit.lean.txt"),JSON.parse(read("API_BINDINGS.json")),
  JSON.parse(read("PROVENANCE.json")),fs.readFileSync(process.argv[2],"utf8"),
  JSON.parse(read("NEW_SCALAR_EVIDENCE.json")),H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if (result.checks_failed) process.exitCode=1;
