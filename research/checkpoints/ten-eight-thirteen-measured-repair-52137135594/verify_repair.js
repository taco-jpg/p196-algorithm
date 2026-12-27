function verifyRepair(input) {
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const rawType=x=>{const at=x.indexOf("theorem "+input.short);return x.slice(at+("theorem "+input.short).length,x.indexOf(":= by",at));};
 const auditType=x=>{const at=x.indexOf("example");return x.slice(at+7,x.indexOf(":=",at));};
 let fixed=input.before,unique=true;
 for(const frame of input.frames){unique=unique&&fixed.split(frame.before).length===2;fixed=fixed.replace(frame.before,frame.after);}
 let inverse=input.after;for(const f of [...input.frames].reverse())inverse=inverse.replace(f.after,f.before);
 C("two_unique_literal_frames",unique&&input.frames.length===2);
 C("forward_reconstruction",fixed===input.after);
 C("inverse_reconstruction",inverse===input.before);
 C("public_raw_type_unchanged",rawType(input.before)===rawType(input.after));
 C("public_raw_type_matches_frozen_inventory",rawType(input.after)===input.rawType);
 C("audit_raw_type_matches_source",auditType(input.audit).trim()===rawType(input.after).trim());
 C("imports_unchanged",JSON.stringify(input.before.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(input.after.split("\n").filter(x=>x.startsWith("import "))));
 C("options_unchanged",JSON.stringify(input.before.split("\n").filter(x=>x.startsWith("set_option ")))===JSON.stringify(input.after.split("\n").filter(x=>x.startsWith("set_option "))));
 C("no_prohibited_proof_tokens",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.after));
 C("directed_rewrite_is_unique",input.after.split("  rw [hb1] at hr2 rl3 rh2\n").length===2);
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_executed:false};
}
