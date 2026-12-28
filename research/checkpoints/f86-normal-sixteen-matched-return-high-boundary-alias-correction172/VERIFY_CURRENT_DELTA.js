function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function verifyHighBoundaryAliasCorrection(files,H){
 const source=files["source/NormalSixteenMatchedReturnHighBoundary.lean"],prior=files["prior/UNCHANGED_303C_SOURCE.lean.txt"],audit=files["source/NormalSixteenMatchedReturnHighBoundaryAudit.lean"];
 const c=JSON.parse(files["SOURCE_CORRECTION.json"]),scope=JSON.parse(files["SOURCE_SCOPE.json"]),r=c.replacements[0],old=decls(prior),now=decls(source);
 const records=[
 {id:"unique_single_forward",pass:prior.split(r.before).length===2&&source===prior.replace(r.before,r.after)},
 {id:"complete_source_inverse",pass:source.replace(r.after,r.before)===prior},
 {id:"same21_declarations",pass:old.length===21&&now.length===21},
 {id:"all21_headers_exact",pass:old.every((x,i)=>x.header===now[i].header)},
 {id:"other20_declarations_exact",pass:old.every((x,i)=>x.name==="future_entry_high_carry_transition"||x.block===now[i].block)},
 {id:"only_selected_proof_changed",pass:old.filter((x,i)=>x.proof!==now[i].proof).length===1&&old.filter((x,i)=>x.proof!==now[i].proof)[0].name==="future_entry_high_carry_transition"},
 {id:"complete_audit_unchanged",pass:H.fingerprint(audit).sha256==="088c895468d9e1c66a6122db1c16fb1ae7d54f2e4c68f3560eee73235596d265"},
 {id:"actual51_whole_declaration_exact",pass:old.at(-1).block===now.at(-1).block},
 {id:"transparent_existing_equation_used",pass:now.find(x=>x.name==="future_entry_high_carry_transition").proof.endsWith("  simpa only [Nat.add_assoc] using bNext\n\n")},
 {id:"no_new_trust_shortcut",pass:!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source)},
 {id:"native_executions_zero",pass:scope.current_native_executions===0}
 ];
 return {schema:1,status:records.every(x=>x.pass)?"PASS_ONE_LINE_STATIC_SOURCE_DELTA_UNCOMPILED":"FAIL_CURRENT_DELTA",check_count:records.length,failed:records.filter(x=>!x.pass).length,records,native_executions:0,prior_author120_reused_without_rerun:true};
}
