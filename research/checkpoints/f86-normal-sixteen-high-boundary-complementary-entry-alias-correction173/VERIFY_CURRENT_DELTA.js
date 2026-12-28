function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function verifyComplementaryAliasCorrection(files,H) {
 const old=files["history/SOURCE_BEFORE.lean.txt"],cur=files["source/NormalSixteenHighBoundaryComplementaryEntry.lean"];
 const audit=files["source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"];
 const delta=JSON.parse(files["SOURCE_DELTA.json"]),scope=JSON.parse(files["SOURCE_SCOPE.json"]);
 const rows=[]; const need=(id,value)=>{rows.push({id,pass:!!value});if(!value)throw Error(id);};
 need("unique_old_span",old.split(delta.before).length===2);
 need("unique_new_span",cur.split(delta.after).length===2);
 need("whole_forward",old.replace(delta.before,delta.after)===cur);
 need("whole_inverse",cur.replace(delta.after,delta.before)===old);
 need("current_source_binding",JSON.stringify(H.fingerprint(cur))===JSON.stringify(scope.source));
 need("complete_audit_exact",JSON.stringify(H.fingerprint(audit))===JSON.stringify(scope.audit));
 const a=decls(old),b=decls(cur);
 need("all_declaration_names_and_order",JSON.stringify(a.map(x=>x.name))===JSON.stringify(b.map(x=>x.name)));
 need("all_headers_exact",a.every((x,i)=>x.header===b[i].header));
 need("sole_changed_proof",a.filter((x,i)=>x.block!==b[i].block).length===1 && a.find((x,i)=>x.block!==b[i].block).name==="high_future_two_nines_enter_complementary");
 need("whole_actual51_unchanged",a.find(x=>x.name==="same_u26_nine_one_nine_high_two_nines_enter_complementary").block===b.find(x=>x.name==="same_u26_nine_one_nine_high_two_nines_enter_complementary").block);
 need("one_explicit_alias_normalization_only",delta.after=== "  change B (i + 1) ≤ 6 at bUpper\n"+delta.before);
 need("no_native_or_old_suite",scope.native_executions===0 && scope.old104_and79_not_rerun===true);
 return {schema:1,status:"PASS_EXACT_SOURCE_ONLY_ALIAS_CORRECTION",passed:rows.length,failed:0,checks:rows,declarations:a.length,old_author104_and79_rerun:false,native_executions:0};
}
