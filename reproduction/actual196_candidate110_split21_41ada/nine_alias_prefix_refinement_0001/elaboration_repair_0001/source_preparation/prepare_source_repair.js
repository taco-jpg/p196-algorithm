function prepareNineAliasFinNormalizationRepair(source,log,describe,utf8Bytes) {
 const before="PersistentPrefixRegister0001.advanceTag]",after=before+" <;> rfl";
 const occurrences=[];let at=0;
 while((at=source.indexOf(before,at))>=0){occurrences.push({old_utf16_offset:at,old_utf8_offset:utf8Bytes(source.slice(0,at)).length,old_end_line:source.slice(0,at).split("\n").length,before,after});at+=before.length;}
 if(occurrences.length!==19)throw Error("Expected nineteen exact proof endings");
 const repaired=source.split(before).join(after);
 const starts=Array.from(source.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)).map(m=>({name:m[3],kind:m[2],private:!!m[1],start:m.index}));
 const statements=raw=>Array.from(raw.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)).map((m,i,all)=>{const end=i+1<all.length?all[i+1].index:raw.length,body=raw.slice(m.index,end),split=Math.min(...[body.indexOf(":="),body.indexOf(" where")].filter(x=>x>=0));return{name:m[3],kind:m[2],private:!!m[1],header:body.slice(0,split),complete:body};});
 const oldDecls=statements(source),newDecls=statements(repaired);
 const errors=Array.from(log.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)).map(x=>({line:+x[1],column:+x[2],message:x[3],log_offset:x.index}));
 const expectedLines=[57,60,63,66,69,72,74,102,104,110,112,118,120,126,128,134,136,142,144];
 const rows=[],eq=(id,a,b)=>rows.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 eq("old-source-bytes",describe(source).bytes,16767);eq("new-source-bytes",describe(repaired).bytes,16919);eq("exact-added-bytes",describe(repaired).bytes-describe(source).bytes,152);
 eq("edit-count",occurrences.length,19);eq("exact-inverse",repaired.split(after).join(before)===source,true);
 eq("actual-error-lines",errors.map(x=>x.line),expectedLines);eq("actual-error-kinds",Array.from(new Set(errors.map(x=>x.message))),["unsolved goals"]);
 eq("declarations-count",oldDecls.length,17);eq("definition-count",oldDecls.filter(x=>x.kind==="def").length,5);eq("theorem-count",oldDecls.filter(x=>x.kind==="theorem").length,12);
 const changed=[];
 oldDecls.forEach((a,i)=>{const b=newDecls[i];eq("declaration-header:"+a.name,b.header,a.header);if(a.complete!==b.complete)changed.push(a.name);if(a.kind==="def")eq("complete-definition:"+a.name,b.complete,a.complete);});
 eq("exact-two-changed-bodies",changed,["projected_new_tag_fixed","next_projection"]);
 for(const a of oldDecls.filter(x=>x.kind==="theorem"&&!changed.includes(x.name)))eq("unchanged-theorem-body:"+a.name,newDecls.find(x=>x.name===a.name).complete,a.complete);
 const prints=x=>x.split("\n").filter(l=>l.startsWith("#print axioms "));eq("ordered-five-prints",prints(repaired),prints(source));eq("print-count",prints(repaired).length,5);
 eq("imports-unchanged",repaired.split("\n").filter(l=>l.startsWith("import ")),source.split("\n").filter(l=>l.startsWith("import ")));
 eq("source-options-unchanged",repaired.split("\n").filter(l=>l.startsWith("set_option ")),source.split("\n").filter(l=>l.startsWith("set_option ")));
 eq("no-holes-or-axiom-declarations",/\b(sorry|admit)\b|^axiom\s/m.test(repaired),false);
 eq("new-finite-tactic-count",repaired.split("decide +kernel").length-1,source.split("decide +kernel").length-1);
 const endings=occurrences.map((x,i)=>({...x,error_line:errors[i].line,new_utf16_offset:x.old_utf16_offset+i*8,new_utf8_offset:x.old_utf8_offset+i*8,declaration:starts.filter(d=>d.start<x.old_utf16_offset).at(-1).name}));
 eq("repair-sites-follow-diagnostic-lines",endings.every(x=>x.old_end_line===x.error_line+1),true);
 const delta={schema:"p196.nine_alias.fin_normalization_repair1.exact_source_delta.v1",old:describe(source),current:describe(repaired),kind:"PROOF_ONLY_ADD_REFLEXIVITY_AFTER_EXISTING_SIMPLIFICATION",changed_bodies:changed,edits:endings,operations:19,inserted_bytes:152,all_17_headers_unchanged:true,all_5_definitions_unchanged:true,all_12_theorem_statements_unchanged:true,other_10_theorem_bodies_unchanged:true,all_5_prints_unchanged:true,exact_forward:true,exact_inverse:true,compiler_calls:0,finite_query_calls:0,old_proof_calls:0};
 return{source:repaired,delta,checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,error_sites:errors,definitions:oldDecls.filter(x=>x.kind==="def").map(x=>x.name),theorem_names:oldDecls.filter(x=>x.kind==="theorem").map(x=>x.name),declaration_headers:oldDecls.map(x=>({name:x.name,kind:x.kind,private:x.private,header:x.header})),prints:prints(source)};
}