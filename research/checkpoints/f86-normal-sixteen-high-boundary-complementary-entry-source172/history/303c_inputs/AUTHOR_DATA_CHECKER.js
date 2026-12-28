function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function expandText(text,templates){
 function atomAt(t,p){while(/\s/.test(t[p]||"")&&p<t.length)p++;const start=p;if(t[p]==="("){let depth=0;do{if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}while(depth&&p<t.length);if(depth)throw Error("Unbalanced term");return{arg:t.slice(start,p),end:p};}const m=t.slice(p).match(/^[A-Za-z_][A-Za-z0-9_'.]*|^[0-9]+/);if(!m)throw Error("Missing atom near "+t.slice(p,p+70));return{arg:m[0],end:p+m[0].length};}
 function one(t,name,def){let out="",at=0,scan=0;for(;;){const ix=t.indexOf(name,scan);if(ix<0)break;const before=t[ix-1]||"",after=t[ix+name.length]||"";if(/[A-Za-z0-9_'.]/.test(before)||/[A-Za-z0-9_'.]/.test(after)){scan=ix+name.length;continue;}let p=ix+name.length;const vals=[];for(const _ of def.args){const a=atomAt(t,p);vals.push(a.arg);p=a.end;}const map=Object.fromEntries(def.args.map((v,j)=>[v,"("+vals[j]+")"]));const body=def.body.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,w=>map[w]??w);out+=t.slice(at,ix)+"("+body+")";at=p;scan=p;}return out+t.slice(at);}
 let t=text;for(const [name,def] of Object.entries(templates))t=one(t,name,def);return t;
}
function verifyHighBoundaryComplementaryPacket(files,H){
 const records=[],check=(id,pass)=>records.push({id,pass:!!pass}),read=n=>JSON.parse(files[n]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=(t,r)=>{const f=H.fingerprint(t);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>f[k]===r[k]);};
 function args(t){let out=[],depth=0,start=-1;for(let i=0;i<t.length;i++){if(t[i]==="("){if(depth===0)start=i+1;depth++;}else if(t[i]===")"){depth--;if(depth===0){const m=t.slice(start,i).match(/^\s*([A-Za-z0-9_' ]+)\s*:/);if(!m)throw Error("Binder parse");out.push(...m[1].trim().split(/\s+/));}}}if(depth)throw Error("Unbalanced telescope");return out;}
 const recipe=read("AUTHOR_DATA_INPUT_RECIPE.json"),scope=read("SOURCE_SCOPE.json"),types=read("PUBLIC_TYPES.json"),c=read("CONSTRUCTION.json"),dep=read("DEPENDENCY_BINDINGS.json"),templates=read("LITERAL_TEMPLATES.json");
 for(const r of recipe.inputs)check("whole_input/"+r.file,typeof files[r.file]==="string"&&fp(files[r.file],r));
 const source=files["source/NormalSixteenHighBoundaryComplementaryEntry.lean"],audit=files["source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"],s=decls(source),a=decls(audit);
 const ps=decls(files["parent/source.lean"]),pa=decls(files["parent/FullTypeAudit.lean"]);
 check("current_source",fp(source,scope.source));check("current_audit",fp(audit,scope.audit));
 check("source_only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.new_object===null&&!scope.native_acceptance);
 check("parent_remains_uncompiled",scope.parent_source.compiled===false&&scope.parent_source.new_object===null&&read("parent/SOURCE_SCOPE.json").status==="SOURCE_ONLY_UNCOMPILED");
 check("no_new_native_or_finite_sweep",scope.new_native_executions===0&&scope.finite_sweeps===0);
 check("no_pool_admission",scope.canonical_pool_admission===false&&scope.P196==="UNDECIDED");
 check("source_claim_f6",scope.source_claim.agentNumber===468&&scope.source_claim.owner==="bowen"&&scope.source_claim.fence===6&&same(scope.source_claim,read("SOURCE_CLAIM.json").task));
 check("exact_single_project_import",same([...source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["NormalSixteenMatchedReturnHighBoundary"]));
 check("declaration_counts",s.length===11&&s.filter(x=>x.private).length===7&&s.filter(x=>!x.private&&x.name!=="ComplementaryPolarityEntry").length===3);
 check("no_trust_shortcut",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
 check("three_source_axiom_queries",(source.match(/^#print axioms /gm)||[]).length===3);
 check("three_literal_axiom_queries",(audit.match(/^#print axioms /gm)||[]).length===3);
 check("parent_source_whole",fp(files["parent/source.lean"],dep.parent_source));check("parent_audit_whole",fp(files["parent/FullTypeAudit.lean"],dep.parent_audit));
 check("parent_readback_whole",fp(files["parent/SOURCE_READBACK.json"],dep.parent_readback));
 check("parent_candidate_join",read("parent/SOURCE_READBACK.json").candidate.commit===scope.parent_source.commit);
 check("five_exact_copies",c.copies.length===5);
 for(const x of c.copies){check("copy_current/"+x.name,source.slice(x.source_start,x.source_start+x.character_length)===x.text&&fp(x.text,x));check("copy_parent/"+x.name,files["parent/source.lean"].slice(x.parent_start,x.parent_start+x.character_length)===x.text);check("copy_unique/"+x.name,source.split(x.text).length===2&&files["parent/source.lean"].split(x.text).length===2);}
 check("two_new_private_helpers",c.new_private_helpers.length===2);
 for(const x of c.new_private_helpers){const d=s.find(y=>y.name===x.name);check("new_private_header/"+x.name,d.header===x.complete_header);check("new_private_proof/"+x.name,d.proof===x.complete_proof&&d.block===x.complete_block&&fp(d.block,x));}
 check("exact_polarity_definition",source.includes(c.definition.text)&&decls(c.definition.text)[0].proof.trim()===templates.ComplementaryPolarityEntry.body);
 check("explicit_lowC_conditional",templates.ComplementaryPolarityEntry.body.includes("b = 0 → carry (nextColumns (nextColumns q L) (L + 1)) i = 1"));
 check("free_polarity_bit_retained",templates.ComplementaryPolarityEntry.body.includes("b ≤ 1")&&!templates.ComplementaryPolarityEntry.body.startsWith("b = 0"));
 const arities=[13,14,51];
 for(let i=0;i<types.public_interfaces.length;i++){const x=types.public_interfaces[i],ds=s.find(d=>d.name===x.name),da=a.find(d=>d.name==="literal_"+x.name),p=c.public_proofs.find(p=>p.name===x.name);
 check("complete_source_type/"+x.name,ds.header.trimEnd()===x.complete_source_type);
 check("complete_literal_type/"+x.name,da.header.trimEnd()===x.complete_literal_type);
 check("argument_order/"+x.name,same(args(ds.telescope),x.args)&&same(args(da.telescope),x.args)&&x.args.length===arities[i]);
 check("public_proof/"+x.name,ds.proof===p.complete_proof&&fp(ds.block,p));
 check("literal_application/"+x.name,da.proof.includes(x.name+" "+x.args.join(" ")));
 if(i<2)check("generic_literal_expansion/"+x.name,expandText(x.complete_source_type,templates).replace("theorem "+x.name,"theorem literal_"+x.name)===x.complete_literal_type);
 }
 check("arities13_14_51",same(types.public_interfaces.map(x=>x.arity),arities));
 const current=s.filter(x=>!x.private).at(-1),old=ps.filter(x=>!x.private).at(-1),ca=a.at(-1),oldA=pa.at(-1);
 check("actual51_telescope_exact",current.telescope===old.telescope&&args(current.telescope).length===51);
 check("literal51_telescope_exact",ca.telescope===oldA.telescope);
 check("whole_source_parent_retained",current.type.startsWith("("+old.type+")"));
 check("whole_literal_parent_retained",ca.type.startsWith("("+oldA.type+")"));
 check("new_literal_suffix_exact",ca.type==="("+oldA.type+")"+expandText(current.type.slice(old.type.length+2),templates));
 check("same_selected_j_base_run",current.proof.includes("obtain ⟨j,base,after,returned,next,noEleven,highBoundary,run,later⟩")&&current.proof.includes("⟨j,base,after,returned,next,noEleven,highBoundary,?_,run,later⟩"));
 check("same_eight_guards",current.proof.includes("intro q30 u31 q32 u33 q34 q35 u37 u39"));
 check("whole_previous_return",current.proof.includes("refine ⟨previous,?_⟩"));
 check("two_following_nines_are_conditional",current.proof.includes("intro high firstNine secondNine")&&current.type.includes("Q U L (j + 1) = 9 → Q U L (j + 2) = 9 →"));
 check("strict_room_derived_not_added",current.proof.includes("(highBoundary high).2.2.2.1")&&current.proof.includes("future_room_from_ancestor V W L j hWV hLW room")&&!/\bomega\b/.test(current.proof));
 const supplier=decls(files["supplier/ComplementaryFutureNineStep.lean"]).find(x=>x.name===c.checked_supplier.endpoint);
 check("exact_checked_supplier_header",supplier.header===c.checked_supplier.complete_public_header);
 check("checked_supplier18_arguments",args(supplier.telescope).length===18);
 check("exact_supplier_source",fp(files["supplier/ComplementaryFutureNineStep.lean"],c.checked_supplier.source));
 check("exact_supplier_audit",fp(files["supplier/ComplementaryFutureNineStepAudit.lean"],c.checked_supplier.audit));
 check("supplier_receipt_success",read("supplier/LEAN_VERIFICATION.json").status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
 check("supplier_object_import_join",same(c.checked_supplier.object,c.checked_supplier.current_parent_object_binding));
 const origins=read("supplier/ORIGINAL_SOURCE_READBACK.json").current_components.filter(x=>x.module==="ComplementaryFutureNineStep");
 check("supplier_original_source_object_join",origins.length===1&&same(origins[0].object,c.checked_supplier.object)&&origins[0].source.sha256===c.checked_supplier.source.sha256);
 check("direct_existing_supplier_call",source.split(c.checked_supplier.application).length===2);
 check("supplier_proof_not_copied",!source.includes(supplier.proof.trim()));
 const bridge=s.find(x=>x.name==="high_future_two_nines_enter_complementary");
 check("lowC1_retained_before_reuse",bridge.type.includes("carry (nextColumns (nextColumns q L) (L + 1)) (i + 2) = 1"));
 check("conditional_next_polarity_preserved",bridge.type.includes("q (i + 3) = 9 →")&&bridge.type.includes("ComplementaryPolarityEntry q L (i + 3) b"));
 check("conditional_next_lowC_one_minus_bit",bridge.type.includes("(i + 3) = 1 - b"));
 const hist=read("history/ACTUAL_ROOM_DRAFT_ISOLATION.json");
 check("unexecuted_draft_preimage_whole",fp(files["history/ACTUAL_ROOM_DRAFT_PREIMAGE.lean.txt"],hist.before)&&hist.native_executions===0);
 const inverse=source.replace(hist.helper_added,"").replace(hist.actual_replacement.after,hist.actual_replacement.before);
 check("complete_room_draft_inverse",inverse===files["history/ACTUAL_ROOM_DRAFT_PREIMAGE.lean.txt"]);
 check("history_has_no_new_axiom_or_premise",hist.public_types_unchanged&&hist.literal_audit_unchanged);
 check("missing_parent_object_explicit",dep.source_only_import_cone.missing_object==="NormalSixteenMatchedReturnHighBoundary.olean"&&dep.source_only_import_cone.no_current_native_overlay_or_physical_revalidation);
 const failed=records.filter(x=>!x.pass);return {schema:1,status:failed.length?"FAIL_CURRENT_SOURCE_DATA":"PASS_CURRENT_SOURCE_DATA_UNCOMPILED",check_count:records.length,passed:records.length-failed.length,failed:failed.length,records,scope:"Current pure source/interface/copy/supplier binding DATA. Parent120 和 historical supplier/native suites are retained without rerun.",native_executions:0,compiled:false};
}
