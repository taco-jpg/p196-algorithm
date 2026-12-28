const reviewTask19 = function reviewTask19(B,I,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),J=n=>JSON.parse(B[n]),M=n=>JSON.parse(I.metadata["$"+n].body);
 for(const[n,r]of Object.entries(I.references))ck("whole_reference_"+n,eq(H(B[n]),pin(r)));
 for(const[n,r]of Object.entries(I.metadata))ck("whole_metadata_"+n,eq(H(r.body),pin(r)));
 const s=B["sources/NongrowingReturnObstructions.lean.txt"],a=B["sources/ImportedAudit.lean.txt"],p=B["proof-only/NongrowingReturnObstructions.lean.txt"],o=B.old_source,oa=B.original_audit,d=J("REPAIR_DELTA.json"),ad=J("ADMISSION_ADAPTER.json"),api=J("API_BINDINGS.json"),bind=J("CURRENT_BINDING.json"),prior=J("historical_review"),author=J("AUTHOR_REPORT.json"),receipt=J("PUBLICATION_READBACK.json");
 ck("core_actual",M("core").sha===I.core&&M("core").tree.sha===bind.source_tree);
 ck("author_chain",M("author").sha===I.author&&eq(M("author").parents.map(x=>x.sha),[I.core])&&M("final").sha===I.final&&eq(M("final").parents.map(x=>x.sha),[I.author]));
 ck("core8_add",M("core_diff").files.length===8&&M("core_diff").files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 ck("author9_add",M("author_diff").files.length===9&&M("author_diff").files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 ck("receipt_only_final",M("final_diff").files.length===1&&M("final_diff").files[0].status==="added"&&M("final_diff").files[0].filename===I.prefix+"/PUBLICATION_READBACK.json"&&M("final_diff").files[0].sha===H(B["PUBLICATION_READBACK.json"]).git_blob);
 for(const[k,t]of[["sources/NongrowingReturnObstructions.lean.txt",s],["sources/ImportedAudit.lean.txt",a],["proof-only/NongrowingReturnObstructions.lean.txt",p]])ck("actual_current_leaf_"+k,M("core_diff").files.some(x=>x.filename===I.prefix+"/"+k&&x.sha===H(t).git_blob));
 ck("actual_original_source_leaf",M("old").sha===I.old.commit&&M("old_diff").files.some(x=>x.filename===I.old.path&&x.sha===H(o).git_blob));
 ck("actual_original_audit_leaf",M("audit_origin").sha===I.original_audit.commit&&M("audit_origin_diff").files.some(x=>x.filename===I.original_audit.path&&x.sha===H(oa).git_blob));
 ck("current_source_origin",bind.source_origin.commit===I.core&&bind.source_origin.path===I.prefix+"/sources/NongrowingReturnObstructions.lean.txt"&&eq(pin(bind.source_origin),H(s)));
 ck("current_printed_audit_origin",bind.audit_origin.commit===I.core&&bind.audit_origin.path===I.prefix+"/sources/ImportedAudit.lean.txt"&&eq(pin(bind.audit_origin),H(a)));
 ck("original_audit_prefix_authority",eq(bind.original_audit_prefix_authority,I.original_audit)&&bind.printed_audit_is_new_explicit_admission_snapshot===true&&eq(H(oa),pin(I.original_audit)));
 ck("exact_source_lengths",H(o).bytes===16657&&H(p).bytes===16769&&H(s).bytes===17342&&H(oa).bytes===2802&&H(a).bytes===3375);
 ck("proof_pair_pins",eq(H(p),pin(d.proof_only_source))&&eq(H(o),pin(d.original_source)));
 ck("exact_two_proof_frames",d.frames.length===2&&d.proof_byte_delta===112&&H(p).bytes-H(o).bytes===112);
 let f=o,b=p;
 for(const q of d.frames){ck("unique_forward_"+q.id,f.split(q.before).length===2);f=f.replace(q.before,q.after);}
 for(const q of [...d.frames].reverse()){ck("unique_inverse_"+q.id,b.split(q.after).length===2);b=b.replace(q.after,q.before);}
 ck("full_proof_forward",f===p);ck("full_proof_inverse",b===o);
 const decl=t=>{const m=[...t.matchAll(/^(private )?(def|theorem) ([A-Za-z_][A-Za-z_0-9]*)/gm)];return Object.fromEntries(m.map((x,i)=>[x[3],{private:!!x[1],header:t.slice(x.index,t.indexOf(":=",x.index)),body:t.slice(x.index,m[i+1]?.index??(t.indexOf("\nend ",x.index)<0?t.length:t.indexOf("\nend ",x.index)))}]));},old=decl(o),cur=decl(p),changed=["two_eleven_nine_width_six","actual196_two_eleven_nine_incoming"];
 ck("all23_names",Object.keys(cur).length===23&&eq(Object.keys(cur),Object.keys(old)));
 ck("only_two_changed_bodies",eq(Object.keys(cur).filter(n=>cur[n].body!==old[n].body),changed));
 for(const n of Object.keys(cur))ck("literal_header_"+n,cur[n].header===old[n].header&&cur[n].private===old[n].private);
 ck("other21_declarations",d.unchanged_declarations.length===21&&eq([...d.unchanged_declarations].sort(),Object.keys(cur).filter(n=>!changed.includes(n)).sort()));
 for(const n of d.unchanged_declarations)ck("literal_body_"+n,cur[n].body===old[n].body);
 const blockPins={};
 for(const q of d.frames){
  const x=cur[q.declaration].body,y=old[q.declaration].body,ix=x.indexOf(q.after),iy=y.indexOf(q.before);
  const prefix=x.slice(0,ix),tail=x.slice(ix+q.after.length).trimEnd();
  blockPins[q.id]={prefix:H(prefix),tail:H(tail)};
  ck("literal_prefix_"+q.id,ix===iy&&prefix===y.slice(0,iy)&&eq(H(prefix),q.unchanged_declaration_prefix_pin));
  ck("literal_tail_"+q.id,tail===y.slice(iy+q.before.length).trimEnd()&&eq(H(tail),q.unchanged_negative_and_remaining_tail_pin));
 }
 ck("width_same_proposition",d.frames[0].after===d.frames[0].before.replace("  by_contra hsmall\n","  by_cases hsmall : 6 ≤ W\n  · exact hsmall\n  apply False.elim\n"));
 ck("carry_same_proposition",d.frames[1].after===d.frames[1].before.replace("    by_contra hn\n","    by_cases hn : carry (columnSum p L) L = 0\n    · exact hn\n    apply False.elim\n"));
 ck("width_negative_parity_tail",cur.two_eleven_nine_width_six.body.includes("have hW5 : W = 5 := by omega")&&cur.two_eleven_nine_width_six.body.includes("have hcentral := ha.2.2.2.2 2 (by omega) (by omega)\n  rw [h2] at hcentral\n  omega"));
 ck("same_actual_growing_exclusion",cur.actual196_two_eleven_nine_incoming.body.includes("exact actual196_eleven_eighteen_impossible (k-1) L p hcanP hL5 hp0 hp1"));
 ck("same_width_bound_before_exclusion",cur.actual196_two_eleven_nine_incoming.body.includes("have hW6 := two_eleven_nine_width_six (columnSum d W) W haD hW h2")&&cur.actual196_two_eleven_nine_incoming.body.includes("have hLW : L+1 = W := by")&&cur.actual196_two_eleven_nine_incoming.body.includes("have hL5 : 5 ≤ L := by omega"));
 ck("same_ng_width_and_join",cur.actual196_two_eleven_nine_incoming.body.includes("simpa only [nextWidth,if_pos hng] using hnextP")&&cur.actual196_two_eleven_nine_incoming.body.includes("simpa only [hjoinP 3 (by omega)] using he"));
 ck("same573_suffix_pin",H(ad.same_exact_suffix).bytes===573&&eq(H(ad.same_exact_suffix),ad.suffix_pin));
 ck("source_adapter_full_forward_inverse",s===p+ad.same_exact_suffix&&s.slice(0,-ad.same_exact_suffix.length)===p);
 ck("audit_adapter_full_forward_inverse",a===oa+ad.same_exact_suffix&&a.slice(0,-ad.same_exact_suffix.length)===oa);
 ck("printed_audit_is_not_old_audit",a!==oa&&ad.original_audit_preserved_as_prefix_not_claimed_byte_identical===true);
 const publicNames=Object.keys(cur).filter(n=>!cur[n].private),eps=publicNames.map(n=>I.module+"."+n),ex=[...a.matchAll(/^example\b/gm)],raws={},rawa={},args={};
 ck("five_exact_endpoint_order",eps.length===5&&eq(eps,ad.endpoints)&&ex.length===5);
 for(let i=0;i<eps.length;i++){
  const n=publicNames[i],ep=eps[i],st=s.indexOf("theorem "+n)+("theorem "+n).length,raw=s.slice(st,s.indexOf(":=",st)),ast=ex[i].index+7,ar=a.slice(ast,a.indexOf(":=",ast));raws[ep]=raw;rawa[ep]=ar;
  const aa=[];let j=0;while(j<raw.length){while(/\s/.test(raw[j]||""))j++;if(raw[j]!=="(")break;let lev=1,e=j+1;for(;e<raw.length&&lev;e++){if(raw[e]==="(")lev++;else if(raw[e]===")")lev--;}const g=raw.slice(j+1,e-1);aa.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));j=e;}args[ep]=aa;
  ck("raw_source_audit_"+n,raw===ar);
  ck("raw_length_"+n,H(raw).bytes===[197,147,211,165,1125][i]);
  ck("callers_"+n,aa.length===[7,6,8,7,8][i]&&eq(aa,api.argument_order[ep])&&api.explicit_argument_counts[ep]===aa.length);
  ck("whole_explicit_imported_call_"+n,a.includes("\n  exact "+ep+" "+aa.join(" ")+"\n"));
 }
 const maps={full_public_types:Object.fromEntries(eps.map(ep=>[ep,raws[ep].trim()])),full_expanded_types:Object.fromEntries(eps.map(ep=>[ep,rawa[ep].trim()])),raw_public_types:raws,raw_expanded_types:rawa};
 for(const[k,v]of Object.entries(maps)){ck("api_"+k,eq(api[k],v));ck("binding_"+k,eq(bind[k],v));ck("historical_"+k,eq(prior[k],v));}
 ck("all_numeric_imported5",api.explicit_imported_types===5&&bind.explicit_imported_types===5&&prior.explicit_imported_types===5);
 const lines=(t,re)=>t.split("\n").filter(x=>re.test(x));
 ck("exact_five_source_prints",eq(lines(s,/^#print axioms /),eps.map(ep=>"#print axioms "+ep)));
 ck("exact_five_audit_prints",eq(lines(a,/^#print axioms /),eps.map(ep=>"#print axioms "+ep)));
 ck("old_source_audit_unprinted",lines(o,/^#print axioms /).length===0&&lines(oa,/^#print axioms /).length===0);
 ck("imports_literal",eq(lines(s,/^import /),lines(o,/^import /))&&lines(s,/^import /).length===2);
 ck("audit_import_literal",eq(lines(a,/^import /),lines(oa,/^import /))&&eq(lines(a,/^import /),["import "+I.module]));
 ck("strict_options_literal",eq(lines(s,/^set_option /),lines(o,/^set_option /))&&eq(lines(a,/^set_option /),lines(oa,/^set_option /))&&lines(s,/^set_option /).length===4);
 ck("no_current_by_contra",!/\bby_contra\b/.test(s));
 ck("no_standalone_decide",!/^\s+decide\s*$/m.test(s));
 ck("no_proof_escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque|partial)\s/m.test(s));
 ck("both_third_wraps_retained",raws[eps[4]].includes("[1,5,9+5*s,x]")&&raws[eps[4]].includes("s ≤ 1"));
 ck("both_full_carry_vectors",raws[eps[4]].includes("[0,0,0,s,a]")&&raws[eps[4]].includes("[0,0,1,1,b]"));
 ck("complete_fourth_cell",raws[eps[4]].includes("a = (x+s)/10 ∧ 1 = (x+b)/10 ∧")&&raws[eps[4]].includes("columnSum d W 3+10*(a+1) = 2*x+s+b"));
 ck("historical86_separate",prior.checks_passed===86&&prior.checks_failed===0&&prior.native_acceptance===false&&eq(H(B.historical_review),pin(d.historical_genuine)));
 ck("author136_returned157_separate",author.checks_passed===136&&author.checks_failed===0&&receipt.returned_reproduction.checks_passed===157&&receipt.returned_reproduction.checks_failed===0);
 ck("author_now_not_independent",author.old_native_pending_review_attribution.reviewer_now_repair_author===true&&author.old_native_pending_review_attribution.current_independent_approval===false);
 ck("no_native_promotion",bind.current_genuine===null&&bind.native_acceptance===false&&api.native_acceptance===false);
 ck("all_action_limits",Object.values(I.operations).every(x=>x===0));
 const consumer=J("current_task26_review"),used=consumer.dependencies.direct_imports.find(x=>x.module===I.module);ck("current_Task26_consumer_source_review",consumer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&consumer.source_origin_commit==="2e8dd3d3ec053d2c1427aba330f128dc55ee0b2a"&&consumer.native_acceptance===false);ck("current_consumed_211_type_and_callers",used.complete_consumed_raw_type===raws[eps[2]]&&eq(used.callers,args[eps[2]]));
 return{schema:"p196-r134-task19-current-repair-checks-v1",source_commit:I.core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,complete_maps:maps,endpoints:eps,argument_order:args,explicit_argument_counts:Object.fromEntries(eps.map(ep=>[ep,args[ep].length])),raw_type_pins:Object.fromEntries(eps.map(ep=>[ep,H(raws[ep])])),changed_declaration_segment_pins:blockPins,qualification:"Fresh bounded two-wrapper and printed-admission review. Historical Native11786+19 and author136/157 remain separate; no old mathematical or author suite was executed."};
};
