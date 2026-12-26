function reviewSource35Repair(I,H){
const checks=[],ck=(id,p,detail)=>checks.push({id,pass:!!p,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const r=I.records,s=r.source.content,a=r.audit.content,b=r.baseline_source.content,ba=r.baseline_audit.content,d=JSON.parse(r.delta.content),p=JSON.parse(r.prior.content),api=JSON.parse(r.api.content),f=JSON.parse(r.failure_binding.content),acc=JSON.parse(r.saved_acceptance.content),cp=JSON.parse(r.checkpoint.content),diag=r.diagnostic.content,P="f2ead26d6bbf3e20180516952c836bc8d37152b3",BP="dfc4ee2838d074f3add068d1959e501ae50c076e",M="P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint";
for(const [n,v]of Object.entries(r))ck("input_pin."+n,pin(v.content,v.pin));
ck("current_paired_origins",I.reviewed_commit===P&&r.source.commit===P&&r.audit.commit===P);
ck("prior_genuine_review",p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.reviewed_commit===BP&&p.checks_failed===0&&p.blockers.length===0&&p.native_acceptance===false);
ck("baseline_source_origin",r.baseline_source.commit===p.source.commit&&r.baseline_source.path===p.source.path&&pin(b,p.source));
ck("baseline_audit_origin",r.baseline_audit.commit===p.audit.commit&&r.baseline_audit.path===p.audit.path&&pin(ba,p.audit));
ck("delta_before_after",d.baseline_commit===BP&&pin(b,d.before)&&pin(s,d.after)&&d.changes.length===2);
let cur=b;for(const x of d.changes){ck("one_forward_frame."+x.id,cur.split(x.before).length-1===1);cur=cur.replace(x.before,x.after);}ck("whole_source_forward",cur===s);
for(const x of [...d.changes].reverse()){ck("one_inverse_frame."+x.id,cur.split(x.after).length-1===1);cur=cur.replace(x.after,x.before);}ck("whole_source_inverse",cur===b);
ck("exact_size_delta",H(s).bytes-H(b).bytes===330);ck("audit_unchanged",a===ba);
const extract=t=>{const matches=Array.from(t.matchAll(/^(private )?theorem (\w+)\b/gm));return matches.map((m,i)=>{let end=i+1<matches.length?matches[i+1].index:t.indexOf("\n#print",m.index);if(end<0)end=t.length;let txt=t.slice(m.index,end);const doc=txt.indexOf("\n/--");if(doc>=0)txt=txt.slice(0,doc);txt=txt.trimEnd();return{name:m[2],private:!!m[1],text:txt,header:txt.slice(0,txt.indexOf(":=")),proof:txt.slice(txt.indexOf(":=")+2)};});};
const ds=extract(s),db=extract(b);ck("same_five_declarations",eq(ds.map(x=>x.name),db.map(x=>x.name))&&ds.length===5);
for(let i=0;i<ds.length;i++)ck("header_unchanged."+ds[i].name,ds[i].header===db[i].header);
const changed=ds.filter((x,i)=>x.text!==db[i].text).map(x=>x.name);ck("exact_two_changed_bodies",eq(changed,["fifth_scalar","three_nongrowing_fifth_columns"]));
for(const n of ["folded_step","growing_fifth_scalar","growing_parent_fifth_column"])ck("whole_declaration_unchanged."+n,ds.find(x=>x.name===n).text===db.find(x=>x.name===n).text);
const scalar=ds.find(x=>x.name==="fifth_scalar").proof;
for(const [X,v]of [["X","r"],["Y","s"],["Z","t"]])ck("explicit_bound_reference."+X,scalar.includes("have h"+X+"b : "+X+" ≤ 9 := Nat.le_trans (by omega : "+X+" ≤ "+X+"+"+v+") h"+X));
ck("three_transitivity_uses",(scalar.match(/Nat\.le_trans/g)||[]).length===3);
ck("same_scalar_branches",scalar.includes("by_cases he0 : e=0\n  · omega\n  · have he1 : e=1 := by omega\n    omega"));
const ng=ds.find(x=>x.name==="three_nongrowing_fifth_columns").proof;
const normalized=["hxc","hr","hxlow","hxback","hxe","hyc","hs","hylow","hyback","hye","hzc","ht","hzlow","hzback","hze"];
const nm=/simp only \[hfour, Nat\.add_zero\] at\s+([A-Za-z0-9_\s]+?)\n  have hX/.exec(ng);
ck("closed_fifth_index_equality",ng.includes("have hfour : 4+1=5 := rfl"));
ck("exact_fifteen_fact_normalization",!!nm&&eq(nm[1].trim().split(/\s+/),normalized));
ck("normalization_before_arithmetic",ng.indexOf("simp only [hfour, Nat.add_zero]")<ng.indexOf("have hX :"));
ck("original_three_actual_folded_steps",(ng.match(/folded_step [xyz] W 4/g)||[]).length===3);
ck("same_actual_carries_scalar_call",ng.includes("exact fifth_scalar (x 4) (y 4) (z 4)\n    (carry x (W-5)) (carry y (W-5)) (carry z (W-5))\n    (carry y 5) e hr hs ht he hX hY hZ hXY hYZ hylow hZQ"));
const directives=(t,k)=>Array.from(t.matchAll(new RegExp("^"+k+" (.+)$","gm")),m=>m[1]);
ck("imports_exact",eq(directives(s,"import"),["P196.Foundations.LychrelDigitSums"])&&eq(directives(s,"import"),directives(b,"import"))&&eq(api.imports,p.imports));
ck("options_exact",eq(directives(s,"set_option"),directives(b,"set_option"))&&eq(directives(s,"set_option"),["autoImplicit false","Elab.async false"]));
ck("namespace_exact",eq(directives(s,"namespace"),[M])&&eq(directives(s,"end"),[M]));
ck("audit_import_exact",eq(directives(a,"import"),[M]));
ck("no_holes_or_tactic_bypass",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|run_tac|implemented_by)\b/.test(s+"\n"+a));
ck("no_linter_escape",!/set_option\s+(?:linter|warningAsError)/.test(s+"\n"+a));
const pm=Array.from(s.matchAll(/^theorem (\w+)\b/gm)),am=Array.from(a.matchAll(/^example\b/gm)),types=[],endpoints=pm.map(m=>M+"."+m[1]);
ck("two_public_endpoints",pm.length===2&&am.length===2&&eq(endpoints,p.endpoints)&&eq(endpoints,api.endpoints));
for(let i=0;i<pm.length;i++){
const m=pm[i],n=am[i],fqn=endpoints[i],rs=s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)),ra=a.slice(n.index+n[0].length,a.indexOf(":=",n.index+n[0].length)),full=rs.trim(),expanded=ra.trim(),header=full.slice(0,full.indexOf(" :\n")),args=Array.from(header.matchAll(/\(([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*)\s*:/g),z=>z[1].trim().split(/\s+/)).flat();
ck("full_literal_type."+fqn,full===expanded&&full===api.full_public_types[fqn]&&expanded===api.full_expanded_types[fqn]);
ck("prior_full_type."+fqn,full===p.full_public_types[fqn]&&expanded===p.full_expanded_types[fqn]);
ck("raw_maps."+fqn,rs===api.raw_public_types[fqn]&&ra===api.raw_expanded_types[fqn]);
ck("type_pin."+fqn,pin(full,api.type_pins[fqn]));
ck("caller_order."+fqn,eq(args,p.argument_order[fqn])&&eq(args,api.argument_order[fqn])&&args.length===[22,16][i]);
const start=a.indexOf(":=",n.index+n[0].length)+2,end=i+1<am.length?am[i+1].index:a.indexOf("#print",start),application=a.slice(start,end).trim().replace(/\s+/g," ");
ck("exact_audit_application."+fqn,application===fqn+" "+args.join(" "));
types.push({fqn,raw_source:rs,raw_audit:ra,full_source:full,full_audit:expanded,raw_equal:rs===ra,pin:H(full),arguments:args,audit_application:application});
}
ck("raw_layout_truthful",types.every(t=>!t.raw_equal)&&api.raw_source_audit_types_equal===false&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
const sc=Array.from(s.matchAll(/^#print axioms (.+)$/gm)),ac=Array.from(a.matchAll(/^#print axioms (.+)$/gm));
ck("source_axiom_commands",eq(sc.map(x=>x[1]),endpoints)&&eq(api.source_axiom_commands,endpoints));
ck("audit_axiom_commands",eq(ac.map(x=>x[1]),endpoints)&&eq(api.audit_axiom_commands,endpoints));
ck("source_prints_inside_namespace",sc.every(x=>x.index>s.indexOf("namespace "+M)&&x.index<s.lastIndexOf("end "+M)));
for(const role of ["source","audit"]){ck("api_role."+role,api[role].commit===P&&api[role].path===r[role].path&&pin(r[role].content,api[role]));ck("checkpoint_role."+role,cp[role].commit===P&&pin(r[role].content,cp[role]));}
ck("saved_diagnostic_identity",r.diagnostic.commit===f.saved_diagnostics.commit&&r.diagnostic.path===f.saved_diagnostics.path&&pin(diag,f.saved_diagnostics));
ck("saved_acceptance_identity",r.saved_acceptance.commit===f.saved_original_acceptance_record.commit&&r.saved_acceptance.path===f.saved_original_acceptance_record.path&&pin(r.saved_acceptance.content,f.saved_original_acceptance_record));
ck("prior_review_failure_binding",r.prior.commit===f.baseline_source_review.commit&&r.prior.path===f.baseline_source_review.path&&pin(r.prior.content,f.baseline_source_review));
ck("original_identity_exact",eq(f.original,acc.identity)&&f.original.run_id===51931467512&&f.original.job_id===160561254940&&f.original.run_attempt===1);
ck("closed_original_terminal",acc.original_terminal.status==="CLOSED"&&acc.original_terminal.original_terminal_acquisitions===1);
ck("actual_original_partition",eq(f.original_partition,acc.partition)&&eq(acc.partition,{accepted:["NineFourteenOneElevenIncomingProfile"],failed:["Source35FifthColumnConstraint"],unattempted:["NineTwoSevenAffineIncomingProfile"]}));
ck("accepted_module_not_source35",acc.accepted.length===1&&acc.accepted[0].module.endsWith(".NineFourteenOneElevenIncomingProfile")&&acc.full_cohort_native_acceptance===false);
ck("accepted_three_stages",eq(acc.stages.slice(0,3).map(x=>[x.name,x.status,x.returncode]),[["01-compile","PASS",0],["01-replay","PASS",0],["01-audit","PASS",0]]));
ck("source35_compile_failed",acc.stages.length===4&&acc.stages[3].name==="02-compile"&&acc.stages[3].status==="FAILED"&&acc.stages[3].returncode===1&&acc.stages[3].module===M);
const errs=Array.from(diag.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g),m=>({line:Number(m[1]),column:Number(m[2]),message:m[3]}));
ck("eleven_saved_errors",errs.length===11);
ck("three_unused_bound_errors",eq(errs.filter(x=>x.message.startsWith("unused variable")).map(x=>[x.line,/unused variable .(h[XYZ])./.exec(x.message)?.[1]]),[[41,"hX"],[41,"hY"],[41,"hZ"]]));
ck("eight_omega_errors",eq(errs.filter(x=>x.message.startsWith("omega")).map(x=>x.line),[89,90,91,92,93,94,95,96]));
ck("diagnostic_distinct_index_atoms",diag.includes("carry x (W - (4 + 1))")&&diag.includes("carry x (W - 5)")&&diag.includes("carry y 5")&&diag.includes("carry z 5"));
ck("failed_axiom_output_not_acceptance",diag.includes("sorryAx")&&f.error_recovery_sorryAx_is_not_acceptance===true&&f.Source35_object_accepted===false);
ck("current_native_pending",api.native_acceptance===false&&cp.native_acceptance===false&&d.native_acceptance===false&&f.native_acceptance===false);
ck("caller_attachment_still_outstanding",cp.original_caller_attachment==="UNRESOLVED"&&p.original_caller_attachment.startsWith("OUTSTANDING")&&s.includes("This file does not prove original caller attachment."));
return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,types,changed_declarations:changed,preserved_declarations:ds.filter((x,i)=>x.text===db[i].text).map(x=>x.name),declaration_headers_unchanged:ds.length,diagnostic_errors:errs,normalized_fact_names:normalized,native_acceptance:false,operations:{lean:0,python:0,native:0,original_endpoints:0,binary_reads:0,validators:0,old_scalar_reruns:0,source_edits:0,gate_changes:0,ref_mutations:0}};
}

// Call reviewSource35Repair(input, H), with the authenticated hash support recorded in VERIFIER_INPUT_MANIFEST.json.
// This verifier performs text/hash checks only; it invokes no native proof, original endpoint, filesystem or network operation.
